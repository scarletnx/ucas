/* SPDX-License-Identifier: GPL-3.0-or-later */
/*
 * Parser and statement driver.
 *
 * Expressions use a Pratt parser over the token arrays.  Where the math
 * reading and the programmer reading of a construct disagree, the parser
 * picks one by a fixed rule and says so with a note:
 *
 *   2x, 3(x+1), 2 sin x      juxtaposition multiplies, binding tighter than
 *                            * and /, so 1/2x is 1/(2x)
 *   sin x^2, sin 2x          a function name without parentheses takes the
 *                            following juxtaposition product as argument
 *   x(y + 1)                 multiplication when x is not a function
 *   xy                       x*y when xy is unknown and x, y are known
 *   |x|                      absolute value in operand position; | is
 *                            bitwise or in operator position
 *   a < b < c                (a < b) && (b < c)
 *   x = 0 inside an expr     comparison ==
 *   sqrt(n) on an integer    floor square root
 *   ^                        power; xor is "xor" or ⊕
 *   1/2                      exact: two integer literals that do not divide
 *                            give a real
 */
#include "ucas.h"
#include "nodesat.h"
#include "cfront.h"
#include "prove.h"
#include "texalu.h"
#include "texenc.h"
#include "props.h"
#include "dword.h"
#include "memk.h"
#include "mma.h"
#include "lperm.h"
#include "tcdot.h"
#include "winograd.h"
#include "fdot.h"
#include "stoch.h"
#include "adamfit.h"
#include "numsearch.h"
#include "ring.h"
#include "absalg.h"
#include "viz.h"
#include "xform.h"
#include "x86.h"
#include "fuse.h"
int node_aig_depth_check(nid root);	/* node.c: guard before bit-blasting */
nid mk_const_r_decimal(double v);	/* node.c: decimal-literal constant */
int homalg_command(struct P *p);	/* homalg.h */
int ec_command(struct P *p);	/* ec.h (absalg.h names a parameter I) */

#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

struct func *funcs;
int nfuncs;
static int capfuncs;

struct func *
func_find(uint32_t name)
{
	int i;

	for (i = 0; i < nfuncs; i++)
		if (funcs[i].name == name)
			return &funcs[i];
	return NULL;
}

struct func *
func_new(uint32_t name)
{
	struct func *f = func_find(name);

	if (f == NULL) {
		if (nfuncs == capfuncs) {
			capfuncs = capfuncs ? capfuncs * 2 : 32;
			funcs = xrealloc(funcs, (size_t)capfuncs * sizeof *funcs);
		}
		f = &funcs[nfuncs++];
	}
	memset(f, 0, sizeof *f);
	f->name = name;
	return f;
}

/* ---- parser state ---- */

#define MAXBIND 32
/* Deeply nested expressions otherwise recurse until the C stack overflows
 * (the parser in prefix/parse_expr and, for a built tree, the node.c tree
 * walks).  One shared cap keeps the limit and the error text consistent. */
#define EXPR_DEPTH_LIMIT 1600
struct P {
	struct toks *t;
	uint32_t i;
	struct func *fn;
	int autop;
	ty_t autoty;
	int abs_depth;
	int expr_depth;   /* expression nesting, bounded to keep the stack safe */
	int fnarg;
	int top_jux;
	int top_paren;    /* the last operand was parenthesized */
	int cmdargs;      /* stop at command option words */
	const char *const *xstop;  /* approx: more option words; 'in' stops */
	ty_t force_ty;    /* animate exec of 32-bit ...: free variables' type */
	int nb;
	uint32_t bname[MAXBIND];
	nid bval[MAXBIND];
	int sg_depth;     /* inside a subgroup operation's arguments */
	nid sgmask;       /* sg_active(m): the lanes that run, or 0 (all) */
	int sgops;        /* subgroup operations built so far */
	int fusepat;      /* parsing a fusion's pattern (parse_fuse) */
	/*
	 * Loop states (bit = slot) that follow a value per lane (cs_loop):
	 * a subgroup operation reads each one's copy in the other lanes, as a
	 * parameter's.  sgread: the loop slots subgroup operations have read
	 * across the lanes.
	 */
	uint64_t lanest, sgread;
	uint32_t lane_name[64], lane_from[64];	/* the state's, what it follows */
	ty_t lane_ty[64];
};

enum {
	BP_TERN = 1, BP_OR, BP_AND, BP_CMP, BP_BOR, BP_XOR, BP_BAND,
	BP_SHIFT, BP_ADD, BP_MUL, BP_UNARY, BP_JUX, BP_POW, BP_POST
};

static nid parse_expr(struct P *p, int minbp);

/* calc: loops, sums, recurrences, ODEs (calc_syntax.inc, included below) */
static nid calc_ident(struct P *p);
static int cs_is_block(struct P *p);
static nid calc_block(struct P *p);
static int calc_statement(struct P *p);
static int calc_command(struct P *p);
static int calc2_command(struct P *p);	/* calc2_syntax.inc */
static int alg_command(struct P *p);	/* alg_syntax.inc */
int ecff_command(struct P *p);		/* ecff_cmd.c: elliptic curves */

static int
pk(struct P *p)
{
	return p->t->kind[p->i];
}

static int
pk2(struct P *p)
{
	return p->i + 1 < p->t->n ? p->t->kind[p->i + 1] : T_EOF;
}

static void
adv(struct P *p)
{
	if (pk(p) != T_EOF)
		p->i++;
	diag_tok = p->i;
}

static int
accept(struct P *p, int k)
{
	if (pk(p) == k) {
		adv(p);
		return 1;
	}
	return 0;
}

static int
is_kw(struct P *p, const char *w)
{
	return tok_is(p->t, p->i, w);
}

static int
accept_kw(struct P *p, const char *w)
{
	if (is_kw(p, w)) {
		adv(p);
		return 1;
	}
	return 0;
}

static void
expect(struct P *p, int k)
{
	diag_tok = p->i;
	if (!accept(p, k))
		fail("expected '%s', found '%.*s'", tok_name(k),
		    pk(p) == T_EOF || pk(p) == T_NL ? 3 : (int)p->t->len[p->i],
		    pk(p) == T_EOF ? "end" : pk(p) == T_NL ? "eol" :
		    p->t->src + p->t->off[p->i]);
}

static void
skip_nl(struct P *p)
{
	while (pk(p) == T_NL)
		adv(p);
}

/* inside an expression: continue onto the next line only if it is indented */
static void
skip_cont(struct P *p)
{
	while (pk(p) == T_NL && p->i + 1 < p->t->n &&
	    p->t->kind[p->i + 1] != T_EOF) {
		uint32_t off = p->t->off[p->i + 1];
		if (off == 0 || p->t->src[off - 1] == '\n' ||
		    p->t->kind[p->i] != T_NL || p->t->src[p->t->off[p->i]] == ';')
			break;
		adv(p);
	}
}

static const char *
ttext(struct P *p, uint32_t i, size_t *n)
{
	*n = p->t->len[i];
	return p->t->src + p->t->off[i];
}

static uint32_t
tsym(struct P *p, uint32_t i)
{
	size_t n;
	const char *s = ttext(p, i, &n);

	if (n == 2 && (unsigned char)s[0] == 0xcf && (unsigned char)s[1] == 0x80)
		return sym_cstr("pi");
	return sym_intern(s, n);
}

static const char *const keywords[] = {
	"and", "or", "not", "xor", "mod", "in", "if", "else", "otherwise",
	"where", "then", "match", "switch", "true", "false", "undefined",
	"uniform", "lanes", NULL
};
static const char *const stopwords[] = {
	"basis", "max", "ops", "model", "as", "using", "to", "metric",
	"nodes", "from", "wrt", "steps", "nocrit", "numerically", "ftz",
	"noftz", "nanbits", NULL
};

static int
word_in(struct P *p, uint32_t i, const char *const *list)
{
	int k;

	for (k = 0; list[k]; k++)
		if (tok_is(p->t, i, list[k]))
			return 1;
	return 0;
}

/* ---- numbers ---- */

static nid
number(struct P *p)
{
	size_t n, i, j = 0;
	const char *s = ttext(p, p->i, &n);
	char buf[80];
	int isreal = 0, f32 = 0;
	uint64_t v;
	nid r;

	if (n >= sizeof buf)
		fail("number too long");
	for (i = 0; i < n; i++)
		if (s[i] != '_')
			buf[j++] = s[i];
	buf[j] = 0;
	if (j > 1 && (buf[j - 1] == 'f' || buf[j - 1] == 'F') &&
	    !(buf[0] == '0' && (buf[1] == 'x' || buf[1] == 'X'))) {
		f32 = 1;
		buf[--j] = 0;
		if (j > 1 && (buf[j - 1] == 'h' || buf[j - 1] == 'H')) {
			f32 = 2;	/* 1.5hf: f16 */
			buf[--j] = 0;
		}
	}
	errno = 0;
	if (buf[0] == '0' && (buf[1] == 'x' || buf[1] == 'X'))
		v = strtoull(buf + 2, NULL, 16);
	else if (buf[0] == '0' && (buf[1] == 'b' || buf[1] == 'B'))
		v = strtoull(buf + 2, NULL, 2);
	else {
		for (i = 0; i < j; i++)
			if (buf[i] == '.' || buf[i] == 'e' || buf[i] == 'E')
				isreal = 1;
		if (isreal) {
			double d;
			nid c;
			errno = 0;
			d = strtod(buf, NULL);
			if (!isfinite(d))
				fail("the real literal %.*s is too large: it "
				    "overflows to infinity (the largest finite "
				    "real is about 1.8e308)", (int)n, s);
			if (d == 0.0 && errno == ERANGE) {
				int nz = 0;
				for (i = 0; i < j; i++)
					if (buf[i] >= '1' && buf[i] <= '9')
						nz = 1;
				if (nz)
					fail("the real literal %.*s is too small: "
					    "it underflows to zero", (int)n, s);
			}
			adv(p);
			/* Bake the provenance into the node at creation time.
			 * O_CONST nodes are interned by flags as well as value,
			 * so this decimal-literal node stays distinct from a
			 * rational such as 1/3 (or a cast integer) that folds to
			 * the same double; NF_DECIMAL cannot leak onto those. */
			c = mk_const_r_decimal(d);
			if (f32)
				return mk_cast(f32 == 2 ? TY_F16 : TY_F32, c);
			return c;
		}
		v = strtoull(buf, NULL, 10);
	}
	if (errno == ERANGE)
		fail("the integer literal %.*s is too large: the largest is "
		    "2^64 - 1 = 18446744073709551615 (a u64)", (int)n, s);
	adv(p);
	r = mk_const_i(v > (uint64_t)INT64_MAX ? TY(K_UINT, 64) : TY_LIT,
	    (int64_t)v);
	return r;
}

/*
 * A minus right before an integer literal past 2^63 - 1 (a u64): 2^63 gives
 * the int -2^63, which int64 holds; a larger one stays the u64 negation,
 * which wraps, and says so.  *v is the literal's value as its bits.
 */
static int
neg_literal(struct P *p, uint32_t at, int64_t *v)
{
	size_t n;
	const char *s = ttext(p, at, &n);

	if ((uint64_t)*v == (uint64_t)INT64_MAX + 1)
		return 1;
	note("-%.*s: %.*s is past 2^63 - 1, so it is a u64 and its negation "
	    "wraps to %llu", (int)n, s, (int)n, s,
	    (unsigned long long)(0 - (uint64_t)*v));
	*v = (int64_t)(0 - (uint64_t)*v);
	return 0;
}

/* ---- names ---- */

struct bfn {
	const char *name;
	int op;
	int arity;
};
static const struct bfn bfns[] = {
	{"sin", O_SIN, 1}, {"cos", O_COS, 1}, {"tan", O_TAN, 1},
	{"exp", O_EXP, 1}, {"log", O_LOG, 1}, {"ln", O_LOG, 1},
	{"sqrt", O_SQRT, 1}, {"isqrt", O_ISQRT, 1}, {"abs", O_ABS, 1},
	{"floor", O_FLOOR, 1}, {"ceil", O_CEIL, 1}, {"sign", O_SIGN, 1},
	{"roundeven", O_ROUNDEVEN, 1},
	{"sgn", O_SIGN, 1}, {"clz", O_CLZ, 1}, {"ctz", O_CTZ, 1},
	{"popcount", O_POPCNT, 1}, {"popcnt", O_POPCNT, 1},
	{"min", O_MIN, 2}, {"max", O_MAX, 2},
	{"asuint", O_ASUINT, 1}, {"bits", O_ASUINT, 1},
	{"asint", O_ASINT, 1}, {"asfloat", O_ASFLOAT, 1},
	{"barrier", O_BARRIER, 1},
	{"sec", O_SEC, 1}, {"csc", O_CSC, 1}, {"cot", O_COT, 1},
	{"atan", O_ATAN, 1}, {"copysign", O_COPYSIGN, 2}, {"fma", O_FMA, 3},
	/* Lambert W; a bare W stays a variable unless called: W(x) */
	{"W", O_LAMBERTW, 1}, {"W0", O_LAMBERTW, 1}, {"lambertw", O_LAMBERTW, 1},
	{"productlog", O_LAMBERTW, 1}, {"Wm1", O_LAMBERTWM1, 1},
	{"lambertwm1", O_LAMBERTWM1, 1},
	/* forms.c */
	{"asin", O_ASIN, 1}, {"arcsin", O_ASIN, 1}, {"acos", O_ACOS, 1},
	{"arccos", O_ACOS, 1}, {"arctan", O_ATAN, 1}, {"atan2", O_ATAN2, 2},
	{"sinh", O_SINH, 1}, {"cosh", O_COSH, 1}, {"tanh", O_TANH, 1},
	{"asinh", O_ASINH, 1}, {"arsinh", O_ASINH, 1}, {"acosh", O_ACOSH, 1},
	{"arcosh", O_ACOSH, 1}, {"atanh", O_ATANH, 1}, {"artanh", O_ATANH, 1},
	/* hyper.c: only when called, conj(z); a bare re or arg is a name */
	{"conj", O_CONJ, 1}, {"re", O_RE, 1}, {"im", O_IM, 1}, {"arg", O_ARG, 1},
	/* dot.c: packed integer dot products */
	{"udot4x8", O_UDOT4X8, 2}, {"sdot4x8", O_SDOT4X8, 2},
	{"sudot4x8", O_SUDOT4X8, 2}, {"udot2x16", O_UDOT2X16, 2},
	{"sdot2x16", O_SDOT2X16, 2}, {"sudot2x16", O_SUDOT2X16, 2},
	{"udot8x4", O_UDOT8X4, 2}, {"sdot8x4", O_SDOT8X4, 2},
	{"sudot8x4", O_SUDOT8X4, 2},
	{"udot4x8sat", O_UDOT4X8S, 3}, {"sdot4x8sat", O_SDOT4X8S, 3},
	{"sudot4x8sat", O_SUDOT4X8S, 3}, {"udot2x16sat", O_UDOT2X16S, 3},
	{"sdot2x16sat", O_SDOT2X16S, 3}, {"sudot2x16sat", O_SUDOT2X16S, 3},
	{"udot8x4sat", O_UDOT8X4S, 3}, {"sdot8x4sat", O_SDOT8X4S, 3},
	{"sudot8x4sat", O_SUDOT8X4S, 3},
	/* inst.c: the catalogue's instructions */
	{"bfe", O_BFE, 3}, {"sbfe", O_SBFE, 3}, {"brev", O_BREV, 1},
	{"mulhi", O_MULHI, 2}, {"smulhi", O_SMULHI, 2}, {"funl", O_FUNL, 3},
	{"funr", O_FUNR, 3}, {"med3", O_MED3, 3}, {"usad4x8", O_USAD4X8, 3},
	{"byteperm", O_BYTEPERM, 3}, {"bfi", O_BFI, 4},
	{"mulwide", O_MULWIDE, 2}, {"madwide", O_MADWIDE, 3},
	{"bytesel", O_BYTESEL, 3},
	{"add4x8", O_ADD4X8, 2}, {"sub4x8", O_SUB4X8, 2},
	{"absdiff4x8", O_ABSDIFF4X8, 2}, {"min4x8", O_MIN4X8, 2},
	{"max4x8", O_MAX4X8, 2}, {"msad4x8", O_MSAD4X8, 3},
	{"add2x16", O_ADD2X16, 2}, {"sub2x16", O_SUB2X16, 2},
	{"mul2x16", O_MUL2X16, 2}, {"min2x16", O_MIN2X16, 2},
	{"max2x16", O_MAX2X16, 2}, {"smin2x16", O_SMIN2X16, 2},
	{"smax2x16", O_SMAX2X16, 2},
	{"lerp4x8", O_LERP4X8, 3}, {"qsad4x8", O_QSAD4X8, 3},
	{"mqsad4x8", O_MQSAD4X8, 3}, {"min3", O_MIN3, 3}, {"max3", O_MAX3, 3},
	{"min_max", O_MINMAX, 3}, {"max_min", O_MAXMIN, 3},
	{"min_add", O_MINADD, 3}, {"max_add", O_MAXADD, 3},
	{"sad32", O_SAD, 3},
	{"addsat", O_ADDSAT, 2}, {"subsat", O_SUBSAT, 2},
	{"ldexp", O_LDEXP, 2}, {"frexp_mant", O_FREXP_MANT, 1},
	{"frexp_exp", O_FREXP_EXP, 1}, {"cubeid", O_CUBEID, 3},
	{"cubesc", O_CUBESC, 3}, {"cubetc", O_CUBETC, 3},
	{"cubema", O_CUBEMA, 3},
	{"tex_cube", O_TEX_CUBE, 3},
	{"trig_preop", O_TRIG_PREOP, 2},
	{"unpack_b10g11r11", O_UNPACK_B10G11R11, 2},
	{"unpack_e5b9g9r9", O_UNPACK_E5B9G9R9, 2},
	{"unpack_a2b10g10r10", O_UNPACK_A2B10G10R10, 2},
	/* astc.c: the ASTC decoder's steps */
	{"astc_partition", O_ASTC_PART, 4}, {"astc_unquant", O_ASTC_UNQ, 2},
	{"astc_unquantw", O_ASTC_UNQW, 2}, {"astc_endpoint", O_ASTC_ENDPOINT, 3},
	{"astc_bilerp", O_ASTC_BILERP, 4}, {"astc_lerp", O_ASTC_LERP, 3},
	{"astc_hdr", O_ASTC_HDR, 3}, {"astc_lerph", O_ASTC_LERPH, 3},
	{"astc_lns", O_ASTC_LNS, 1}, {"astc_f16", O_ASTC_F16, 1},
	{NULL, 0, 0}
};

static const struct bfn *
builtin(struct P *p, uint32_t i)
{
	int k;

	for (k = 0; bfns[k].name; k++)
		if (tok_is(p->t, i, bfns[k].name)) {
			/* one letter (W), conj re im arg: only called, and a
			 * user's function wins */
			if ((bfns[k].name[1] == 0 || bfns[k].op == O_CONJ ||
			    bfns[k].op == O_RE || bfns[k].op == O_IM ||
			    bfns[k].op == O_ARG) && (i + 1 >= p->t->n ||
			    p->t->kind[i + 1] != T_LP || func_find(tsym(p, i))))
				return NULL;
			return &bfns[k];
		}
	return NULL;
}

static int
param_slot(struct P *p, uint32_t name)
{
	int j;

	if (p->fn == NULL)
		return -1;
	for (j = 0; j < p->fn->np; j++)
		if (p->fn->p[j].name == name)
			return j;
	return -1;
}

static nid
param_var(struct P *p, int j)
{
	return mk_var((uint32_t)j, p->fn->p[j].name, p->fn->p[j].ty);
}

static int
binding(struct P *p, uint32_t name)
{
	int j;

	for (j = p->nb; j-- > 0;)
		if (p->bname[j] == name)
			return j;
	return -1;
}

/* a name that is a value: binding, parameter or constant */
static nid
value_name(struct P *p, const char *s, size_t n)
{
	uint32_t name = sym_intern(s, n);
	int j;

	if ((j = binding(p, name)) >= 0)
		return p->bval[j];
	if ((j = param_slot(p, name)) >= 0)
		return param_var(p, j);
	if ((n == 2 && !memcmp(s, "pi", 2)) ||
	    (n == 2 && (unsigned char)s[0] == 0xcf))
		return mk_const_r(M_PI);
	if (n == 1 && s[0] == 'e')
		return mk_const_r(M_E);
	if (n == 2 && (unsigned char)s[0] == 0xc2)   /* 45° */
		return mk_const_r(M_PI / 180);
	if (n == 3 && !memcmp(s, "inf", 3))
		return mk_const_r(INFINITY);
	/* the word, as the English front end writes it */
	if (n == 8 && !memcmp(s, "infinity", 8))
		return mk_const_r(INFINITY);
	return 0;
}

static nid
new_auto_param(struct P *p, uint32_t name)
{
	struct param *pp;
	ty_t t;

	if (p->fn->np >= MAXP)
		fail("too many parameters");
	pp = &p->fn->p[p->fn->np];
	memset(pp, 0, sizeof *pp);
	pp->name = name;
	pp->ty = p->autoty;
	/* inline annotation: x: u4 */
	if (pk(p) == T_COLON && pk2(p) == T_ID) {
		size_t n;
		const char *s = ttext(p, p->i + 1, &n);
		if (ty_parse(s, n, &t)) {
			pp->ty = t;
			adv(p);
			adv(p);
		}
	}
	p->fn->np++;
	return param_var(p, p->fn->np - 1);
}

static nid call_user(struct P *p, struct func *g, nid *args, int nargs);

/*
 * Subgroup operations (sg.c), by ucas's names and GLSL's.  The subgroup's
 * size is the range of the function's `lane` parameter (lane: u32 in
 * 0..31), else the active model's `warp`.  In an operand that is a
 * value per lane the parameter becomes the operation's bound lane; an
 * operation that is itself a value per lane (a scan, a shuffle by the
 * lane) reads the lane it runs in.
 */
enum { SGF_OP, SGF_EXCL, SGF_SHUFXOR, SGF_BCAST, SGF_BCAST1, SGF_ROT,
	SGF_SEG, SGF_SORT, SGF_ACTIVE, SGF_DERIV, SGF_QUAD, SGF_QBCAST,
	SGF_CLUSTER, SGF_PART, SGF_PADD };
static const struct sgfn {
	const char *name, *glsl;
	int kind, op, arity;
	int k;		/* a quad swap: the lane bits it flips */
} sgfns[] = {
	{"sg_ballot", "subgroupBallot", SGF_OP, O_SGBALLOT, 1},
	{"sg_any", "subgroupAny", SGF_OP, O_SGANY, 1},
	{"sg_all", "subgroupAll", SGF_OP, O_SGALL, 1},
	{"sg_add", "subgroupAdd", SGF_OP, O_SGADD, 1},
	{"sg_min", "subgroupMin", SGF_OP, O_SGMIN, 1},
	{"sg_max", "subgroupMax", SGF_OP, O_SGMAX, 1},
	{"sg_and", "subgroupAnd", SGF_OP, O_SGAND, 1},
	{"sg_or", "subgroupOr", SGF_OP, O_SGOR, 1},
	{"sg_xor", "subgroupXor", SGF_OP, O_SGXOR, 1},
	{"sg_clustered_add", "subgroupClusteredAdd", SGF_CLUSTER, O_SGCADD2, 2},
	{"sg_partition", "subgroupPartitionNV", SGF_PART, O_SGPART, 1},
	{"sg_partitioned_add", "subgroupPartitionedAddNV", SGF_PADD, O_SGPADD, 2},
	{"sg_shuffle", "subgroupShuffle", SGF_OP, O_SGSHUF, 2},
	{"sg_scan", "subgroupInclusiveAdd", SGF_OP, O_SGSCAN, 1},
	{"sg_exclusive", "subgroupExclusiveAdd", SGF_EXCL, O_SGSCAN, 1},
	{"sg_shuffle_xor", "subgroupShuffleXor", SGF_SHUFXOR, O_SGSHUF, 2},
	{"sg_broadcast", "subgroupBroadcast", SGF_BCAST, O_SGSHUF, 2},
	{"sg_broadcast_first", "subgroupBroadcastFirst", SGF_BCAST1, O_SGSHUF, 1},
	{"sg_rotate", "subgroupRotate", SGF_ROT, O_SGSHUF, 2},
	{"sg_segscan", "sg_segscan", SGF_SEG, O_SGSCAN, 2},
	{"sg_sort", "sg_sort", SGF_SORT, O_SGSHUF, 1},
	{"sg_active", "sg_active", SGF_ACTIVE, O_SGBALLOT, 1},
	{"sg_dfdx", "dFdxFine", SGF_DERIV, O_SGDDX, 1},
	{"sg_dfdy", "dFdyFine", SGF_DERIV, O_SGDDY, 1},
	{"sg_fwidth", "fwidthFine", SGF_DERIV, O_SGFWIDTH, 1},
	/* a quad is 4 lanes, bit 0 its column and bit 1 its row */
	{"sg_quad_swap_h", "subgroupQuadSwapHorizontal", SGF_QUAD, O_SGSHUF, 1,
	    1},
	{"sg_quad_swap_v", "subgroupQuadSwapVertical", SGF_QUAD, O_SGSHUF, 1, 2},
	{"sg_quad_swap_d", "subgroupQuadSwapDiagonal", SGF_QUAD, O_SGSHUF, 1, 3},
	{"sg_quad_broadcast", "subgroupQuadBroadcast", SGF_QBCAST, O_SGSHUF, 2},
	{NULL, NULL, 0, 0, 0, 0}
};

static const struct sgfn *
sg_builtin(struct P *p, uint32_t i)
{
	int k;

	if (i + 1 >= p->t->n || p->t->kind[i + 1] != T_LP)
		return NULL;
	for (k = 0; sgfns[k].name; k++)
		if (tok_is(p->t, i, sgfns[k].name) || tok_is(p->t, i, sgfns[k].glsl))
			return &sgfns[k];
	return NULL;
}

static int
sg_lane_param(struct P *p)
{
	return param_slot(p, sym_cstr("lane"));
}

/*
 * A value per lane is a function of the lane and of what the lanes share:
 * a parameter that is not `uniform` has one value in each lane, which an
 * operand evaluated in every lane cannot name.
 */
static void
sg_shared_only(struct P *p, nid e, const char *what)
{
	uint64_t mask = 0;
	int j, s;

	if (p->fn == NULL)
		return;
	for (j = 0; j < p->fn->np; j++)
		if (!p->fn->p[j].uniform)
			mask |= 1ULL << j;
	/* a name the expression brought in itself (no declaration to say
	 * either way): the reading that makes sense, said */
	while (p->autop && (s = sg_reads(e, mask)) != 0) {
		p->fn->p[s - 1].uniform = 1;
		mask &= ~(1ULL << (s - 1));
		note("%s is read across the lanes by %s: taken as shared by "
		    "the lanes (uniform)", sym_str(p->fn->p[s - 1].name), what);
	}
	if ((s = sg_reads(e, mask)) != 0)
		fail("%s reads %s in every lane, and %s is a value per lane (not "
		    "`uniform`): declare it %s: %s uniform, or write the lanes' "
		    "values as a function of lane (a bit or a field of a "
		    "shared word, a table's entry)", what,
		    sym_str(p->fn->p[s - 1].name), sym_str(p->fn->p[s - 1].name),
		    sym_str(p->fn->p[s - 1].name), p->fn->p[s - 1].ty ?
		    ty_str(p->fn->p[s - 1].ty) : "u32");
}

/*
 * sg_active(m): m, a uniform parameter, is the lanes that run (bit l for
 * lane l) for the function's subgroup operations, all of them after it;
 * its value is m's low W bits, the ballot of true.
 */
static nid
sg_active_decl(struct P *p, nid m, int W)
{
	ty_t bt = TY(K_UINT, W > 32 ? 64 : 32);
	nid x = m;

	while (N.op[x] == O_CAST)
		x = N.a[x];
	if (!p->fn || N.op[x] != O_VAR || N.ki[x] < 0 || N.ki[x] >= p->fn->np ||
	    !p->fn->p[N.ki[x]].uniform || !TY_ISINT(N.ty[x]))
		fail("sg_active takes a uniform parameter of the function, the "
		    "mask of the lanes that run: %s is not one", node_str(m));
	if (p->sgops)
		fail("sg_active(%s) comes before the subgroup operations it "
		    "masks", node_str(m));
	x = mk_cast(bt, x);
	if (p->sgmask && p->sgmask != x)
		fail("sg_active: one mask a function (%s, then %s)",
		    node_str(p->sgmask), node_str(x));
	p->sgmask = x;
	return W == 64 ? x : mk_bin(O_AND, x, mk_const_i(bt,
	    (int64_t)((1ULL << W) - 1)));
}

/* what an inactive lane gives a reduction: the value that changes no
 * other (the type's largest for a min, smallest for a max, every bit for
 * an and, none for an or and an xor) */
static nid
sg_identity_of(const struct sgfn *g, nid v)
{
	ty_t t = N.ty[v];
	int w, sg;

	if (t == TY_BOOL || TYK(t) == K_LIT)
		t = TY(K_UINT, 32);
	if ((g->op == O_SGMIN || g->op == O_SGMAX) && TYK(t) != K_UINT &&
	    TYK(t) != K_SINT)
		fail("%s under sg_active takes a machine integer (uN, iN), whose "
		    "inactive lanes give the type's %s: %s has none", g->name,
		    g->op == O_SGMIN ? "largest" : "smallest", ty_str(t));
	w = TYW(t);
	sg = TYK(t) == K_SINT;
	switch (g->op) {
	case O_SGMIN:
		return sg ? mk_const_i(t, (int64_t)((1ULL << (w - 1)) - 1)) :
		    mk_un(O_NOT, mk_const_i(t, 0));
	case O_SGMAX:
		return sg ? mk_const_i(t, w == 64 ? INT64_MIN :
		    -(int64_t)(1ULL << (w - 1))) : mk_const_i(t, 0);
	case O_SGAND:
		return mk_un(O_NOT, mk_const_i(t, 0));
	}
	return mk_const_i(t, 0);
}

/* m is a ballot sg_partition made: the node, or under sg_active the node
 * and the mask of the lanes that run */
static int
sg_is_partition(struct P *p, nid m)
{
	while (N.op[m] == O_CAST)
		m = N.a[m];
	if (N.op[m] == O_SGPART)
		return 1;
	return N.op[m] == O_AND && p->sgmask && ((N.op[N.a[m]] == O_SGPART &&
	    N.b[m] == p->sgmask) || (N.op[N.b[m]] == O_SGPART &&
	    N.a[m] == p->sgmask));
}

/* the lane of here's quad that subgroupQuadBroadcast reads: (here & ~3)
 * | i, i in 0..3 */
static nid
sg_quad_lane(nid here, nid i)
{
	ty_t u = TY(K_UINT, 32);

	return mk_bin(O_OR, mk_bin(O_AND, mk_cast(u, here), mk_const_i(u,
	    ~3u)), mk_cast(u, i));
}

/* a shuffle under sg_active: undefined when the lane it reads is not
 * active */
static nid
sg_masked_shuffle(struct P *p, const struct sgfn *g, nid v, nid *args,
    nid here, int W)
{
	nid w = mk_const_i(TY_LIT, W), i;
	ty_t u = TY(K_UINT, 32);

	switch (g->kind) {
	case SGF_SHUFXOR:
		i = mk_bin(O_XOR, here, args[1]);
		break;
	case SGF_BCAST1:
		i = mk_const_i(u, 0);
		break;
	case SGF_QUAD:
		i = mk_bin(O_XOR, mk_cast(u, here), mk_const_i(u, g->k));
		break;
	case SGF_QBCAST:
		i = sg_quad_lane(here, args[1]);
		break;
	case SGF_ROT:
		i = mk_bin(O_MOD, mk_bin(O_ADD, mk_cast(u, here), mk_cast(u,
		    args[1])), mk_const_i(u, W));
		break;
	default:
		i = args[1];
	}
	v = mk_sg(O_SGSHUF, v, i, w);
	v = mk_sel(sg_active_bit(p->sgmask, mk_cast(u, i)), v,
	    mk_undef(N.ty[v]));
	/* past the quad: undefined */
	return g->kind == SGF_QBCAST && !is_const(args[1]) ? mk_sel(mk_bin(O_LT,
	    mk_cast(u, args[1]), mk_const_i(u, 4)), v, mk_undef(N.ty[v])) : v;
}

static nid
sg_apply(struct P *p, const struct sgfn *g, nid *args, int n)
{
	int j = sg_lane_param(p), W = 0;
	int64_t lo, hi;
	nid w, v, here = 0;

	/* a scan, a clustered sum and a partition take the lane they are
	 * for as one argument more, as they are printed when it is not the
	 * lane itself */
	if (n != g->arity && !(n == g->arity + 1 && ((g->op == O_SGSCAN &&
	    g->kind == SGF_OP) || g->kind == SGF_CLUSTER || g->kind == SGF_PART)))
		fail("%s takes %d argument%s", g->name, g->arity,
		    g->arity == 1 ? "" : "s");
	if (j >= 0 && TY_ISINT(p->fn->p[j].ty)) {
		param_bounds(&p->fn->p[j], &lo, &hi);
		if (lo == 0 && hi >= 1 && hi < SG_MAXW)
			W = (int)hi + 1;
	}
	/* a fusion's pattern matches any size (fuse.c): 32 to build it,
	 * without the active model, which the prelude's own models are
	 * parsed before there is */
	if (p->fusepat && (W < 2 || W > SG_MAXW))
		W = 32;
	if (!W && model_active())
		W = (int)model_active()->par[MP_WARP];
	if (W < 2 || W > SG_MAXW)
		fail("%s needs the subgroup's size: give the function a "
		    "parameter lane: u32 in 0..N-1, or use a model that states "
		    "`warp: N` (2 to %d)", g->name, SG_MAXW);
	w = mk_const_i(TY_LIT, W);
	/* the value per lane: the parameter is the operation's own lane */
	v = args[0];
	if (j >= 0) {
		nid map[MAXP] = {0};
		map[j] = mk_cast(p->fn->p[j].ty, sg_lane());
		v = subst(v, map, j + 1);
		if (g->kind == SGF_SEG)
			args[1] = subst(args[1], map, j + 1);
		here = param_var(p, j);
	} else if (p->sg_depth)
		here = sg_lane();
	/*
	 * A declared parameter that is not uniform has a value in each lane;
	 * read across the lanes it is that lane's value, which has no exact
	 * value here (sg_lane_copy): cost prices it at the worst, and
	 * evaluating it is refused.  A name the expression brought in itself
	 * is taken as shared (sg_shared_only).
	 */
	if (p->fn && !p->autop) {
		nid map[MAXP] = {0};
		int k, any = 0;
		for (k = 0; k < p->fn->np; k++)
			if (k != j && !p->fn->p[k].uniform) {
				/* lanes: one of W free words, which SAT reads */
				map[k] = p->fn->p[k].lanes ? sg_lanes_copy(k,
				    p->fn->p[k].name, p->fn->p[k].ty, W) :
				    sg_lane_copy(k, p->fn->p[k].name,
				    p->fn->p[k].ty, W);
				any = 1;
			}
		if (any) {
			v = subst(v, map, p->fn->np);
			if (g->kind == SGF_SEG)
				args[1] = subst(args[1], map, p->fn->np);
		}
	}
	/* a loop's state that follows a value per lane: the same */
	if (p->fn && !p->autop) {
		uint64_t st = (node_slots(v) | (g->kind == SGF_SEG ?
		    node_slots(args[1]) : 0)) & ~((1ULL << MAXP) - 1);
		p->sgread |= st;
		if (st & p->lanest) {
			nid smap[64] = {0};
			int s;
			for (s = MAXP; s < 64; s++)
				if ((st & p->lanest) >> s & 1)
					smap[s] = sg_state_copy(s, p->lane_name[s],
					    p->lane_ty[s], W, p->lane_from[s]);
			v = subst(v, smap, 64);
			if (g->kind == SGF_SEG)
				args[1] = subst(args[1], smap, 64);
		}
	}
	if (g->kind == SGF_ACTIVE)
		return sg_active_decl(p, args[0], W);
	if (!here && (g->op == O_SGSCAN || g->kind == SGF_SHUFXOR ||
	    g->kind == SGF_ROT || g->kind == SGF_SORT || g->kind == SGF_DERIV ||
	    g->kind == SGF_QUAD || g->kind == SGF_QBCAST ||
	    g->kind == SGF_CLUSTER || g->kind == SGF_PART || g->kind == SGF_PADD))
		fail("%s is a value per lane: give the function a parameter "
		    "lane: u32 in 0..%d", g->name, W - 1);
	if (g->kind == SGF_PADD && !sg_is_partition(p, args[1]))
		fail("%s takes the ballot sg_partition gives (%s is not one): on "
		    "the card another has a value only when it is a partition, "
		    "each lane's mask naming the lanes of its part, its own "
		    "among them, which the other lanes' masks cannot be checked "
		    "for here", g->name, node_str(args[1]));
	if ((g->kind == SGF_QUAD || g->kind == SGF_QBCAST) && W % 4)
		fail("%s reads quads of 4 lanes: a subgroup of %d lanes has none",
		    g->name, W);
	if (g->kind == SGF_QBCAST && is_const(args[1]) && (N.ki[args[1]] < 0 ||
	    N.ki[args[1]] > 3))
		fail("%s: the lane it reads is one of its quad, 0 to 3, not %lld",
		    g->name, (long long)N.ki[args[1]]);
	p->sgops++;
	if (p->sgmask) {
		/* the inactive lanes: no bit in a ballot, nothing to a vote, a
		 * sum or a scan, and undefined to a shuffle that reads one */
		nid act = sg_active_bit(p->sgmask, sg_lane());
		if (g->kind == SGF_SEG || g->kind == SGF_SORT ||
		    g->kind == SGF_DERIV)
			fail("%s under sg_active(%s): not defined for inactive "
			    "lanes yet", g->name, node_str(p->sgmask));
		if (g->op == O_SGBALLOT || g->op == O_SGANY)
			v = mk_bin(O_LAND, v, act);
		else if (g->op == O_SGALL)
			v = mk_bin(O_LOR, v, mk_un(O_LNOT, act));
		else if (g->op == O_SGADD || g->op == O_SGSCAN)
			v = mk_sel(act, v, mk_const_i(N.ty[v], 0));
		else if (g->kind == SGF_CLUSTER || g->kind == SGF_PADD)
			v = mk_sel(act, v, mk_const_i(N.ty[v], 0));
		else if (g->kind == SGF_PART)
			/* the partition of the active lanes */
			return mk_bin(O_AND, mk_sg(O_SGPART, v, n == 2 ? args[1] :
			    here, w), p->sgmask);
		else if (g->op >= O_SGMIN && g->op <= O_SGXOR) {
			if (N.ty[v] == TY_BOOL || TYK(N.ty[v]) == K_LIT)
				v = mk_cast(TY(K_UINT, 32), v);
			v = mk_sel(act, v, sg_identity_of(g, v));
		}
		else
			return sg_masked_shuffle(p, g, v, args, here, W);
	}
	switch (g->kind) {
	case SGF_DERIV:
		return mk_sg(g->op, v, here, w);
	case SGF_CLUSTER: {
		/* one operation a cluster size; a cluster of the whole
		 * subgroup is its sum, of one lane the lane's own value */
		int64_t cn = is_const(args[1]) ? N.ki[args[1]] : 0;
		nid at = n == 3 ? args[2] : here, map[SG_LANE_SLOT + 1];
		if (cn < 1 || cn > W || (cn & (cn - 1)))
			fail("%s: the cluster is a constant power of two from 1 to the "
			    "subgroup's %d lanes, not %s", g->name, W,
			    node_str(args[1]));
		if (cn == W)
			return mk_sg(O_SGADD, v, w, 0);
		if (cn == 1) {
			memset(map, 0, sizeof map);
			map[SG_LANE_SLOT] = mk_cast(TY(K_UINT, 32), at);
			return subst(v, map, SG_LANE_SLOT + 1);
		}
		{
			int op = O_SGCADD2;
			while (SGCADD_N(op) < cn)
				op++;
			return mk_sg(op, v, at, w);
		}
	}
	case SGF_PART:
		return mk_sg(O_SGPART, v, n == 2 ? args[1] : here, w);
	case SGF_PADD:
		return mk_sg(O_SGPADD, v, args[1], w);
	case SGF_EXCL:
		v = mk_sg(O_SGSCAN, v, here, w);
		return mk_bin(O_SUB, v, mk_cast(N.ty[v], args[0]));
	case SGF_SEG: {
		/*
		 * the sum of v over the lanes from the last head at or below
		 * this one (lane 0 when none is) to this one: the scan here
		 * less the exclusive scan in that lane, read by a shuffle;
		 * that lane is the highest set bit of the heads' ballot, lane
		 * 0's bit added, at or below this lane
		 */
		ty_t bt = TY(K_UINT, W > 32 ? 64 : 32), u = TY(K_UINT, 32);
		nid hb = mk_sg(O_SGBALLOT, args[1], w, 0), m, start, q;
		m = mk_bin(O_SUB, mk_bin(O_SHL, mk_const_i(bt, 2), mk_cast(bt,
		    here)), mk_const_i(bt, 1));
		start = mk_bin(O_SUB, mk_const_i(u, W > 32 ? 63 : 31),
		    mk_cast(u, mk_un(O_CLZ, mk_bin(O_AND, mk_bin(O_OR, hb,
		    mk_const_i(bt, 1)), m))));
		q = mk_sg(O_SGSCAN, v, sg_lane(), w);
		q = mk_bin(O_SUB, q, mk_cast(N.ty[q], v));
		v = mk_sg(O_SGSCAN, v, here, w);
		return mk_bin(O_SUB, v, mk_sg(O_SGSHUF, q, start, w));
	}
	case SGF_SORT:
		/* in lane l the l-th smallest of v over the lanes */
		if (!TY_ISINT(N.ty[v]) || N.ty[v] == TY_BOOL)
			fail("sg_sort sorts integers: v is %s", ty_str(N.ty[v]));
		if (TYK(N.ty[v]) == K_LIT)
			v = mk_cast(TY(K_INT, 32), v);
		if ((v = sg_sorted(v, here, 0, W)) == 0)
			fail("sg_sort: the bitonic network needs a power-of-two "
			    "subgroup, and this one has %d lanes", W);
		return v;
	case SGF_SHUFXOR:
		return mk_sg(O_SGSHUF, v, mk_bin(O_XOR, here, args[1]), w);
	case SGF_BCAST:
		return mk_sg(O_SGSHUF, v, args[1], w);
	case SGF_BCAST1:
		return mk_sg(O_SGSHUF, v, mk_const_i(TY_LIT, 0), w);
	case SGF_QUAD:
		return mk_sg(O_SGSHUF, v, mk_bin(O_XOR, mk_cast(TY(K_UINT, 32),
		    here), mk_const_i(TY(K_UINT, 32), g->k)), w);
	case SGF_QBCAST:
		/* undefined when the lane it reads is past the quad */
		v = mk_sg(O_SGSHUF, v, sg_quad_lane(here, args[1]), w);
		return is_const(args[1]) ? v : mk_sel(mk_bin(O_LT,
		    mk_cast(TY(K_UINT, 32), args[1]), mk_const_i(TY(K_UINT, 32), 4)),
		    v, mk_undef(N.ty[v]));
	case SGF_ROT:
		return mk_sg(O_SGSHUF, v, mk_bin(O_MOD, mk_bin(O_ADD,
		    mk_cast(TY(K_UINT, 32), here), mk_cast(TY(K_UINT, 32),
		    args[1])), mk_const_i(TY(K_UINT, 32), W)), w);
	}
	if (g->op == O_SGSHUF)
		return mk_sg(O_SGSHUF, v, args[1], w);
	if (g->op == O_SGSCAN)
		return mk_sg(O_SGSCAN, v, n == 2 ? args[1] : here, w);
	return mk_sg(g->op, v, w, 0);
}

static nid
sg_call(struct P *p, const struct sgfn *g, nid *args, int n)
{
	nid r = sg_apply(p, g, args, n);

	sg_shared_only(p, r, g->name);
	if (!p->sg_depth && sg_has_lane(r))
		fail("%s: lane is a value per lane; outside the operand it has "
		    "to be a parameter, f(..., lane: u32 in 0..N-1)", g->name);
	return r;
}

static int
next_is_fn(struct P *p)
{
	uint32_t i = p->i;

	if (p->t->kind[i] != T_ID)
		return 0;
	if (builtin(p, i))
		return 1;
	{
		struct func *g = func_find(tsym(p, i));
		return g && g->np >= 1 && param_slot(p, tsym(p, i)) < 0;
	}
}

static int
starts_operand(struct P *p)
{
	switch (pk(p)) {
	case T_NUM:
	case T_LP:
	case T_SQRT:
		return 1;
	case T_ID:
		if (word_in(p, p->i, keywords) && !is_kw(p, "match") &&
		    !is_kw(p, "switch") && !is_kw(p, "not") &&
		    !is_kw(p, "true") && !is_kw(p, "false"))
			return 0;
		if (p->cmdargs && word_in(p, p->i, stopwords))
			return 0;
		if (p->xstop && word_in(p, p->i, p->xstop))
			return 0;
		return 1;
	}
	return 0;
}

static int
parse_args(struct P *p, nid *args, int max)
{
	int n = 0, saved = p->abs_depth, savedf = p->fnarg;

	p->abs_depth = 0;
	p->fnarg = 0;
	expect(p, T_LP);
	if (!accept(p, T_RP)) {
		do {
			if (n == max)
				fail("too many arguments");
			args[n++] = parse_expr(p, 0);
		} while (accept(p, T_COMMA));
		expect(p, T_RP);
	}
	p->abs_depth = saved;
	p->fnarg = savedf;
	return n;
}

static nid
apply_builtin(struct P *p, const struct bfn *b, nid *args, int n)
{
	nid a;

	if (n != b->arity)
		fail("%s takes %d argument%s", b->name, b->arity,
		    b->arity == 1 ? "" : "s");
	a = args[0];
	if (IS_DOT(b->op))
		return mk_dot(b->op, args[0], args[1], b->arity == 3 ? args[2] : 0);
	if (b->op == O_BFI) {
		/* four operands: the field's place and width ride in one */
		if (!is_const(args[2]) || !is_const(args[3]) ||
		    !TY_ISINT(N.ty[args[2]]) || !TY_ISINT(N.ty[args[3]]))
			fail("bfi takes a constant offset and count: %s and %s",
			    node_str(args[2]), node_str(args[3]));
		if (N.ki[args[2]] < 0 || N.ki[args[3]] < 0 ||
		    N.ki[args[2]] + N.ki[args[3]] > 32)
			fail("bfi: bits %lld..%lld are not a field of a 32-bit "
			    "word", (long long)N.ki[args[2]],
			    (long long)(N.ki[args[2]] + N.ki[args[3]] - 1));
		return mk_inst(O_BFI, args[0], args[1], bfi_field((int)
		    N.ki[args[2]], (int)N.ki[args[3]]));
	}
	if (IS_ASTC(b->op))
		return astc_call(b->op, args);
	if (IS_INST(b->op))
		return mk_inst(b->op, args[0], b->arity >= 2 ? args[1] : 0,
		    b->arity == 3 ? args[2] : 0);
	if (b->arity == 3)
		return mk_fma(args[0], args[1], args[2]);
	if (b->arity == 2)
		return mk_bin(b->op, args[0], args[1]);
	if (b->op == O_BARRIER)
		return mk_barrier(a);
	if (b->op == O_SQRT && TY_ISINT(N.ty[a]) &&
	    !(is_const(a) && TYK(N.ty[a]) == K_LIT)) {
		note("sqrt of the integer %s read as floor square root "
		    "isqrt(); write sqrt(real(%s)) for the real one",
		    node_str(a), node_str(a));
		return mk_un(O_ISQRT, a);
	}
	(void)p;
	return mk_un(b->op, a);
}

/* identifier in operand position */
static nid
ident(struct P *p)
{
	uint32_t at = p->i, name = tsym(p, at);
	size_t n;
	const char *s = ttext(p, at, &n);
	const struct bfn *b;
	const struct sgfn *sf;
	struct func *g;
	nid args[MAXP], r;
	ty_t ct;
	int na, kind;
	int64_t wk;

	if ((r = value_name(p, s, n)) != 0) {
		/* a where name is one operand, however its value is written */
		p->top_paren = binding(p, name) >= 0;
		adv(p);
		return r;
	}
	/* the lane of a subgroup operation's operand, when the function
	 * has no parameter of that name */
	if (p->sg_depth && n == 4 && !memcmp(s, "lane", 4)) {
		adv(p);
		return sg_lane();
	}
	if ((sf = sg_builtin(p, at)) != NULL && !func_find(name)) {
		adv(p);
		p->sg_depth++;
		na = parse_args(p, args, 3);
		p->sg_depth--;
		return sg_call(p, sf, args, na);
	}
	if ((r = calc_ident(p)) != 0)
		return r;
	/* a tensor core's block FMA (tcdot.c) */
	if (n == 6 && !memcmp(s, "tc_dot", 6) && pk2(p) == T_LP &&
	    !func_find(name)) {
		adv(p);
		if (parse_args(p, args, 3) != 3)
			fail("tc_dot(A, B, c): two tables of f16 and an f32");
		return tc_dot_call(args[0], args[1], args[2]);
	}
	/* type conversion: u8(x), f32(x), f16(x), real(n) */
	if (pk2(p) == T_LP && ty_parse(s, n, &ct)) {
		adv(p);
		na = parse_args(p, args, 1);
		if (na != 1)
			fail("a conversion takes one argument");
		return mk_cast(ct, args[0]);
	}
	if (atomic_lookup(s, n, &kind)) {
		adv(p);
		if (parse_args(p, args, 2) != 2)
			fail("atomics take (value, operand)");
		return mk_atomic(kind, args[0], args[1]);
	}
	/* the texture unit's reads (texalu.h) */
	if (pk2(p) == T_LP && (kind = tex_lookup(s, n, &na, &wk)) != 0) {
		int bits = na, want = (kind == O_FETCH_BORDER ? 3 :
		    kind == O_TEX_BILINEAR ? 4 : kind == O_TEX_TRILINEAR ? 6 :
		    kind == O_TEX_COMPARE ? 5 : 2) + (IS_FETCH(kind) && na ==
		    TEX_OFFNAME);
		adv(p);
		if (parse_args(p, args, kind == O_TEX_TRILINEAR || kind ==
		    O_TEX_COMPARE ? MAXP : 4) != want)
			fail("%s takes %s%s", opinfo[kind].name, kind ==
			    O_TEX_BILINEAR ? "(table, width, x, y)" : kind ==
			    O_TEX_TRILINEAR ? "(table, width, height, x, y, z)" :
			    kind == O_TEX_COMPARE ?
			    "(table, width, x, y, reference)" :
			    kind == O_FETCH_BORDER ?
			    "(table, index, border value)" :
			    kind == O_FETCH_LAYER ? "(table, layer "
			    "coordinate)" : IS_FETCH(kind) || IS_TEXEL(kind) ?
			    "(table, index)" :
			    "(table, x)", IS_FETCH(kind) && na == TEX_OFFNAME ?
			    " and a constant offset last" : "");
		if (kind == O_TEX_BILINEAR) {
			int nm = (int)n;
			/* the name as written, without its grid's bits */
			while (nm > 0 && s[nm - 1] >= '0' && s[nm - 1] <= '9')
				nm--;
			if (!is_const(args[1]) || !TY_ISINT(N.ty[args[1]]) ||
			    N.ki[args[1]] < 1 || N.ki[args[1]] > 0xffffff)
				fail("%.*s's width is a constant from 1 to "
				    "16777215, not %s", nm, s, node_str(args[1]));
			return mk_tex(kind, TEX_KI(bits, N.ki[args[1]]) | wk,
			    args[0], args[2], args[3]);
		}
		if (kind == O_TEX_TRILINEAR) {
			int k, nm = (int)n;
			/* the name as written, without its grid's bits */
			while (nm > 0 && s[nm - 1] >= '0' && s[nm - 1] <= '9')
				nm--;
			for (k = 1; k <= 2; k++)
				if (!is_const(args[k]) ||
				    !TY_ISINT(N.ty[args[k]]) || N.ki[args[k]] < 1 ||
				    N.ki[args[k]] > 0xffffff)
					fail("%.*s's %s is a constant from 1 to "
					    "16777215, not %s", nm, s, k == 1 ?
					    "width" : "height", node_str(args[k]));
			return mk_tex(kind, TEX_KI(bits, N.ki[args[1]]) |
			    TEX_KH(N.ki[args[2]]) | wk, args[0], args[3],
			    tex_args(args[4], args[5]));
		}
		if (kind == O_TEX_COMPARE) {
			if (!is_const(args[1]) || !TY_ISINT(N.ty[args[1]]) ||
			    N.ki[args[1]] < 1 || N.ki[args[1]] > 0xffffff)
				fail("tex_compare's width is a constant from 1 to "
				    "16777215, not %s", node_str(args[1]));
			return mk_tex(kind, TEX_KI(bits, N.ki[args[1]]) | wk,
			    args[0], args[2], tex_args(args[3], args[4]));
		}
		if (IS_FETCH(kind) && na == TEX_OFFNAME) {
			nid o = args[want - 1];
			if (!is_const(o) || !TY_ISINT(N.ty[o]) || N.ki[o] < -8 ||
			    N.ki[o] > 7)
				fail("%s_offset's offset is a constant from -8 "
				    "to 7 (every device's ConstOffset range), not "
				    "%s", opinfo[kind].name, node_str(o));
			return mk_tex(kind, TEX_KOFF(N.ki[o]), args[0], args[1],
			    kind == O_FETCH_BORDER ? args[2] : 0);
		}
		return mk_tex(kind, TEX_KI(bits, 0) | wk, args[0], args[1],
		    kind == O_FETCH_BORDER ? args[2] : 0);
	}
	if ((b = builtin(p, at)) != NULL) {
		adv(p);
		if (pk(p) == T_LP) {
			na = parse_args(p, args, b->arity > 3 ? b->arity : 3);
			return apply_builtin(p, b, args, na);
		}
		if (b->arity != 1)
			fail("%s needs parentheses: %s(a, b)", b->name, b->name);
		p->fnarg++;
		args[0] = parse_expr(p, BP_JUX);
		p->fnarg--;
		return apply_builtin(p, b, args, 1);
	}
	if ((g = func_find(name)) != NULL && (p->fn == NULL || g != p->fn)) {
		adv(p);
		if (g->np == 0)
			return g->body;
		if (pk(p) == T_LP) {
			na = parse_args(p, args, MAXP);
			return call_user(p, g, args, na);
		}
		if (g->np != 1)
			fail("%s takes %d arguments", sym_str(name), g->np);
		p->fnarg++;
		args[0] = parse_expr(p, BP_JUX);
		p->fnarg--;
		return call_user(p, g, args, 1);
	}
	/* xy -> x*y when every piece is a known value */
	if (n > 1) {
		size_t i = 0, l;
		nid prod = 0, v = 0;
		int parts = 0;
		while (i < n) {
			for (l = n - i; l > 0; l--)
				if ((v = value_name(p, s + i, l)) != 0)
					break;
			if (l == 0)
				break;
			prod = prod ? mk_bin(O_MUL, prod, v) : v;
			parts++;
			i += l;
		}
		if (i == n && parts > 1) {
			note("'%.*s' is not defined: read as a product %s",
			    (int)n, s, node_str(prod));
			adv(p);
			return prod;
		}
		/* anonymous expressions: short letter runs are products */
		if (p->autop && n == 2 && isalpha((unsigned char)s[0]) &&
		    isalpha((unsigned char)s[1]) && pk2(p) != T_COLON) {
			nid x, y;
			adv(p);
			x = value_name(p, s, 1);
			if (!x)
				x = new_auto_param(p, sym_intern(s, 1));
			y = value_name(p, s + 1, 1);
			if (!y)
				y = new_auto_param(p, sym_intern(s + 1, 1));
			note("'%.*s' read as %c*%c (single-letter variables)",
			    (int)n, s, s[0], s[1]);
			return mk_bin(O_MUL, x, y);
		}
	}
	if (p->autop && p->fn) {
		adv(p);
		return new_auto_param(p, name);
	}
	fail("'%.*s' is not defined", (int)n, s);
	return 0;
}

/* the W of slot's lane copies in e (sg_lane_copy), or 0 */
static int
copy_width(nid e, int slot, uint8_t *seen)
{
	uint32_t j;
	int w;

	if (e == 0 || seen[e] || !(N.fl[e] & NF_LANEREAD))
		return 0;
	seen[e] = 1;
	if (N.op[e] == O_VAR)
		return N.ki[e] == SG_COPY_SLOT + slot ? (int)N.b[e] : 0;
	if (N.op[e] == O_TABLE) {
		for (j = 0; j < N.b[e]; j++)
			if ((w = copy_width(N.lst[N.a[e] + j], slot, seen)) != 0)
				return w;
		return 0;
	}
	if ((w = copy_width(N.a[e], slot, seen)) != 0 ||
	    (w = copy_width(N.b[e], slot, seen)) != 0)
		return w;
	return copy_width(N.c[e], slot, seen);
}

/*
 * An argument as the other lanes pass it: the caller's parameters that
 * are not uniform become their own lane copies; what the lanes share
 * (constants, uniform parameters) is the same in every lane.
 */
static nid
arg_in_lanes(struct P *p, nid a, int W)
{
	nid map[MAXP] = {0};
	int k, any = 0;

	if (!p->fn || p->autop)
		return a;
	for (k = 0; k < p->fn->np; k++)
		if (!p->fn->p[k].uniform && !sg_is_lane(param_var(p, k))) {
			map[k] = sg_lane_copy(k, p->fn->p[k].name,
			    p->fn->p[k].ty, W);
			any = 1;
		}
	return any ? subst(a, map, p->fn->np) : a;
}

static nid
call_user(struct P *p, struct func *g, nid *args, int na)
{
	nid map[SG_COPY_SLOT + MAXP] = {0};
	int j;

	if (na != g->np)
		fail("%s takes %d argument%s, got %d", sym_str(g->name), g->np,
		    g->np == 1 ? "" : "s", na);
	for (j = 0; j < na; j++) {
		ty_t want = g->p[j].ty, have = N.ty[args[j]];
		if (have != want && TYK(have) != K_LIT && !is_const(args[j]))
			note("argument %d of %s converted from %s to %s", j + 1,
			    sym_str(g->name), ty_str(have), ty_str(want));
		map[j] = mk_cast(want, args[j]);
	}
	if (N.fl[g->body] & NF_LANES)
		fail("%s reads a lanes parameter across the lanes: its values "
		    "are the function's own, a call cannot pass them yet",
		    sym_str(g->name));
	/* g's parameters read in the other lanes: the arguments there */
	if (N.fl[g->body] & NF_LANEREAD)
		for (j = 0; j < na; j++) {
			uint8_t *seen = xcalloc(N.n, 1);
			int w = copy_width(g->body, j, seen);
			free(seen);
			if (w)
				map[SG_COPY_SLOT + j] = arg_in_lanes(p, map[j],
				    w);
		}
	{
		nid r = subst(g->body, map, (N.fl[g->body] & NF_LANEREAD) ?
		    SG_COPY_SLOT + MAXP : na);
		sg_shared_only(p, r, sym_str(g->name));
		return r;
	}
}

/* ---- match / piecewise ---- */

static int64_t
pat_num(struct P *p)
{
	int neg = accept(p, T_MINUS);
	uint32_t at = p->i;
	int64_t k;
	nid v;

	if (pk(p) != T_NUM)
		fail("expected a number in the pattern");
	v = number(p);
	if (!is_const(v) || !TY_ISINT(N.ty[v]))
		fail("patterns are integers");
	k = N.ki[v];
	if (neg && N.ty[v] == TY(K_UINT, 64) && neg_literal(p, at, &k))
		return INT64_MIN;
	return neg && N.ty[v] != TY(K_UINT, 64) ? -k : k;
}

static nid
parse_match(struct P *p)
{
	nid scrut, conds[256], vals[256], dflt = 0, c, acc;
	int n = 0, k;

	adv(p);
	scrut = parse_expr(p, BP_CMP + 1);
	skip_nl(p);
	expect(p, T_LC);
	for (;;) {
		while (accept(p, T_NL) || accept(p, T_COMMA))
			;
		if (accept(p, T_RC))
			break;
		if (n == 256)
			fail("too many match arms");
		c = 0;
		if (accept_kw(p, "_") || accept_kw(p, "default") ||
		    accept_kw(p, "else") || accept_kw(p, "otherwise")) {
			c = 0;
		} else {
			do {
				int64_t lo = pat_num(p), hi = lo;
				nid one;
				if (accept(p, T_DOTDOT))
					hi = pat_num(p);
				if (lo == hi)
					one = mk_bin(O_EQ, scrut, mk_const_i(TY_LIT, lo));
				else
					one = mk_bin(O_LAND,
					    mk_bin(O_GE, scrut, mk_const_i(TY_LIT, lo)),
					    mk_bin(O_LE, scrut, mk_const_i(TY_LIT, hi)));
				c = c ? mk_bin(O_LOR, c, one) : one;
			} while (accept(p, T_BAR) || accept(p, T_COMMA));
		}
		if (!accept(p, T_ARROW) && !accept(p, T_COLON))
			fail("expected '=>' or ':' after the pattern");
		if (c == 0)
			dflt = parse_expr(p, 0);
		else {
			conds[n] = c;
			vals[n++] = parse_expr(p, 0);
		}
	}
	acc = dflt ? dflt : mk_undef(TY_LIT);
	if (!dflt)
		note("match has no default arm: other values are outside the "
		    "domain");
	for (k = n; k-- > 0;)
		acc = mk_sel(conds[k], vals[k], acc);
	return acc;
}

static nid
parse_piecewise(struct P *p)
{
	nid conds[256], vals[256], dflt = 0, acc, e;
	int n = 0, k;

	adv(p);
	for (;;) {
		while (accept(p, T_NL) || accept(p, T_COMMA))
			;
		if (accept(p, T_RC))
			break;
		if (n == 256)
			fail("too many pieces");
		e = parse_expr(p, 0);
		if (accept_kw(p, "if") || accept(p, T_COLON)) {
			conds[n] = parse_expr(p, 0);
			vals[n++] = e;
		} else {
			accept_kw(p, "otherwise");
			accept_kw(p, "else");
			dflt = e;
		}
	}
	acc = dflt ? dflt : mk_undef(TY_LIT);
	for (k = n; k-- > 0;)
		acc = mk_sel(conds[k], vals[k], acc);
	return acc;
}

/* ---- expressions ---- */

/* Table literals are the only prefix form with a large scratch array.  Keep
 * it in a helper so its 4 KB does not sit in every recursive prefix() frame. */
static nid
parse_table(struct P *p)
{
	nid items[1024];
	int n = 0, saved = p->abs_depth;

	p->abs_depth = 0;
	adv(p);
	skip_nl(p);
	if (pk(p) != T_RB) {
		do {
			skip_nl(p);
			if (n == 1024)
				fail("table too long");
			items[n++] = parse_expr(p, 0);
			skip_nl(p);
		} while (accept(p, T_COMMA));
	}
	expect(p, T_RB);
	p->abs_depth = saved;
	if (n == 0)
		fail("empty table");
	return mk_table(items, (uint32_t)n);
}

static nid
prefix(struct P *p)
{
	nid e;
	int n, saved;

	diag_tok = p->i;
	p->top_jux = 0;
	p->top_paren = 0;
	switch (pk(p)) {
	case T_NUM:
		return number(p);
	case T_ID:
		if (is_kw(p, "match") || is_kw(p, "switch"))
			return parse_match(p);
		if (accept_kw(p, "not"))
			return mk_un(O_LNOT, parse_expr(p, BP_UNARY));
		if (accept_kw(p, "true"))
			return mk_const_i(TY_BOOL, 1);
		if (accept_kw(p, "false"))
			return mk_const_i(TY_BOOL, 0);
		if (accept_kw(p, "undefined"))
			return mk_undef(TY_LIT);
		return ident(p);
	case T_LP:
		saved = p->abs_depth;
		p->abs_depth = 0;
		n = p->fnarg;
		p->fnarg = 0;
		adv(p);
		skip_cont(p);
		e = parse_expr(p, 0);
		skip_cont(p);
		expect(p, T_RP);
		p->abs_depth = saved;
		p->fnarg = n;
		p->top_jux = 0;
		p->top_paren = 1;
		return e;
	case T_MINUS:
		adv(p);
		n = (int)p->i;
		e = parse_expr(p, BP_UNARY);
		if (p->t->kind[n] == T_NUM && p->i == (uint32_t)n + 1 &&
		    is_const(e) && N.ty[e] == TY(K_UINT, 64)) {
			int64_t k = N.ki[e];
			return neg_literal(p, (uint32_t)n, &k) ?
			    mk_const_i(TY_LIT, INT64_MIN) :
			    mk_const_i(TY(K_UINT, 64), k);
		}
		return mk_un(O_NEG, e);
	case T_PLUS:
		adv(p);
		return parse_expr(p, BP_UNARY);
	case T_TILDE:
		adv(p);
		return mk_un(O_NOT, parse_expr(p, BP_UNARY));
	case T_BANG:
		adv(p);
		return mk_un(O_LNOT, parse_expr(p, BP_UNARY));
	case T_SQRT:
		adv(p);
		return apply_builtin(p, &bfns[6], (e = parse_expr(p, BP_POW),
		    &e), 1);
	case T_BAR:
		adv(p);
		p->abs_depth++;
		n = p->fnarg;
		p->fnarg = 0;
		e = parse_expr(p, 0);
		p->fnarg = n;
		p->abs_depth--;
		if (pk(p) != T_BAR)
			fail("missing closing '|' of an absolute value");
		adv(p);
		p->top_jux = 0;
		return mk_un(O_ABS, e);
	case T_OROR:
		fail("'||' cannot start an operand; write '| |x| |' for nested "
		    "absolute values");
		break;
	case T_LB:
		return parse_table(p);
	case T_LC:
		if (cs_is_block(p))
			return calc_block(p);
		return parse_piecewise(p);
	}
	if (pk(p) == T_EOF || pk(p) == T_NL)
		fail("expected an expression");
	fail("unexpected '%s'", tok_name(pk(p)));
	return 0;
}

static int
cmp_op(struct P *p, int *op)
{
	switch (pk(p)) {
	case T_EQ: *op = O_EQ; return 1;
	case T_ASSIGN: *op = O_EQ; return 2;
	case T_NE: *op = O_NE; return 1;
	case T_LT: *op = O_LT; return 1;
	case T_LE: *op = O_LE; return 1;
	case T_GT: *op = O_GT; return 1;
	case T_GE: *op = O_GE; return 1;
	}
	return 0;
}

static int
infix(struct P *p, int *op)
{
	int c;

	if ((c = cmp_op(p, op)) != 0)
		return BP_CMP;
	switch (pk(p)) {
	case T_QUES: return BP_TERN;
	case T_OROR: *op = O_LOR; return BP_OR;
	case T_ANDAND: *op = O_LAND; return BP_AND;
	case T_BAR:
		if (p->abs_depth > 0)
			return 0;
		*op = O_OR;
		return BP_BOR;
	case T_XOR: *op = O_XOR; return BP_XOR;
	case T_AMP: *op = O_AND; return BP_BAND;
	case T_SHL: *op = O_SHL; return BP_SHIFT;
	case T_SHR: *op = O_SHR; return BP_SHIFT;
	case T_PLUS: *op = O_ADD; return BP_ADD;
	case T_MINUS: *op = O_SUB; return BP_ADD;
	case T_STAR: *op = O_MUL; return BP_MUL;
	case T_SLASH: *op = O_DIV; return BP_MUL;
	case T_PCT: *op = O_MOD; return BP_MUL;
	case T_CARET: *op = O_POW; return BP_POW;
	case T_ID:
		if (is_kw(p, "or")) { *op = O_LOR; return BP_OR; }
		if (is_kw(p, "and")) { *op = O_LAND; return BP_AND; }
		if (is_kw(p, "xor")) { *op = O_XOR; return BP_XOR; }
		if (is_kw(p, "mod")) { *op = O_MOD; return BP_MUL; }
		if (is_kw(p, "in") && !p->xstop) { *op = O_NONE; return BP_CMP; }
		return 0;
	}
	return 0;
}

/* & | << >> ~ xor in the statement around token i */
static int
bitwise_context(struct P *p, uint32_t i)
{
	uint32_t a = i, b = i;

	while (a > 0 && p->t->kind[a - 1] != T_NL)
		a--;
	while (b < p->t->n && p->t->kind[b] != T_NL && p->t->kind[b] != T_EOF)
		b++;
	for (; a < b; a++) {
		int k = p->t->kind[a];
		if (k == T_AMP || k == T_SHL || k == T_SHR || k == T_TILDE ||
		    k == T_XOR || tok_is(p->t, a, "xor") ||
		    (k == T_BAR && a > 0 && p->t->kind[a - 1] != T_LP))
			return 1;
	}
	return 0;
}

static nid
parse_expr(struct P *p, int minbp)
{
	nid lhs, rhs, c, x;
	int lastjux, op, bp, chained = 0, prevcmp = 0;
	int lparen, rparen;
	nid prevr = 0;

	if (++p->expr_depth > EXPR_DEPTH_LIMIT)
		fail("expression nesting too deep (limit %d)", EXPR_DEPTH_LIMIT);
	lhs = prefix(p);
	lastjux = p->top_jux;
	lparen = p->top_paren;

	for (;;) {
		diag_tok = p->i;
		if (pk(p) == T_LB && BP_POST >= minbp) {
			int saved = p->abs_depth;
			p->abs_depth = 0;
			adv(p);
			rhs = parse_expr(p, 0);
			expect(p, T_RB);
			p->abs_depth = saved;
			lhs = mk_index(lhs, rhs);
			lastjux = 0;
			lparen = 0;
			continue;
		}
		if (pk(p) == T_SUP && BP_POW >= minbp) {
			size_t n;
			const char *s = ttext(p, p->i, &n);
			int e = (unsigned char)s[1] == 0xb2 ? 2 : 3;
			adv(p);
			lhs = mk_bin(O_POW, lhs, mk_const_i(TY_LIT, e));
			lastjux = 0;
			lparen = 0;
			continue;
		}
		bp = infix(p, &op);
		if (bp == 0) {
			/* juxtaposition: implicit multiplication */
			if (starts_operand(p) && BP_JUX >= minbp &&
			    !(p->fnarg && next_is_fn(p))) {
				int paren = pk(p) == T_LP &&
				    !(p->t->fl[p->i] & TF_SPACE) &&
				    p->t->kind[p->i - 1] == T_ID;
				uint32_t at = p->i;
				rhs = parse_expr(p, BP_JUX + 1);
				if (paren && N.op[lhs] == O_VAR) {
					diag_tok = at;
					note("%s(...) read as multiplication: %s is "
					    "not a function", node_str(lhs),
					    node_str(lhs));
				}
				lhs = mk_bin(O_MUL, lhs, rhs);
				lastjux = 1;
				lparen = 0;
				continue;
			}
			break;
		}
		if (bp < minbp)
			break;
		if (bp == BP_CMP && prevcmp && minbp <= BP_CMP) {
			/* a < b < c */
			chained = 1;
		}
		adv(p);
		if (!(bp == BP_CMP && op != O_NONE))
			lparen = 0;
		if (bp == BP_TERN) {
			nid a, b;
			skip_cont(p);
			a = parse_expr(p, 0);
			skip_cont(p);
			expect(p, T_COLON);
			skip_cont(p);
			b = parse_expr(p, BP_TERN);
			lhs = mk_sel(lhs, a, b);
			lastjux = 0;
			continue;
		}
		skip_cont(p);
		if (bp == BP_CMP) {
			if (op == O_NONE && pk(p) == T_LC) {	/* x in {a, b} */
				nid any = 0;
				adv(p);
				do {
					nid v = parse_expr(p, BP_CMP + 1);
					nid e = mk_bin(O_EQ, lhs, v);
					any = any ? mk_bin(O_LOR, any, e) : e;
				} while (accept(p, T_COMMA));
				expect(p, T_RC);
				lhs = any;
				prevcmp = 0;
				lastjux = 0;
				continue;
			}
			if (op == O_NONE) {   /* x in a..b */
				nid lo = parse_expr(p, BP_CMP + 1), hi;
				if (pk(p) == T_COMMA)
					fail("`in` before a list without braces has two "
					    "readings: the values `in {%.*s, ...}`, or one "
					    "value and the next condition after the comma; "
					    "write the braces, or a range a..b",
					    (int)p->t->len[p->i - 1], p->t->src +
					    p->t->off[p->i - 1]);
				expect(p, T_DOTDOT);
				hi = parse_expr(p, BP_CMP + 1);
				c = mk_bin(O_LAND, mk_bin(O_GE, lhs, lo),
				    mk_bin(O_LE, lhs, hi));
				lhs = c;
				prevcmp = 0;
				lastjux = 0;
				continue;
			}
			if (p->t->kind[p->i - 1] == T_ASSIGN)
				note("'=' inside an expression read as '=='");
			rhs = parse_expr(p, BP_CMP + 1);
			rparen = p->top_paren;
			if ((!lparen && (N.op[lhs] == O_AND || N.op[lhs] == O_OR ||
			    N.op[lhs] == O_XOR)) || (!rparen && (N.op[rhs] == O_AND ||
			    N.op[rhs] == O_OR || N.op[rhs] == O_XOR)))
			{
				struct sbuf pb = {0};
				print_paren(&pb, mk_bin(op, lhs, rhs));
				note("bitwise operators bind tighter than comparisons "
				    "here (unlike C): read as %s", sb_str(&pb));
				free(pb.p);
			}
			c = mk_bin(op, chained ? prevr : lhs, rhs);
			if (chained) {
				note("chained comparison read as a conjunction");
				lhs = mk_bin(O_LAND, lhs, c);
			} else
				lhs = c;
			prevr = rhs;
			prevcmp = 1;
			lparen = rparen;
			chained = 0;
			lastjux = 0;
			continue;
		}
		prevcmp = 0;
		{
			uint32_t opat = p->i - 1;
			rhs = parse_expr(p, bp == BP_POW ? BP_POW : bp + 1);
			if (op == O_POW && p->t->len[opat] == 1 &&
			    TY_ISINT(N.ty[lhs]) && TY_ISINT(N.ty[rhs]) &&
			    strcmp(diag_file, "<english>") != 0 &&
			    bitwise_context(p, opat)) {
				static const char *const xo[] = {
				    "xor (bitwise exclusive or)", "power"};
				/* Default to power, the documented meaning of "^",
				 * just as when no bitwise operator is nearby.  With
				 * the old default (xor) the same `1 ^ x` was read as
				 * power in `f(x)=1^x` but as xor in
				 * `g(x)=(1^x) xor 0`, so a value-preserving rewrite
				 * changed the answer and equiv falsely reported a
				 * difference (fuzz NLP-1).  The question is still
				 * asked next to bitwise operators, and an explicit
				 * assume.caret=xor still selects xor; only the
				 * no-assume default is now context-independent. */
				int k = nlp_ask_pref("caret", "\"^\" between integers, "
				    "next to bitwise operators", xo, 2, 1,
				    "write xor or ** to say which");
				if (nlp_asked)
					fail_quiet();
				if (k == 0)
					op = O_XOR;
			}
		}
		if (op == O_DIV && p->top_jux) {
			note("%s/%s read as %s/(%s); write (%s/...)%s for the "
			    "other reading", node_str(lhs), node_str(rhs),
			    node_str(lhs), node_str(rhs), node_str(lhs),
			    "...");
		}
		if (op == O_POW && TY_SIZED(N.ty[lhs]) && TYK(N.ty[lhs]) !=
		    K_BOOL && !is_const(rhs) && p->t->len[p->i - 1] == 1)
			note("'^' is power; use 'xor' or '⊕' for exclusive or");
		x = mk_bin(op, lhs, rhs);
		lhs = x;
		lastjux = 0;
		lparen = 0;
	}
	p->top_jux = lastjux;
	p->top_paren = lparen;
	p->expr_depth--;
	return lhs;
}

/* ---- statements ---- */

static int
at_eos(struct P *p)
{
	return pk(p) == T_NL || pk(p) == T_EOF;
}

static void
expect_eos(struct P *p)
{
	diag_tok = p->i;
	if (!at_eos(p))
		fail("unexpected '%.*s' after the statement",
		    (int)p->t->len[p->i], p->t->src + p->t->off[p->i]);
}

/* default type of untyped parameters from what the body uses */
static ty_t
infer_param_type(struct P *p, uint32_t from, int *why)
{
	uint32_t i;
	int depth = 0;
	static const char *const intwords[] = {
		"xor", "mod", "popcount", "popcnt", "clz", "ctz", "isqrt",
		"match", "switch", NULL
	};

	*why = 0;
	for (i = from; i < p->t->n; i++) {
		int k = p->t->kind[i];
		if (k == T_LP || k == T_LB)
			depth++;
		if (k == T_RP || k == T_RB)
			depth--;
		if ((k == T_NL && depth <= 0) || k == T_EOF)
			break;
		/* in a command, '~' and option words end the expression */
		if (p->cmdargs && depth <= 0 && (k == T_TILDE ||
		    word_in(p, i, stopwords)))
			break;
		if (k == T_AMP || k == T_XOR || k == T_SHL || k == T_SHR ||
		    k == T_PCT || k == T_TILDE || k == T_LB) {
			*why = 1;
			return TY_INT;
		}
		if (k == T_ID && word_in(p, i, intwords)) {
			*why = 1;
			return TY_INT;
		}
	}
	return TY_REAL;
}

static void
parse_bound(struct P *p, int64_t *iv, double *rv, int *isreal, int *past)
{
	/* any constant expression: -pi/2, 1e-3, 2^16 - 1 */
	struct func *saved = p->fn;
	nid v;

	p->fn = NULL;
	v = parse_expr(p, BP_CMP + 1);
	p->fn = saved;
	if (!is_const(v))
		fail("a range bound must be a constant expression");
	if (TY_FP(N.ty[v])) {
		*isreal = 1;
		*rv = N.kr[v];
		*iv = (int64_t)*rv;
	} else {
		*iv = N.ki[v];
		*rv = (double)*iv;
		if (N.ty[v] == TY(K_UINT, 64) && *iv < 0) {
			/* a u64 past 2^63 - 1: its value, for a real range */
			*rv = (double)(uint64_t)*iv;
			*past = 1;
		}
	}
}

static void
parse_range(struct P *p, struct param *pp, int *realrange)
{
	int r1 = 0, r2 = 0, p1 = 0, p2 = 0;

	parse_bound(p, &pp->lo, &pp->rlo, &r1, &p1);
	expect(p, T_DOTDOT);
	parse_bound(p, &pp->hi, &pp->rhi, &r2, &p2);
	pp->ranged = 1;
	*realrange = r1 || r2;
	/* an integer range is int64: a bound past it has no place there */
	if ((p1 || p2) && !(pp->ty ? TY_FP(pp->ty) || TYK(pp->ty) == K_REAL :
	    *realrange))
		fail("%s's range bound %llu is too large: an integer range "
		    "takes at most 2^63 - 1 = 9223372036854775807 (without a "
		    "range a u64 takes every value)",
		    sym_str(pp->name),
		    (unsigned long long)(uint64_t)(p1 ? pp->lo : pp->hi));
	if (pp->rlo > pp->rhi && *realrange)
		fail("empty range %g..%g: the low end is above the high end",
		    pp->rlo, pp->rhi);
	if (pp->rlo > pp->rhi)
		fail("empty range %lld..%lld: the low end is above the high "
		    "end", (long long)pp->lo, (long long)pp->hi);
}

/*
 * A parameter's values listed, `x: u32 in {3, 17, 40}`: parse_params
 * keeps them here and parse_def makes them a conjunct of the where clause
 * (x == 3 || x == 17 || x == 40), which the domain enumerates as a list
 * (eval.c, where_set); the parameter's range is their hull.
 */
#define PSET_MAX 128
static struct {
	int n[MAXP];
	int64_t v[MAXP][PSET_MAX];
} psets;

static void
parse_set(struct P *p, struct param *pp, int j)
{
	int64_t lo = 0, hi = 0;
	int k;

	expect(p, T_LC);
	psets.n[j] = 0;
	do {
		int64_t v;
		double r;
		int real = 0, past = 0;
		if (psets.n[j] == PSET_MAX)
			fail("%s: at most %d values in a list", sym_str(pp->name),
			    PSET_MAX);
		parse_bound(p, &v, &r, &real, &past);
		if (real)
			fail("%s: a list of values is of integers", sym_str(pp->name));
		/* the list's hull becomes the range, which is int64 */
		if (past)
			fail("%s's listed value %llu is too large: a list takes "
			    "at most 2^63 - 1 = 9223372036854775807, as a range "
			    "does (without a list a u64 takes every value)",
			    sym_str(pp->name), (unsigned long long)(uint64_t)v);
		if (pp->ty && TY_ISINT(pp->ty) && TY_SIZED(pp->ty) &&
		    int_norm(pp->ty, v) != v)
			fail("%s: %lld is not a %s", sym_str(pp->name), (long long)v,
			    ty_str(pp->ty));
		for (k = 0; k < psets.n[j] && psets.v[j][k] != v; k++)
			;
		if (k < psets.n[j])
			continue;	/* a value listed twice is one value */
		psets.v[j][psets.n[j]++] = v;
		if (psets.n[j] == 1 || v < lo)
			lo = v;
		if (psets.n[j] == 1 || v > hi)
			hi = v;
	} while (accept(p, T_COMMA));
	expect(p, T_RC);
	pp->ranged = 1;
	pp->lo = lo;
	pp->hi = hi;
	pp->rlo = (double)lo;
	pp->rhi = (double)hi;
}

static void
parse_params(struct P *p, struct func *f, int *typed)
{
	struct param *pp;
	size_t n;
	const char *s;
	ty_t t;
	int rr;

	memset(psets.n, 0, sizeof psets.n);
	expect(p, T_LP);
	if (accept(p, T_RP))
		return;
	do {
		if (f->np == MAXP)
			fail("at most %d parameters", MAXP);
		if (pk(p) != T_ID)
			fail("expected a parameter name");
		pp = &f->p[f->np];
		memset(pp, 0, sizeof *pp);
		pp->name = tsym(p, p->i);
		pp->ty = 0;
		adv(p);
		rr = 0;
		if (accept(p, T_COLON)) {
			if (pk(p) == T_NUM || pk(p) == T_MINUS) {
				parse_range(p, pp, &rr);
			} else {
				s = ttext(p, p->i, &n);
				if (pk(p) != T_ID || !ty_parse(s, n, &t))
					fail("unknown type '%.*s' (real, f16, f32, "
					    "f64, int, bool, uN, iN)", (int)n, s);
				pp->ty = t;
				adv(p);
			}
		}
		if (accept_kw(p, "uniform"))
			pp->uniform = 1;
		else if (accept_kw(p, "lanes"))
			pp->lanes = 1;
		if (accept_kw(p, "in")) {
			if (pk(p) == T_LC)
				parse_set(p, pp, f->np);
			else
				parse_range(p, pp, &rr);
		}
		if (accept_kw(p, "uniform"))
			pp->uniform = 1;
		else if (accept_kw(p, "lanes"))
			pp->lanes = 1;
		if (pp->uniform && pp->lanes)
			fail("%s is uniform (one value for the lanes) or lanes (a "
			    "value in each), not both", sym_str(pp->name));
		if (pp->lanes && (!pp->ty || !TY_ISINT(pp->ty) ||
		    !TY_SIZED(pp->ty) || pp->ty == TY_BOOL))
			fail("%s: a lanes parameter is a machine integer (uN, iN): "
			    "its values in the lanes are decided by SAT",
			    sym_str(pp->name));
		if (pp->ty == 0 && pp->ranged)
			pp->ty = rr ? TY_REAL : TY_INT;
		if (pp->ty && TY_ISINT(pp->ty) && rr)
			fail("integer parameter with a real range");
		if (pp->ty)
			typed[f->np] = 1;
		f->np++;
	} while (accept(p, T_COMMA));
	expect(p, T_RP);
}

/* where y = e, cond, ... : bindings first, then the body, then filters */
static uint32_t
find_where(struct P *p, uint32_t from)
{
	uint32_t i;
	int depth = 0;

	for (i = from; i < p->t->n; i++) {
		int k = p->t->kind[i];
		if (k == T_LP || k == T_LB || k == T_LC)
			depth++;
		if (k == T_RP || k == T_RB || k == T_RC)
			depth--;
		if (k == T_EOF)
			break;
		if (k == T_NL && depth <= 0) {
			if (i + 1 < p->t->n && tok_is(p->t, i + 1, "where"))
				continue;
			break;
		}
		if (depth <= 0 && tok_is(p->t, i, "where"))
			return i;
	}
	return NOTOK;
}

static uint32_t
parse_where(struct P *p, uint32_t w, nid *cond)
{
	*cond = 0;
	p->i = w;
	while (accept_kw(p, "where") || accept(p, T_COMMA)) {
		skip_nl(p);
		if (pk(p) == T_ID && pk2(p) == T_ASSIGN &&
		    param_slot(p, tsym(p, p->i)) < 0) {
			if (p->nb == MAXBIND)
				fail("too many where bindings");
			p->bname[p->nb] = tsym(p, p->i);
			adv(p);
			adv(p);
			p->bval[p->nb] = parse_expr(p, 0);
			name_hint(p->bval[p->nb], p->bname[p->nb]);
			p->nb++;
		} else {
			nid c = mk_bool(parse_expr(p, 0));
			*cond = *cond ? mk_bin(O_LAND, *cond, c) : c;
		}
		while (pk(p) == T_NL && p->i + 1 < p->t->n &&
		    tok_is(p->t, p->i + 1, "where"))
			adv(p);
	}
	expect_eos(p);
	return p->i;
}

static void
parse_def(struct P *p)
{
	uint32_t name = tsym(p, p->i), w, end;
	struct func tmp, *f;
	int typed[MAXP] = {0}, why, j;
	ty_t dt;
	nid cond = 0;

	memset(&tmp, 0, sizeof tmp);
	tmp.name = name;
	adv(p);
	if (pk(p) == T_LP)
		parse_params(p, &tmp, typed);
	else
		p->autop = 1;
	expect(p, T_ASSIGN);
	dt = infer_param_type(p, p->i, &why);
	for (j = 0; j < tmp.np; j++)
		if (!typed[j] && tmp.p[j].ty == 0) {
			tmp.p[j].ty = dt;
			if (why)
				note("%s has no type: inferred %s from the "
				    "integer operations in the body",
				    sym_str(tmp.p[j].name), ty_str(dt));
		}
	p->fn = &tmp;
	p->sgmask = 0;
	p->sgops = 0;
	p->autoty = dt;
	p->nb = 0;
	w = find_where(p, p->i);
	end = 0;
	if (w != NOTOK) {
		uint32_t bodyat = p->i;
		end = parse_where(p, w, &cond);
		p->i = bodyat;
	}
	tmp.body = parse_expr(p, 0);
	while (pk(p) == T_NL && w != NOTOK && p->i < w)
		adv(p);
	if (w != NOTOK) {
		diag_tok = p->i;
		if (p->i != w)
			fail("unexpected '%.*s'", (int)p->t->len[p->i],
			    p->t->src + p->t->off[p->i]);
		p->i = end;
	}
	expect_eos(p);
	for (j = 0; j < tmp.np; j++)
		if (psets.n[j]) {
			/* the listed values as a conjunct of the where clause */
			nid x = mk_var((uint32_t)j, tmp.p[j].name, tmp.p[j].ty), c = 0;
			int k;
			if (!TY_ISINT(tmp.p[j].ty))
				fail("%s: a list of values is for an integer parameter, "
				    "not %s", sym_str(tmp.p[j].name), ty_str(tmp.p[j].ty));
			for (k = 0; k < psets.n[j]; k++) {
				nid e = mk_bin(O_EQ, x, mk_const_i(tmp.p[j].ty,
				    psets.v[j][k]));
				c = c ? mk_bin(O_LOR, c, e) : e;
			}
			cond = cond ? mk_bin(O_LAND, c, cond) : c;
		}
	if (p->autop && tmp.np > 0) {
		struct sbuf b = {0};
		for (j = 0; j < tmp.np; j++)
			sb_printf(&b, "%s%s", j ? ", " : "",
			    sym_str(tmp.p[j].name));
		note("%s has free variables: defined as %s(%s)",
		    sym_str(name), sym_str(name), sb_str(&b));
		free(b.p);
	}
	tmp.where = cond;
	f = func_new(name);
	*f = tmp;
	p->fn = NULL;
	p->autop = 0;
	p->nb = 0;
}

/* rule NAME(a: T, ...) = L => R: kept by find.c, proved there */
static void
parse_rule(struct P *p)
{
	struct func tmp;
	int typed[MAXP] = {0}, j;
	nid l, r;

	memset(&tmp, 0, sizeof tmp);
	tmp.name = tsym(p, p->i);
	adv(p);
	if (pk(p) != T_LP)
		fail("rule %s: name its variables with their type: rule %s(a: u32) "
		    "= L => R", sym_str(tmp.name), sym_str(tmp.name));
	parse_params(p, &tmp, typed);
	for (j = 0; j < tmp.np; j++)
		if (!typed[j])
			fail("rule %s: %s has no type (rule %s(a: u32) = L => R)",
			    sym_str(tmp.name), sym_str(tmp.p[j].name),
			    sym_str(tmp.name));
		else if (tmp.p[j].ranged)
			fail("rule %s: %s takes every value of its type: a rule "
			    "holds for all of them (a range or a list is for a "
			    "function)", sym_str(tmp.name), sym_str(tmp.p[j].name));
	expect(p, T_ASSIGN);
	p->fn = &tmp;
	p->sgmask = 0;
	p->sgops = 0;
	p->nb = 0;
	l = parse_expr(p, 0);
	expect(p, T_ARROW);
	r = parse_expr(p, 0);
	expect_eos(p);
	p->fn = NULL;
	notes_flush();
	tmp.body = l;
	cmd_rule(&tmp, l, r);
}

/*
 * Set while `equiv F EXPR` parses EXPR: the anonymous function starts with
 * F's parameters, so its free variables are F's by name and in F's types
 * (#490: find's forms are computed in those types), and an expression
 * without them is a function of F's parameters all the same (#489).
 */
static const struct func *cmd_like;

/* a function argument to a command: a name, or an anonymous expression */
static struct func *
cmd_func(struct P *p)
{
	static uint32_t anon;
	static unsigned anon_turn;
	struct func *f, tmp;
	uint32_t at = p->i;
	int why;
	const struct func *like = cmd_like;

	cmd_like = NULL;	/* this argument only, whatever happens */

	if (pk(p) == T_ID && (f = func_find(tsym(p, at))) != NULL &&
	    (at + 1 >= p->t->n || p->t->kind[at + 1] == T_NL ||
	    p->t->kind[at + 1] == T_EOF || p->t->kind[at + 1] == T_TILDE ||
	    word_in(p, at + 1, stopwords) || p->t->kind[at + 1] == T_ID ||
	    p->t->kind[at + 1] == T_NUM)) {
		adv(p);
		return f;
	}
	/* a command takes at most two anonymous functions: alternate slots */
	anon = sym_cstr(anon_turn++ & 1 ? "_2" : "_");
	/*
	 * A unary function's name alone, "integrate W0", "range exp": the
	 * function of x.  (A bare one-letter W stays a variable.)
	 */
	if (pk(p) == T_ID && builtin(p, at) != NULL &&
	    builtin(p, at)->arity == 1 && builtin(p, at)->op != O_BARRIER &&
	    (at + 1 >= p->t->n || p->t->kind[at + 1] == T_NL ||
	    p->t->kind[at + 1] == T_EOF || p->t->kind[at + 1] == T_TILDE ||
	    word_in(p, at + 1, stopwords) ||
	    (p->xstop && word_in(p, at + 1, p->xstop)))) {
		const struct bfn *bf = builtin(p, at);
		nid xv;
		memset(&tmp, 0, sizeof tmp);
		tmp.name = anon;
		tmp.anon = 1;
		tmp.np = 1;
		tmp.p[0].name = sym_cstr("x");
		tmp.p[0].ty = TY_REAL;
		xv = mk_var(0, tmp.p[0].name, TY_REAL);
		adv(p);
		tmp.body = apply_builtin(p, bf, &xv, 1);
		note("%s alone read as %s", bf->name, node_str(tmp.body));
		f = func_new(anon);
		*f = tmp;
		return f;
	}
	if (tok_is(p->t, at, "W") && func_find(tsym(p, at)) == NULL &&
	    (at + 1 >= p->t->n || p->t->kind[at + 1] == T_NL ||
	    p->t->kind[at + 1] == T_EOF || word_in(p, at + 1, stopwords)))
		note("W alone is a variable here; W(x) or W0 is the Lambert W "
		    "function");
	memset(&tmp, 0, sizeof tmp);
	tmp.name = anon;
	tmp.anon = 1;
	if (like) {
		int j;
		tmp.np = like->np;
		for (j = 0; j < like->np; j++) {
			tmp.p[j].name = like->p[j].name;
			tmp.p[j].ty = like->p[j].ty;
		}
	}
	p->fn = &tmp;
	p->sgmask = 0;
	p->sgops = 0;
	p->autop = 1;
	p->cmdargs = 1;
	p->autoty = infer_param_type(p, p->i, &why);
	if (p->force_ty)
		p->autoty = p->force_ty;
	tmp.body = parse_expr(p, 0);
	p->cmdargs = 0;
	p->autop = 0;
	p->fn = NULL;
	f = func_new(anon);
	*f = tmp;
	return f;
}

/*
 * A bare name that stands alone as the argument to commands which take a
 * named function (equiv, and the analysis commands show/table/range/wrap/
 * domain) names a function, not the start of an anonymous expression
 * ("x+0"): report an undefined one instead of letting cmd_func turn it into
 * a free identity variable (which would make `equiv f nosuch` look equal to
 * f, or `table nosuch` print a confident identity table).  Other commands
 * legitimately take free variables (egf n, error two ~ x), so the strict
 * check belongs here, not in cmd_func itself.
 */
static struct func *
cmd_named_func(struct P *p, const struct func *f)
{
	uint32_t at = p->i;
	int j;

	/* one of F's parameters (`equiv f x`): the anonymous identity */
	if (f && pk(p) == T_ID)
		for (j = 0; j < f->np; j++)
			if (f->p[j].name == tsym(p, at)) {
				struct func *g;
				cmd_like = f;
				g = cmd_func(p);
				cmd_like = NULL;
				return g;
			}
	if (pk(p) == T_ID && func_find(tsym(p, at)) == NULL &&
	    builtin(p, at) == NULL &&
	    (at + 1 >= p->t->n || p->t->kind[at + 1] == T_NL ||
	    p->t->kind[at + 1] == T_EOF || p->t->kind[at + 1] == T_TILDE ||
	    word_in(p, at + 1, stopwords) || p->t->kind[at + 1] == T_ID ||
	    p->t->kind[at + 1] == T_NUM))
		fail("undefined function %s", sym_str(tsym(p, at)));
	{
		struct func *g;
		cmd_like = f;
		g = cmd_func(p);
		cmd_like = NULL;
		return g;
	}
}

/* ---- prelude: bases and the cost model ---- */

static const char prelude[] =
    "basis c { and(x, y) = x & y; or(x, y) = x | y; xor(x, y) = x xor y;"
    " not(x) = ~x }\n"
    "basis spirv : c {}\n"
    "basis a64 : c { bic(x, y) = x & ~y; orn(x, y) = x | ~y;"
    " eon(x, y) = x xor ~y }\n"
    "basis a64sha : a64 { bsl(s, x, y) = (s & x) | (~s & y);"
    " eor3(x, y, z) = x xor y xor z; bcax(x, y, z) = x xor (y & ~z) }\n"
    "basis x86bmi : c { andn(x, y) = ~x & y }\n"
    "basis avx512 : x86bmi { ternlog(x, y, z) = lut }\n"
    "basis nand { nand(x, y) = ~(x & y) }\n"
    /*
     * NVIDIA GT 1030 (GP108, sm_61) through SPIR-V, measured on the card
     * (driver 580.178.04) by tests/gt1030: issue cost per SPIR-V
     * operation relative to fadd, from throughput with the SMs full
     * (tests/gt1030/results/2026-11-11.md).  Integer division is
     * emulated (by a constant: multiply-high and shifts); fdiv, sqrt and
     * the SFU functions are 1/4 rate; fp64 is 1/32.  load, store and
     * atomic_global are cache-resident accesses (DRAM-bound streams cost
     * 90-140); branch is a taken uniform branch with its reconvergence,
     * diverge what a split warp adds ("keep-up").  The costs are on a 1/8
     * grid (exact binary fractions, within 1% of the measurements).  f16
     * is not measured: GP108 has no f16 arithmetic.
     *
     * Dot products: DP4A (OpUDot/OpSDot on 4 x 8-bit packed lanes) is
     * one instruction, measured as udot4x8 + iadd = 2.14 and sdot4x8 +
     * iadd = 2.00 (x_dp4a alone 1.14): dot4x8 is 1.  sudot4x8 is the
     * same instruction (IDP4A.S8.U8) and was not measured separately.
     * udot4x8sat measured 6.47: DP4A has no saturating form, the driver
     * emulates it.  No 2 x 16 or 8 x 4 form: those are not listed, so
     * they are unavailable here (sm_61's DP2A multiplies 16-bit lanes by
     * 8-bit ones, which SPIR-V cannot say).
     */
    "model gt1030 {\n"
    "  iadd: 1, logic: 1, shift: 2, imul: 3, idiv: 28.5, idivk: 8.75,\n"
    "  cmp: 2.375, select: 1.625, minmax: 1, bitcnt: 3, conv: 3, bitcast: 0,\n"
    "  fadd: 1, fmul: 1, fdiv: 3, fsqrt: 4, ftrans: 4, fpow: 8, f64: 32.375,\n"
    "  load: 6.875, branch: 6.25, diverge: 14.375, barrier: 9.125,\n"
    "  atomic_shared: 6.625, atomic_global: 50, store: 15,\n"
    "  dot4x8: 1, dot4x8sat: 6.5\n"
    /*
     * Subgroups (a warp: 32 lanes), from the same run.  A shuffle is
     * 4.00 (sg_shuffle; by xor, broadcast, rotate and the quad swap 4.00
     * to 4.07 with the add their step has), the sum over the lanes 32.63
     * and the inclusive scan 60.24 (each less the step's add).  A ballot
     * of a compare, ballot(a == b) + b and a < b of either sign, is 4.82
     * (tests/gt1030/probe.py, 2026-11-13): 1.5 above the compare and the
     * add; a ballot of a bit, ballot((a & 1) != 0) + b, is 3.65, which
     * ballot_bit below takes.  A vote of a compare with its select,
     * any(a == b) ? c : d and all(a < b) ? c : d, is 6.01: 2 above the
     * compare and the select.
     */
    "  sg_ballot: 1.5, sg_vote: 2, sg_add: 32.625, sg_shuffle: 4,\n"
    "  sg_scan: 60.25,\n"
    /*
     * The shuffle's forms (tests/gt1030/probe.py, 2026-11-13, a step
     * of the form alone): by xor 4.01, the quad swap (xor 1) 4.00, the
     * rotate 4.01, each one SHFL (11 B a step) where the plain shuffle
     * is 4.00: SHFL.BFLY and SHFL.UP form the index themselves, so the
     * fusions take the index operation off.  A ballot of a bit, (a & 1)
     * != 0, with its add is 3.65 (the 11-11 run): 2.625 less the add.
     * The minimum over the lanes is 32.12 with its add (395 B, the shuffle
     * tree, as subgroupAdd's 33.63).  From the 11-11 run, each less what
     * its step adds: the clustered sum of 4 (19.44), NV's partition
     * (MATCH, emulated on sm_61, 54.54), the sum within a partition
     * (65.16), the subgroup barrier (1.34).  max, and, or and xor over
     * the lanes are the same code as min and measured 33.9 to 62.6 with
     * intervals of 9 to 15%, so they wait for the probe's second run.
     */
    "  sg_min: 31.125, sg_cluster4: 19.5, sg_partition: 54.5,\n"
    "  sg_partadd: 65.125, sg_barrier: 1.375\n"
    "  fuse shfl_xor(v: any, lane: lane, k: const) = sg_shuffle(v, lane xor k)"
    " : sg_shuffle\n"
    "  fuse shfl_rot(v: any, lane: lane, d: const, w: const) ="
    " sg_shuffle(v, (lane + d) % w) : sg_shuffle\n"
    "  fuse ballot_bit(a: int) = sg_ballot((a & 1) != 0) : 2.625\n"
    /*
     * A fine derivative's exchange within the quad (the graphics run:
     * frag_dfdx 4.22, x_deriv 3.22 and the subtract's fadd).
     */
    "  sg_deriv: 3.25\n"
    /*
     * Signed division and the remainders (udiv, umod, sdiv and by 7, the
     * mean of the two runs, less the add each step has); a signed
     * remainder is not measured: sdiv plus what a remainder adds.  The
     * fusions the per-class prices miss, from the tests that measure
     * them: lop3_select and lop3_xor3 (one LOP3: 2.00 with the add),
     * imad and imul_const (the add folds into the XMAD chain: 3.0),
     * shl_const_add, shr_const_add, imul_pow2 and udiv_pow2 (2.0: a
     * shift by a constant and an add cost one shift), fmad_contract
     * (FFMA: 1.0; fmad_precise, NoContraction, 2.0), fneg_add and
     * fabs_add (source modifiers: 1.0).
     */
    "  sdiv: 36, sdivk: 21, irem: 32.25, iremk: 13.5\n"
    "  fuse lop3 = lut 3 : logic\n"
    "  fuse imad(a: int, b: int, c: int) = a * b + c : imul\n"
    "  fuse shl_add(a: int, k: const, b: int) = (a << k) + b : shift\n"
    "  fuse shr_add(a: int, k: const, b: int) = (a >> k) + b : shift\n"
    "  fuse ffma(a: float, b: float, c: float) = a * b + c : fmul contract\n"
    "  fuse ffms(a: float, b: float, c: float) = a * b - c : fmul contract\n"
    "  fuse ffmr(a: float, b: float, c: float) = c - a * b : fmul contract\n"
    "  fuse fneg(a: float) = -a : 0 in fadd fmul\n"
    "  fuse fabs(a: float) = abs(a) : 0 in fadd fmul\n"
    /*
     * The memory kinds, from the same run: workgroup memory is 32 banks
     * of 4 bytes, each address after the first on a bank costs
     * bank_conflict (32 on one bank: 127); a block read is the constant
     * cache (uniform address) or serialised (a different address in each
     * lane); streams are DRAM-bound loads and stores (16 MiB); a shared
     * float add is a compare-and-swap loop; a sampled read costs less
     * than a fetch.
     */
    "  load_shared: 3, store_shared: 3, bank_conflict: 4,\n"
    "  banks: 32, bank_bytes: 4, warp: 32,\n"
    "  load_ubo: 4.125, load_ubo_div: 148.125,\n"
    "  load_stream: 80.625, store_stream: 111,\n"
    "  atomic_shared_same: 63.75, atomic_shared_f: 24.25,\n"
    "  atomic_global_f: 138.75, atomic_global_64: 264.625,\n"
    "  atomic_global_cas: 143.5, atomic_global_stream: 137.5,\n"
    "  tex_fetch: 43.125, tex_sample: 21.625, tex_sample_f32: 54.75,\n"
    "  image_load: 31.875\n"
    /*
     * The texture unit (texalu.c): the two filtered reads above are an
     * explicit-LOD bilinear read of an rgba8 texture (x_tex_bilinear,
     * 21.65 and 21.31) and of an rgba32f one (54.80).  A nearest read of
     * the same rgba8 texture is 22.65 with its add, as the bilinear one
     * beside it in that run (22.42; tests/gt1030/probe.py, tex_nearest),
     * and a bilinear read of an R8 texture of that size 16.04
     * (tex_bilinear_r8): tex_sample_8, the class of texalu's byte reads.
     * tex_within (how far the filter's result is from the exact weighted
     * sum) is not listed: the probe's filter run could not tell the
     * weight grid, so nothing filtered is offered yet.  subtexel is
     * subTexelPrecisionBits as vulkaninfo read it on the card.
     */
    "  tex_nearest: 21.625, tex_sample_8: 15, subtexel: 8\n"
    /*
     * The catalogue's classes (inst.c) where the driver makes one
     * instruction of the step, from tests/gt1030/probe.py (2026-11-13),
     * each less its add: bitfieldExtract 2.25 (BFE, 21 B a step; the
     * corpus's bfe 2.20), bitfieldReverse 2.25 (BREV; the corpus's
     * bitreverse 2.26), a byte swap by shifts and masks 2.05 (one PRMT,
     * 21 B).  funnel and sad4x8 are the time of what the driver makes of
     * them, 4 and about 14 instructions: (a << s) | (b >> (32 - s)) 9.09,
     * four byte differences and their sum 16.24.  mulwide is a u32 x u32
     * product taken as u64 (the driver sees the zero extension), the
     * high word read with its add 13.96.  Not listed: mulhi (9.55 where
     * the corpus's identical umulhi gave 5.11), med3 (its probe's clamps
     * were undefined).
     */
    "  bfe: 1.25, brev: 1.25, byteperm: 1, funnel: 8.125, sad4x8: 15.25,\n"
    "  mulwide: 13\n"
    /*
     * 64-bit integers, from the 11-11 run (tests/gt1030/results): an add
     * is two instructions with the carry (u64_add 2.02), a multiply the
     * XMAD sequence of its three partial products (u64_mul 15.52, 160 B a
     * step), a shift by a variable 3 of its step's 4.01 (u64_shl, three
     * instructions), the other 1 the and on its count's low word.
     */
    "  iadd64: 2, imul64: 15.5, shift64: 3\n"
    /* measured: the f32 -> f16 -> f32 round trip costs nothing and does
     * not round (tests/gt1030/results/2026-11-11.md, f16 round trip) */
    "  folds f32 -> f16 -> f32\n"
    "}\n"
    /*
     * Later NVIDIA parts: ESTIMATES, not measurements.  The classes the
     * CUDA C++ Programming Guide's table of arithmetic throughput
     * (results per clock per SM) covers are its ratios to fp32 add; the
     * rest (division emulation, select, memory, branches, barriers,
     * atomics) are gt1030's measurements, carried over unchanged.
     *
     * sm75 (Turing): fp32 64/clk; int add, logic, shift, compare and
     * IMAD 64 (so imul 1: a 32-bit multiply is one IMAD from Volta on);
     * popc/clz and conversions 16; SFU 16; fp64 2.  IDP4A issues on the
     * integer pipe at the IMAD rate (64): dot4x8 1.  No saturating
     * IDP4A: dot4x8sat as on sm_61 (the same emulation, at the same
     * int:fp32 rate of 1:1).  cmp: the table's ratio plus the 0.375
     * gt1030 measured above its own (the comparison's bool result).
     */
    /*
     * (`folds none` in these three: the f16 round trip is a measurement
     * of GP108's driver, where f16 has no arithmetic, and is not carried
     * over to parts that were not measured.  Nor are the catalogue's
     * classes: sm_61's BFE, BREV and PRMT, and what its driver makes of
     * the ones it has not, are not a later part's: GA104's run of the
     * corpus (tests/ga104) has the bfe step at 6.77 in 78 B and the
     * bitreverse one at 6.87, where gt1030's are 2.20 and 2.26.  The
     * 64-bit integer classes are emulation, carried over as the division
     * is: ga104 measured u64_add 1.74 and u64_mul 6.81, vangogh 2.00 and
     * 16.97, gt1030 2.02 and 15.52, where a model without them charges
     * one 32-bit add and multiply.)
     */
    "model sm75 : gt1030 {\n"
    "  iadd: 1, logic: 1, shift: 1, imul: 1, cmp: 1.375, minmax: 1,\n"
    "  bitcnt: 4, conv: 4, fdiv: 3, fsqrt: 4, ftrans: 4, f64: 32,\n"
    "  dot4x8: 1, dot4x8sat: 6.5,\n"
    "  bfe: none, brev: none, byteperm: none, funnel: none, sad4x8: none,\n"
    "  mulwide: none\n"
    "  folds none\n"
    "}\n"
    /*
     * sm86 (Ampere GA10x): fp32 128/clk (two FP32 paths), the integer
     * pipe 64: every integer class costs twice an fadd; SFU 16; fp64 2.
     * dot4x8 2 (IDP4A at the integer rate), dot4x8sat 13 (the sm_61
     * emulation at half the fp32 rate).  Estimates, as above.
     */
    "model sm86 : gt1030 {\n"
    "  iadd: 2, logic: 2, shift: 2, imul: 2, cmp: 2.75, minmax: 2,\n"
    "  bitcnt: 8, conv: 8, fdiv: 6, fsqrt: 8, ftrans: 8, f64: 64,\n"
    "  dot4x8: 2, dot4x8sat: 13,\n"
    "  bfe: none, brev: none, byteperm: none, funnel: none, sad4x8: none,\n"
    "  mulwide: none\n"
    "  folds none\n"
    "}\n"
    /*
     * rdna2 (AMD gfx10.3): ESTIMATES from AMD's RDNA2 ISA guide and
     * published rates, not measurements; memory, branches, barriers and
     * atomics are gt1030's, carried over.  32-bit integer multiply
     * (v_mul_lo_u32) and the transcendental unit are quarter rate, fp64
     * 1/16.  The dot instructions are full rate and have a clamp bit, so
     * the saturating forms cost the same: v_dot4_u32_u8, v_dot4_i32_i8
     * (4 x 8 bits), v_dot8_u32_u4, v_dot8_i32_i4 (8 x 4 bits).  No mixed
     * signedness (RDNA3's v_dot4_i32_iu8) and no 2 x 16-bit integer dot.
     * A shuffle by a xor of a constant and a quad's broadcast or swap are
     * a DPP or v_permlanex16 modifier on a VALU move (sg_shuffle_xor,
     * sg_quad 1), where a shuffle at any index is ds_bpermute through the
     * LDS crossbar (gt1030's 4, kept); v_dot2_f32_f16 adds two f16
     * products into an f32 at full rate (fdot2 1).
     */
    "model rdna2 : gt1030 {\n"
    "  iadd: 1, logic: 1, shift: 1, imul: 4, cmp: 1.375, minmax: 1,\n"
    "  bitcnt: 1, conv: 1, fdiv: 3, fsqrt: 4, ftrans: 4, f64: 16,\n"
    "  dot4x8: none, dot4x8sat: none,\n"
    "  udot4x8: 1, sdot4x8: 1, udot4x8sat: 1, sdot4x8sat: 1,\n"
    "  udot8x4: 1, sdot8x4: 1, udot8x4sat: 1, sdot8x4sat: 1,\n"
    "  sg_shuffle_xor: 1, sg_quad: 1, fdot2: 1,\n"
    "  bfe: none, brev: none, byteperm: none, funnel: none, sad4x8: none,\n"
    "  mulwide: none\n"
    /*
     * ESTIMATES (from the RDNA2 ISA guide, not measured): DPP16 makes a
     * row's xor (row_xmask, k < 16) or a quad's permutation (quad_perm) a
     * source modifier of a VOP1/VOP2 add, multiply or fmac (its
     * multiplicand), so the exchange costs nothing where every use of
     * it is one of those.  The cover also lets it into the addend of a
     * contracted fma, which v_fmac_f32 cannot take (an approximation).
     */
    "  fuse dpp_xor(v: any, lane: lane, k: const u4) = "
    "sg_shuffle(v, lane xor k) : 0 in fadd fmul iadd\n"
    "  fuse dpp_quad(v: any, lane: lane, i: const u2) = "
    "sg_shuffle(v, (lane & 4294967292) | i) : 0 in fadd fmul iadd\n"
    "  folds none\n"
    "}\n"
/* GPU models: measured-only. Every priced class has a direct corpus
 * measurement (tests/<arch>/results/2026-11-16.md). Unmeasured classes
 * are 'none', never inherited from a different architecture.
 * Fusions are the ones the corpus measured directly. */
     "model gfx902 {\n"
     "  warp: 64,\n"
     "  atomic_global: 20.34,\n"
     "  atomic_global_64: 259.83,\n"
     "  atomic_global_cas: 130.29,\n"
     "  atomic_global_stream: 129.76,\n"
     "  atomic_shared: 9.95,\n"
     "  atomic_shared_f: 185.05,\n"
     "  atomic_shared_same: 32.74,\n"
     "  bank_conflict: 55.75,\n"
     "  barrier: 11.02,\n"
     "  bitcast: 0.00,\n"
     "  bitcnt: 0.28,\n"
     "  cmp: 1.03,\n"
     "  conv: 1.02,\n"
     "  diverge: 1.15,\n"
     "  f64: 7.33,\n"
     "  fadd: 1.00,\n"
     "  fdiv: 5.16,\n"
     "  fmul: 1.00,\n"
     "  fpow: 4.68,\n"
     "  fsqrt: 4.09,\n"
     "  ftrans: 4.00,\n"
     "  iadd: 0.72,\n"
     "  idiv: 29.63,\n"
     "  idivk: 6.30,\n"
     "  image_load: 15.27,\n"
     "  imul: 4.00,\n"
     "  load: 8.44,\n"
     "  load_shared: 2.66,\n"
     "  load_stream: 60.86,\n"
     "  load_ubo: 0.80,\n"
     "  load_ubo_div: 59.37,\n"
     "  logic: 0.28,\n"
     "  minmax: 1.28,\n"
     "  select: 0.80,\n"
     "  sg_add: 7.76,\n"
     "  sg_ballot: 1.60,\n"
     "  sg_scan: 7.82,\n"
     "  sg_shuffle: 9.24,\n"
     "  shift: 1.00,\n"
     "  store: 9.44,\n"
     "  store_stream: 58.72,\n"
     "  tex_fetch: 15.03,\n"
     "  tex_sample: 17.38,\n"
     "  tex_sample_f32: 88.60,\n"
     "  dot4x8: none,\n"
     "  dot4x8sat: none,\n"
     "  sdot4x8: none,\n"
     "  sudot4x8: none,\n"
     "  udot4x8: none,\n"
     "  udot8x4: none,\n"
     "  sdot8x4: none,\n"
     "  sudot8x4: none,\n"
     "  udot4x8sat: none,\n"
     "  sdot4x8sat: none,\n"
     "  sudot4x8sat: none,\n"
     "  udot8x4sat: none,\n"
     "  sdot8x4sat: none,\n"
     "  sudot8x4sat: none,\n"
     "  fdot2: none,\n"
     "  subtexel: none,\n"
     "  fuse ffma(a: float, b: float, c: float) = a*b + c : fmul contract,\n"
     "  fuse shl_add(a: int, k: const, b: int) = (a << k) + b : shift\n"
     "  folds none\n"
     "}\n"
     "model gfx90c {\n"
     "  warp: 64,\n"
     "  atomic_global: 21.19,\n"
     "  atomic_global_64: 385.11,\n"
     "  atomic_global_cas: 193.34,\n"
     "  atomic_global_stream: 193.31,\n"
     "  atomic_shared: 9.98,\n"
     "  atomic_shared_f: 172.08,\n"
     "  atomic_shared_same: 32.96,\n"
     "  bank_conflict: 56.24,\n"
     "  barrier: 9.53,\n"
     "  bitcast: 0.00,\n"
     "  bitcnt: 0.29,\n"
     "  cmp: 0.99,\n"
     "  conv: 1.00,\n"
     "  diverge: 1.41,\n"
     "  f64: 8.17,\n"
     "  fadd: 1.00,\n"
     "  fdiv: 5.02,\n"
     "  fmul: 1.00,\n"
     "  fpow: 4.56,\n"
     "  fsqrt: 3.99,\n"
     "  ftrans: 4.00,\n"
     "  iadd: 0.70,\n"
     "  idiv: 31.08,\n"
     "  idivk: 6.21,\n"
     "  image_load: 34.18,\n"
     "  imul: 3.99,\n"
     "  load: 8.37,\n"
     "  load_shared: 2.66,\n"
     "  load_stream: 89.18,\n"
     "  load_ubo: 0.84,\n"
     "  load_ubo_div: 58.43,\n"
     "  logic: 0.30,\n"
     "  minmax: 1.29,\n"
     "  select: 0.82,\n"
     "  sg_add: 7.79,\n"
     "  sg_ballot: 1.67,\n"
     "  sg_deriv: 1.00,\n"
     "  sg_scan: 7.75,\n"
     "  sg_shuffle: 9.14,\n"
     "  shift: 1.00,\n"
     "  store: 9.52,\n"
     "  store_stream: 90.87,\n"
     "  tex_fetch: 31.70,\n"
     "  tex_sample: 18.19,\n"
     "  tex_sample_f32: 89.80,\n"
     "  dot4x8: none,\n"
     "  dot4x8sat: none,\n"
     "  sdot4x8: none,\n"
     "  sudot4x8: none,\n"
     "  udot4x8: none,\n"
     "  udot8x4: none,\n"
     "  sdot8x4: none,\n"
     "  sudot8x4: none,\n"
     "  udot4x8sat: none,\n"
     "  sdot4x8sat: none,\n"
     "  sudot4x8sat: none,\n"
     "  udot8x4sat: none,\n"
     "  sdot8x4sat: none,\n"
     "  sudot8x4sat: none,\n"
     "  fdot2: none,\n"
     "  subtexel: none,\n"
     "  fuse ffma(a: float, b: float, c: float) = a*b + c : fmul contract,\n"
     "  fuse shl_add(a: int, k: const, b: int) = (a << k) + b : shift\n"
     "  folds none\n"
     "}\n"
     "model gp107 {\n"
     "  warp: 32,\n"
     "  atomic_global: 60.34,\n"
     "  atomic_global_64: 271.35,\n"
     "  atomic_global_cas: 166.52,\n"
     "  atomic_global_stream: 141.96,\n"
     "  atomic_shared: 6.79,\n"
     "  atomic_shared_f: 24.82,\n"
     "  atomic_shared_same: 65.62,\n"
     "  bank_conflict: 126.63,\n"
     "  barrier: 9.24,\n"
     "  bitcast: 0.00,\n"
     "  bitcnt: 2.99,\n"
     "  branch: 6.83,\n"
     "  cmp: 2.38,\n"
     "  conv: 2.98,\n"
     "  diverge: 14.61,\n"
     "  f64: 32.03,\n"
     "  fadd: 1.00,\n"
     "  fdiv: 3.01,\n"
     "  fmul: 1.00,\n"
     "  fpow: 7.95,\n"
     "  fsqrt: 3.97,\n"
     "  ftrans: 3.99,\n"
     "  iadd: 1.01,\n"
     "  idiv: 28.46,\n"
     "  idivk: 8.92,\n"
     "  image_load: 36.29,\n"
     "  imul: 3.01,\n"
     "  load: 7.27,\n"
     "  load_shared: 3.14,\n"
     "  load_stream: 66.90,\n"
     "  load_ubo: 4.16,\n"
     "  load_ubo_div: 162.69,\n"
     "  logic: 1.01,\n"
     "  minmax: 1.08,\n"
     "  select: 1.63,\n"
     "  sg_add: 32.87,\n"
     "  sg_deriv: 3.23,\n"
     "  sg_scan: 61.54,\n"
     "  sg_shuffle: 4.02,\n"
     "  shift: 2.01,\n"
     "  store: 17.10,\n"
     "  store_shared: 3.05,\n"
     "  store_stream: 87.57,\n"
     "  tex_fetch: 57.19,\n"
     "  tex_sample: 21.82,\n"
     "  tex_sample_f32: 66.02,\n"
     "  dot4x8: none,\n"
     "  dot4x8sat: none,\n"
     "  sdot4x8: none,\n"
     "  sudot4x8: none,\n"
     "  udot4x8: none,\n"
     "  udot8x4: none,\n"
     "  sdot8x4: none,\n"
     "  sudot8x4: none,\n"
     "  udot4x8sat: none,\n"
     "  sdot4x8sat: none,\n"
     "  sudot4x8sat: none,\n"
     "  udot8x4sat: none,\n"
     "  sdot8x4sat: none,\n"
     "  sudot8x4sat: none,\n"
     "  fdot2: none,\n"
     "  subtexel: none,\n"
     "  fuse ffma(a: float, b: float, c: float) = a*b + c : fmul contract,\n"
     "  fuse imad(a: int, b: int, c: int) = a*b + c : imul\n"
     "  folds none\n"
     "}\n"

    /*
     * NVIDIA GA104 (GeForce RTX 3060 Ti, sm_86), measured through SPIR-V
     * by tests/ga104 with snx-shaderperf (driver 620.70.06): issue cost
     * per warp instruction relative to fadd, from throughput with the
     * SMs full.  The parent sm86 supplies the fusions and the classes
     * the corpus does not fit.  The fit differs from sm86's estimates:
     * integer add is full rate (1.13, not 2), imul 1.70 not 2, integer
     * division 19.26 not 28.5, fp64 61.68 not 64.  Branch fitted below
     * zero and bitcast at zero: both keep sm86's prices, a branch's cost
     * being absorbed by the other classes in the fit.  Latencies in SM
     * clocks are in the test report.
     *
     * The memory kinds, the subgroup operations and the signed division
     * and remainders are this run's too (sm86 carries gt1030's, measured
     * on another GPU), mapped as gt1030 maps its own run: load_stream and
     * store_stream the DRAM-bound streams, bank_conflict each address
     * after the first of the 32-way conflict ((125.02 - 7.62) / 31),
     * tex_sample and tex_sample_f32 the rgba8 and rgba32f bilinear reads,
     * sg_deriv the quad exchange of frag_dfdx, and sdiv, sdivk, irem and
     * iremk the sdiv, sdiv by 7, umod and umod by 7 tests less their add.
     * The ballot fits below zero (-0.03) and is priced 0.
     */
    "model ga104 : sm86 {\n"
    "  iadd: 1.13, logic: 2.70, shift: 1.93, imul: 1.70, idiv: 19.26, idivk: 4.12,\n"
    "  cmp: 1.30, select: 2.27, minmax: 2.48, bitcnt: 5.75, conv: 2.48,\n"
    "  fadd: 1, fmul: 0.99, fdiv: 5.85, fsqrt: 6.79, ftrans: 6.79, fpow: 13.75,\n"
    "  f64: 61.68, load: 8.94, diverge: 10.26, barrier: 2.94,\n"
    "  atomic_shared: 7.72, atomic_global: 48.24, store: 34.48,\n"
    "  sdiv: 22.04, sdivk: 18.02, irem: 20.28, iremk: 5.80,\n"
    "  load_shared: 7.62, store_shared: 7.55, bank_conflict: 3.79,\n"
    "  load_ubo: 25.05, load_ubo_div: 534.82,\n"
    "  load_stream: 142.75, store_stream: 79.62,\n"
    "  atomic_shared_same: 108.81, atomic_shared_f: 22.53,\n"
    "  atomic_global_f: 216.47, atomic_global_64: 354.77,\n"
    "  atomic_global_cas: 253.80, atomic_global_stream: 231.57,\n"
    "  tex_fetch: 21.27, tex_sample: 41.89, tex_sample_f32: 70.72,\n"
    "  image_load: 19.49,\n"
    "  sg_ballot: 0, sg_vote: 0.55, sg_add: 26.06, sg_shuffle: 6.88,\n"
    "  sg_scan: 41.15, sg_deriv: 6.98\n"
    "}\n"
    /*
     * AMD VANGOUGH (Steam Deck, gfx10.3 / RDNA2), measured through
     * SPIR-V by tests/vangogh with snx-shaderperf (Mesa 26.x, RADV):
     * issue cost per wave instruction relative to fadd, from throughput
     * with the CUs full.  The fit is the mean of two independent runs of
     * the corpus's 145 compute/ALU/memory tests: the graphics stages
     * time below zero on RADV and the corpus passes their shaders twice,
     * and RADV's ACO refuses the float atomic and subgroup partition
     * opcodes, so those tests are excluded.  The parent rdna2 supplies
     * the fusions and unmeasured classes.  Logic and bitcnt fit near
     * zero because the LOP3/BMI fusions absorb them; they keep rdna2's
     * prices, as do branch and bitcast.  Latencies in SM clocks are in
     * the test report.
     *
     * The memory kinds, the subgroup operations and the signed division
     * and remainders are from the run's report
     * (tests/vangogh/results/2026-11-16), not rdna2's, which carries
     * gt1030's, measured on another GPU.  They are
     * mapped as gt1030 maps its own run (see ga104).  bank_conflict is
     * (62.98 - 0.58) / 31 for the test's 32 lanes on one bank; a shared
     * store fits below zero (-0.43) and is priced 0.  The float global
     * atomic is not measured (ACO refuses it): it is priced as this
     * run's compare-and-swap, the loop it would be.  sg_deriv needs the
     * graphics stages and keeps the parent's price.
     */
    "model vangogh : rdna2 {\n"
    "  iadd: 0.93, shift: 1.00, imul: 3.94, idiv: 33.37, idivk: 6.92,\n"
    "  cmp: 1.05, select: 0.95, minmax: 1.08, conv: 1.01,\n"
    "  fadd: 1, fmul: 1.00, fdiv: 3.68, fsqrt: 3.94, ftrans: 3.96, fpow: 4.06,\n"
    "  f64: 15.96, load: 4.44, diverge: 1.29, barrier: 6.58,\n"
    "  atomic_shared: 8.70, atomic_global: 17.61, store: 18.71,\n"
    "  sdiv: 39.52, sdivk: 7.01, irem: 31.94, iremk: 12.69,\n"
    "  load_shared: 0.58, store_shared: 0, bank_conflict: 2.01,\n"
    "  load_ubo: 0.16, load_ubo_div: 7.23,\n"
    "  load_stream: 27.85, store_stream: 27.25,\n"
    "  atomic_shared_same: 30.51, atomic_shared_f: 187.99,\n"
    "  atomic_global_f: 128.24, atomic_global_64: 224.39,\n"
    "  atomic_global_cas: 128.24, atomic_global_stream: 114.98,\n"
    "  tex_fetch: 9.82, tex_sample: 15.06, tex_sample_f32: 30.38,\n"
    "  image_load: 9.57,\n"
    "  sg_ballot: 1.44, sg_vote: 0.42, sg_add: 10.82, sg_shuffle: 12.13,\n"
    "  sg_scan: 13.63\n"
    "}\n"
    /*
     * ARM Mali-G715 (Pixel 9, Tensor G4, Valhall) through SPIR-V,
     * measured on the phone by tests/mali-g715 over adb (driver
     * v1.r54p3): issue cost per SPIR-V operation relative to fadd, from
     * throughput on an idle GPU.  Subgroups are 16 lanes.  The integer
     * ALU runs at half the FP32 rate (iadd, logic, shift and minmax are
     * 1.83, and cmp is cheaper than one add because a compare and its
     * select share an issue), the multiply is 4x fadd, and division is
     * emulated (by a constant: multiply-high and shifts).  fsqrt, fdiv
     * and the SFU functions are 1/1.5 to 1/15 rate; a cache-resident
     * load or store is 16 to 27, an atomic 118 to 147, and a taken
     * branch with its reconvergence 23.  No f64: the GPU has no fp64.
     */
    "model mali_g715 {\n"
    "  iadd: 1.87, logic: 1.83, shift: 1.87, imul: 7.57, idiv: 36.82, idivk: 18.23,\n"
    "  cmp: 0.87, select: 1.62, minmax: 1.83, bitcnt: 5.59, conv: 1.28, bitcast: 0,\n"
    "  fadd: 1, fmul: 1.01, fdiv: 6.17, fsqrt: 14.44, ftrans: 7.3, fpow: 14.88,\n"
    "  load: 16.25, branch: 23.17, diverge: 14.45, barrier: 20.04,\n"
    "  atomic_shared: 118.07, atomic_global: 146.52, store: 26.94\n"
    "}\n";

static void
parse_basis(struct P *p)
{
	struct basis *b, *parent;
	struct func tmp;
	struct gate *g, ng;
	uint32_t name;
	int j;

	adv(p);
	if (pk(p) != T_ID)
		fail("expected a basis name");
	name = tsym(p, p->i);
	adv(p);
	b = basis_new(name);
	if (accept(p, T_COLON)) {
		if (pk(p) != T_ID || (parent = basis_find(tsym(p, p->i))) == NULL)
			fail("unknown basis");
		adv(p);
		b->ng = parent->ng;
		memcpy(b->g, parent->g, sizeof b->g);
	}
	skip_nl(p);
	expect(p, T_LC);
	for (;;) {
		skip_nl(p);
		if (accept(p, T_RC))
			break;
		if (pk(p) != T_ID)
			fail("expected a gate: name(x, y) = expr");
		if (b->ng == MAXGATE)
			fail("too many gates");
		/* Parse into a local gate: a failure part-way through this gate
		 * must not leave a phantom (e.g. cost 0) in the basis. */
		g = &ng;
		memset(g, 0, sizeof *g);
		memset(&tmp, 0, sizeof tmp);
		g->name = tsym(p, p->i);
		adv(p);
		expect(p, T_LP);
		do {
			if (pk(p) != T_ID || tmp.np == 3)
				fail("gates take 1 to 3 named inputs");
			tmp.p[tmp.np].name = tsym(p, p->i);
			tmp.p[tmp.np].ty = TY(K_UINT, 1);
			g->pname[tmp.np] = tmp.p[tmp.np].name;
			tmp.np++;
			adv(p);
		} while (accept(p, T_COMMA));
		expect(p, T_RP);
		expect(p, T_ASSIGN);
		g->arity = (uint8_t)tmp.np;
		if (is_kw(p, "lut") && pk2(p) != T_LP) {
			/* any function of the inputs: a truth-table instruction */
			adv(p);
			g->lut = 1;
			g->body = mk_const_i(TY(K_UINT, 1), 0);
		} else {
			p->fn = &tmp;
			p->sgmask = 0;
			p->sgops = 0;
			g->body = mk_cast(TY(K_UINT, 1), parse_expr(p, 0));
			p->fn = NULL;
		}
		g->cost = 1;
		if (accept_kw(p, "cost")) {
			nid c;
			if (pk(p) == T_MINUS)
				fail("gate cost must be a non-negative integer");
			c = number(p);
			/* is_const() is also true for real literals, whose value
			 * lives in kr[c] and whose ki[c] reads as 0; without the
			 * TY_FP test a "cost 2.9" would silently become a
			 * phantom cost-0 gate. */
			if (!is_const(c) || TY_FP(N.ty[c]) || N.ki[c] < 0 ||
			    N.ki[c] > INT32_MAX)
				fail("gate cost must be a non-negative integer "
				    "that fits in an int");
			g->cost = (int)N.ki[c];
		}
		/* commit only once the whole gate parsed and validated */
		if (g->lut) {
			/* a gate of the same name replaces the inherited one */
			for (j = 0; j < b->ng; j++)
				if (b->g[j].name == g->name) {
					b->g[j] = *g;
					break;
				}
			if (j == b->ng)
				b->g[b->ng++] = *g;
		} else {
			basis_finish_gate(b, g);
			for (j = 0; j < b->ng; j++)
				if (b->g[j].name == g->name)
					break;
			b->g[j] = *g;
			if (j == b->ng)
				b->ng++;
		}
	}
	expect_eos(p);
}

/* a variable of pattern e that is not one of its np inputs, or 0 */
static nid
pat_stray(nid e, int np, int depth)
{
	nid r;
	uint32_t j;

	if (e == 0 || depth > 64)
		return 0;
	if (N.op[e] == O_VAR)
		return N.ki[e] < 0 || N.ki[e] >= np ? e : 0;
	if (N.op[e] == O_CONST)
		return 0;
	if (N.op[e] == O_TABLE) {
		for (j = 0; j < N.b[e]; j++)
			if ((r = pat_stray(N.lst[N.a[e] + j], np, depth + 1)) != 0)
				return r;
		return 0;
	}
	if ((r = pat_stray(N.a[e], np, depth + 1)) != 0 ||
	    (r = pat_stray(N.b[e], np, depth + 1)) != 0)
		return r;
	return pat_stray(N.c[e], np, depth + 1);
}

/*
 * In a model: `fuse NAME(a: int, ...) = PATTERN : COST [contract] [in
 * CLASS ...] [on CLASS ...]`, `fuse NAME = lut K : COST`, `nofuse NAME`
 * (src/fuse.h).
 * COST is a sum of numbers, classes and number*class.
 */
static void
parse_fuse(struct P *p, struct model *m)
{
	static const char *const kinds[] = {"int", "float", "const", "any",
	    "lane"};
	struct fusion f;
	struct func tmp;
	int off = is_kw(p, "nofuse"), k;
	size_t n;
	const char *s;
	nid v;

	adv(p);
	if (pk(p) != T_ID)
		fail("expected a fusion name");
	memset(&f, 0, sizeof f);
	memset(&tmp, 0, sizeof tmp);
	f.name = tsym(p, p->i);
	adv(p);
	if (off) {
		fuse_remove(m, f.name);
		return;
	}
	if (accept(p, T_LP)) {
		do {
			if (pk(p) != T_ID || tmp.np == FUSE_MAXP)
				fail("a fusion takes 1 to %d named inputs", FUSE_MAXP);
			tmp.p[tmp.np].name = f.pname[tmp.np] = tsym(p, p->i);
			adv(p);
			expect(p, T_COLON);
			for (k = 0; k < 5 && !is_kw(p, kinds[k]); k++)
				;
			if (k == 5 && pk(p) == T_ID) {
				/* uN, sN: an integer of a proved width */
				int bits = 0;
				size_t q;
				s = ttext(p, p->i, &n);
				for (q = 1; q < n && s[q] >= '0' && s[q] <= '9' &&
				    bits <= FUSE_MAXBITS; q++)
					bits = bits * 10 + (s[q] - '0');
				if ((s[0] == 'u' || s[0] == 's') && n > 1 && q == n &&
				    bits >= 1 && bits <= FUSE_MAXBITS) {
					f.pbits[tmp.np] = (uint8_t)bits;
					f.psgn[tmp.np] = s[0] == 's';
					k = FP_INT;
				}
			}
			if (k == 5)
				fail("a fusion's input is int, float, const, any, lane, "
				    "or an integer of a proved width (u1 to u%d, s1 to "
				    "s%d)", FUSE_MAXBITS, FUSE_MAXBITS);
			if (k == FP_LANE && tmp.p[tmp.np].name != sym_cstr("lane"))
				fail("a fusion's lane input is named lane (lane: lane), "
				    "as a function's lane parameter is: %s: lane",
				    sym_str(tmp.p[tmp.np].name));
			adv(p);
			/* const uN: a constant in [0, 2^N) */
			if (k == FP_CONST && pk(p) == T_ID) {
				int bits = 0;
				size_t q;
				s = ttext(p, p->i, &n);
				for (q = 1; q < n && s[q] >= '0' && s[q] <= '9' &&
				    bits <= FUSE_MAXBITS; q++)
					bits = bits * 10 + (s[q] - '0');
				if (s[0] == 'u' && n > 1 && q == n && bits >= 1 &&
				    bits <= FUSE_MAXBITS) {
					f.pbits[tmp.np] = (uint8_t)bits;
					adv(p);
				}
			}
			f.pkind[tmp.np] = (uint8_t)k;
			tmp.p[tmp.np].ty = k == FP_FLOAT ? TY_F32 : TY_INT;
			/*
			 * in a subgroup operation's operand an input is what the
			 * lane computes there, not a value per lane read across
			 * the lanes (sg_apply): it stays the pattern's input
			 */
			tmp.p[tmp.np].uniform = k != FP_LANE;
			if (k == FP_LANE) {
				tmp.p[tmp.np].ranged = 1;
				tmp.p[tmp.np].lo = 0;
				tmp.p[tmp.np].hi = 31;
			}
			tmp.np++;
		} while (accept(p, T_COMMA));
		expect(p, T_RP);
		f.np = tmp.np;
	}
	expect(p, T_ASSIGN);
	if (is_kw(p, "lut") && pk2(p) == T_NUM) {
		adv(p);
		v = number(p);
		f.lut = (int)N.ki[v];
		if (f.lut < 2 || f.lut > 6 || f.np)
			fail("lut takes 2 to 6 inputs and no named ones");
	} else {
		if (!f.np)
			fail("expected `lut K` or named inputs: fuse %s(a: int, ...)",
			    sym_str(f.name));
		p->fn = &tmp;
		p->sgmask = 0;
		p->sgops = 0;
		p->fusepat = 1;
		f.pat = parse_expr(p, 0);
		p->fusepat = 0;
		p->fn = NULL;
		/* the lane in an operand is the lane input, as sg_priced
		 * makes it in what the pattern is matched against */
		for (k = 0; k < f.np; k++)
			if (f.pkind[k] == FP_LANE)
				f.pat = sg_flat(f.pat, mk_var((uint32_t)k, f.pname[k],
				    tmp.p[k].ty));
		if (N.op[f.pat] == O_VAR || N.op[f.pat] == O_CONST)
			fail("a fusion's pattern is an operation");
		if ((v = pat_stray(f.pat, f.np, 0)) != 0)
			fail("%s in the pattern of fusion %s is none of its inputs "
			    "(%s): a pattern is an expression over its inputs alone%s",
			    node_str(v), sym_str(f.name), node_str(f.pat),
			    sg_is_lane(v) ? "; the lane's index is an input lane: "
			    "lane" : "");
	}
	expect(p, T_COLON);
	do {
		double mul = 1;
		if (pk(p) == T_NUM) {
			v = number(p);
			mul = TY_FP(N.ty[v]) ? N.kr[v] : (double)N.ki[v];
			if (!accept(p, T_STAR)) {
				f.k += (float)mul;
				continue;
			}
		}
		s = ttext(p, p->i, &n);
		if (pk(p) != T_ID || (k = cclass_find(s, n)) < 0)
			fail("unknown cost class '%.*s' (see 'models')", (int)n, s);
		if (f.nt == FUSE_MAXT)
			fail("a fusion's cost has at most %d classes", FUSE_MAXT);
		adv(p);
		f.tcls[f.nt] = (int16_t)k;
		f.tmul[f.nt++] = (float)mul;
	} while (accept(p, T_PLUS));
	for (;;) {
		if (accept_kw(p, "contract"))
			f.contract = 1;
		else if (accept_kw(p, "in")) {
			while (pk(p) == T_ID && (s = ttext(p, p->i, &n)) != NULL &&
			    (k = cclass_find(s, n)) >= 0) {
				if (k >= 64)
					fail("`in %s`: a modifier's users are among "
					    "the first 64 classes", cclass_name[k]);
				f.users |= 1ULL << k;
				adv(p);
			}
			if (!f.users)
				fail("`in` lists the cost classes that absorb it");
			if (opinfo[N.op[f.pat]].arity < 1 || f.lut)
				fail("a modifier is one operation");
		} else if (accept_kw(p, "on")) {
			while (pk(p) == T_ID && (s = ttext(p, p->i, &n)) != NULL &&
			    (k = cclass_find(s, n)) >= 0) {
				if (k >= C_NBASE)
					fail("`on` takes the classes of ordinary operations "
					    "(fadd, fmul, iadd ...), not %s", cclass_name[k]);
				f.makers |= 1ULL << k;
				adv(p);
			}
			if (!f.makers)
				fail("`on` lists the cost classes of the operations it "
				    "folds into");
			if (f.lut)
				fail("a result modifier is a pattern over its input");
		} else
			break;
	}
	if (f.users && f.makers)
		fail("a fusion is a source modifier (in) or a result modifier "
		    "(on), not both");
	fuse_add(m, &f);
}

/*
 * latency CLASS: N, CLASS: N ... to the end of the line: each class's
 * latency in the prices' unit; `latency none` takes the parent's back.
 * A class it does not list keeps its price as its latency.
 */
static void
parse_latency(struct P *p, struct model *m)
{
	size_t n;
	const char *s;
	int k, j;
	float l;
	nid v;

	adv(p);
	accept(p, T_COLON);
	if (accept_kw(p, "none")) {
		for (k = 0; k < C_NCLASS; k++)
			m->lat[k] = NAN;
		m->nlat = 0;
		return;
	}
	do {
		s = ttext(p, p->i, &n);
		if (pk(p) != T_ID || (k = cclass_find(s, n)) == -2 || k == -1)
			fail("latency: unknown cost class '%.*s' (see "
			    "'models'): latency fadd: 6, fmul: 6", (int)n, s);
		adv(p);
		if (!accept(p, T_COLON))
			expect(p, T_ASSIGN);
		v = number(p);
		l = TY_FP(N.ty[v]) ? (float)N.kr[v] : (float)N.ki[v];
		for (j = k <= -100 ? -k - 100 : k; j < (k <= -100 ? -k - 97 :
		    k + 1); j++) {
			if (!(l >= 0) || l > 1e6f)
				fail("latency %s: from 0 to 1e6, not %g",
				    cclass_name[j], (double)l);
			if (isnan(m->lat[j]))
				m->nlat++;
			m->lat[j] = l;
		}
	} while (accept(p, T_COMMA) && pk(p) == T_ID);
}

static void
parse_model(struct P *p)
{
	struct model *m, *parent;
	size_t n;
	const char *s;
	int k, inherited = 0, store_given = 0;
	uint64_t given = 0;
	nid v;

	adv(p);
	if (pk(p) != T_ID)
		fail("expected a model name");
	m = model_new(tsym(p, p->i));
	fuse_reset(m);
	adv(p);
	if (accept(p, T_COLON)) {
		if (pk(p) != T_ID || (parent = model_find(tsym(p, p->i))) == NULL)
			fail("unknown model");
		adv(p);
		memcpy(m->c, parent->c, sizeof m->c);
		memcpy(m->par, parent->par, sizeof m->par);
		fuse_inherit(m, parent);
		memcpy(m->fold, parent->fold, sizeof m->fold);
		m->nfold = parent->nfold;
		memcpy(m->par, parent->par, sizeof m->par);
		memcpy(m->lat, parent->lat, sizeof m->lat);
		m->nlat = parent->nlat;
		inherited = 1;
	}
	skip_nl(p);
	expect(p, T_LC);
	for (;;) {
		while (accept(p, T_NL) || accept(p, T_COMMA))
			;
		if (accept(p, T_RC))
			break;
		if (is_kw(p, "fuse") || is_kw(p, "nofuse")) {
			parse_fuse(p, m);
			continue;
		}
		s = ttext(p, p->i, &n);
		if (pk(p) != T_ID)
			fail("expected a cost class");
		if (n == 7 && !memcmp(s, "latency", 7)) {
			parse_latency(p, m);
			continue;
		}
		if (n == 5 && !memcmp(s, "folds", 5)) {
			/* folds T -> M -> T: a round trip the driver drops */
			ty_t ty[3];
			int j;
			adv(p);
			accept(p, T_COLON);
			if (accept_kw(p, "none")) {	/* not the parent's either */
				m->nfold = 0;
				continue;
			}
			for (j = 0; j < 3; j++) {
				size_t tn;
				const char *ts = ttext(p, p->i, &tn);
				if (pk(p) != T_ID || !ty_parse(ts, tn, &ty[j]) ||
				    TYK(ty[j]) != K_FLOAT)
					fail("folds: expected a float type (folds f32 "
					    "-> f16 -> f32)");
				adv(p);
				if (j < 2 && !accept(p, T_ARROW))
					fail("folds: expected '->' (folds f32 -> f16 "
					    "-> f32)");
			}
			if (ty[0] != ty[2] || TYW(ty[1]) >= TYW(ty[0]))
				fail("folds: a round trip T -> M -> T through a "
				    "narrower M, not %s -> %s -> %s", ty_str(ty[0]),
				    ty_str(ty[1]), ty_str(ty[2]));
			for (j = 0; j < m->nfold; j++)
				if (m->fold[j][0] == ty[0] && m->fold[j][1] == ty[1])
					break;
			if (j == m->nfold) {
				if (m->nfold == MAXFOLD)
					fail("folds: at most %d per model", MAXFOLD);
				m->fold[j][0] = ty[0];
				m->fold[j][1] = ty[1];
				m->nfold++;
			}
			continue;
		}
		if (n == 14 && !memcmp(s, "float_controls", 14)) {
			/* float_controls: rte32 ftz32 ...: the modes the device
			 * lets a module declare; none: not stated */
			int bits = 0, w;
			adv(p);
			if (!accept(p, T_COLON))
				expect(p, T_ASSIGN);
			if (accept_kw(p, "none")) {
				m->par[MP_FLOAT_CONTROLS] = 0;
				continue;
			}
			while (pk(p) == T_ID) {
				size_t wn;
				const char *ws = ttext(p, p->i, &wn);
				for (w = 0; w < FC_NWORD; w++)
					if (strlen(fc_word[w]) == wn && !memcmp(ws,
					    fc_word[w], wn))
						break;
				if (w == FC_NWORD)
					fail("float_controls: '%.*s' is not a mode: rteN, "
					    "rtzN, ftzN, preserveN or szinpN, N 16, 32 or "
					    "64 (none: not stated)", (int)wn, ws);
				bits |= 1 << w;
				adv(p);
			}
			if (!bits)
				fail("float_controls: expected the modes (rte32 ftz32 "
				    "...) or none");
			m->par[MP_FLOAT_CONTROLS] = (float)bits;
			continue;
		}
		k = (n == 3 && !memcmp(s, "all", 3)) ? -1 : cclass_find(s, n);
		if (k == -2) {
			/* parameters, not prices: banks, bank_bytes, warp (memk.h);
			 * subtexel, tex_within (texalu.h); `none` takes one back */
			int q;
			for (q = 0; q < MP_NPAR; q++)
				if (strlen(mparam_name[q]) == n && !memcmp(s,
				    mparam_name[q], n))
					break;
			if (q < MP_NPAR) {
				adv(p);
				if (!accept(p, T_COLON))
					expect(p, T_ASSIGN);
				if (is_kw(p, "none")) {
					adv(p);
					m->par[q] = 0;
					continue;
				}
				v = number(p);
				m->par[q] = TY_FP(N.ty[v]) ? (float)N.kr[v] :
				    (float)N.ki[v];
				if (q == MP_SUBTEXEL) {
					if (m->par[q] < 1 || m->par[q] > TEX_MAXBITS ||
					    m->par[q] != (int)m->par[q])
						fail("subtexel: a whole number of bits from 1 "
						    "to %d, not %g", TEX_MAXBITS,
						    (double)m->par[q]);
				} else if (q == MP_TEX_WITHIN) {
					if (!(m->par[q] > 0 && m->par[q] <= 1e6f))
						fail("tex_within: more than 0 and at most 1e6 "
						    "ulps, not %g (none: not stated)",
						    (double)m->par[q]);
				} else if (q == MP_CACHE) {
					if (!(m->par[q] >= 1024) || m->par[q] > 0x1p40f ||
					    m->par[q] != floorf(m->par[q]))
						fail("cache: a whole number of bytes from 1024 to "
						    "2^40, not %g (none: not stated)",
						    (double)m->par[q]);
				} else if (!(m->par[q] >= 1) || m->par[q] > 4096)
					fail("%s: a count from 1 to 4096, not %g",
					    mparam_name[q], (double)m->par[q]);
				continue;
			}
		}
		if (k == -2)
			fail("unknown cost class '%.*s' (see 'models')", (int)n, s);
		adv(p);
		if (!accept(p, T_COLON))
			expect(p, T_ASSIGN);
		if ((k <= -100 || k >= C_DOT_FIRST) && is_kw(p, "none")) {
			/* a dot form (or a subgroup operation) taken away from
			 * an inherited model */
			int j, j0 = k <= -100 ? -k - 100 : k;
			adv(p);
			/* (a memory kind: back to its fallback's price) */
			for (j = j0; j < j0 + (k <= -100 ? 3 : 1); j++)
				m->c[j] = C_ABSENT(j) ? INFINITY : NAN;
			continue;
		}
		v = number(p);
		if (k == -1) {
			/* every class the model has anyway: dot forms are
			 * listed one by one */
			for (k = 0; k < C_NBASE; k++)
				m->c[k] = TY_FP(N.ty[v]) ? (float)N.kr[v] :
				    (float)N.ki[v];
		} else if (k <= -100) {
			int j;
			for (j = -k - 100; j < -k - 100 + 3; j++)
				m->c[j] = TY_FP(N.ty[v]) ? (float)N.kr[v] :
				    (float)N.ki[v];
		} else {
			m->c[k] = TY_FP(N.ty[v]) ? (float)N.kr[v] :
			    (float)N.ki[v];
			if (k == C_STORE)
				store_given = 1;
			if (k < C_NBASE)
				if (k < 64)	/* the classes it asks about are */
					given |= 1ULL << k;
		}
	}
	/* a model that does not price stores: as dear as its loads */
	if (!inherited && !store_given)
		m->c[C_STORE] = m->c[C_LOAD];
	/*
	 * nor signed division or remainders: as its divisions; a signed
	 * remainder not given is the signed division plus what a remainder
	 * adds to the unsigned one
	 */
	if (!inherited) {
		for (k = 0; k < 2; k++) {
			if (!(given >> (C_SDIV + k) & 1))
				m->c[C_SDIV + k] = m->c[C_IDIV + k];
			if (!(given >> (C_IREM + k) & 1))
				m->c[C_IREM + k] = m->c[C_IDIV + k];
			if (!(given >> (C_SREM + k) & 1))
				m->c[C_SREM + k] = m->c[C_SDIV + k] +
				    m->c[C_IREM + k] - m->c[C_IDIV + k];
		}
	}
	if (m->nlat && !(m->par[MP_OCCUPANCY] > 0))
		fail("model %s lists latencies but no occupancy: say how many "
		    "warps a scheduler keeps resident to hide them (occupancy: "
		    "N), or take them back with `latency none`",
		    sym_str(m->name));
	expect_eos(p);
}

/* ---- commands ---- */

/*
 * `occupancy N` on cost, find or scheme: the warps that hide latency, for
 * this request (a shader's registers decide it more than the card).
 */
float
occupancy_word(struct P *p)
{
	nid v = number(p);
	float o = TY_FP(N.ty[v]) ? (float)N.kr[v] : (float)N.ki[v];

	if (!(o >= 1) || o > 4096 || o != floorf(o))
		fail("occupancy: a whole count of warps from 1 to 4096, not %g",
		    (double)o);
	return o;
}

/* the request's occupancy in effect for its command; said when inert */
void
occupancy_set(float o, const struct model *m)
{
	if (o > 0 && !m->nlat)
		note("occupancy %g changes nothing: %s lists no latencies, so "
		    "its prices are throughput alone", (double)o,
		    sym_str(m->name));
	model_occupancy_request(o);
}

static int
opt_int(struct P *p, const char *kw, int dflt)
{
	if (accept_kw(p, kw)) {
		nid v = number(p);
		int64_t x = N.ki[v];
		/* a u64 literal stores its bits in ki; a value above INT_MAX
		 * would wrap when cast, and a negative one silently changes
		 * the meaning of the option (e.g. an empty table). */
		if (TY_FP(N.ty[v]) || x < 0 || (uint64_t)x > INT_MAX)
			fail("%s: expected a non-negative integer of at most %d",
			    kw, INT_MAX);
		return (int)x;
	}
	return dflt;
}

static void
help(void)
{
	puts(
"definitions\n"
"  f(x: u8, y: i16 in -5..5) = expr [where y = expr, cond]\n"
"  g = x^2 + 1               free variables become parameters\n"
"  basis name [: parent] { gate(x, y) = expr [cost n]; ... }\n"
"  model name [: parent] { class: cost, ..., fuse f(a: int, ...) = expr : cost }\n"
"types: real (math), f16 f32 f64 (IEEE), int (math), uN iN (wrapping), bool\n"
"commands (F is a function name or an expression like isqrt(x: u4))\n"
"  show F | parse EXPR | table F [max n] | funcs | models | help\n"
"  range F [nocrit] | domain F | wrap F | crit F | diff F [x]\n"
"  equiv F G [ftz|noftz] [nanbits] | error G ~ F\n"
"  fit G ~ F [metric maxrel|maxabs|rms]\n"
"  gates F [basis b] [max k] [nodes n] [as c]\n"
"  find F [n] [max cost] [occupancy w] | more [n]\n"
"  cost F [model m] [consecutive i] [occupancy w] | use m\n"
"  stoke F [steps n] [restarts r] [len l] [seed k] [model m]\n"
"  pit F G [trials n] [seed k] | phash F [seed k] [model m]\n"
"  dword F [tol r | atol t | ulp x] [model m] | foldproof F [model m]\n"
"  banks F [, G ...] [size n] [elem b] [model m]\n"
"  intatomic F [count n] [tol t] [global] [model m]\n"
"  rop F [model m] | texalu F [tol e] [model m]\n"
"  texenc T [, U] [astc BWxBH [srgb] | eac | etc2 [srgb] | bc7 [srgb] |\n"
"    bc6h] [rows w] [tol e]\n"
"  approx F [in a..b] [degree n|a..b] [error e] [ulp u] [as f32|f64|real]\n"
"    [relative|absolute] [odd|even|nosym] [keep endpoints|x1, x2..]\n"
"    [weight W] [at c] [fma|nofma] [norefine] [list n] [name p] [c]\n"
"  approx more [n]\n"
"  adamfit F [in a..b | x in a..b, y in c..d] [as f32|f64|real] [ops + - * /\n"
"    fma sqrt exp log ...] [count n] [size n] [steps n] [lr r] [restarts n]\n"
"    [wcost w] [werr w] [cref c] [budget n] [error e|ulp u] [auto] [list n]\n"
"    [seed k] [seconds s] [name p] [nocert]   (F: ucas, or NAME of a ```c or\n"
"    ```glsl block; integer results: fixed-point forms)\n"
"  animate [hillis|blelloch|sequential] scan [n N] [fps F] [seconds S]\n"
"    [random [seed K] | values a, b, ...] [f32] [MODEL] [to NAME]\n"
"  plot F, G ... [x in a..b] [y in c..d] [deriv] [tangent a] [logx|logy]\n"
"    [contour|heatmap|wireframe|3d] [rotate] [animate t] [slices|parallel]\n"
"    [polar] [field] [fps F] [frames N] [to NAME]; plot3d F; neighbourhood F\n"
"    [at a]\n"
"loops and calculus\n"
"  sum(i, lo, hi, e) | prod(...) | x[0] = c; x[k+1] = ... | { for/while/if }\n"
"  closed F | scheme F [more] [model m] [occupancy w] | continuous F\n"
"  integrate F [wrt x] [from a to b] | antiderivative F [wrt x]\n"
"  diff F [x y ...] [n] | grad|hessian|laplacian F [at a, b] | F'' | F'(a)\n"
"  jacobian F, G [wrt x, y] [at ...] | ddir F along v [at p] [raw]\n"
"  limit F x -> a[+|-] [from left|right] | lim x->a F | wronskian F, G, ...\n"
"  taylor F [x] [at a] [order n] | implicit L = R [for y] [wrt x] [order 2]\n"
"  y' = f(t, y); y(0) = c | pde name { ... } | dsolve y [from a to b] "
"[steps n]\n"
"complex numbers (i is the unit) and trig forms\n"
"  complex F | re F | im F | conj F | modulus F | arg F | polar F\n"
"  nthroots N F | unity N | trig F [expand|reduce|product|sum|sincos|exp|"
"harmonic|half|inverse]\n"
"algebra\n"
"  expand|factor|simplify|together|cancel F | collect|apart F [in x]\n"
"  gcd|lcm P, Q | resultant P, Q [in x] | discriminant P [in x]\n"
"  quo|rem P, Q [in x] | divide P by Q | substitute x = a in F\n"
"  solve L = R [, L2 = R2] [for x, y]\n"
"properties\n"
"  monotonic|period|periodic|parity|symmetry|bounded|injective|surjective|\n"
"    bijective|continuity|discontinuities|convexity|asymptotes|zeros F\n"
"    [x] [in a..b] | identify EXPR | identify L = R\n"
"complex, quaternion, octonion (z, w complex; i j k; e1..e31)\n"
"  holomorphic F | residue F at a | poles F | integrate F around |z| = r\n"
"  table quaternion|octonion|sedenion | algebra NAME [property]\n"
"  zerodivisors | associator a, b, c | commutator a, b\n"
"  rotate V by Q | rotate V by ANGLE about AXIS | axisangle | rotmatrix |\n"
"    frommatrix | slerp\n"
"rings and finite fields (Z/n, mod n, GF(p^n [, aes|0x11b|f]))\n"
"  ring R [EXPR|units|zerodivisors|ideals|field|table|minpoly A|log A]\n"
"  inverse A mod N | order A mod N | phi N | carmichael N | factorint N\n"
"  crt | solve ... mod m | legendre | jacobi | sqrtmod | primroot N |\n"
"    dlog A base G mod N | magic D [uN|iN] | gf2matrix EXPR [uN]\n"
"  factor|irreducible|primitive|roots F over GF(q) | det|rank|nullspace|\n"
"    inverse M mod p\n"
"integrals and solids\n"
"  area F [and G] [from a to b] [riemann [N] [left|right|mid|trapezoid|\n"
"    simpson]] [accumulate] | revolve F [and G] [from a to b]\n"
"    [about x|y|y = c|x = c] [disk|washer|shell] [still] [rotate]\n"
"  volume | surfacearea | arclength F from a to b | centroid F [and G]\n"
"English works too: 'what is the range of x squared for a signed byte x?'\n"
"  ('help english' for more)");
}

/* ---- approx: parsing hooks (the command itself is in approx.c) ---- */

int
cmdp_kw(struct P *p, const char *w)
{
	return accept_kw(p, w);
}

int
cmdp_tok(struct P *p, int kind)
{
	return accept(p, kind);
}

int
cmdp_at(struct P *p, int kind)
{
	return pk(p) == kind;
}

int
cmdp_eos(struct P *p)
{
	return at_eos(p);
}

void
cmdp_fail_here(struct P *p)
{
	diag_tok = p->i;
}

/* an identifier, copied to buf */
int
cmdp_word(struct P *p, char *buf, size_t n)
{
	size_t len;
	const char *s;

	if (pk(p) != T_ID)
		return 0;
	s = ttext(p, p->i, &len);
	snprintf(buf, n, "%.*s", (int)len, s);
	adv(p);
	return 1;
}

/* a function argument that also stops at 'in' and the words in stop[] */
struct func *
cmdp_func(struct P *p, const char *const *stop)
{
	struct func *f;

	p->xstop = stop;
	f = cmd_func(p);
	p->xstop = NULL;
	return f;
}

/*
 * The source text from the next token to the next blank, the tokens
 * inside it skipped: a path ("work/a.png") as it was written
 */
int
cmdp_raw(struct P *p, char *buf, size_t n)
{
	const char *src = p->t->src;
	uint32_t o, e;

	if (at_eos(p))
		return 0;
	o = p->t->off[p->i];
	for (e = o; src[e] && !isspace((unsigned char)src[e]); e++)
		;
	snprintf(buf, n, "%.*s", (int)(e - o), src + o);
	while (!at_eos(p) && p->t->off[p->i] < e)
		adv(p);
	return 1;
}

/* token position, to look ahead and back off ("32-bit" or "32*x") */
uint32_t
cmdp_pos(struct P *p)
{
	return p->i;
}

void
cmdp_seek(struct P *p, uint32_t pos)
{
	p->i = pos;
	diag_tok = pos;
}

/*
 * the rest of the statement as written, up to the end of its line or
 * the first identifier in stop[] (may be NULL)
 */
int
cmdp_rest(struct P *p, char *buf, size_t n, const char *const *stop)
{
	uint32_t a = p->i, b = p->i;
	size_t len;
	int from = 0;

	if (at_eos(p))
		return 0;

	while (b < p->t->n && p->t->kind[b] != T_NL && p->t->kind[b] != T_EOF) {
		if (stop != NULL && b > a && p->t->kind[b] == T_ID) {
			size_t l, k;
			const char *w = ttext(p, b, &l);
			for (k = 0; stop[k]; k++)
				if (strlen(stop[k]) == l && !strncmp(stop[k], w, l))
					break;
			if (l == 4 && !strncmp(w, "from", 4))
				from = 1;
			/*
			 * "to NAME" (a file) ends it only as one last word with
			 * no "from" before it: "from 0 to pi" is a range
			 */
			if (stop[k] && l == 2 && !strncmp(w, "to", 2)) {
				uint8_t k2 = b + 2 < p->t->n ? p->t->kind[b + 2] : T_EOF;
				if (!from && b + 1 < p->t->n && p->t->kind[b + 1] == T_ID &&
				    (k2 == T_NL || k2 == T_EOF))
					break;
				b++;
				continue;
			}
			if (stop[k])
				break;
		}
		b++;
	}
	len = p->t->off[b - 1] + p->t->len[b - 1] - p->t->off[a];
	if (len >= n)
		len = n - 1;
	memcpy(buf, p->t->src + p->t->off[a], len);
	buf[len] = 0;
	p->i = b;
	return 1;
}

/* a plain integer literal token, else 0 */
int
cmdp_int(struct P *p, int64_t *v)
{
	nid n;

	if (pk(p) != T_NUM)
		return 0;
	n = number(p);
	if (!is_const(n) || TY_FP(N.ty[n]))
		return 0;
	*v = N.ki[n];
	return 1;
}

/* an anonymous function whose free variables all have type ty */
struct func *
cmdp_func_typed(struct P *p, const char *const *stop, ty_t ty)
{
	struct func *f;

	p->xstop = stop;
	p->force_ty = ty;
	f = cmd_func(p);
	p->force_ty = 0;
	p->xstop = NULL;
	return f;
}

/* a constant expression such as -pi/2; stops at '..' and ',' */
double
cmdp_number(struct P *p, const char *const *stop)
{
	nid e;

	diag_tok = p->i;
	p->xstop = stop;
	p->cmdargs = 1;
	e = parse_expr(p, BP_CMP + 1);
	p->cmdargs = 0;
	p->xstop = NULL;
	if (!is_const(e))
		fail("expected a constant, found %s", node_str(e));
	return TY_FP(N.ty[e]) ? N.kr[e] : (double)N.ki[e];
}

/*
 * plot.c: a command's function argument given as text (a piece of a
 * plot's list), read as cmd_func reads one; errors unwind to the caller
 */
struct func *
cmd_func_text(const char *src)
{
	struct toks *const t = xcalloc(1, sizeof *t);
	struct P *const q = xcalloc(1, sizeof *q);
	struct toks *dt = diag_toks;
	uint32_t di = diag_tok;
	jmp_buf saved;
	struct func *f;

	memcpy(saved, fail_jmp, sizeof saved);
	q->t = t;
	diag_toks = t;
	if (setjmp(fail_jmp)) {
		memcpy(fail_jmp, saved, sizeof saved);
		diag_toks = dt;
		diag_tok = di;
		toks_free(t);
		free(t);
		free(q);
		longjmp(fail_jmp, 1);
	}
	lex(t, src);
	f = cmd_func(q);
	if (!at_eos(q))
		fail("unexpected '%.*s' in %s", (int)t->len[q->i],
		    t->src + t->off[q->i], src);
	memcpy(fail_jmp, saved, sizeof saved);
	diag_toks = dt;
	diag_tok = di;
	toks_free(t);
	free(t);
	free(q);
	return f;
}

/* equiv_scan enumerates the whole parameter domain (run_open -> diter_init
 * with maxexh == EXH) before it samples and falls through to the SAT/AIG
 * path.  A function whose real domain fits that budget is compared
 * exhaustively and never bit-blasts, however deep its body: the AIG depth
 * guard must not reject it.  Build the very same iterator here so the
 * decision includes declared `in`/`where` bounds: deriving the size from
 * TYW alone would send a 2-point `x: u16 in 0..1` domain down the AIG path
 * and wrongly refuse a deep-but-exhaustive comparison. */
static int
equiv_exhaustive(const struct func *f)
{
	struct diter d;

	diter_init(&d, f, 1ULL << 22, 1001, 0);	/* maxexh = analyze.c:EXH */
	return d.exhaustive;
}

/*
 * hyper.c: a statement with complex, quaternion or octonion numbers (i,
 * z, e1, q: quat ...) runs there, as text; 1 when it did.
 */
static int
hyper_hook(struct P *p)
{
	static char buf[8192];
	uint32_t a = p->i, b = a;
	int depth = 0;
	size_t len;

	while (b < p->t->n && p->t->kind[b] != T_EOF) {
		if (p->t->kind[b] == T_LC)
			depth++;
		if (p->t->kind[b] == T_RC)
			depth--;
		if (p->t->kind[b] == T_NL && depth <= 0) {
			if (b + 1 < p->t->n && tok_is(p->t, b + 1, "where"))
				return 0;
			break;
		}
		b++;
	}
	if (b == a)
		return 0;
	len = p->t->off[b - 1] + p->t->len[b - 1] - p->t->off[a];
	if (len >= sizeof buf)
		return 0;
	memcpy(buf, p->t->src + p->t->off[a], len);
	buf[len] = 0;
	if (!hyper_statement(buf))
		return 0;
	p->i = b;
	return 1;
}

static void
statement(struct P *p)
{
	struct func *f, *g;
	struct basis *b;
	struct model *m;
	nid e;
	int n, k;

	skip_nl(p);
	if (pk(p) == T_EOF)
		return;
	/* a statement that failed inside equiv leaves no mode behind */
	float_ftz = nsat_ftz = nsat_floats = 0;
	equiv_nanbits = nsat_nanbits = 0;
	model_occupancy_request(0);
	diag_tok = p->i;
	/* a line naming a ring (GF(2^8, aes) 0x57 * 0x83) is ring.c's, even
	 * when hyper.c would read it as a value */
	/* texalu F: reads through the texture unit (texalu.h) */
	if (pk(p) == T_ID && texalu_command(p))
		return;
	/* texenc T: a table as BC4 blocks (texenc.h) */
	if (pk(p) == T_ID && texenc_command(p))
		return;
	if (pk(p) == T_ID && ring_command(p))
		return;
	if (pk(p) == T_ID && prove_command(p))	/* theorem, prove ... (prove.h) */
		return;
	if (pk(p) == T_ID && ecff_command(p))	/* elliptic curves over F_q */
		return;
	/* elliptic curves, Diophantine equations (ec_cmd.c): before
	 * hyper.c tries the line ("ec y^2 = x^3 - x" as e*c ...) */
	if (pk(p) == T_ID && ec_command(p))
		return;
	if (pk(p) == T_ID && absalg_command(p))	/* snf, abgroup ... */
		return;
	if (pk(p) == T_ID && homalg_command(p))	/* homology ... (homalg) */
		return;
	/* model zen4, mca, intrinsic ... (x86.c): before hyper.c reads
	 * "mca f" as a product */
	if (x86_command(p))
		return;
	if (hyper_hook(p))
		return;
	if (pk(p) == T_ID && (pk2(p) == T_ID || pk2(p) == T_NUM ||
	    pk2(p) == T_NL || pk2(p) == T_EOF || pk2(p) == T_LP ||
	    pk2(p) == T_BAR || pk2(p) == T_MINUS || pk2(p) == T_SQRT ||
	    pk2(p) == T_LB || pk2(p) == T_LC)) {
		/* commands */
		if (is_kw(p, "basis") && pk2(p) == T_ID) {
			parse_basis(p);
			return;
		}
		if (is_kw(p, "model") && pk2(p) == T_ID) {
			parse_model(p);
			return;
		}
#define CMD(w) (is_kw(p, w) && (adv(p), 1))
		if (ring_command(p))    /* Z/n, GF(q), ... (ring.c) */
			return;
		/* transforms, series and sums (xform.c, series.c) */
		if (xform_command(p))
			return;
		if (alg_command(p))	/* expand, factor, solve ... (alg.c) */
			return;
		if (calc2_command(p))
			return;
		if (rop_command(p))	/* fixed function as compute (rop.c) */
			return;
		/* simplify a SPIR-V block (spirv.c), from "SAT simplify" ... */
		if (is_kw(p, "spvsimplify")) {
			double budget = 6, ulp = 0;
			int nofile = 0, fmode = 0, fapprox = 0, fpercomp = 0, fonly = 0;
			int fsearch = 0;
			uint64_t fseed = stoch_seed();
			adv(p);
			spirv_fn_opts(0);
			while (!at_eos(p)) {
				if (accept_kw(p, "budget") && pk(p) == T_NUM) {
					/* one number: "budget 60 nofile" is not 60 * nofile */
					nid nn = number(p);
					budget = TY_FP(N.ty[nn]) ? N.kr[nn] : (double)N.ki[nn];
				}
				else if (accept_kw(p, "nofile"))
					nofile = 1;
				else if (accept_kw(p, "assume") && pk(p) == T_ID) {
					char nm[48];
					int64_t lo, hi;
					int neg;
					cmdp_word(p, nm, sizeof nm);
					neg = accept(p, T_MINUS);
					if (!cmdp_int(p, &lo))
						fail("simplify: assume NAME LO HI");
					lo = neg ? (int64_t)(0 - (uint64_t)lo) : lo;
					neg = accept(p, T_MINUS);
					if (!cmdp_int(p, &hi))
						fail("simplify: assume NAME LO HI");
					hi = neg ? (int64_t)(0 - (uint64_t)hi) : hi;
					spirv_assume(nm, lo, hi);
				} else if (accept_kw(p, "fassume") && pk(p) == T_ID) {
					/* fassume NAME LO HI LOOPEN HIOPEN (float simplify) */
					char nm[48];
					double v[4];
					int i, neg;
					cmdp_word(p, nm, sizeof nm);
					for (i = 0; i < 4; i++) {
						neg = accept(p, T_MINUS);
						if (pk(p) != T_NUM)
							fail("simplify: fassume NAME LO HI LOOPEN HIOPEN");
						{
							nid nn = number(p);
							v[i] = TY_FP(N.ty[nn]) ? N.kr[nn] :
							    (double)N.ki[nn];
						}
						v[i] = neg ? -v[i] : v[i];
					}
					spirv_assume_float(nm, v[0], v[1], v[2] != 0, v[3] != 0);
				} else if (accept_kw(p, "functions"))
					spirv_fn_opts(1);	/* the function level alone */
				else if (accept_kw(p, "nofunctions"))
					spirv_fn_opts(2);
				else if (accept_kw(p, "float"))
					fonly = 1;
				else if (accept_kw(p, "exact"))
					fmode = 1;
				else if (accept_kw(p, "ulp") && pk(p) == T_NUM) {
					nid nn = number(p);
					ulp = TY_FP(N.ty[nn]) ? N.kr[nn] : (double)N.ki[nn];
					fmode = 2;
				} else if (accept_kw(p, "approx"))
					fapprox = 1;
				else if (accept_kw(p, "search")) {
					/* the polynomials' coefficient search (fsimp.c) */
					char sw[24];
					if (!cmdp_word(p, sw, sizeof sw))
						sw[0] = 0;
					if (!strcmp(sw, "anneal") || !strcmp(sw, "annealing"))
						fsearch = NS_ANNEAL;
					else if (!strcmp(sw, "cmaes") || !strcmp(sw, "cma"))
						fsearch = NS_CMAES;
					else
						fail("simplify: search is anneal or cmaes (the float "
						    "polynomials' coefficient search), not '%s'", sw);
				} else if (accept_kw(p, "seed")) {
					nid nn;
					double v;
					if (pk(p) != T_NUM)
						fail("simplify: seed K, a whole number");
					nn = number(p);
					v = TY_FP(N.ty[nn]) ? N.kr[nn] : (double)N.ki[nn];
					if (!(v >= 0) || v > 9e15 || v != floor(v))
						fail("simplify: seed is a whole number from 0, not %g",
						    v);
					fseed = (uint64_t)v;
				} else if (accept_kw(p, "percomp"))
					fpercomp = 1;
				else if (accept_kw(p, "foldproof"))
					spirv_dword_opts(1);	/* folded round trips kept */
				else if (is_kw(p, "tol") || is_kw(p, "atol")) {
					/* the f64 results' requirement, as for dword */
					int abs_ = is_kw(p, "atol");
					nid nn;
					double v;
					adv(p);
					if (pk(p) != T_NUM)
						fail("simplify: %s needs a number after it",
						    abs_ ? "atol T" : "tol R");
					nn = number(p);
					v = TY_FP(N.ty[nn]) ? N.kr[nn] : (double)N.ki[nn];
					if (!(v > 0) || !isfinite(v))
						fail("simplify: %s is an error bound above 0, "
						    "not %g", abs_ ? "atol T" : "tol R", v);
					spirv_dword_req(abs_ ? DW_ATOL : DW_TOL, v);
				}
				else if (accept_kw(p, "advice"))
					spirv_advice_opt(1);
				else if (accept_kw(p, "overdraw")) {
					/* the fragments a pixel gets, for the advice's
					 * early fragment tests */
					nid nn;
					double v;
					if (pk(p) != T_NUM)
						fail("simplify: overdraw K needs the fragments a "
						    "pixel gets, a number from 1");
					nn = number(p);
					v = TY_FP(N.ty[nn]) ? N.kr[nn] : (double)N.ki[nn];
					if (!(v >= 1) || v > 1e6)
						fail("simplify: overdraw K is the fragments a "
						    "pixel gets, from 1 to 1e6, not %g", v);
					spirv_overdraw_opt(v);
					spirv_advice_opt(1);
				}
				else if (accept_kw(p, "texture")) {
					/* the descriptor the host binds a table's texture
					 * at: the read is written into the module */
					long sv[2];
					int j;
					for (j = 0; j < 2; j++) {
						nid nn;
						double v;
						if (!accept_kw(p, j ? "binding" : "set") ||
						    pk(p) != T_NUM)
							fail("simplify: texture set S binding B, the "
							    "descriptor set and binding the host gives "
							    "the table's texture");
						nn = number(p);
						v = TY_FP(N.ty[nn]) ? N.kr[nn] : (double)N.ki[nn];
						if (!(v >= 0) || v > 65535 || v != floor(v))
							fail("simplify: texture %s is a whole number "
							    "from 0 to 65535, not %g", j ? "binding" :
							    "set", v);
						sv[j] = (long)v;
					}
					spirv_tex_binding((int)sv[0], (int)sv[1]);
				}
				else if (accept_kw(p, "sink")) {
					char fm[48];
					int got = cmdp_word(p, fm, sizeof fm);
					if (got && (!strcmp(fm, "int") || !strcmp(fm,
					    "integer")))
						spirv_sink_int();
					else if (!got || !spirv_sink_opt(fm))
						fail("simplify: sink FORMAT is unormN or snormN (2 "
						    "to 23 bits), f16, or a format's name with fewer "
						    "bits than f32 (rgba8, rgba8_snorm, rgb10a2, "
						    "rgba16f, r8g8b8a8_unorm, b8g8r8a8_srgb), or int "
						    "(a floor or an int() may move its integer by "
						    "one): '%s' is none of them", got ? fm : "");
				}
				else
					adv(p);
			}
			spirv_float_opts(fmode, ulp, fapprox, fpercomp, fonly, fsearch,
			    fseed);
			if (code_block == NULL)
				fail("simplify: attach the SPIR-V (a ```spv block or a "
				    "file)");
			if (budget < 0.5)
				budget = 0.5;
			if (budget > 60)
				budget = 60;
			spirv_simplify(code_block, budget, nofile);
			return;
		}
		/* plot (plot.c) */
		if ((is_kw(p, "plot") || is_kw(p, "plot3d") ||
		    is_kw(p, "neighbourhood") || is_kw(p, "neighborhood")) &&
		    !func_find(tsym(p, p->i))) {
			int mode = is_kw(p, "plot") ? 0 : is_kw(p, "plot3d") ? 1 : 2;
			adv(p);
			cmd_plot(p, mode);
			return;
		}
		/* area, revolve, volume, arclength ... (viz.c) */
		if (viz_command(p))
			return;
		/* animate (anim.c) */
		if (is_kw(p, "animate") && !func_find(tsym(p, p->i))) {
			adv(p);
			cmd_animate(p);
			return;
		}
		/* monotonic, period, identify, zeros ... (props.c) */
		if (props_command(p))
			return;
		/* dword, foldproof: fp64 as f32 pairs, driver folds (dword.h) */
		if (dword_command(p) || fold_command(p))
			return;
		/* banks, intatomic: the memory side of a model (memk.c) */
		if (memk_command(p))
			return;
		/* mma: a warp's matrix product without a matrix unit (mma.c) */
		if (mma_command(p))
			return;
		/* lperm: a lane map as xor exchange stages (lperm.c) */
		if (lperm_command(p))
			return;
		/* tcdot: a tensor core's block FMA, its bound (tcdot.c) */
		if (tcdot_command(p))
			return;
		/* winograd: the inner product in half the multiplies */
		if (winograd_command(p))
			return;
		/* ozaki: a float dot product as integer dots (fdot.c) */
		if (ozaki_command(p))
			return;
		/* stoke, pit, phash: stochastic search (stoch.c) */
		if (stoch_command(p))
			return;
		/* adamfit: shapes fitted by Adam, priced, certified (adamfit.c) */
		if (adamfit_command(p))
			return;
		/* approx (approx.c) */
		if (is_kw(p, "approx") && !func_find(tsym(p, p->i))) {
			adv(p);
			cmd_approx(p);
			return;
		}
		if (is_kw(p, "rule") && !func_find(tsym(p, p->i)) &&
		    p->i + 2 < p->t->n && p->t->kind[p->i + 1] == T_ID &&
		    p->t->kind[p->i + 2] == T_LP) {
			adv(p);
			parse_rule(p);
			return;
		}
		if (is_kw(p, "rules") && !func_find(tsym(p, p->i))) {
			int nin = 2, w = 32, cost = 3;
			double secs = 10;
			adv(p);
			if (!accept_kw(p, "infer"))
				fail("rules infer [inputs N] [width W] [cost C] [seconds S]");
			for (;;) {
				if (is_kw(p, "inputs"))
					nin = opt_int(p, "inputs", nin);
				else if (is_kw(p, "width"))
					w = opt_int(p, "width", w);
				else if (is_kw(p, "cost"))
					cost = opt_int(p, "cost", cost);
				else if (accept_kw(p, "seconds")) {
					nid v = number(p);
					secs = TY_FP(N.ty[v]) ? N.kr[v] : (double)N.ki[v];
				} else
					break;
			}
			expect_eos(p);
			notes_flush();
			cmd_rules_infer(nin, w, cost, secs);
			return;
		}
		if (is_kw(p, "snippets") && !func_find(tsym(p, p->i))) {
			char sname[96] = "";
			int nin = 2, w = 32, cost = 4, fresh = 0;
			double secs = 10;
			adv(p);
			if (!accept_kw(p, "grow"))
				fail("snippets grow [NAME] [fresh] [inputs N] [width W] "
				    "[cost C] [seconds S]");
			if (pk(p) == T_ID && !is_kw(p, "inputs") && !is_kw(p, "width") &&
			    !is_kw(p, "cost") && !is_kw(p, "seconds") &&
			    !is_kw(p, "fresh")) {
				size_t sn;
				const char *ss = ttext(p, p->i, &sn);
				snprintf(sname, sizeof sname, "%.*s", (int)sn, ss);
				adv(p);
			}
			for (;;) {
				if (is_kw(p, "inputs"))
					nin = opt_int(p, "inputs", nin);
				else if (is_kw(p, "width"))
					w = opt_int(p, "width", w);
				else if (is_kw(p, "cost"))
					cost = opt_int(p, "cost", cost);
				else if (accept_kw(p, "seconds")) {
					nid v = number(p);
					secs = TY_FP(N.ty[v]) ? N.kr[v] : (double)N.ki[v];
				} else if (accept_kw(p, "fresh"))
					fresh = 1;
				else
					break;
			}
			expect_eos(p);
			notes_flush();
			cmd_snippets_grow(sname[0] ? sname : NULL, nin, w, cost, secs,
			    fresh);
			return;
		}
		if (CMD("help")) {
			help();
			return;
		}
		if (CMD("funcs")) {
			for (k = 0; k < nfuncs; k++)
				if (!funcs[k].anon)
					cmd_show(&funcs[k]);
			return;
		}
		if (CMD("models")) {
			cmd_models();
			return;
		}
		if (CMD("use")) {
			if (pk(p) != T_ID || (m = model_find(tsym(p, p->i))) == NULL) {
				char nm[640];
				size_t n = 0;
				const char *s = pk(p) == T_ID ? ttext(p, p->i, &n) : "";
				model_names(nm, sizeof nm);
				fail("unknown model %s%.*s%s (the models: %s)", n ? "'" :
				    "", (int)n, s, n ? "'" : "", nm);
			}
			adv(p);
			expect_eos(p);
			model_set_active(m);
			printf("cost model: %s\n", sym_str(m->name));
			return;
		}
		if (CMD("more")) {
			n = pk(p) == T_NUM ? (int)N.ki[number(p)] : 5;
			expect_eos(p);
			cmd_more(n);
			return;
		}
		if (CMD("parse")) {
			struct func tmp;
			struct sbuf sb = {0};
			memset(&tmp, 0, sizeof tmp);
			tmp.name = sym_cstr("_");
			p->fn = &tmp;
			p->sgmask = 0;
			p->sgops = 0;
			p->autop = 1;
			p->autoty = infer_param_type(p, p->i, &k);
			e = parse_expr(p, 0);
			p->fn = NULL;
			p->autop = 0;
			expect_eos(p);
			print_paren(&sb, e);
			printf("%s\n", sb_str(&sb));
			free(sb.p);
			return;
		}
		if (pk(p) == T_ID && (is_kw(p, "show") || is_kw(p, "table") ||
		    is_kw(p, "range") || is_kw(p, "domain") ||
		    is_kw(p, "wrap") || is_kw(p, "crit") || is_kw(p, "diff") ||
		    is_kw(p, "equiv") || is_kw(p, "gates") || is_kw(p, "find") ||
		    is_kw(p, "fit") || is_kw(p, "error") || is_kw(p, "cost")) &&
		    !func_find(tsym(p, p->i))) {
			char cmd[16];
			size_t cn;
			const char *cs = ttext(p, p->i, &cn);
			snprintf(cmd, sizeof cmd, "%.*s", (int)cn, cs);
			adv(p);
			if (!strcmp(cmd, "gates") && is_kw(p, "npn") &&
			    !func_find(tsym(p, p->i))) {
				adv(p);
				expect_eos(p);
				notes_flush();
				cmd_npn();
				return;
			}
			/* a negative result count is not a function expression:
			 * reject it here before cmd_func reads "f - 1" as one. */
			if (!strcmp(cmd, "find") && pk(p) == T_ID &&
			    func_find(tsym(p, p->i)) && p->i + 2 < p->t->n &&
			    p->t->kind[p->i + 1] == T_MINUS &&
			    p->t->kind[p->i + 2] == T_NUM)
				fail("find: the number of results must be from 0 to %d",
				    INT_MAX);
			if (!strcmp(cmd, "equiv") || !strcmp(cmd, "show") ||
			    !strcmp(cmd, "table") || !strcmp(cmd, "range") ||
			    !strcmp(cmd, "wrap") || !strcmp(cmd, "domain"))
				f = cmd_named_func(p, NULL);
			else
				f = cmd_func(p);
			if (!strcmp(cmd, "show")) {
				expect_eos(p);
				notes_flush();
				cmd_show(f);
			} else if (!strcmp(cmd, "table")) {
				n = opt_int(p, "max", 64);
				expect_eos(p);
				notes_flush();
				cmd_table(f, n);
			} else if (!strcmp(cmd, "range")) {
				int nocrit = accept_kw(p, "nocrit");
				expect_eos(p);
				notes_flush();
				range_nocrit = nocrit;
				cmd_range(f);
				range_nocrit = 0;
			} else if (!strcmp(cmd, "domain")) {
				expect_eos(p);
				notes_flush();
				cmd_domain(f);
			} else if (!strcmp(cmd, "wrap")) {
				expect_eos(p);
				notes_flush();
				cmd_wrap(f);
			} else if (!strcmp(cmd, "crit")) {
				expect_eos(p);
				notes_flush();
				cmd_crit(f);
			} else if (!strcmp(cmd, "diff")) {
				k = 0;
				if (pk(p) == T_ID) {
					uint32_t nm = tsym(p, p->i);
					for (k = 0; k < f->np; k++)
						if (f->p[k].name == nm)
							break;
					if (k == f->np)
						fail("%s has no parameter %s",
						    sym_str(f->name), sym_str(nm));
					adv(p);
				}
				expect_eos(p);
				notes_flush();
				cmd_diff(f, k);
			} else if (!strcmp(cmd, "equiv") || !strcmp(cmd, "fit") ||
			    !strcmp(cmd, "error")) {
				int metric = 0, ftz = -1, nanbits = -1;
				accept(p, T_TILDE);
				accept_kw(p, "to");
				g = !strcmp(cmd, "equiv") ? cmd_named_func(p, f) :
				    cmd_func(p);
				while (!strcmp(cmd, "equiv")) {
					if (accept_kw(p, "ftz"))
						ftz = 1;
					else if (accept_kw(p, "noftz"))
						ftz = 0;
					else if (accept_kw(p, "nanbits"))
						nanbits = 1;
					else
						break;
				}
				if (accept_kw(p, "metric")) {
					if (accept_kw(p, "maxrel"))
						metric = 0;
					else if (accept_kw(p, "maxabs"))
						metric = 1;
					else if (accept_kw(p, "rms"))
						metric = 2;
					else
						fail("metric is maxrel, maxabs or rms");
				}
				expect_eos(p);
				notes_flush();
				if (!strcmp(cmd, "equiv")) {
					/* A flat chain (x*x*... with 800 factors) parses
					 * fine but bit-blasts recursively in nodesat.c
					 * and overflows the stack.  Reject it up front,
					 * but only when the comparison actually reaches
					 * the AIG builder: small integer domains are
					 * checked exhaustively and never bit-blast. */
					if (!equiv_exhaustive(f) ||
					    !equiv_exhaustive(g)) {
						node_aig_depth_check(f->body);
						node_aig_depth_check(g->body);
					}
					cmd_equiv(f, g, ftz, nanbits);
				} else if (!strcmp(cmd, "fit"))
					cmd_fit(f, g, metric);
				else
					cmd_error(f, g);
			} else if (!strcmp(cmd, "gates")) {
				int emit = 0, maxc = 12;
				b = basis_find(sym_cstr("c"));
				for (;;) {
					if (accept_kw(p, "basis")) {
						if (pk(p) != T_ID ||
						    (b = basis_find(tsym(p, p->i))) == NULL)
							fail("unknown basis");
						adv(p);
					} else if (is_kw(p, "max"))
						maxc = opt_int(p, "max", 12);
					else if (accept_kw(p, "nodes")) {
						nid v = number(p);
						gates_budget = TY_FP(N.ty[v]) ?
						    (uint64_t)N.kr[v] : (uint64_t)N.ki[v];
					}
					else if (accept_kw(p, "as")) {
						if (!accept_kw(p, "c"))
							fail("only 'as c' is supported");
						emit = 1;
					} else
						break;
				}
				expect_eos(p);
				notes_flush();
				cmd_gates(f, b, maxc, emit);
			} else if (!strcmp(cmd, "find")) {
				int want = 5, maxc = 0, stoke, snip, saturate;
				uint32_t fnm2 = f->name;
				char sname[96] = "";
				float occ = 0;
				if (pk(p) == T_NUM) {
					nid v = number(p);
					int64_t x = N.ki[v];
					if (TY_FP(N.ty[v]) || x < 0 ||
					    (uint64_t)x > INT_MAX)
						fail("find: the number of results must "
						    "be from 0 to %d", INT_MAX);
					want = (int)x;
				}
				maxc = opt_int(p, "max", 0);
				if (accept_kw(p, "occupancy"))
					occ = occupancy_word(p);
				stoke = accept_kw(p, "stoke");	/* then the MCMC search */
				saturate = accept_kw(p, "saturate");
				snip = accept_kw(p, "snippets");
				if (snip && pk(p) == T_ID) {
					size_t sn;
					const char *ss = ttext(p, p->i, &sn);
					snprintf(sname, sizeof sname, "%.*s", (int)sn, ss);
					adv(p);
				}
				expect_eos(p);
				occupancy_set(occ, model_active());
				notes_flush();
				cmd_find(f, want, NULL, maxc, snip, sname[0] ? sname :
				    NULL, saturate);
				model_occupancy_request(0);
				if (stoke)
					stoke_find(func_find(fnm2));
			} else if (!strcmp(cmd, "cost")) {
				int cons = -1;
				float occ = 0;
				m = model_active();
				for (;;) {
					if (accept_kw(p, "model")) {
						if (pk(p) != T_ID ||
						    (m = model_find(tsym(p, p->i))) == NULL)
							fail("unknown model");
						adv(p);
					} else if (accept_kw(p, "occupancy")) {
						occ = occupancy_word(p);
					} else if (accept_kw(p, "consecutive")) {
						/* an index that runs along the lanes of a warp */
						if (pk(p) != T_ID)
							fail("cost: consecutive NAME, a parameter");
						for (cons = 0; cons < f->np; cons++)
							if (f->p[cons].name == tsym(p, p->i))
								break;
						if (cons == f->np || !TY_ISINT(f->p[cons].ty))
							fail("cost: consecutive takes an integer "
							    "parameter of the function");
						adv(p);
					} else
						break;
				}
				expect_eos(p);
				occupancy_set(occ, m);
				notes_flush();
				diverge_consecutive(cons);
				cmd_cost(f, m);
				diverge_consecutive(-1);
				model_occupancy_request(0);
			}
			return;
		}
		if (calc_command(p))
			return;
		if (forms_command(p))   /* complex, polar, trig ... (forms.c) */
			return;
#undef CMD
	}
	if (calc_statement(p))
		return;
	/* definition? */
	if (pk(p) == T_ID) {
		uint32_t i = p->i + 1;
		int depth = 0;
		if (p->t->kind[i] == T_LP) {
			for (; i < p->t->n; i++) {
				if (p->t->kind[i] == T_LP)
					depth++;
				else if (p->t->kind[i] == T_RP && --depth == 0)
					break;
				else if (p->t->kind[i] == T_EOF ||
				    p->t->kind[i] == T_NL)
					break;
			}
			i++;
		}
		if (i < p->t->n && p->t->kind[i] == T_ASSIGN) {
			parse_def(p);
			return;
		}
	}
	/* bare expression: evaluate it */
	{
		struct func tmp;
		memset(&tmp, 0, sizeof tmp);
		tmp.name = sym_cstr("_");
		tmp.anon = 1;
		p->fn = &tmp;
		p->sgmask = 0;
		p->sgops = 0;
		p->autop = 1;
		p->autoty = infer_param_type(p, p->i, &k);
		e = parse_expr(p, 0);
		p->fn = NULL;
		p->autop = 0;
		expect_eos(p);
		notes_flush();
		if (tmp.np == 0 && is_const(e)) {
			struct sbuf sb = {0};
			fmt_val(&sb, N.ty[e], N.ki[e], N.kr[e]);
			printf("%s\n", sb_str(&sb));
			free(sb.p);
		} else if (tmp.np == 0 && N.op[e] == O_UNDEF) {
			printf("undefined\n");
		} else {
			tmp.body = e;
			f = func_new(tmp.name);
			*f = tmp;
			cmd_show(f);
		}
	}
}

static void
echo_stmt(struct P *p)
{
	uint32_t i = p->i, s, e;
	const char *src = p->t->src;

	while (i < p->t->n && p->t->kind[i] == T_NL)
		i++;
	if (i >= p->t->n || p->t->kind[i] == T_EOF)
		return;
	s = p->t->off[i];
	e = s;
	/* through the end of the statement's last line */
	{
		uint32_t j = i;
		int depth = 0;
		for (; j < p->t->n; j++) {
			int k = p->t->kind[j];
			if (k == T_LC)
				depth++;
			if (k == T_RC)
				depth--;
			if (k == T_EOF)
				break;
			if (k == T_NL && depth <= 0) {
				if (j + 1 < p->t->n && tok_is(p->t, j + 1, "where"))
					continue;
				break;
			}
			e = p->t->off[j] + p->t->len[j];
		}
	}
	printf("> ");
	for (; s < e; s++) {
		putchar(src[s]);
		if (src[s] == '\n')
			printf("  ");
	}
	putchar('\n');
}

static void
skip_stmt(struct P *p)
{
	int depth = 0;

	while (pk(p) != T_EOF) {
		if (pk(p) == T_LC)
			depth++;
		if (pk(p) == T_RC)
			depth--;
		if (pk(p) == T_NL && depth <= 0) {
			adv(p);
			if (!is_kw(p, "where"))
				break;
			continue;
		}
		adv(p);
	}
}

static void run_source1(const char *src, const char *file, int echo);

/*
 * Runs may nest (animate exec runs an approximation request): the
 * caller's fail_jmp is put back, or a later fail() jumps into a frame
 * that has returned.
 */
/*
 * cfront's commands take file paths and C, which the ucas lexer does not
 * read: a line starting "c optimize", "c lower" or "c targets" runs on
 * its text (cf_cmd.c), the rest around it as usual.
 */
static int
c_line(const char *p, size_t n)
{
	return n > 2 && p[0] == 'c' && p[1] == ' ' && (!strncmp(p + 2, "optimi",
	    6) || !strncmp(p + 2, "lower", 5) || !strncmp(p + 2, "targets", 7));
}

static void run_source0(const char *src, const char *file, int echo);

void
run_source(const char *src, const char *file, int echo)
{
	const char *p = src, *seg = src;

	while (*p) {
		const char *e = strchr(p, '\n');
		if (e == NULL)
			e = p + strlen(p);
		if (c_line(p, (size_t)(e - p))) {
			jmp_buf saved;
			char *line;
			if (p > seg) {
				char *pre = xmalloc((size_t)(p - seg) + 1);
				memcpy(pre, seg, (size_t)(p - seg));
				pre[p - seg] = 0;
				run_source0(pre, file, echo);
				free(pre);
			}
			line = xmalloc((size_t)(e - p) + 1);
			memcpy(line, p, (size_t)(e - p));
			line[e - p] = 0;
			if (echo)
				printf("> %s\n", line);
			memcpy(saved, fail_jmp, sizeof saved);
			if (setjmp(fail_jmp) == 0)
				cfront_line(line + 2);
			else
				rep_failed();
			memcpy(fail_jmp, saved, sizeof saved);
			notes_flush();
			fflush(stdout);
			free(line);
			seg = *e ? e + 1 : e;
		}
		p = *e ? e + 1 : e;
	}
	if (seg == src)
		run_source0(src, file, echo);
	else if (*seg)
		run_source0(seg, file, echo);
}

/* the prelude (definitions, gt1030, the x86 models), once; a C line
 * that comes first (cfront_line) needs the models too */
void
ucas_prelude(void)
{
	static int prelude_done;

	nodes_init();
	if (!prelude_done) {
		prelude_done = 1;
		run_source(prelude, "<prelude>", 0);
		model_set_active(model_find(sym_cstr("gt1030")));
		x86_prelude();	/* the x86 µarchs as cost models (x86data.c) */
	}
}

static void
run_source0(const char *src, const char *file, int echo)
{
	jmp_buf saved;
	struct toks *dt = diag_toks;
	const char *df = diag_file;
	uint32_t di = diag_tok;

	memcpy(saved, fail_jmp, sizeof saved);
	run_source1(src, file, echo);
	memcpy(fail_jmp, saved, sizeof saved);
	diag_toks = dt;	/* errors after it point at the caller's text */
	diag_file = df;
	diag_tok = di;
}

static void
run_source1(const char *src, const char *file, int echo)
{
	/* both live across setjmp, so they are reached through pointers */
	struct toks *const t = xcalloc(1, sizeof *t);
	struct P *const p = xcalloc(1, sizeof *p);

	ucas_prelude();
	diag_file = file;
	diag_toks = t;
	p->t = t;
	if (setjmp(fail_jmp)) {   /* lexer error */
		rep_failed();
		toks_free(t);
		free(t);
		free(p);
		return;
	}
	lex(t, src);
	for (;;) {
		if (setjmp(fail_jmp)) {
			/* resume after the failed statement */
			p->fn = NULL;
			p->autop = 0;
			p->cmdargs = 0;
			p->xstop = NULL;
			p->force_ty = 0;
			p->abs_depth = 0;
			p->expr_depth = 0;
			p->fnarg = 0;
			p->nb = 0;
			p->fusepat = 0;
			fflush(stdout);
			rep_failed();
			if (nlp_asked)
				break;   /* a question is out (fail_quiet) */
			skip_stmt(p);
			continue;
		}
		skip_nl(p);
		if (pk(p) == T_EOF)
			break;
		if (echo)
			echo_stmt(p);
		statement(p);
		notes_flush();
		fflush(stdout);
		if (nlp_asked)
			break;   /* a question is out: the rest waits for the answer */
		skip_nl(p);
	}
	toks_free(t);
	free(t);
	free(p);
	diag_toks = NULL;
}

/* calc: loops, sums, recurrences, ODE/PDE statements and commands */
#include "calc_syntax.inc"
#include "calc2_syntax.inc"
#include "alg_syntax.inc"
