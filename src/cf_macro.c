/* SPDX-License-Identifier: GPL-3.0-or-later */
/*
 * cfront: macro rewrites (macro.md).
 *
 * A whole entry point (main, or a function the contract names) is
 * replaced by a program built from what it does: every input the
 * contract allows is run through a C interpreter, and the output trace
 * of each run (the bytes written to stdout and stderr, the calls of
 * the ordering holes with their arguments, the exit status or the
 * return value) is recorded.  The new program reproduces the traces:
 * inputs with the same kind of trace form a group, the group is chosen
 * by a range test or a table, and each value in the trace is fitted as
 * a function of the inputs' features (a constant, an affine or
 * quadratic form, a table).  The result is checked by running the new
 * program through the same interpreter on every input (translation
 * validation) and priced by the same cost meter as the original.
 *
 * This is partial evaluation and supercompilation taken to the limit
 * of a finite input domain, with the program rebuilt from its
 * input-output behaviour as in programming by example:
 *   Y. Futamura, "Partial evaluation of computation process: an
 *     approach to a compiler-compiler", Systems, Computers, Controls
 *     2(5), 1971;
 *   N. D. Jones, C. K. Gomard, P. Sestoft, "Partial Evaluation and
 *     Automatic Program Generation", Prentice Hall, 1993;
 *   V. F. Turchin, "The concept of a supercompiler", ACM TOPLAS 8(3),
 *     292-325, 1986;
 *   S. Gulwani, "Automating string processing in spreadsheets using
 *     input-output examples", POPL 2011;
 *   A. Solar-Lezama, L. Tancau, R. Bodik, S. Seshia, V. Saraswat,
 *     "Combinatorial sketching for finite programs", ASPLOS 2006.
 * Checked as in translation validation:
 *   A. Pnueli, M. Siegel, E. Singerman, "Translation validation",
 *     TACAS 1998, LNCS 1384;
 *   G. C. Necula, "Translation validation for an optimizing compiler",
 *     PLDI 2000.
 *
 * The whitelist (the contract): nothing outside the translation unit
 * is assumed.  Every input read (a parameter of the entry, argc, an
 * argv string, an extern global) must have a bound, and every function
 * called that is not defined in the unit must be modelled: as a pure
 * function (`model PROTO = EXPR`, a C expression of its parameters, or
 * a C body), or as an ordering hole (`order PROTO [= EXPR]`): a call
 * whose position in the trace matters, that observes its arguments and
 * does not clobber memory (a frame condition, as in separation logic:
 * J. C. Reynolds, "Separation logic: a logic for shared mutable data
 * structures", LICS 2002), with a pure model of its result.  Ordering is
 * the only effect a hole may have (cf. effect systems: J. M. Lucassen,
 * D. K. Gifford, "Polymorphic effect systems", POPL 1988).  A model is
 * checked to be pure while it runs: it may not write memory it did not
 * allocate, write output or call a hole.  Contracts in the sense of
 * B. Meyer, "Applying 'design by contract'", IEEE Computer 25(10), 1992.
 *
 * What C's library is known to do is built in (ISO/IEC 9899:2011,
 * clause 7): strlen, strcmp, mem*, str*, malloc and free, the ctype
 * functions, atoi and strtol, printf and its family, exit.  An error a
 * program does not check for is assumed not to happen: malloc's result
 * never compared with a null pointer means malloc does not fail; errno
 * never read means strtol's ERANGE inputs are outside the domain.  An
 * error that is checked needs the contract to say `assume malloc ok`.
 * The inputs on which the original has undefined behaviour (C11 3.4.3)
 * are outside the domain too; both are counted in the report.  On
 * exploiting such assumptions: X. Wang, N. Zeldovich, M. F. Kaashoek,
 * A. Solar-Lezama, "Towards optimization-safe systems: analyzing the
 * impact of undefined behavior", SOSP 2013.
 *
 * The output is not meant to be read; it is tied to the cost model:
 * the pass is applied only with the option `macro` (and then only when
 * it is cheaper), and otherwise proposed as a hint when it beats what
 * c optimize does without it.
 */
#include <ctype.h>
#include <math.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "cfront.h"

#define MC_MAXIN 16
#define MC_MAXFN 64
#define MC_MAXENT 32
#define MC_POINTS 65536L
#define MC_STEPS 2000000L
#define MC_MAXEV 64		/* events per trace */
#define MC_MAXARG 8		/* arguments of a hole observed */

/* ================================================================
 * The contract
 * ================================================================ */

enum { MI_INT, MI_STR, MI_FLT };
struct mc_input {
	char name[64];		/* a parameter, a global, argc, argv[K] */
	int kind;
	int64_t lo, hi;		/* MI_INT: the values; MI_STR: the lengths */
	int clo, chi;		/* MI_STR: the characters */
	int argv;		/* argv[K]: K, else -1 */
	double flo, fhi;	/* MI_FLT: the values (sampled only) */
};
enum { MF_MODEL = 1, MF_ORDER };
struct mc_fn {
	char name[64];
	int kind;
	int result;		/* MF_ORDER: has a result model */
	int line;
};
struct mc_contract {
	int nent;
	char ent[MC_MAXENT][64];
	int nin;
	struct mc_input in[MC_MAXIN];
	int nfn;
	struct mc_fn fn[MC_MAXFN];
	int nok;
	char ok[16][32];	/* assume NAME ok */
	long points, steps;
	struct sbuf tail;	/* the models as C */
	char err[300];
};

static const char *
skipsp(const char *s)
{
	while (*s == ' ' || *s == '\t')
		s++;
	return s;
}

/* a number or a character constant 'c' */
static int
cnum(const char **ps, int64_t *v)
{
	const char *s = skipsp(*ps);
	char *e;

	if (s[0] == '\'' && s[1] && s[2] == '\'') {
		*v = (unsigned char)s[1];
		*ps = s + 3;
		return 1;
	}
	*v = strtoll(s, &e, 0);
	if (e == s)
		return 0;
	*ps = e;
	return 1;
}

static int
word(const char **ps, char *w, size_t n)
{
	const char *s = skipsp(*ps);
	size_t k = 0;

	while (*s && *s != ' ' && *s != '\t' && *s != '\n' && k + 1 < n)
		w[k++] = *s++;
	w[k] = 0;
	*ps = s;
	return k > 0;
}

/* the function's name in a prototype: the identifier before '(' */
static int
proto_name(const char *p, const char *lp, char *name, size_t n)
{
	const char *e = lp, *b;

	while (e > p && (e[-1] == ' ' || e[-1] == '\t'))
		e--;
	b = e;
	while (b > p && (isalnum((unsigned char)b[-1]) || b[-1] == '_'))
		b--;
	if (b == e || (size_t)(e - b) >= n)
		return 0;
	memcpy(name, b, (size_t)(e - b));
	name[e - b] = 0;
	return 1;
}

/* the matching ')' of the '(' at p */
static const char *
close_paren(const char *p)
{
	int d = 0;

	for (; *p; p++) {
		if (*p == '(')
			d++;
		else if (*p == ')' && --d == 0)
			return p;
	}
	return NULL;
}

static int
cerr(struct mc_contract *c, int line, const char *fmt, const char *a)
{
	char m[200];

	snprintf(m, sizeof m, fmt, a);
	snprintf(c->err, sizeof c->err, "contract line %d: %s", line, m);
	return 0;
}

/*
 * The contract's lines:
 *   entry NAME
 *   input NAME LO HI                     an integer input
 *   input NAME str LMIN LMAX CLO CHI     a string (char * or argv[K])
 *   model PROTO = EXPR                   a pure function
 *   model PROTO { BODY }                 (the body may span lines,
 *                                        ending with a line "}")
 *   order PROTO [= EXPR]                 an ordering hole
 *   assume NAME ok                       a checked error never happens
 *   points N, steps N                    the domain's and a run's caps
 */
static int
contract_parse(struct mc_contract *c, const char *text)
{
	const char *p = text;
	int line = 0;

	memset(c, 0, sizeof *c);
	c->points = MC_POINTS;
	c->steps = MC_STEPS;
	sb_puts(&c->tail, "");
	while (p && *p) {
		const char *e = strchr(p, '\n'), *s;
		char ln[2048], w[64];
		size_t n = e ? (size_t)(e - p) : strlen(p);
		line++;
		if (n >= sizeof ln)
			return cerr(c, line, "line too long%s", "");
		memcpy(ln, p, n);
		ln[n] = 0;
		p = e ? e + 1 : NULL;
		if (strchr(ln, '#') && !strstr(ln, "'#'"))
			*strchr(ln, '#') = 0;
		s = ln;
		if (!word(&s, w, sizeof w))
			continue;
		if (!strcmp(w, "entry")) {
			if (c->nent == MC_MAXENT || !word(&s, c->ent[c->nent],
			    sizeof c->ent[0]))
				return cerr(c, line, "entry NAME%s", "");
			c->nent++;
		} else if (!strcmp(w, "input")) {
			struct mc_input *in = &c->in[c->nin];
			char t[16];
			const char *s2;
			if (c->nin == MC_MAXIN)
				return cerr(c, line, "too many inputs%s", "");
			memset(in, 0, sizeof *in);
			in->argv = -1;
			if (!word(&s, in->name, sizeof in->name))
				return cerr(c, line, "input NAME ...%s", "");
			if (!strncmp(in->name, "argv[", 5))
				in->argv = atoi(in->name + 5);
			s2 = s;
			if (word(&s2, t, sizeof t) && (!strcmp(t, "float") ||
			    !strcmp(t, "double"))) {
				char *e1, *e2;
				s = s2;
				in->kind = MI_FLT;
				in->flo = strtod(s, &e1);
				in->fhi = strtod(e1, &e2);
				if (e1 == s || e2 == e1 || !(in->fhi >= in->flo))
					return cerr(c, line, "input NAME float LO HI%s", "");
				if (in->argv >= 0)
					return cerr(c, line, "argv[K] is a string%s", "");
			} else if ((s2 = s, word(&s2, t, sizeof t)) &&
			    !strcmp(t, "str")) {
				int64_t a, b, x, y;
				s = s2;
				if (!cnum(&s, &a) || !cnum(&s, &b) || !cnum(&s, &x) ||
				    !cnum(&s, &y) || a < 0 || b < a || b > 64 ||
				    x < 1 || y < x || y > 255)
					return cerr(c, line, "input NAME str LMIN LMAX "
					    "CLO CHI (lengths 0..64, characters "
					    "1..255)%s", "");
				in->kind = MI_STR;
				in->lo = a;
				in->hi = b;
				in->clo = (int)x;
				in->chi = (int)y;
			} else {
				if (!cnum(&s, &in->lo) || !cnum(&s, &in->hi) ||
				    in->hi < in->lo)
					return cerr(c, line, "input NAME LO HI%s", "");
				if (in->argv >= 0)
					return cerr(c, line, "argv[K] is a string: "
					    "input argv[K] str ...%s", "");
				in->kind = MI_INT;
			}
			c->nin++;
		} else if (!strcmp(w, "model") || !strcmp(w, "order")) {
			struct mc_fn *f = &c->fn[c->nfn];
			const char *lp = strchr(s, '('), *rp, *q;
			int order = w[0] == 'o';
			if (c->nfn == MC_MAXFN)
				return cerr(c, line, "too many functions%s", "");
			memset(f, 0, sizeof *f);
			f->line = line;
			if (!lp || !(rp = close_paren(lp)) ||
			    !proto_name(s, lp, f->name, sizeof f->name))
				return cerr(c, line, "%s PROTO ...: a C prototype "
				    "(int f(int x))", w);
			f->kind = order ? MF_ORDER : MF_MODEL;
			q = skipsp(rp + 1);
			if (order) {
				/* the result's model: a static function of its
				 * own, ucas_hole_NAME */
				if (*q == '=') {
					f->result = 1;
					sb_printf(&c->tail, "static %.*sucas_hole_%s%.*s "
					    "{ return (%s); }\n", (int)(lp - s -
					    strlen(f->name)), s, f->name,
					    (int)(rp - lp + 1), lp, q + 1);
				} else if (*q)
					return cerr(c, line, "order PROTO [= EXPR]%s",
					    "");
			} else if (*q == '=')
				sb_printf(&c->tail, "%.*s { return (%s); }\n",
				    (int)(rp - s + 1), s, q + 1);
			else if (*q == '{') {
				sb_printf(&c->tail, "%.*s %s\n", (int)(rp - s + 1),
				    s, q);
				/* a body on the following lines, to a "}" line */
				if (!strchr(q, '}'))
					while (p && *p) {
						const char *ls = p, *e2 = strchr(p, '\n');
						size_t n2 = e2 ? (size_t)(e2 - p) : strlen(p);
						line++;
						sb_printf(&c->tail, "%.*s\n", (int)n2, ls);
						p = e2 ? e2 + 1 : NULL;
						if (*skipsp(ls) == '}')
							break;
					}
			} else
				return cerr(c, line, "model PROTO = EXPR, or model "
				    "PROTO { BODY }%s", "");
			c->nfn++;
		} else if (!strcmp(w, "assume")) {
			char nm[32], ok[8];
			if (!word(&s, nm, sizeof nm) || !word(&s, ok, sizeof ok) ||
			    strcmp(ok, "ok") || c->nok == 16)
				return cerr(c, line, "assume NAME ok%s", "");
			snprintf(c->ok[c->nok++], sizeof c->ok[0], "%s", nm);
		} else if (!strcmp(w, "points") || !strcmp(w, "steps")) {
			int64_t v;
			if (!cnum(&s, &v) || v < 1)
				return cerr(c, line, "%s N", w);
			if (w[0] == 'p')
				c->points = (long)v;
			else
				c->steps = (long)v;
		} else
			return cerr(c, line, "unknown directive '%s' (entry, input, "
			    "model, order, assume, points, steps)", w);
	}
	return 1;
}

static const struct mc_fn *
contract_fn(const struct mc_contract *c, const char *name)
{
	int k;

	for (k = 0; k < c->nfn; k++)
		if (!strcmp(c->fn[k].name, name))
			return &c->fn[k];
	return NULL;
}

static int
contract_ok(const struct mc_contract *c, const char *name)
{
	int k;

	for (k = 0; k < c->nok; k++)
		if (!strcmp(c->ok[k], name))
			return 1;
	return 0;
}

/* ================================================================
 * The interpreter: C99 on LP64 x86-64, every UB a stop
 * ================================================================ */

enum { MO_DEAD, MO_VAR, MO_HEAP, MO_STR, MO_FUNC, MO_TMP, MO_FILE };
struct mobj {
	uint32_t off, size;
	uint8_t kind, ro, opaque;
	uint32_t sym;		/* MO_FUNC: the function; MO_VAR: the variable */
	char what[48];		/* opaque: what it is */
	uint32_t site;		/* MO_HEAP: its allocation site + 1 (OB) */
	uint32_t frame;		/* the frame it was allocated in */
	uint64_t va;		/* its address for the caches: statics, the
				 * heap (malloc's header between objects) and
				 * a stack that frames reuse, apart */
};

/*
 * Observations for the architecture rewrites (cf_arch.inc): what each
 * allocation site's objects do, and what each function of the file is
 * called with and touches, over every run.
 */
#define OB_SITES 64
#define OB_FNS 64
static struct mc_ob {
	int on;
	uint32_t nsite;
	uint32_t site[OB_SITES];	/* the call node */
	uint64_t size[OB_SITES];
	uint8_t varsize[OB_SITES], outlives[OB_SITES], resized[OB_SITES],
	    calloc_[OB_SITES], multi[OB_SITES];
	long count[OB_SITES];
	uint32_t nfree;
	uint32_t freen[OB_SITES * 2], freesite[OB_SITES * 2];
	uint8_t freebad[OB_SITES * 2];
	int nfn;
	uint32_t fsym[OB_FNS];
	uint8_t impure[OB_FNS], nonint[OB_FNS];
	int na[OB_FNS];
	int64_t lo[OB_FNS][4], hi[OB_FNS][4];
	long calls[OB_FNS];
	int nstk;
	int stk[64];
	uint32_t floor[64];
	/* call sites: the value each returned, per frame */
	uint32_t ncs;
	uint32_t csn[256], csframe[256];
	uint64_t csval[256];
	uint8_t csvaries[256], csagain[256];
	/* functions of one string: the strings they were called with */
	uint8_t sfn[OB_FNS], spos[OB_FNS];
	int slmin[OB_FNS], slmax[OB_FNS], scmin[OB_FNS], scmax[OB_FNS];
	/* struct fields (by their field index): accesses, the integers
	 * stored, and how often two fields of one object are accessed
	 * within OB_WIN accesses of each other (affinity: Chilimbi,
	 * Davidson, Larus, PLDI 1999) */
	uint32_t nfld;
	uint32_t fld[256];
	long facc[256];
	uint8_t fset[256], fnonint[256];
	int64_t fmin[256], fmax[256];
	uint32_t aff[256][256];
	uint32_t fobj[256];	/* the global whose object it was in + 1 */
	uint8_t fmixed[256];	/* in other objects too (or not a global) */
	uint64_t fsites[256];	/* the malloc sites of its heap objects */
	uint64_t rbase[8];
	int rslot[8], rpos;
	/* arrays: the range of the integers stored in each */
	uint32_t nar;
	uint32_t asym[64];
	int64_t amin[64], amax[64];
} OB;
struct mv {
	uint64_t u;
	double d;
};

/* how a run ended */
enum { RUN_OK, RUN_UB, RUN_NOERR, RUN_REFUSE, RUN_LIMIT };
enum { EV_OUT, EV_HOLE, EV_END };
#define END_RET 0
#define END_EXIT 1
#define END_ABORT 2

static struct {
	/* per unit */
	struct cf_unit *u;
	const struct mc_contract *c;
	const struct cf_target *t;
	int wrapv;
	uint32_t *dty;		/* per AST node: the type, arrays decayed */
	uint32_t *par;		/* per AST node: its parent */
	uint32_t *strix;	/* per AST node: CA_STR's string + 1 */
	struct sbuf strb;	/* the decoded strings */
	uint32_t *stroff, *strlen_;
	uint32_t nstr;
	uint32_t contract_file;	/* the "<contract>" file's index, or ~0 */
	int errno_read;		/* the program reads errno */
	uint32_t sym_errno, sym_stdout, sym_stderr;
	/* per run */
	struct mobj *o;
	uint32_t no, ocap;
	uint8_t *heap, *ini;
	size_t nh, hcap;
	uint32_t *gobj;		/* per symbol: its object (globals) */
	uint32_t *gtouch;
	uint32_t ngt, gtcap;
	uint32_t *sobj;		/* per string: its object this run */
	uint32_t *lsym, *lobj;	/* locals of the frames */
	uint32_t nl, lcap, fbase;
	int depth;
	uint32_t seek;		/* a label or case being jumped to */
	uint32_t gotolab;
	struct mv ret;
	long steps, maxsteps;
	double cost;
	int inpure;		/* inside a model */
	uint32_t pure_floor;
	char purefn[64];
	const int64_t *ival;	/* this run's input values */
	uint32_t file_out, file_err;
	/* the trace: appended to the table's arrays */
	uint32_t ev0;
	int status;
	char why[300];
	uint32_t why_line;
	jmp_buf jb;
	/* the inputs bound this run: argc, argv */
	int argc_bound;
	/* the static region: string literals and const globals, built
	 * once per unit (as a loader would) and shared by the runs */
	int nocost, static_ok;
	uint32_t nstatic_o, nstatic_gt;
	size_t nstatic_h;
	uint32_t frame, nframe;	/* the current frame's id, ids given */
	uint64_t vstatic, vheap, vstack, vstatic0;
	uint64_t vslab[48];
	uint32_t *chk;		/* per call node: the line its allocation's
				 * result is checked at (an error expected) */
	/* vector units: per for statement the lanes a compiler would run
	 * it in (1: scalar), and the scale of the loop being run */
	uint8_t *vlanes;
	double vscale;
	/* per access node of such a loop: 1 unit stride, 2..8 a strided
	 * (interleaved) access, 255 a gather or scatter */
	uint8_t *vacc;
} M;

/* the trace table, over all runs */
static struct mc_ev {
	uint8_t *kind, *fd;
	uint32_t *name, *v0, *nv;
	uint32_t n, cap;
} EV;
static struct mc_va {
	uint8_t *isb;
	int64_t *iv;
	uint32_t *boff, *blen;
	uint32_t n, cap;
} VA;
static struct mc_by {
	uint8_t *p;
	size_t n, cap;
} BY;

#define AM (M.u->A)
#define SM (M.u->S)

static void mstop(int status, uint32_t at, const char *fmt, ...)
#ifdef __GNUC__
    __attribute__((noreturn))
#endif
    ;

static void
mstop(int status, uint32_t at, const char *fmt, ...)
{
	va_list ap;

	va_start(ap, fmt);
	vsnprintf(M.why, sizeof M.why, fmt, ap);
	va_end(ap);
	M.status = status;
	M.why_line = at && at < AM.n ? M.u->tk.line[AM.t0[at]] : 0;
	longjmp(M.jb, 1);
}

static void
step(void)
{
	if (++M.steps > M.maxsteps)
		mstop(RUN_LIMIT, 0, "still running after %ld steps", M.maxsteps);
}

static void
by_put(const void *p, size_t n)
{
	if (BY.n + n > BY.cap) {
		BY.cap = BY.cap ? BY.cap * 2 : 1 << 16;
		while (BY.n + n > BY.cap)
			BY.cap *= 2;
		BY.p = xrealloc(BY.p, BY.cap);
	}
	memcpy(BY.p + BY.n, p, n);
	BY.n += n;
}

static uint32_t
va_new(int isb, int64_t iv, const void *b, uint32_t n)
{
	uint32_t i;

	if (VA.n == VA.cap) {
		VA.cap = newcap(VA.cap, VA.n + 1);
		VA.isb = xrealloc(VA.isb, VA.cap);
		VA.iv = xrealloc(VA.iv, VA.cap * sizeof *VA.iv);
		VA.boff = xrealloc(VA.boff, VA.cap * sizeof *VA.boff);
		VA.blen = xrealloc(VA.blen, VA.cap * sizeof *VA.blen);
	}
	i = VA.n++;
	VA.isb[i] = (uint8_t)isb;
	VA.iv[i] = iv;
	VA.boff[i] = (uint32_t)BY.n;
	VA.blen[i] = n;
	if (isb)
		by_put(b, n);
	return i;
}

static uint32_t
ev_new(int kind, int fd, uint32_t name)
{
	uint32_t i;

	if (EV.n - M.ev0 >= MC_MAXEV)
		mstop(RUN_REFUSE, 0, "more than %d output events in one run",
		    MC_MAXEV);
	if (EV.n == EV.cap) {
		EV.cap = newcap(EV.cap, EV.n + 1);
		EV.kind = xrealloc(EV.kind, EV.cap);
		EV.fd = xrealloc(EV.fd, EV.cap);
		EV.name = xrealloc(EV.name, EV.cap * sizeof *EV.name);
		EV.v0 = xrealloc(EV.v0, EV.cap * sizeof *EV.v0);
		EV.nv = xrealloc(EV.nv, EV.cap * sizeof *EV.nv);
	}
	i = EV.n++;
	EV.kind[i] = (uint8_t)kind;
	EV.fd[i] = (uint8_t)fd;
	EV.name[i] = name;
	EV.v0[i] = VA.n;
	EV.nv[i] = 0;
	return i;
}

/* bytes written to stream fd (1 stdout, 2 stderr), merged with the
 * previous event when it wrote to the same stream */
static void
emit_out(int fd, const void *p, size_t n)
{
	if (M.inpure)
		mstop(RUN_REFUSE, 0, "the model %s writes output (models must "
		    "be pure)", M.purefn);
	if (n == 0)
		return;
	{
		int k;
		for (k = 0; k < OB.nstk; k++)
			OB.impure[OB.stk[k]] = 1;
	}
	if (EV.n > M.ev0 && EV.kind[EV.n - 1] == EV_OUT &&
	    EV.fd[EV.n - 1] == fd) {
		uint32_t v = EV.v0[EV.n - 1];
		if (VA.boff[v] + VA.blen[v] == BY.n) {
			by_put(p, n);
			VA.blen[v] += (uint32_t)n;
			return;
		}
	}
	ev_new(EV_OUT, fd, 0);
	va_new(1, 0, p, (uint32_t)n);
	EV.nv[EV.n - 1] = 1;
}

/* ---- types ---- */

enum { TC_VOID, TC_INT, TC_FLT, TC_DBL, TC_PTR, TC_AGG, TC_FUNC, TC_BAD };

static int
tcls(uint32_t t)
{
	switch (CT.kind[t]) {
	case CT_VOID: return TC_VOID;
	case CT_FLOAT: return TC_FLT;
	case CT_DOUBLE: return TC_DBL;
	case CT_PTR: return TC_PTR;
	case CT_ARRAY: case CT_STRUCT: case CT_UNION: return TC_AGG;
	case CT_FUNC: return TC_FUNC;
	case CT_LDOUBLE: case CT_VEC: case CT_COMPLEX: return TC_BAD;
	case CT_SBITINT: case CT_UBITINT:	/* __int128 is not run */
		return CT.size[t] > 8 ? TC_BAD : TC_INT;
	default: return TC_INT;
	}
}

static uint64_t
norm(uint64_t u, uint32_t t)
{
	unsigned sz = CT.size[t], bits;
	uint64_t m;

	if (CT.kind[t] == CT_BOOL)
		return u != 0;
	if (sz >= 8 || sz == 0)
		return u;
	bits = sz * 8;
	m = (1ULL << bits) - 1;
	u &= m;
	if (ct_is_signed(t) && ((u >> (bits - 1)) & 1))
		u |= ~m;
	return u;
}

static struct mv
mvi(uint64_t u)
{
	struct mv v;

	v.u = u;
	v.d = 0;
	return v;
}

static struct mv
mvd(double d)
{
	struct mv v;

	v.u = 0;
	v.d = d;
	return v;
}

static const char *
tname(uint32_t t)
{
	static char b[4][80];
	static int k;
	struct sbuf s = {0};

	k = (k + 1) & 3;
	ct_str(&s, t, "");
	snprintf(b[k], sizeof b[k], "%s", s.p ? s.p : "?");
	free(s.p);
	return b[k];
}

static struct mv
conv(struct mv v, uint32_t from, uint32_t to, uint32_t at)
{
	int cf = tcls(from), ct = tcls(to);

	if (ct == TC_VOID || ct == TC_AGG)
		return v;
	if (cf == TC_BAD || ct == TC_BAD)
		mstop(RUN_REFUSE, at, "a value of type %s (not modelled)",
		    tname(cf == TC_BAD ? from : to));
	if (CT.kind[to] == CT_BOOL)
		return mvi(cf == TC_FLT || cf == TC_DBL ? v.d != 0 : v.u != 0);
	switch (ct) {
	case TC_INT:
		if (cf == TC_INT)
			return mvi(norm(v.u, to));
		if (cf == TC_FLT || cf == TC_DBL) {
			double d = trunc(v.d);
			unsigned bits = CT.size[to] * 8;
			if (ct_is_signed(to)) {
				double lo = -ldexp(1, (int)bits - 1),
				    hi = ldexp(1, (int)bits - 1);
				if (!(d >= lo && d < hi))
					mstop(RUN_UB, at, "a floating value out of "
					    "range of %s (C11 6.3.1.4)", tname(to));
				return mvi(norm((uint64_t)(int64_t)d, to));
			}
			if (!(d > -1.0 && d < ldexp(1, (int)bits)))
				mstop(RUN_UB, at, "a floating value out of range of "
				    "%s (C11 6.3.1.4)", tname(to));
			return mvi(norm((uint64_t)d, to));
		}
		if (cf == TC_PTR)
			mstop(RUN_REFUSE, at, "a pointer converted to an integer "
			    "(addresses are not modelled)%s", "");
		break;
	case TC_FLT:
	case TC_DBL: {
		double d;
		if (cf == TC_INT)
			d = ct_is_signed(from) ? (double)(int64_t)v.u : (double)v.u;
		else if (cf == TC_FLT || cf == TC_DBL)
			d = v.d;
		else
			mstop(RUN_REFUSE, at, "a pointer converted to a float%s", "");
		if (ct == TC_FLT) {
			if (cf == TC_INT) {
				/* one rounding, from the integer */
				float f = ct_is_signed(from) ? (float)(int64_t)v.u :
				    (float)v.u;
				return mvd(f);
			}
			return mvd((float)d);
		}
		if (cf == TC_INT && !ct_is_signed(from))
			return mvd((double)v.u);
		return mvd(d);
	}
	case TC_PTR:
		if (cf == TC_PTR || cf == TC_FUNC)
			return v;
		if (cf == TC_INT && v.u == 0)
			return mvi(0);
		if (cf == TC_INT)
			mstop(RUN_REFUSE, at, "an integer converted to a pointer%s",
			    "");
		break;
	}
	return v;
}

/* ---- memory ---- */

static uint32_t
obj_new(uint32_t size, int kind)
{
	uint32_t i;
	size_t need = (size + 7) & ~(size_t)7;

	if (M.no == M.ocap) {
		M.ocap = newcap(M.ocap, M.no + 1);
		M.o = xrealloc(M.o, M.ocap * sizeof *M.o);
	}
	if (M.no >= (1u << 24))
		mstop(RUN_REFUSE, 0, "more than 2^24 objects%s", "");
	if (M.nh + need > M.hcap) {
		size_t c = M.hcap ? M.hcap * 2 : 1 << 16;
		while (M.nh + need > c)
			c *= 2;
		if (c > ((size_t)1 << 31))
			mstop(RUN_REFUSE, 0, "more than 2 GB of memory%s", "");
		M.heap = xrealloc(M.heap, c);
		M.ini = xrealloc(M.ini, c);
		M.hcap = c;
	}
	i = M.no++;
	memset(&M.o[i], 0, sizeof M.o[i]);
	M.o[i].off = (uint32_t)M.nh;
	M.o[i].size = size;
	M.o[i].kind = (uint8_t)kind;
	M.o[i].va = M.vstatic;
	M.vstatic += (size + 15) & ~(uint64_t)15;
	memset(M.heap + M.nh, 0, need);
	memset(M.ini + M.nh, 0, need);
	M.nh += need;
	return i;
}

#define ADDR(o, off) (((uint64_t)(o) << 32) | (uint32_t)(off))
#define AOBJ(a) ((uint32_t)((a) >> 32))
#define AOFF(a) ((uint32_t)(a))

/* n bytes at a: the object's memory; wr 1 write, 0 read (initialised
 * bytes only), 2 read whatever is there (copies of aggregates) */
static uint8_t *
mem_at(uint64_t a, uint32_t n, int wr, uint32_t at)
{
	uint32_t ob = AOBJ(a), off = AOFF(a), k;
	struct mobj *o;

	if (a == 0)
		mstop(RUN_UB, at, "a null pointer dereferenced%s", "");
	if (ob == 0 || ob >= M.no)
		mstop(RUN_UB, at, "an invalid pointer dereferenced%s", "");
	o = &M.o[ob];
	if (o->kind == MO_DEAD)
		mstop(RUN_UB, at, "an object used after its lifetime ended%s",
		    "");
	if (o->kind == MO_FUNC || o->kind == MO_FILE)
		mstop(RUN_UB, at, "a function or FILE dereferenced%s", "");
	if (o->opaque)
		mstop(RUN_REFUSE, at, "reads %s, which has no bound in the "
		    "contract (the whitelist: add an input line)", o->what);
	if ((uint64_t)off + n > o->size)
		mstop(RUN_UB, at, "an access out of bounds (offset %u of an "
		    "object of %u bytes)", off, o->size);
	if (OB.nstk) {
		int k;
		for (k = 0; k < OB.nstk; k++)
			if ((wr == 1 && ob < OB.floor[k]) || (wr != 1 &&
			    o->kind == MO_VAR && !o->ro && SM.kind[o->sym] == CS_GLOBAL &&
			    M.gobj[o->sym] == ob))
				OB.impure[OB.stk[k]] = 1;
	}
	if (wr == 1) {
		if (o->ro)
			mstop(RUN_UB, at, "a write to a string literal or const "
			    "object%s", "");
		if (M.inpure && ob < M.pure_floor)
			mstop(RUN_REFUSE, at, "the model %s writes memory it does not "
			    "own (models must be pure)", M.purefn);
		memset(M.ini + o->off + off, 1, n);
	} else if (wr == 0)
		for (k = 0; k < n; k++)
			if (!M.ini[o->off + off + k])
				mstop(RUN_UB, at, "reads uninitialised memory%s", "");
	return M.heap + o->off + off;
}

static uint64_t
ptr_add(uint64_t a, int64_t d, uint32_t at)
{
	uint32_t ob = AOBJ(a);
	int64_t off = (int64_t)AOFF(a) + d;

	if (a == 0) {
		if (d == 0)
			return 0;
		mstop(RUN_UB, at, "arithmetic on a null pointer%s", "");
	}
	if (ob >= M.no || M.o[ob].kind == MO_DEAD)
		mstop(RUN_UB, at, "arithmetic on an invalid pointer%s", "");
	if (M.o[ob].kind == MO_FUNC || M.o[ob].kind == MO_FILE)
		mstop(RUN_UB, at, "arithmetic on a function pointer%s", "");
	if (M.o[ob].opaque)
		mstop(RUN_REFUSE, at, "uses %s, which has no bound in the "
		    "contract", M.o[ob].what);
	if (off < 0 || off > (int64_t)M.o[ob].size)
		mstop(RUN_UB, at, "a pointer out of its object (C11 6.5.6p8)%s",
		    "");
	return ADDR(ob, off);
}

static struct mv
mload(uint64_t a, uint32_t t, uint32_t at)
{
	int c = tcls(t);
	uint8_t *p;
	uint64_t u = 0;

	if (c == TC_BAD)
		mstop(RUN_REFUSE, at, "a value of type %s (not modelled)",
		    tname(t));
	p = mem_at(a, CT.size[t], 0, at);
	if (c == TC_FLT) {
		float f;
		memcpy(&f, p, 4);
		return mvd(f);
	}
	if (c == TC_DBL) {
		double d;
		memcpy(&d, p, 8);
		return mvd(d);
	}
	memcpy(&u, p, CT.size[t]);
	if (c == TC_INT)
		u = norm(u, t);
	if (CT.kind[t] == CT_BOOL && u > 1)
		mstop(RUN_UB, at, "a _Bool holding neither 0 nor 1%s", "");
	return mvi(u);
}

static void
mstore(uint64_t a, uint32_t t, struct mv v, uint32_t at)
{
	int c = tcls(t);
	uint8_t *p;

	if (c == TC_BAD)
		mstop(RUN_REFUSE, at, "a value of type %s (not modelled)",
		    tname(t));
	p = mem_at(a, CT.size[t], 1, at);
	if (OB.on && c == TC_INT) {
		uint32_t ob = AOBJ(a), sy = M.o[ob].sym, k;
		if (M.o[ob].kind == MO_VAR && CT.kind[SM.ty[sy]] == CT_ARRAY) {
			int64_t x = (int64_t)norm(v.u, t);
			for (k = 0; k < OB.nar && OB.asym[k] != sy; k++)
				;
			if (k == OB.nar && k < 64) {
				OB.asym[k] = sy;
				OB.amin[k] = OB.amax[k] = x;
				OB.nar++;
			}
			if (k < OB.nar) {
				OB.amin[k] = x < OB.amin[k] ? x : OB.amin[k];
				OB.amax[k] = x > OB.amax[k] ? x : OB.amax[k];
			}
		}
	}
	if (c == TC_FLT) {
		float f = (float)v.d;
		memcpy(p, &f, 4);
	} else if (c == TC_DBL)
		memcpy(p, &v.d, 8);
	else
		memcpy(p, &v.u, CT.size[t]);
}

/* aggregates: n bytes from s to d, initialisation state with them */
static void
mcopy(uint64_t d, uint64_t s, uint32_t n, uint32_t at)
{
	uint8_t *ps, *pd;
	uint32_t so, dof;

	if (n == 0)
		return;
	(void)mem_at(s, n, 2, at);
	(void)mem_at(d, n, 1, at);
	so = M.o[AOBJ(s)].off + AOFF(s);
	dof = M.o[AOBJ(d)].off + AOFF(d);
	ps = M.heap + so;
	pd = M.heap + dof;
	memmove(pd, ps, n);
	memmove(M.ini + dof, M.ini + so, n);
}

/* ---- strings of the unit ---- */

static void
decode_str(uint32_t n, struct sbuf *b)
{
	uint32_t t;

	for (t = AM.t0[n]; t <= AM.t1[n] && t < M.u->tk.n; t++) {
		size_t len;
		const char *s, *e;
		if (M.u->tk.kind[t] != CK_STR)
			continue;
		s = cf_tok_text(M.u, t, &len);
		e = s + len;
		while (s < e && *s != '"')
			s++;
		s++;
		e--;	/* the closing quote */
		while (s < e) {
			int c = (unsigned char)*s++;
			if (c == '\\' && s < e) {
				c = (unsigned char)*s++;
				switch (c) {
				case 'n': c = 10; break;
				case 't': c = 9; break;
				case 'r': c = 13; break;
				case 'a': c = 7; break;
				case 'b': c = 8; break;
				case 'f': c = 12; break;
				case 'v': c = 11; break;
				case 'x': {
					int v = 0;
					while (s < e && isxdigit((unsigned char)*s)) {
						v = v * 16 + (isdigit((unsigned char)*s) ?
						    *s - '0' : tolower((unsigned char)*s) -
						    'a' + 10);
						s++;
					}
					c = v & 255;
					break;
				}
				default:
					if (c >= '0' && c <= '7') {
						int v = c - '0', k = 1;
						while (k < 3 && s < e && *s >= '0' && *s <= '7')
							v = v * 8 + (*s++ - '0'), k++;
						c = v & 255;
					}
				}
			}
			sb_putc(b, c);
		}
	}
}

static uint32_t
str_obj(uint32_t n)
{
	uint32_t i = M.strix[n] - 1, ob;

	if (M.sobj[i])
		return M.sobj[i];
	ob = obj_new(M.strlen_[i] + 1, MO_STR);
	memcpy(M.heap + M.o[ob].off, M.strb.p + M.stroff[i], M.strlen_[i]);
	memset(M.ini + M.o[ob].off, 1, M.strlen_[i] + 1);
	M.o[ob].ro = 1;
	M.sobj[i] = ob;
	return ob;
}

/* ---- variables ---- */

static struct mv eval(uint32_t n);
static uint64_t addr(uint32_t n);
static void init_obj(uint64_t a, uint32_t ty, uint32_t in, uint32_t at);

static const struct mc_input *
input_named(const char *name, int *ix)
{
	int k;

	for (k = 0; k < M.c->nin; k++)
		if (!strcmp(M.c->in[k].name, name)) {
			if (ix)
				*ix = k;
			return &M.c->in[k];
		}
	return NULL;
}

static uint32_t
func_obj(uint32_t s)
{
	if (M.gobj[s])
		return M.gobj[s];
	M.gobj[s] = obj_new(0, MO_FUNC);
	M.o[M.gobj[s]].sym = s;
	if (M.ngt == M.gtcap) {
		M.gtcap = newcap(M.gtcap, M.ngt + 1);
		M.gtouch = xrealloc(M.gtouch, M.gtcap * sizeof *M.gtouch);
	}
	M.gtouch[M.ngt++] = s;
	return M.gobj[s];
}

static int entry_is_main;

/* const objects: arrays of const elements too */
static int
is_const_ty(uint32_t t)
{
	while (CT.kind[t] == CT_ARRAY)
		t = CT.base[t];
	return (CT.qual[t] & CQ_CONST) != 0;
}

static uint32_t
global_obj(uint32_t s, uint32_t at)
{
	uint32_t ty = SM.ty[s], ob, d = SM.decl[s];
	const char *name = sym_str(SM.name[s]);
	const struct mc_input *in;
	int ix;

	if (M.gobj[s])
		return M.gobj[s];
	if (tcls(ty) == TC_BAD)
		mstop(RUN_REFUSE, at, "the global %s has a type not modelled",
		    name);
	ob = obj_new(CT.size[ty], MO_VAR);
	M.o[ob].sym = s;
	M.gobj[s] = ob;
	if (M.ngt == M.gtcap) {
		M.gtcap = newcap(M.gtcap, M.ngt + 1);
		M.gtouch = xrealloc(M.gtouch, M.gtcap * sizeof *M.gtouch);
	}
	M.gtouch[M.ngt++] = s;
	if (s == M.sym_stdout || s == M.sym_stderr) {
		uint64_t f = ADDR(s == M.sym_stdout ? M.file_out : M.file_err, 0);
		memcpy(M.heap + M.o[ob].off, &f, 8);
		memset(M.ini + M.o[ob].off, 1, 8);
		return ob;
	}
	if (s == M.sym_errno) {
		memset(M.ini + M.o[ob].off, 1, CT.size[ty]);
		return ob;
	}
	if ((in = input_named(name, &ix)) != NULL && in->kind == MI_INT &&
	    tcls(ty) == TC_INT) {
		struct mv v = mvi((uint64_t)M.ival[ix]);
		mstore(ADDR(ob, 0), ty, v, at);
		return ob;
	}
	if (in && in->kind == MI_FLT && (tcls(ty) == TC_FLT ||
	    tcls(ty) == TC_DBL)) {
		double d;
		memcpy(&d, &M.ival[ix], sizeof d);
		mstore(ADDR(ob, 0), ty, conv(mvd(d), ct_basic(CT_DOUBLE), ty, at),
		    at);
		return ob;
	}
	/* an extern object with no definition, or (for an entry other
	 * than main) any global that is not const: its value is whatever
	 * the rest of the program left there */
	if ((SM.stclass[s] == 'e' && (d == 0 || AM.a[d] == 0)) ||
	    (!entry_is_main && !is_const_ty(ty))) {
		M.o[ob].opaque = 1;
		snprintf(M.o[ob].what, sizeof M.o[ob].what, "the global %s",
		    name);
		return ob;
	}
	memset(M.ini + M.o[ob].off, 1, CT.size[ty]);	/* static: zero */
	if (d && AM.kind[d] == CA_DECL && AM.a[d])
		init_obj(ADDR(ob, 0), ty, AM.a[d], d);
	if (is_const_ty(ty))
		M.o[ob].ro = 1;
	return ob;
}

static uint32_t
local_obj(uint32_t s)
{
	uint32_t k, ob;

	for (k = M.nl; k > M.fbase; k--)
		if (M.lsym[k - 1] == s)
			return M.lobj[k - 1];
	ob = obj_new(CT.size[SM.ty[s]], MO_VAR);
	M.o[ob].sym = s;
	M.vstatic -= (CT.size[SM.ty[s]] + 15) & ~(uint64_t)15;
	M.o[ob].va = M.vstack;
	M.vstack += (CT.size[SM.ty[s]] + 7) & ~(uint64_t)7;
	if (M.nl == M.lcap) {
		M.lcap = newcap(M.lcap, M.nl + 1);
		M.lsym = xrealloc(M.lsym, M.lcap * sizeof *M.lsym);
		M.lobj = xrealloc(M.lobj, M.lcap * sizeof *M.lobj);
	}
	M.lsym[M.nl] = s;
	M.lobj[M.nl] = ob;
	M.nl++;
	return ob;
}

static uint32_t
var_obj(uint32_t s, uint32_t at)
{
	if (SM.kind[s] == CS_GLOBAL)
		return global_obj(s, at);
	if (SM.kind[s] == CS_FUNC)
		return func_obj(s);
	return local_obj(s);
}

/* the cost meter: the target's per-operation numbers (cf_target) */
#define COST(x) (M.nocost ? 0 : (M.cost += (x) * M.vscale))
/* simple ALU work at a third of the target's number: a core issues
 * three or four of them a cycle (J. L. Hennessy, D. A. Patterson,
 * ch. 3); memory and branch misses keep their latencies */
#define C_ALU (M.t->c_alu / 3.0)
/*
 * The memory side and the branches, simulated (a model, not a
 * measurement): an L1 data cache of 32 KB (8 ways) and an L2 of 1 MB
 * (16 ways), 64-byte lines, LRU; an access that hits L1 costs the
 * target's load, an L2 hit 14 cycles, a miss of both 40 (an L3 hit:
 * typical figures, U. Drepper, "What every programmer should know about
 * memory", 2007; J. L. Hennessy, D. A. Patterson, "Computer
 * Architecture: A Quantitative Approach", ch. 2), an L3 of 8 MB at 40
 * and memory at 200 (as the code below says).  Each conditional
 * branch has a 2-bit saturating counter (J. E. Smith, "A study of
 * branch prediction strategies", ISCA 1981), each switch the last
 * target it went to; a wrong guess costs the target's branch miss.
 * The state is cold at the start of each run of main (a process) and
 * warm across the runs of any other entry (a function called again and
 * again, its inputs in a scrambled order).
 */
#define MC_L1S 64
#define MC_L1W 8
#define MC_L2S 1024
#define MC_L2W 16
#define MC_L3S 8192
#define MC_L3W 16
#define MC_BP 4096
/* a level: tags with the generation they were filled in (a reset is a
 * new generation, not a memset) */
struct mc_level {
	uint64_t *tag;
	uint32_t *age, *gen;
	uint32_t sets, ways;
};
static struct {
	struct mc_level l[3];
	uint32_t tick, g;
	uint8_t bp[MC_BP];
	uint32_t bt[MC_BP], bpg[MC_BP];
	long hits[4];
	long bmiss;
	int init;
} UA;

static void
uarch_reset(void)
{
	static const uint32_t sets[3] = {MC_L1S, MC_L2S, MC_L3S},
	    ways[3] = {MC_L1W, MC_L2W, MC_L3W};
	int k;

	if (!UA.init) {
		for (k = 0; k < 3; k++) {
			size_t n = (size_t)sets[k] * ways[k];
			UA.l[k].tag = xcalloc(n, sizeof *UA.l[k].tag);
			UA.l[k].age = xcalloc(n, sizeof *UA.l[k].age);
			UA.l[k].gen = xcalloc(n, sizeof *UA.l[k].gen);
			UA.l[k].sets = sets[k];
			UA.l[k].ways = ways[k];
		}
		UA.init = 1;
	}
	UA.g++;			/* every line and counter invalid */
	UA.tick = 0;
	memset(UA.hits, 0, sizeof UA.hits);
	UA.bmiss = 0;
}

/* line in level k: 1 a hit; else filled (LRU) and 0 */
static int
level_access(int k, uint64_t line, int fill)
{
	struct mc_level *L = &UA.l[k];
	uint32_t set = (uint32_t)(line % L->sets), w, v = 0;
	size_t b = (size_t)set * L->ways;

	for (w = 0; w < L->ways; w++)
		if (L->gen[b + w] == UA.g && L->tag[b + w] == line) {
			L->age[b + w] = UA.tick;
			return 1;
		}
	if (!fill)
		return 0;
	for (w = 0; w < L->ways; w++) {
		if (L->gen[b + w] != UA.g) {
			v = w;
			break;
		}
		if (L->age[b + w] < L->age[b + v])
			v = w;
	}
	L->tag[b + v] = line;
	L->gen[b + v] = UA.g;
	L->age[b + v] = UA.tick;
	return 0;
}

/* one line: 0 L1, 1 L2, 2 L3, 3 memory; filled on the way, the next
 * line prefetched into L2 on an L2 miss (a next-line prefetcher: A. J.
 * Smith, "Cache memories", ACM Computing Surveys 14(3), 1982) */
static int
cache_line(uint64_t line)
{
	int r;

	UA.tick++;
	if (level_access(0, line, 1))
		return 0;
	if (level_access(1, line, 1))
		return 1;
	r = level_access(2, line, 1) ? 2 : 3;
	(void)level_access(1, line + 1, 1);
	(void)level_access(2, line + 1, 1);
	return r;
}

static double
mem_cost(uint64_t a, uint32_t n)
{
	uint32_t ob = AOBJ(a);
	uint64_t lin, l0, l1;
	double c = 0;

	if (ob == 0 || ob >= M.no)
		return 0;
	lin = M.o[ob].va + AOFF(a);
	l0 = lin / 64;
	l1 = (lin + (n ? n : 1) - 1) / 64;
	for (; l0 <= l1; l0++) {
		int r = cache_line(l0);
		UA.hits[r]++;
		/* a vector load serves its lanes' elements at once */
		c += r == 0 ? M.t->c_load * M.vscale : r == 1 ? 14 : r == 2 ? 40 :
		    200;
	}
	return c;
}

/* a conditional branch at node n went (taken) */
static double
branch_cost(uint32_t n, int taken)
{
	uint32_t i = n % MC_BP;
	int guess;

	if (UA.bpg[i] != UA.g) {
		UA.bpg[i] = UA.g;
		UA.bp[i] = 1;	/* weakly not taken */
		UA.bt[i] = 0;
	}
	guess = UA.bp[i] >= 2;
	if (taken && UA.bp[i] < 3)
		UA.bp[i]++;
	else if (!taken && UA.bp[i] > 0)
		UA.bp[i]--;
	if (guess != taken) {
		UA.bmiss++;
		return C_ALU + M.t->c_branch_miss;
	}
	return C_ALU;
}

static double
switch_cost(uint32_t n, uint32_t target)
{
	uint32_t i = n % MC_BP;
	double c = 2 * C_ALU;

	if (UA.bpg[i] != UA.g) {
		UA.bpg[i] = UA.g;
		UA.bt[i] = 0;
	}
	if (UA.bt[i] != target) {
		UA.bmiss++;
		c += M.t->c_branch_miss;
	}
	UA.bt[i] = target;
	return c;
}

/* memory: not scaled (mem_cost scales the hits itself) */
#define MEMC(a, n) (M.nocost ? 0 : (M.cost += mem_cost((a), (n))))

/* an access of node in a vectorised loop: a strided one moves its
 * stride's data per element and is shuffled; a gather or scatter is
 * an access per element (a few cycles each, no vector saving) */
static void
vmem(uint32_t node, uint64_t a, uint32_t size)
{
	uint8_t c = M.vscale < 1 && M.vacc && node < AM.n ? M.vacc[node] : 0;

	if (M.nocost)
		return;
	if (c >= 2 && c <= 8) {
		double vs = M.vscale;
		M.vscale = vs * c > 1 ? 1 : vs * c;
		M.cost += mem_cost(a, size);
		M.vscale = vs;
		COST(C_ALU * c);	/* the shuffles */
		return;
	}
	if (c == 255) {
		double vs = M.vscale;
		M.vscale = 1;
		M.cost += mem_cost(a, size) + 1;	/* a lane of vpgather */
		M.vscale = vs;
		return;
	}
	M.cost += mem_cost(a, size);
}

/* memory reached through a pointer, an array or a global (locals are
 * registers) */
static int
mem_access(uint32_t n)
{
	int k = AM.kind[n];

	if (k == CA_INDEX || k == CA_DEREF || k == CA_ARROW)
		return 1;
	if (k == CA_MEMBER)
		return mem_access(AM.a[n]);
	if (k == CA_ID)
		return SM.kind[AM.iv[n]] == CS_GLOBAL ||
		    SM.addr_taken[AM.iv[n]];
	return 0;
}

/* ---- arithmetic ---- */

static int
is_cmp(int op)
{
	return op == '<' || op == '>' || op == CO_LE || op == CO_GE ||
	    op == CO_EQ || op == CO_NE;
}

static int64_t
ptr_cmp(int op, uint64_t a, uint64_t b, uint32_t at)
{
	if (op == CO_EQ)
		return a == b;
	if (op == CO_NE)
		return a != b;
	if (AOBJ(a) != AOBJ(b) || a == 0)
		mstop(RUN_UB, at, "pointers into different objects compared "
		    "(C11 6.5.8p5)%s", "");
	switch (op) {
	case '<': return AOFF(a) < AOFF(b);
	case '>': return AOFF(a) > AOFF(b);
	case CO_LE: return AOFF(a) <= AOFF(b);
	default: return AOFF(a) >= AOFF(b);
	}
}

static uint32_t
elem_size(uint32_t pt)
{
	uint32_t b = CT.base[pt];

	if (CT.kind[b] == CT_VOID)
		return 1;	/* GNU C: void * arithmetic in bytes */
	if (CT.kind[b] == CT_FUNC || !CT.complete[b])
		mstop(RUN_REFUSE, 0, "arithmetic on a pointer to an incomplete "
		    "type%s", "");
	return CT.size[b];
}

/*
 * a op b, with a of type ta and b of type tb (as evaluated), the
 * result of type rt (the operator's type: the usual arithmetic
 * conversions, the promoted left operand of a shift, int for a
 * comparison)
 */
static struct mv
arith(int op, struct mv a, uint32_t ta, struct mv b, uint32_t tb,
    uint32_t rt, uint32_t at)
{
	int ca = tcls(ta), cb = tcls(tb);
	uint32_t ct;

	if (ca == TC_FUNC)
		ca = TC_PTR;
	if (cb == TC_FUNC)
		cb = TC_PTR;
	/* pointers */
	if (ca == TC_PTR || cb == TC_PTR) {
		COST(C_ALU);
		if (is_cmp(op)) {
			if (ca != TC_PTR)
				a = conv(a, ta, tb, at);
			if (cb != TC_PTR)
				b = conv(b, tb, ta, at);
			return mvi((uint64_t)ptr_cmp(op, a.u, b.u, at));
		}
		if (op == '-' && ca == TC_PTR && cb == TC_PTR) {
			uint32_t es = elem_size(ta);
			if (AOBJ(a.u) != AOBJ(b.u) || a.u == 0)
				mstop(RUN_UB, at, "pointers into different objects "
				    "subtracted (C11 6.5.6p9)%s", "");
			return mvi((uint64_t)(((int64_t)AOFF(a.u) -
			    (int64_t)AOFF(b.u)) / (int64_t)es));
		}
		if (op == '+' || op == '-') {
			uint32_t pt = ca == TC_PTR ? ta : tb;
			struct mv p = ca == TC_PTR ? a : b, i = ca == TC_PTR ? b : a;
			uint32_t it = ca == TC_PTR ? tb : ta;
			int64_t k = ct_is_signed(it) ? (int64_t)i.u : (int64_t)i.u;
			if (op == '-')
				k = -k;
			return mvi(ptr_add(p.u, k * (int64_t)elem_size(pt), at));
		}
		mstop(RUN_REFUSE, at, "an operation on pointers not modelled%s", "");
	}
	if (is_cmp(op))
		ct = ct_usual(ta, tb);
	else
		ct = rt;
	if (op == CO_SHL || op == CO_SHR) {
		uint32_t lt = ct_promote(ta), st = ct_promote(tb);
		int64_t sh;
		unsigned w = CT.size[lt] * 8;
		a = conv(a, ta, lt, at);
		b = conv(b, tb, st, at);
		sh = ct_is_signed(st) ? (int64_t)b.u : (int64_t)(b.u > 1000 ? 1000 :
		    b.u);
		COST(C_ALU);
		if (sh < 0 || sh >= (int64_t)w)
			mstop(RUN_UB, at, "a shift by %lld (C11 6.5.7p3)",
			    (long long)sh);
		if (op == CO_SHR) {
			if (ct_is_signed(lt))
				return mvi(norm((uint64_t)((int64_t)a.u >> sh), lt));
			return mvi(norm(a.u >> sh, lt));
		}
		if (ct_is_signed(lt) && !M.wrapv) {
			int64_t x = (int64_t)a.u;
			__int128 r = (__int128)x * ((__int128)1 << sh);
			if (x < 0)
				mstop(RUN_UB, at, "a left shift of a negative value "
				    "(C11 6.5.7p4)%s", "");
			if (r >= ((__int128)1 << (w - 1)))
				mstop(RUN_UB, at, "a left shift that overflows "
				    "(C11 6.5.7p4)%s", "");
		}
		return mvi(norm(a.u << sh, lt));
	}
	a = conv(a, ta, ct, at);
	b = conv(b, tb, ct, at);
	if (tcls(ct) == TC_FLT || tcls(ct) == TC_DBL) {
		int fl = tcls(ct) == TC_FLT;
		double x = a.d, y = b.d, r;
		COST(op == '/' ? 4 * M.t->c_mul : M.t->c_mul);
		switch (op) {
		case '+': r = x + y; break;
		case '-': r = x - y; break;
		case '*': r = x * y; break;
		case '/': r = x / y; break;
		case '<': return mvi(x < y);
		case '>': return mvi(x > y);
		case CO_LE: return mvi(x <= y);
		case CO_GE: return mvi(x >= y);
		case CO_EQ: return mvi(x == y);
		case CO_NE: return mvi(x != y);
		default:
			mstop(RUN_REFUSE, at, "a float operation not modelled%s", "");
		}
		return mvd(fl ? (double)(float)r : r);
	}
	{
		int sg = ct_is_signed(ct);
		unsigned w = CT.size[ct] * 8;
		int64_t x = (int64_t)a.u, y = (int64_t)b.u;
		__int128 r = 0, lo = -((__int128)1 << (w - 1)),
		    hi = ((__int128)1 << (w - 1)) - 1;
		uint64_t u;
		switch (op) {
		case '*':
			COST(M.t->c_mul);
			break;
		case '/': case '%':
			COST(w > 32 ? M.t->c_div64 : M.t->c_div32);
			break;
		default:
			COST(C_ALU);
		}
		if (is_cmp(op)) {
			int c;
			if (sg)
				c = op == '<' ? x < y : op == '>' ? x > y : op == CO_LE ?
				    x <= y : op == CO_GE ? x >= y : op == CO_EQ ? x == y :
				    x != y;
			else
				c = op == '<' ? a.u < b.u : op == '>' ? a.u > b.u :
				    op == CO_LE ? a.u <= b.u : op == CO_GE ? a.u >= b.u :
				    op == CO_EQ ? a.u == b.u : a.u != b.u;
			return mvi((uint64_t)c);
		}
		if ((op == '/' || op == '%') && b.u == 0)
			mstop(RUN_UB, at, "a division by zero (C11 6.5.5p5)%s", "");
		if (sg) {
			switch (op) {
			case '+': r = (__int128)x + y; break;
			case '-': r = (__int128)x - y; break;
			case '*': r = (__int128)x * y; break;
			case '/':
			case '%':
				if (y == -1 && x == (int64_t)lo)
					mstop(RUN_UB, at, "INT_MIN / -1 (C11 6.5.5p6)%s",
					    "");
				r = op == '/' ? x / y : x % y;
				break;
			case '&': r = x & y; break;
			case '|': r = x | y; break;
			case '^': r = x ^ y; break;
			default:
				mstop(RUN_REFUSE, at, "an operator not modelled%s", "");
			}
			if ((r < lo || r > hi) && !M.wrapv)
				mstop(RUN_UB, at, "a signed overflow in %s (C11 6.5p5)",
				    tname(ct));
			return mvi(norm((uint64_t)r, ct));
		}
		switch (op) {
		case '+': u = a.u + b.u; break;
		case '-': u = a.u - b.u; break;
		case '*': u = a.u * b.u; break;
		case '/': u = a.u / b.u; break;
		case '%': u = a.u % b.u; break;
		case '&': u = a.u & b.u; break;
		case '|': u = a.u | b.u; break;
		case '^': u = a.u ^ b.u; break;
		default:
			mstop(RUN_REFUSE, at, "an operator not modelled%s", "");
		}
		return mvi(norm(u, ct));
	}
}

static int
truthv(struct mv v, uint32_t t)
{
	int c = tcls(t);

	return c == TC_FLT || c == TC_DBL ? v.d != 0 : v.u != 0;
}

static int
truth(uint32_t n)
{
	struct mv v = eval(n);
	int t = truthv(v, M.dty[n]);

	COST(branch_cost(n, t));
	return t;
}

/* ---- lvalues ---- */

static uint32_t
strip_icast(uint32_t n)
{
	while (AM.kind[n] == CA_CAST && AM.iv[n] == 1)
		n = AM.a[n];
	return n;
}

static uint64_t
addr(uint32_t n)
{
	switch (AM.kind[n]) {
	case CA_ID: {
		uint32_t s = (uint32_t)AM.iv[n];
		return ADDR(var_obj(s, n), 0);
	}
	case CA_INDEX: {
		struct mv p = eval(AM.a[n]), i = eval(AM.b[n]);
		uint32_t pt = M.dty[AM.a[n]], it = M.dty[AM.b[n]];
		int64_t k = (int64_t)i.u;
		if (tcls(pt) != TC_PTR)
			mstop(RUN_REFUSE, n, "a subscript not modelled%s", "");
		if (!ct_is_signed(it) && i.u > (uint64_t)INT64_MAX)
			mstop(RUN_UB, n, "a subscript out of bounds%s", "");
		COST(C_ALU * 0.5);
		return ptr_add(p.u, k * (int64_t)elem_size(pt), n);
	}
	case CA_DEREF: {
		struct mv p = eval(AM.a[n]);
		return p.u;
	}
	case CA_MEMBER:
		return addr(AM.a[n]) + CT.foff[AM.iv[n]];
	case CA_ARROW: {
		struct mv p = eval(AM.a[n]);
		if (p.u == 0)
			mstop(RUN_UB, n, "-> on a null pointer%s", "");
		return ptr_add(p.u, CT.foff[AM.iv[n]], n);
	}
	case CA_STR:
		return ADDR(str_obj(n), 0);
	case CA_COMPOUND: {
		uint32_t ty = AM.ty[n], ob = obj_new(CT.size[ty], MO_TMP);
		memset(M.ini + M.o[ob].off, 1, CT.size[ty]);
		init_obj(ADDR(ob, 0), ty, AM.a[n], n);
		return ADDR(ob, 0);
	}
	case CA_CAST:
		if (AM.iv[n] == 1)
			return addr(AM.a[n]);
		break;
	}
	mstop(RUN_REFUSE, n, "an lvalue of this kind is not modelled%s", "");
	return 0;
}

/* the value of an lvalue expression of type t at a */
/* a struct field accessed at a (stored: v, an integer when isint) */
static void
ob_field(uint64_t a, uint32_t f, int store, int isint, int64_t v)
{
	uint32_t k, base;
	int j;

	if (!OB.on || M.inpure)
		return;
	for (k = 0; k < OB.nfld && OB.fld[k] != f; k++)
		;
	if (k == OB.nfld) {
		if (k == 256)
			return;
		OB.fld[k] = f;
		OB.nfld++;
	}
	OB.facc[k]++;
	{
		uint32_t ob = AOBJ(a), sy = 0;
		if (ob && ob < M.no && M.o[ob].kind == MO_VAR &&
		    SM.kind[M.o[ob].sym] == CS_GLOBAL && M.gobj[M.o[ob].sym] == ob)
			sy = M.o[ob].sym + 1;
		if (!sy && ob && ob < M.no && M.o[ob].kind == MO_HEAP &&
		    M.o[ob].site && M.o[ob].site <= 64)
			OB.fsites[k] |= 1ULL << (M.o[ob].site - 1);
		else if (!sy)
			OB.fmixed[k] = 1;
		else if (!OB.fobj[k])
			OB.fobj[k] = sy;
		else if (OB.fobj[k] != sy)
			OB.fmixed[k] = 1;
	}
	if (store) {
		if (!isint)
			OB.fnonint[k] = 1;
		else if (!OB.fset[k]) {
			OB.fset[k] = 1;
			OB.fmin[k] = OB.fmax[k] = v;
		} else {
			OB.fmin[k] = v < OB.fmin[k] ? v : OB.fmin[k];
			OB.fmax[k] = v > OB.fmax[k] ? v : OB.fmax[k];
		}
	}
	base = (uint32_t)0;
	(void)base;
	a -= CT.foff[f];
	for (j = 0; j < 8; j++)
		if (OB.rbase[j] == a && OB.rslot[j] != (int)k && OB.rslot[j] >= 0)
			OB.aff[OB.rslot[j]][k]++, OB.aff[k][OB.rslot[j]]++;
	OB.rbase[OB.rpos] = a;
	OB.rslot[OB.rpos] = (int)k;
	OB.rpos = (OB.rpos + 1) & 7;
}

/* bit-fields: the unit of the field's type at a; the bits, as GCC and
 * clang read them (a plain int bit-field is signed) */
static int
is_bf(uint32_t n)
{
	return (AM.kind[n] == CA_MEMBER || AM.kind[n] == CA_ARROW) &&
	    CT.fbits && CT.fbits[AM.iv[n]];
}

static struct mv
bf_load(uint64_t a, uint32_t f, uint32_t at)
{
	uint32_t t = ct_unqual(CT.fty[f]), w = CT.fbits[f], b = CT.fbit[f];
	uint64_t u = 0, v;
	uint8_t *p = mem_at(a, CT.size[t], 2, at);

	memcpy(&u, p, CT.size[t]);
	v = (u >> b) & (w >= 64 ? ~0ULL : (1ULL << w) - 1);
	if (ct_is_signed(t) && w < 64 && ((v >> (w - 1)) & 1))
		v |= ~((1ULL << w) - 1);
	COST(2 * C_ALU);
	return mvi(norm(v, t));
}

static void
bf_store(uint64_t a, uint32_t f, struct mv v, uint32_t at)
{
	uint32_t t = ct_unqual(CT.fty[f]), w = CT.fbits[f], b = CT.fbit[f];
	uint64_t u = 0, m = (w >= 64 ? ~0ULL : (1ULL << w) - 1) << b;
	uint8_t *p = mem_at(a, CT.size[t], 2, at);

	memcpy(&u, p, CT.size[t]);
	u = (u & ~m) | ((v.u << b) & m);
	p = mem_at(a, CT.size[t], 1, at);
	memcpy(p, &u, CT.size[t]);
	COST(4 * C_ALU);
}

static struct mv
rvalue_at(uint64_t a, uint32_t n)
{
	uint32_t t = AM.ty[n];
	int c = tcls(t);

	if (is_bf(n)) {
		if (mem_access(n))
			MEMC(a, CT.size[ct_unqual(CT.fty[AM.iv[n]])]);
		ob_field(a, (uint32_t)AM.iv[n], 0, 0, 0);
		return bf_load(a, (uint32_t)AM.iv[n], n);
	}
	if (OB.on && (AM.kind[n] == CA_MEMBER || AM.kind[n] == CA_ARROW))
		ob_field(a, (uint32_t)AM.iv[n], 0, 0, 0);

	if (c == TC_AGG) {
		if (CT.kind[t] == CT_ARRAY)
			return mvi(a);	/* decays */
		return mvi(a);		/* aggregates by address */
	}
	if (c == TC_FUNC)
		return mvi(a);
	if (mem_access(n))
		vmem(n, a, CT.size[t]);
	return mload(a, t, n);
}

static void
store_to(uint64_t a, uint32_t lt, struct mv v, uint32_t vt, uint32_t at)
{
	if (tcls(lt) == TC_AGG)
		mcopy(a, v.u, CT.size[lt], at);
	else
		mstore(a, lt, conv(v, vt, lt, at), at);
}

/* ---- initializers ---- */

static void
init_obj(uint64_t a, uint32_t ty, uint32_t in, uint32_t at)
{
	uint32_t k, n;

	if (in == 0)
		return;
	if (AM.kind[in] == CA_INIT) {
		n = AM.b[in];
		if (CT.kind[ty] == CT_ARRAY) {
			uint32_t et = CT.base[ty], es = CT.size[et];
			if (CT.count[ty] >= 0 && n > CT.count[ty])
				n = (uint32_t)CT.count[ty];
			for (k = 0; k < n; k++) {
				uint32_t e = AM.lst[AM.a[in] + k];
				if (AM.d[e])
					mstop(RUN_REFUSE, at, "a designated initializer%s",
					    "");
				init_obj(a + (uint64_t)k * es, et, e, at);
			}
			return;
		}
		if (CT.kind[ty] == CT_STRUCT || CT.kind[ty] == CT_UNION) {
			uint32_t st = ct_unqual(ty), nf = CT.nf[st];
			if (CT.kind[ty] == CT_UNION && nf > 1)
				nf = 1;
			for (k = 0; k < n && k < nf; k++) {
				uint32_t e = AM.lst[AM.a[in] + k], f = CT.fst[st] + k;
				if (AM.d[e])
					mstop(RUN_REFUSE, at, "a designated initializer%s",
					    "");
				if (CT.fbits && CT.fbits[f]) {
					struct mv v = eval(e);
					bf_store(a + CT.foff[f], f, conv(v, M.dty[e],
					    ct_unqual(CT.fty[f]), at), at);
					ob_field(a + CT.foff[f], f, 1, 1, (int64_t)bf_load(a +
					    CT.foff[f], f, at).u);
				} else {
					init_obj(a + CT.foff[f], CT.fty[f], e, at);
					if (OB.on && tcls(CT.fty[f]) == TC_INT &&
					    AM.kind[e] != CA_INIT)
						ob_field(a + CT.foff[f], f, 1, 1, (int64_t)mload(a +
						    CT.foff[f], ct_unqual(CT.fty[f]), at).u);
					else if (OB.on)
						ob_field(a + CT.foff[f], f, 1, 0, 0);
				}
			}
			return;
		}
		if (n >= 1)
			init_obj(a, ty, AM.lst[AM.a[in]], at);
		return;
	}
	if (AM.kind[in] == CA_STR && CT.kind[ty] == CT_ARRAY) {
		uint32_t i = M.strix[in] - 1, len = M.strlen_[i] + 1;
		uint8_t *p;
		if (CT.count[ty] >= 0 && len > CT.count[ty])
			len = (uint32_t)CT.count[ty];
		p = mem_at(a, len, 1, at);
		memcpy(p, M.strb.p + M.stroff[i], len);
		if (len > M.strlen_[i])
			p[M.strlen_[i]] = 0;
		return;
	}
	{
		struct mv v = eval(in);
		store_to(a, ty, v, M.dty[in], at);
	}
}

/* ---- calls ---- */

static struct mv call(uint32_t n);
static int exec(uint32_t n);

static struct mv
incdec(uint32_t n)
{
	int k = AM.kind[n], inc = k == CA_POSTINC || k == CA_PREINC,
	    post = k == CA_POSTINC || k == CA_POSTDEC;
	uint32_t lv = AM.a[n], lt = ct_unqual(AM.ty[lv]);
	uint64_t a = addr(lv);
	struct mv old, nw;

	if (mem_access(lv))
		vmem(lv, a, CT.size[lt]);
	if (is_bf(lv)) {
		uint32_t f = (uint32_t)AM.iv[lv], it = ct_basic(CT_INT),
		    rt = ct_usual(ct_promote(lt), it);
		old = bf_load(a, f, n);
		nw = conv(arith(inc ? '+' : '-', old, lt, mvi(1), it, rt, n), rt, lt,
		    n);
		bf_store(a, f, nw, n);
		nw = bf_load(a, f, n);
		ob_field(a, f, 1, 1, (int64_t)nw.u);
		return post ? old : nw;
	}
	old = mload(a, lt, n);
	if (tcls(lt) == TC_PTR)
		nw = mvi(ptr_add(old.u, (inc ? 1 : -1) * (int64_t)elem_size(lt), n));
	else {
		uint32_t it = ct_basic(CT_INT);
		uint32_t rt = tcls(lt) == TC_INT ? ct_usual(ct_promote(lt), it) : lt;
		nw = arith(inc ? '+' : '-', old, lt, mvi(1), it, rt, n);
		nw = conv(nw, rt, lt, n);
	}
	mstore(a, lt, nw, n);
	if (OB.on && (AM.kind[lv] == CA_MEMBER || AM.kind[lv] == CA_ARROW))
		ob_field(a, (uint32_t)AM.iv[lv], 1, tcls(lt) == TC_INT,
		    (int64_t)nw.u);
	return post ? old : nw;
}

static struct mv
assign(uint32_t n)
{
	int op = (int)AM.iv[n];
	uint32_t lv = AM.a[n], rv = AM.b[n], lt = ct_unqual(AM.ty[lv]);
	uint64_t a = addr(lv);
	struct mv r, v;

	if (is_bf(lv)) {
		uint32_t f = (uint32_t)AM.iv[lv];
		r = eval(rv);
		if (mem_access(lv))
			MEMC(a, CT.size[lt]);
		if (op == '=')
			v = conv(r, M.dty[rv], lt, n);
		else {
			struct mv old = bf_load(a, f, n);
			uint32_t rt = op == CO_SHL || op == CO_SHR ? ct_promote(lt) :
			    ct_usual(ct_promote(lt), M.dty[rv]);
			v = conv(arith(op, old, lt, r, M.dty[rv], rt, n), rt, lt, n);
		}
		bf_store(a, f, v, n);
		ob_field(a, f, 1, 1, (int64_t)bf_load(a, f, n).u);
		return bf_load(a, f, n);
	}
	if (op == '=') {
		r = eval(rv);
		if (mem_access(lv))
			vmem(lv, a, CT.size[lt]);
		store_to(a, lt, r, M.dty[rv], n);
		if (OB.on && (AM.kind[lv] == CA_MEMBER || AM.kind[lv] == CA_ARROW))
			ob_field(a, (uint32_t)AM.iv[lv], 1, tcls(lt) == TC_INT,
			    tcls(lt) == TC_INT ? (int64_t)conv(r, M.dty[rv], lt, n).u : 0);
		return tcls(lt) == TC_AGG ? mvi(a) : conv(r, M.dty[rv], lt, n);
	}
	{
		uint32_t rt;
		struct mv old;
		r = eval(rv);
		if (mem_access(lv))
			vmem(lv, a, CT.size[lt]), vmem(lv, a, CT.size[lt]);
		old = mload(a, lt, n);
		if (tcls(lt) == TC_PTR)
			rt = lt;
		else if (op == CO_SHL || op == CO_SHR)
			rt = ct_promote(lt);
		else
			rt = ct_usual(lt, M.dty[rv]);
		v = arith(op, old, lt, r, M.dty[rv], rt, n);
		v = conv(v, tcls(lt) == TC_PTR ? lt : rt, lt, n);
		mstore(a, lt, v, n);
		if (OB.on && (AM.kind[lv] == CA_MEMBER || AM.kind[lv] == CA_ARROW))
			ob_field(a, (uint32_t)AM.iv[lv], 1, tcls(lt) == TC_INT,
			    (int64_t)v.u);
		return v;
	}
}

static struct mv
eval(uint32_t n)
{
	uint32_t ty = M.dty[n];

	step();
	switch (AM.kind[n]) {
	case CA_NUM:
	case CA_CHARLIT:
		return mvi(norm((uint64_t)AM.iv[n], ty));
	case CA_FNUM:
		return mvd(AM.fv[n]);
	case CA_STR:
		return mvi(ADDR(str_obj(n), 0));
	case CA_ID: {
		uint32_t s = (uint32_t)AM.iv[n];
		if (SM.kind[s] == CS_FUNC)
			return mvi(ADDR(func_obj(s), 0));
		return rvalue_at(ADDR(var_obj(s, n), 0), n);
	}
	case CA_INDEX:
	case CA_DEREF:
	case CA_MEMBER:
	case CA_ARROW:
		if (AM.kind[n] == CA_DEREF && tcls(AM.ty[n]) == TC_FUNC)
			return eval(AM.a[n]);
		return rvalue_at(addr(n), n);
	case CA_CALL:
		return call(n);
	case CA_POSTINC: case CA_POSTDEC: case CA_PREINC: case CA_PREDEC:
		return incdec(n);
	case CA_ADDR: {
		uint32_t a = AM.a[n];
		if (AM.kind[a] == CA_ID && SM.kind[AM.iv[a]] == CS_FUNC)
			return mvi(ADDR(func_obj((uint32_t)AM.iv[a]), 0));
		if (AM.kind[a] == CA_DEREF)
			return eval(AM.a[a]);
		if (is_bf(a))
			mstop(RUN_UB, n, "the address of a bit-field (C11 6.5.3.2p1)%s",
			    "");
		return mvi(addr(a));
	}
	case CA_PLUS:
		return conv(eval(AM.a[n]), M.dty[AM.a[n]], ty, n);
	case CA_NEG: {
		struct mv v = conv(eval(AM.a[n]), M.dty[AM.a[n]], ty, n);
		return arith('-', tcls(ty) == TC_INT ? mvi(0) : mvd(0.0), ty, v,
		    ty, ty, n);
	}
	case CA_BNOT: {
		struct mv v = conv(eval(AM.a[n]), M.dty[AM.a[n]], ty, n);
		COST(C_ALU);
		return mvi(norm(~v.u, ty));
	}
	case CA_LNOT:
		COST(C_ALU);
		return mvi(!truthv(eval(AM.a[n]), M.dty[AM.a[n]]));
	case CA_CAST: {
		struct mv v = eval(AM.a[n]);
		if (tcls(ty) != tcls(M.dty[AM.a[n]]) || CT.size[ty] !=
		    CT.size[M.dty[AM.a[n]]])
			COST(C_ALU * 0.5);
		return conv(v, M.dty[AM.a[n]], ty, n);
	}
	case CA_BIN: {
		struct mv a = eval(AM.a[n]), b = eval(AM.b[n]);
		return arith((int)AM.iv[n], a, M.dty[AM.a[n]], b, M.dty[AM.b[n]],
		    ty, n);
	}
	case CA_LAND:
		if (!truth(AM.a[n]))
			return mvi(0);
		return mvi((uint64_t)truth(AM.b[n]));
	case CA_LOR:
		if (truth(AM.a[n]))
			return mvi(1);
		return mvi((uint64_t)truth(AM.b[n]));
	case CA_COND: {
		uint32_t k = truth(AM.a[n]) ? AM.b[n] : AM.c[n];
		struct mv v = eval(k);
		if (tcls(ty) == TC_VOID || tcls(ty) == TC_AGG)
			return v;
		return conv(v, M.dty[k], ty, n);
	}
	case CA_ASSIGN:
		return assign(n);
	case CA_COMMA:
		(void)eval(AM.a[n]);
		return eval(AM.b[n]);
	case CA_COMPOUND:
		return rvalue_at(addr(n), n);
	}
	mstop(RUN_REFUSE, n, "an expression of this kind is not modelled%s", "");
	return mvi(0);
}

/* ---- statements ---- */

enum { S_NORM, S_BRK, S_CONT, S_RET, S_GOTO };

static uint32_t cur_fn;

static void
decl_exec(uint32_t n)
{
	uint32_t s = (uint32_t)AM.iv[n], ty = SM.ty[s], ob;

	if (SM.kind[s] != CS_LOCAL || CT.kind[ty] == CT_FUNC)
		return;		/* statics are initialised once, at first use */
	if (tcls(ty) == TC_BAD || (CT.kind[ty] == CT_ARRAY && CT.count[ty] < 0))
		mstop(RUN_REFUSE, n, "a local of a type not modelled (%s)",
		    tname(ty));
	ob = local_obj(s);
	/* a fresh lifetime each time the declaration is reached */
	memset(M.ini + M.o[ob].off, 0, M.o[ob].size);
	if (AM.a[n]) {
		if (tcls(ty) == TC_AGG)
			memset(M.ini + M.o[ob].off, 1, M.o[ob].size),
			    memset(M.heap + M.o[ob].off, 0, M.o[ob].size);
		init_obj(ADDR(ob, 0), ty, AM.a[n], n);
	}
}

static uint32_t
find_label(uint32_t n, uint32_t lab)
{
	uint32_t k, r;

	if (n == 0)
		return 0;
	switch (AM.kind[n]) {
	case CA_LABEL:
		if ((uint32_t)AM.iv[n] == lab)
			return n;
		return find_label(AM.a[n], lab);
	case CA_CASE: case CA_DEFAULT:
		return find_label(AM.a[n], lab);
	case CA_BLOCK:
		for (k = 0; k < AM.b[n]; k++)
			if ((r = find_label(AM.lst[AM.a[n] + k], lab)) != 0)
				return r;
		return 0;
	case CA_IF:
		if ((r = find_label(AM.b[n], lab)) != 0)
			return r;
		return find_label(AM.c[n], lab);
	case CA_WHILE: case CA_SWITCH:
		return find_label(AM.b[n], lab);
	case CA_DO:
		return find_label(AM.a[n], lab);
	case CA_FOR:
		return find_label(AM.d[n], lab);
	}
	return 0;
}

static int
loop_body(uint32_t body, int *r)
{
	*r = exec(body);
	if (*r == S_BRK) {
		*r = S_NORM;
		return 0;
	}
	if (*r == S_CONT)
		*r = S_NORM;
	return *r == S_NORM;
}

static int
exec(uint32_t n)
{
	int r;
	uint32_t k;

	if (n == 0)
		return S_NORM;
	step();
	switch (AM.kind[n]) {
	case CA_BLOCK:
		for (k = 0; k < AM.b[n]; k++)
			if ((r = exec(AM.lst[AM.a[n] + k])) != S_NORM)
				return r;
		return S_NORM;
	case CA_EXPR:
		if (!M.seek)
			(void)eval(AM.a[n]);
		return S_NORM;
	case CA_DECL:
		if (!M.seek)
			decl_exec(n);
		return S_NORM;
	case CA_IF:
		if (M.seek) {
			r = exec(AM.b[n]);
			if (!M.seek)
				return r;
			return exec(AM.c[n]);
		}
		return exec(truth(AM.a[n]) ? AM.b[n] : AM.c[n]);
	case CA_WHILE:
		for (;;) {
			if (!M.seek && !truth(AM.a[n]))
				return S_NORM;
			if (!loop_body(AM.b[n], &r))
				return r;
			if (M.seek)
				return S_NORM;
		}
	case CA_DO:
		for (;;) {
			if (!loop_body(AM.a[n], &r))
				return r;
			if (M.seek)
				return S_NORM;
			if (!truth(AM.b[n]))
				return S_NORM;
		}
	case CA_FOR: {
		double vs = M.vscale, c0 = M.cost;
		long iters = 0;
		int lanes = M.vlanes ? M.vlanes[n] : 0;
		if (!M.seek && AM.a[n])
			(void)exec(AM.a[n]);
		if (lanes > 1) {
			M.vscale = vs / lanes;
			COST(10 * lanes);	/* the setup and the reduction's end */
			c0 = M.cost;		/* the iterations' cost from here */
		}
		for (;;) {
			if (!M.seek && AM.b[n] && !truth(AM.b[n])) {
				/* the last iterations, short of a vector, run as
				 * scalars */
				if (lanes > 1 && iters > 0 && !M.nocost) {
					double per = (M.cost - c0) / iters;
					M.cost += per * (double)(iters % lanes) * (lanes - 1);
				}
				M.vscale = vs;
				return S_NORM;
			}
			iters++;
			if (!loop_body(AM.d[n], &r)) {
				M.vscale = vs;
				return r;
			}
			if (M.seek) {
				M.vscale = vs;
				return S_NORM;
			}
			if (AM.c[n])
				(void)eval(AM.c[n]);
		}
	}
	case CA_RETURN:
		if (M.seek)
			return S_NORM;
		if (AM.a[n]) {
			uint32_t rt = CT.base[SM.ty[AM.iv[cur_fn]]];
			struct mv v = eval(AM.a[n]);
			if (tcls(rt) == TC_AGG) {
				uint32_t ob = obj_new(CT.size[rt], MO_TMP);
				mcopy(ADDR(ob, 0), v.u, CT.size[rt], n);
				M.ret = mvi(ADDR(ob, 0));
			} else
				M.ret = conv(v, M.dty[AM.a[n]], rt, n);
		}
		return S_RET;
	case CA_BREAK:
		return M.seek ? S_NORM : S_BRK;
	case CA_CONTINUE:
		return M.seek ? S_NORM : S_CONT;
	case CA_GOTO:
		if (M.seek)
			return S_NORM;
		M.gotolab = (uint32_t)AM.iv[n];
		return S_GOTO;
	case CA_LABEL:
	case CA_CASE:
	case CA_DEFAULT:
		if (M.seek == n)
			M.seek = 0;
		return exec(AM.a[n]);
	case CA_SWITCH: {
		uint32_t dflt = 0, tgt;
		struct mv v;
		uint32_t vt = ct_promote(M.dty[AM.a[n]]);
		if (M.seek) {
			r = exec(AM.b[n]);
			return r == S_BRK ? S_NORM : r;
		}
		v = conv(eval(AM.a[n]), M.dty[AM.a[n]], vt, n);
		/* the cost once the target is known: below */
		/* a case constant converted to the promoted type (6.8.4.2p5) */
		tgt = 0;
		{
			/* scan the cases with the value converted */
			uint32_t st[256], ns = 0;
			st[ns++] = AM.b[n];
			while (ns && !tgt) {
				uint32_t x = st[--ns];
				switch (AM.kind[x]) {
				case CA_CASE:
					if (norm((uint64_t)AM.iv[x], vt) == v.u) {
						tgt = x;
						break;
					}
					if (ns < 256)
						st[ns++] = AM.a[x];
					break;
				case CA_DEFAULT:
					if (!dflt)
						dflt = x;
					/* fall through */
				case CA_LABEL:
					if (ns < 256)
						st[ns++] = AM.a[x];
					break;
				case CA_BLOCK:
					for (k = AM.b[x]; k > 0 && ns < 256; k--)
						st[ns++] = AM.lst[AM.a[x] + k - 1];
					break;
				case CA_IF:
					if (AM.c[x] && ns < 256)
						st[ns++] = AM.c[x];
					if (ns < 256)
						st[ns++] = AM.b[x];
					break;
				case CA_WHILE:
					if (ns < 256)
						st[ns++] = AM.b[x];
					break;
				case CA_DO:
					if (ns < 256)
						st[ns++] = AM.a[x];
					break;
				case CA_FOR:
					if (ns < 256)
						st[ns++] = AM.d[x];
					break;
				}
			}
		}
		if (!tgt)
			tgt = dflt;
		COST(switch_cost(n, tgt));
		if (!tgt)
			return S_NORM;
		M.seek = tgt;
		r = exec(AM.b[n]);
		M.seek = 0;
		return r == S_BRK ? S_NORM : r;
	}
	case CA_EMPTY:
	case CA_TYPEDEF:
		return S_NORM;
	}
	mstop(RUN_REFUSE, n, "a statement of this kind is not modelled%s", "");
	return S_NORM;
}

/* ---- the library: what C99 clause 7 says these functions do ---- */

struct bbuf {
	uint8_t *p;
	size_t n, cap;
};

static void
bb_put(struct bbuf *b, const void *p, size_t n)
{
	if (b->n + n + 1 > b->cap) {
		b->cap = b->cap ? b->cap * 2 : 256;
		while (b->n + n + 1 > b->cap)
			b->cap *= 2;
		b->p = xrealloc(b->p, b->cap);
	}
	memcpy(b->p + b->n, p, n);
	b->n += n;
	b->p[b->n] = 0;
}

/* the C string at a: its bytes (valid until the next allocation) */
static const uint8_t *
cstr(uint64_t a, uint32_t *len, uint32_t at)
{
	uint32_t ob = AOBJ(a), off = AOFF(a), k;
	const uint8_t *p;

	(void)mem_at(a, 0, 2, at);
	if (off >= M.o[ob].size)
		mstop(RUN_UB, at, "a string past the end of its object%s", "");
	p = M.heap + M.o[ob].off + off;
	for (k = 0; off + k < M.o[ob].size; k++) {
		if (!M.ini[M.o[ob].off + off + k])
			mstop(RUN_UB, at, "a string reads uninitialised memory%s", "");
		if (p[k] == 0) {
			*len = k;
			COST(1 + 0.25 * k);
			MEMC(a, k + 1);
			return p;
		}
	}
	mstop(RUN_UB, at, "a string with no terminating null in its object%s",
	    "");
	return NULL;
}

/* n initialised bytes at a */
static const uint8_t *
cbytes(uint64_t a, uint32_t n, uint32_t at)
{
	if (n == 0)
		return (const uint8_t *)"";
	MEMC(a, n);
	return mem_at(a, n, 0, at);
}

static void
mend(int how, int64_t v, int hasv)
{
	uint32_t e = ev_new(EV_END, how, 0);

	if (hasv) {
		va_new(0, v, NULL, 0);
		EV.nv[e] = 1;
	}
	M.status = RUN_OK;
	longjmp(M.jb, 1);
}

static int
file_fd(struct mv f, uint32_t at)
{
	if (AOBJ(f.u) == M.file_out && f.u)
		return 1;
	if (AOBJ(f.u) == M.file_err && f.u)
		return 2;
	mstop(RUN_REFUSE, at, "a stream other than stdout and stderr%s", "");
	return 0;
}

static int
is_charptr(uint32_t t)
{
	uint32_t b;

	if (tcls(t) != TC_PTR)
		return 0;
	b = CT.kind[CT.base[t]];
	return b == CT_CHAR || b == CT_SCHAR || b == CT_UCHAR;
}

/*
 * printf's conversions (C11 7.21.6.1), on the host's snprintf with the
 * same conversion specification and an argument of the type it
 * expects; %p and %n are refused (addresses are not modelled)
 */
static int
cformat(const uint8_t *f, uint32_t flen, struct mv *av, uint32_t *at_,
    int na, int k, struct bbuf *out, uint32_t n)
{
	uint32_t i = 0;
	int nconv = 0;

	while (i < flen) {
		char spec[32], buf[512];
		int sl = 0, len = 0, prec = -1, star = 0, r;
		uint8_t c;
		if (f[i] != '%') {
			uint32_t j = i;
			while (j < flen && f[j] != '%')
				j++;
			bb_put(out, f + i, j - i);
			i = j;
			continue;
		}
		spec[sl++] = '%';
		i++;
		if (i < flen && f[i] == '%') {
			bb_put(out, "%", 1);
			i++;
			continue;
		}
		while (i < flen && strchr("-+ #0", f[i]) && sl < 20)
			spec[sl++] = (char)f[i++];
		if (i < flen && f[i] == '*') {
			int64_t w;
			if (k >= na || tcls(at_[k]) != TC_INT || CT.size[at_[k]] != 4)
				mstop(RUN_UB, n, "printf: * needs an int argument%s", "");
			w = (int64_t)av[k++].u;
			sl += snprintf(spec + sl, sizeof spec - sl, "%d", (int)w);
			i++;
			star = 1;
		} else
			while (i < flen && isdigit(f[i]) && sl < 24)
				spec[sl++] = (char)f[i++];
		if (i < flen && f[i] == '.') {
			spec[sl++] = '.';
			i++;
			if (i < flen && f[i] == '*') {
				if (k >= na || tcls(at_[k]) != TC_INT ||
				    CT.size[at_[k]] != 4)
					mstop(RUN_UB, n, "printf: .* needs an int "
					    "argument%s", "");
				prec = (int)(int64_t)av[k++].u;
				sl += snprintf(spec + sl, sizeof spec - sl, "%d", prec);
				i++;
			} else {
				prec = 0;
				while (i < flen && isdigit(f[i]) && sl < 28) {
					prec = prec * 10 + (f[i] - '0');
					spec[sl++] = (char)f[i++];
				}
			}
		}
		(void)star;
		/* length: hh h l ll z j t (L refused) */
		if (i < flen && f[i] == 'h') {
			len = 1, i++;
			if (i < flen && f[i] == 'h')
				len = 0, i++;
			else
				len = 1;
			len = len ? 2 : 1;	/* 1 hh, 2 h */
		} else if (i < flen && f[i] == 'l') {
			len = 3, i++;
			if (i < flen && f[i] == 'l')
				len = 4, i++;
		} else if (i < flen && (f[i] == 'z' || f[i] == 'j' || f[i] == 't'))
			len = 3, i++;
		else if (i < flen && f[i] == 'L')
			mstop(RUN_REFUSE, n, "printf: long double%s", "");
		if (i >= flen)
			mstop(RUN_UB, n, "printf: an incomplete conversion%s", "");
		c = f[i++];
		nconv++;
		if (strchr("diuoxXc", c)) {
			int need = len >= 3 ? 8 : 4;
			uint64_t u;
			if (k >= na || tcls(at_[k]) != TC_INT ||
			    (int)CT.size[at_[k]] != need)
				mstop(RUN_UB, n, "printf: %%%c with an argument of "
				    "another type (C11 7.21.6.1p9)", c);
			u = av[k++].u;
			if (c == 'c') {
				spec[sl++] = 'c';
				spec[sl] = 0;
				r = snprintf(buf, sizeof buf, spec, (int)(unsigned char)u);
			} else {
				if (len >= 3)
					spec[sl++] = 'l';
				spec[sl++] = (char)c;
				spec[sl] = 0;
				if (len == 1)
					u = (c == 'd' || c == 'i') ? (uint64_t)(int64_t)
					    (signed char)u : (unsigned char)u;
				else if (len == 2)
					u = (c == 'd' || c == 'i') ? (uint64_t)(int64_t)
					    (short)u : (unsigned short)u;
				if (len >= 3)
					r = (c == 'd' || c == 'i') ? snprintf(buf, sizeof buf,
					    spec, (long)u) : snprintf(buf, sizeof buf, spec,
					    (unsigned long)u);
				else
					r = (c == 'd' || c == 'i') ? snprintf(buf, sizeof buf,
					    spec, (int)u) : snprintf(buf, sizeof buf, spec,
					    (unsigned)u);
			}
		} else if (strchr("fFeEgGaA", c)) {
			if (k >= na || (tcls(at_[k]) != TC_DBL))
				mstop(RUN_UB, n, "printf: %%%c needs a double", c);
			spec[sl++] = (char)c;
			spec[sl] = 0;
			r = snprintf(buf, sizeof buf, spec, av[k++].d);
			COST(60);
		} else if (c == 's') {
			uint32_t l;
			const uint8_t *s;
			if (k >= na || !is_charptr(at_[k]))
				mstop(RUN_UB, n, "printf: %%s needs a char *%s", "");
			if (prec >= 0) {
				/* reads at most prec bytes (no null needed) */
				uint64_t a = av[k].u;
				uint32_t ob = AOBJ(a);
				(void)mem_at(a, 0, 2, n);
				for (l = 0; (int)l < prec; l++) {
					const uint8_t *q = mem_at(a + l, 1, 0, n);
					if (*q == 0)
						break;
				}
				(void)ob;
				s = mem_at(a, l, 0, n);
			} else
				s = cstr(av[k].u, &l, n);
			k++;
			{
				/* the bytes as an argument: a copy, with the
				 * precision applied already */
				char *tmp = xmalloc(l + 1);
				memcpy(tmp, s, l);
				tmp[l] = 0;
				if (memchr(tmp, 0, l))
					l = (uint32_t)strlen(tmp);
				spec[sl++] = 's';
				spec[sl] = 0;
				r = snprintf(buf, sizeof buf, spec, tmp);
				if (r >= (int)sizeof buf) {
					char *big = xmalloc((size_t)r + 1);
					snprintf(big, (size_t)r + 1, spec, tmp);
					bb_put(out, big, (size_t)r);
					free(big);
					free(tmp);
					continue;
				}
				free(tmp);
			}
		} else if (c == 'p' || c == 'n')
			mstop(RUN_REFUSE, n, "printf: %%%c (addresses are not "
			    "modelled)", c);
		else
			mstop(RUN_UB, n, "printf: an unknown conversion %%%c", c);
		if (r < 0 || r >= (int)sizeof buf)
			mstop(RUN_REFUSE, n, "printf: a conversion longer than %d "
			    "bytes", (int)sizeof buf);
		bb_put(out, buf, (size_t)r);
	}
	if (k < na)
		;	/* extra arguments are evaluated and ignored (7.21.6.1p2) */
	return nconv;
}

static void
out_bytes(int fd, const void *p, size_t n, int nconv)
{
	COST(40 + 0.5 * n + 25 * nconv);
	emit_out(fd, p, n);
}

static uint32_t
heap_obj(uint64_t p, uint32_t at, const char *fn)
{
	uint32_t ob = AOBJ(p);

	if (ob == 0 || ob >= M.no || M.o[ob].kind != MO_HEAP || AOFF(p))
		mstop(RUN_UB, at, "%s of a pointer malloc did not return, or "
		    "freed already (C11 7.22.3.3)", fn);
	return ob;
}

static int64_t
cparse_long(const uint8_t *s, uint32_t len, int base, uint32_t *used,
    int *over)
{
	uint32_t i = 0, d0;
	int neg = 0;
	__int128 v = 0;

	*over = 0;
	while (i < len && isspace(s[i]))
		i++;
	if (i < len && (s[i] == '+' || s[i] == '-'))
		neg = s[i++] == '-';
	if ((base == 0 || base == 16) && i + 1 < len && s[i] == '0' &&
	    (s[i + 1] == 'x' || s[i + 1] == 'X') && i + 2 < len &&
	    isxdigit(s[i + 2]))
		i += 2, base = 16;
	else if (base == 0)
		base = i < len && s[i] == '0' ? 8 : 10;
	d0 = i;
	for (; i < len; i++) {
		int d = isdigit(s[i]) ? s[i] - '0' : isalpha(s[i]) ?
		    tolower(s[i]) - 'a' + 10 : 99;
		if (d >= base)
			break;
		v = v * base + d;
		if (v > (__int128)INT64_MAX + 1)
			*over = 1, v = (__int128)INT64_MAX + 1;
	}
	if (i == d0) {
		*used = 0;
		return 0;
	}
	*used = i;
	if (neg)
		v = -v;
	if (v > INT64_MAX || v < INT64_MIN)
		*over = 1;
	if (*over)
		return neg ? INT64_MIN : INT64_MAX;
	return (int64_t)v;
}

static struct mv call_defined(uint32_t s, uint32_t fn, struct mv *av,
    uint32_t *at_, int na, uint32_t n);

static uint32_t
func_named(const char *name)
{
	uint32_t s, id = sym_cstr(name);

	for (s = 0; s < SM.n; s++)
		if (SM.name[s] == id && SM.kind[s] == CS_FUNC)
			return s;
	return NOTOK;
}

/* an ordering hole: its call is an event; it observes its arguments and
 * clobbers nothing; its result is its model's */
static struct mv
hole(uint32_t n, uint32_t s, const struct mc_fn *f, struct mv *av,
    uint32_t *at_, int na)
{
	uint32_t ft = SM.ty[s], np = CT.nf[ft], e;
	int k;

	if (M.inpure)
		mstop(RUN_REFUSE, n, "the model %s calls the hole %s (models must "
		    "be pure)", M.purefn, f->name);
	if (na > MC_MAXARG)
		mstop(RUN_REFUSE, n, "a hole with more than %d arguments",
		    MC_MAXARG);
	for (k = 0; k < OB.nstk; k++)
		OB.impure[OB.stk[k]] = 1;
	e = ev_new(EV_HOLE, 0, SM.name[s]);
	for (k = 0; k < na; k++) {
		uint32_t pt = (uint32_t)k < np ? CT.fty[CT.fst[ft] + k] : at_[k];
		if (tcls(pt) == TC_INT) {
			struct mv v = conv(av[k], at_[k], pt, n);
			va_new(0, (int64_t)v.u, NULL, 0);
		} else if (is_charptr(pt) || is_charptr(at_[k])) {
			uint32_t l;
			const uint8_t *p = cstr(av[k].u, &l, n);
			char *tmp = xmalloc(l + 1);
			memcpy(tmp, p, l);
			va_new(1, 0, tmp, l);
			free(tmp);
		} else
			mstop(RUN_REFUSE, n, "the hole %s takes a %s (only integers "
			    "and strings are observed)", f->name, tname(pt));
	}
	EV.nv[e] = (uint32_t)na;
	COST(10 + na);
	if (f->result) {
		char nm[96];
		uint32_t hs;
		snprintf(nm, sizeof nm, "ucas_hole_%s", f->name);
		hs = func_named(nm);
		if (hs == NOTOK || !SM.decl[hs])
			mstop(RUN_REFUSE, n, "the hole %s's result model is missing",
			    f->name);
		return call_defined(hs, SM.decl[hs], av, at_, na, n);
	}
	if (tcls(CT.base[ft]) != TC_VOID && AM.kind[M.par[n]] != CA_EXPR)
		mstop(RUN_REFUSE, n, "the result of the hole %s is used but not "
		    "modelled (order PROTO = EXPR)", f->name);
	return mvi(0);
}

/*
 * a heap object's address: the next slot of its size class, classes as
 * jemalloc (FreeBSD's malloc) has them: no header, four classes in each
 * doubling past 16 bytes (J. Evans, "A scalable concurrent malloc(3)
 * implementation for FreeBSD", BSDCan 2006); objects of one class are
 * laid out one after another, as in a slab
 */
static uint64_t
size_class(uint64_t n)
{
	uint64_t k = 16, step;

	if (n <= 8)
		return 8;
	if (n <= 16)
		return 16;
	while (k * 2 < n)
		k *= 2;
	step = k / 4;
	return (n + step - 1) / step * step;
}

static void
heap_va(uint32_t ob, uint64_t sz)
{
	uint64_t c = size_class(sz);
	int b = 0;

	M.vstatic -= (sz + 15) & ~(uint64_t)15;
	while (b < 47 && (1ULL << b) < c)
		b++;
	/* a slab per class: regions 2^30 apart */
	M.o[ob].va = M.vheap + ((uint64_t)b << 30) + M.vslab[b];
	M.vslab[b] += c;
}

static void
ob_alloc(uint32_t ob, uint32_t n, uint64_t sz, int isc)
{
	uint32_t k;

	M.o[ob].frame = M.frame;
	if (!OB.on)
		return;
	for (k = 0; k < OB.nsite && OB.site[k] != n; k++)
		;
	if (k == OB.nsite) {
		if (k == OB_SITES)
			return;
		OB.site[k] = n;
		OB.size[k] = sz;
		OB.nsite++;
	}
	if (OB.size[k] != sz)
		OB.varsize[k] = 1;
	{
		/* two of its objects alive in one frame: one buffer is not
		 * enough */
		uint32_t q;
		for (q = 1; q < ob; q++)
			if (M.o[q].kind == MO_HEAP && M.o[q].site == k + 1 &&
			    M.o[q].frame == M.frame)
				OB.multi[k] = 1;
	}
	OB.calloc_[k] |= (uint8_t)isc;
	OB.count[k]++;
	M.o[ob].site = k + 1;
}

static void
ob_free(uint32_t ob, uint32_t n)
{
	uint32_t k;

	if (!OB.on)
		return;
	for (k = 0; k < OB.nfree && OB.freen[k] != n; k++)
		;
	if (k == OB.nfree) {
		if (k == OB_SITES * 2)
			return;
		OB.freen[k] = n;
		OB.freesite[k] = M.o[ob].site;
		OB.nfree++;
	}
	if (OB.freesite[k] != M.o[ob].site)
		OB.freebad[k] = 1;
}

/* a call site's value in this frame: the same as last time? */
static void
ob_call(uint32_t n, struct mv r)
{
	uint32_t k;
	uint64_t v = r.u ^ (uint64_t)(int64_t)(r.d * 4096.0);

	for (k = 0; k < OB.ncs && OB.csn[k] != n; k++)
		;
	if (k == OB.ncs) {
		if (k == 256)
			return;
		OB.csn[k] = n;
		OB.csframe[k] = ~0u;
		OB.ncs++;
	}
	if (OB.csframe[k] == M.frame) {
		OB.csagain[k] = 1;
		if (OB.csval[k] != v)
			OB.csvaries[k] = 1;
	}
	OB.csframe[k] = M.frame;
	OB.csval[k] = v;
}

#define ARGS(k) (k < na ? av[k] : mvi(0))
#define NEED(k) do { if (na < (k)) mstop(RUN_UB, n, "%s: too few " \
	"arguments", name); } while (0)

static struct mv
builtin(uint32_t n, const char *name, struct mv *av, uint32_t *at_, int na)
{
	struct bbuf b = {0};

	/* a call into the library: the call, the return, its setup (the
	 * ctype functions and abs are inline) */
	if (!strncmp(name, "str", 3) || !strncmp(name, "mem", 3) ||
	    !strncmp(name, "ato", 3))
		COST(5);

	if (!strcmp(name, "printf") || !strcmp(name, "fprintf")) {
		int fd = 1, f0 = 0, nc;
		uint32_t l;
		const uint8_t *fm;
		char *fc;
		NEED(1);
		if (name[0] == 'f') {
			NEED(2);
			fd = file_fd(av[0], n);
			f0 = 1;
		}
		fm = cstr(av[f0].u, &l, n);
		fc = xmalloc(l + 1);
		memcpy(fc, fm, l);
		nc = cformat((const uint8_t *)fc, l, av, at_, na, f0 + 1, &b, n);
		free(fc);
		out_bytes(fd, b.p, b.n, nc);
		{
			int64_t r = (int64_t)b.n;
			free(b.p);
			return mvi((uint64_t)r);
		}
	}
	if (!strcmp(name, "sprintf") || !strcmp(name, "snprintf")) {
		int f0 = name[0] == 's' && name[1] == 'n' ? 2 : 1, nc;
		uint32_t l;
		const uint8_t *fm;
		char *fc;
		uint64_t cap;
		size_t wr;
		NEED(f0 + 1);
		fm = cstr(av[f0].u, &l, n);
		fc = xmalloc(l + 1);
		memcpy(fc, fm, l);
		nc = cformat((const uint8_t *)fc, l, av, at_, na, f0 + 1, &b, n);
		free(fc);
		COST(20 + 0.5 * b.n + 25 * nc);
		cap = f0 == 2 ? av[1].u : (uint64_t)b.n + 1;
		if (cap > 0) {
			wr = b.n < cap ? b.n : (size_t)cap - 1;
			{
				uint8_t *d = mem_at(av[0].u, (uint32_t)wr + 1, 1, n);
				memcpy(d, b.p ? b.p : (uint8_t *)"", wr);
				d[wr] = 0;
			}
		}
		{
			int64_t r = (int64_t)b.n;
			free(b.p);
			return mvi((uint64_t)r);
		}
	}
	if (!strcmp(name, "puts") || !strcmp(name, "fputs")) {
		uint32_t l;
		const uint8_t *s;
		int fd = 1;
		NEED(name[0] == 'f' ? 2 : 1);
		if (name[0] == 'f')
			fd = file_fd(av[1], n);
		s = cstr(av[0].u, &l, n);
		bb_put(&b, s, l);
		if (name[0] == 'p')
			bb_put(&b, "\n", 1);
		out_bytes(fd, b.p, b.n, 0);
		free(b.p);
		return mvi(name[0] == 'p' ? 1 : 1);
	}
	if (!strcmp(name, "putchar") || !strcmp(name, "fputc") ||
	    !strcmp(name, "putc")) {
		uint8_t c;
		int fd = 1;
		NEED(strcmp(name, "putchar") ? 2 : 1);
		if (strcmp(name, "putchar"))
			fd = file_fd(av[1], n);
		c = (uint8_t)av[0].u;
		COST(5);	/* putc is a macro over the buffer */
		emit_out(fd, &c, 1);
		return mvi(c);
	}
	if (!strcmp(name, "fwrite")) {
		uint64_t tot;
		const uint8_t *p;
		int fd;
		NEED(4);
		fd = file_fd(av[3], n);
		tot = av[1].u * av[2].u;
		if (av[1].u && tot / av[1].u != av[2].u)
			mstop(RUN_UB, n, "fwrite: the size overflows%s", "");
		p = cbytes(av[0].u, (uint32_t)tot, n);
		bb_put(&b, p, (size_t)tot);
		out_bytes(fd, b.p, b.n, 0);
		free(b.p);
		return mvi(av[2].u);
	}
	if ((!strcmp(name, "malloc") || !strcmp(name, "calloc") ||
	    !strcmp(name, "realloc")) && M.chk[n])
		mstop(RUN_REFUSE, n, "%s's result is checked for null at line %u: "
		    "the program expects it to fail; the contract must say `assume "
		    "%s ok`", name, M.chk[n], name);
	if (!strcmp(name, "malloc") || !strcmp(name, "calloc")) {
		uint64_t sz = av[0].u;
		uint32_t ob;
		NEED(name[0] == 'c' ? 2 : 1);
		if (name[0] == 'c') {
			if (av[1].u && sz * av[1].u / av[1].u != sz)
				mstop(RUN_NOERR, n, "calloc's size overflows: an error "
				    "the program does not check for%s", "");
			sz *= av[1].u;
		}
		if (sz > (1u << 28))
			mstop(RUN_REFUSE, n, "%s of %llu bytes", name,
			    (unsigned long long)sz);
		ob = obj_new((uint32_t)sz, MO_HEAP);
		heap_va(ob, sz);
		ob_alloc(ob, n, sz, name[0] == 'c');
		if (name[0] == 'c')
			memset(M.ini + M.o[ob].off, 1, (size_t)sz);
		COST(20 + (name[0] == 'c' ? sz / 16.0 : 0));
		return mvi(ADDR(ob, 0));
	}
	if (!strcmp(name, "realloc")) {
		uint32_t ob, old;
		uint64_t sz;
		NEED(2);
		sz = av[1].u;
		if (sz > (1u << 28))
			mstop(RUN_REFUSE, n, "realloc of %llu bytes",
			    (unsigned long long)sz);
		ob = obj_new((uint32_t)sz, MO_HEAP);
		heap_va(ob, sz);
		ob_alloc(ob, n, sz, 0);
		if (M.o[ob].site)
			OB.resized[M.o[ob].site - 1] = 1;
		if (av[0].u) {
			uint32_t c;
			old = heap_obj(av[0].u, n, "realloc");
			if (M.o[old].site)
				OB.resized[M.o[old].site - 1] = 1;
			c = M.o[old].size < sz ? M.o[old].size : (uint32_t)sz;
			memcpy(M.heap + M.o[ob].off, M.heap + M.o[old].off, c);
			memcpy(M.ini + M.o[ob].off, M.ini + M.o[old].off, c);
			M.o[old].kind = MO_DEAD;
			COST(c / 8.0);
		}
		COST(30);
		return mvi(ADDR(ob, 0));
	}
	if (!strcmp(name, "free")) {
		NEED(1);
		if (av[0].u) {
			uint32_t fo = heap_obj(av[0].u, n, "free");
			ob_free(fo, n);
			M.o[fo].kind = MO_DEAD;
		}
		COST(20);
		return mvi(0);
	}
	if (!strcmp(name, "strlen")) {
		uint32_t l;
		NEED(1);
		(void)cstr(av[0].u, &l, n);
		return mvi(l);
	}
	if (!strcmp(name, "strcmp") || !strcmp(name, "strncmp")) {
		uint32_t la, lb, k, lim = UINT32_MAX;
		const uint8_t *a, *bb;
		uint8_t *ca;
		int r = 0;
		NEED(name[3] == 'n' ? 3 : 2);
		if (name[3] == 'n')
			lim = av[2].u > UINT32_MAX ? UINT32_MAX : (uint32_t)av[2].u;
		/* strncmp may stop before a null: compare what both have */
		a = cstr(av[0].u, &la, n);
		ca = xmalloc(la + 1);
		memcpy(ca, a, la + 1);
		bb = cstr(av[1].u, &lb, n);
		for (k = 0; k < lim; k++) {
			int x = k <= la ? ca[k] : 0, y = k <= lb ? bb[k] : 0;
			if (x != y) {
				r = x < y ? -1 : 1;
				break;
			}
			if (x == 0)
				break;
		}
		free(ca);
		return mvi((uint64_t)(int64_t)r);
	}
	if (!strcmp(name, "memcmp")) {
		const uint8_t *a, *bb;
		uint8_t *ca;
		uint32_t l;
		int r;
		NEED(3);
		l = (uint32_t)av[2].u;
		a = cbytes(av[0].u, l, n);
		ca = xmalloc(l + 1);
		memcpy(ca, a, l);
		bb = cbytes(av[1].u, l, n);
		r = memcmp(ca, bb, l);
		free(ca);
		COST(2 + l / 16.0);
		return mvi((uint64_t)(int64_t)(r < 0 ? -1 : r > 0));
	}
	if (!strcmp(name, "memcpy") || !strcmp(name, "memmove")) {
		uint32_t l;
		NEED(3);
		l = (uint32_t)av[2].u;
		if (av[2].u > UINT32_MAX)
			mstop(RUN_UB, n, "%s of more than 4 GB", name);
		if (l) {
			if (name[3] == 'c' && AOBJ(av[0].u) == AOBJ(av[1].u)) {
				uint32_t a = AOFF(av[0].u), c = AOFF(av[1].u);
				if (a < c + l && c < a + l)
					mstop(RUN_UB, n, "memcpy of overlapping objects "
					    "(C11 7.24.2.1p2)%s", "");
			}
			(void)cbytes(av[1].u, l, n);
			mcopy(av[0].u, av[1].u, l, n);
		}
		COST(4 + l / 16.0);
		return av[0];
	}
	if (!strcmp(name, "memset")) {
		uint32_t l;
		NEED(3);
		l = (uint32_t)av[2].u;
		if (l)
			memset(mem_at(av[0].u, l, 1, n), (int)(av[1].u & 255), l);
		COST(4 + l / 16.0);
		return av[0];
	}
	if (!strcmp(name, "strcpy") || !strcmp(name, "strcat")) {
		uint32_t l, dl = 0;
		const uint8_t *s;
		uint8_t *tmp;
		NEED(2);
		if (name[3] == 'c' && name[4] == 'a')
			(void)cstr(av[0].u, &dl, n);
		s = cstr(av[1].u, &l, n);
		tmp = xmalloc(l + 1);
		memcpy(tmp, s, l + 1);
		memcpy(mem_at(ptr_add(av[0].u, dl, n), l + 1, 1, n), tmp, l + 1);
		free(tmp);
		return av[0];
	}
	if (!strcmp(name, "strncpy")) {
		uint32_t l, k, lim;
		const uint8_t *s;
		uint8_t *tmp, *d;
		NEED(3);
		lim = (uint32_t)av[2].u;
		s = cstr(av[1].u, &l, n);
		tmp = xcalloc((size_t)lim + 1, 1);
		for (k = 0; k < lim && k < l; k++)
			tmp[k] = s[k];
		if (lim) {
			d = mem_at(av[0].u, lim, 1, n);
			memcpy(d, tmp, lim);
		}
		free(tmp);
		return av[0];
	}
	if (!strcmp(name, "strchr") || !strcmp(name, "strrchr")) {
		uint32_t l, k;
		const uint8_t *s;
		uint8_t c;
		int64_t at = -1;
		NEED(2);
		s = cstr(av[0].u, &l, n);
		c = (uint8_t)av[1].u;
		for (k = 0; k <= l; k++)
			if (s[k] == c) {
				at = k;
				if (name[3] == 'c')
					break;
			}
		return mvi(at < 0 ? 0 : ptr_add(av[0].u, at, n));
	}
	if (!strcmp(name, "memchr")) {
		uint32_t l, k;
		const uint8_t *s;
		NEED(3);
		l = (uint32_t)av[2].u;
		s = cbytes(av[0].u, l, n);
		for (k = 0; k < l; k++)
			if (s[k] == (uint8_t)av[1].u)
				return mvi(ptr_add(av[0].u, k, n));
		return mvi(0);
	}
	if (!strcmp(name, "abs") || !strcmp(name, "labs")) {
		int64_t x = (int64_t)av[0].u;
		NEED(1);
		if ((name[0] == 'a' && x == INT32_MIN) || x == INT64_MIN)
			mstop(RUN_UB, n, "%s of the most negative value (C11 "
			    "7.22.6.1)", name);
		COST(C_ALU * 2);
		return mvi((uint64_t)(x < 0 ? -x : x));
	}
	if (!strcmp(name, "atoi") || !strcmp(name, "atol") ||
	    !strcmp(name, "strtol")) {
		uint32_t l, used;
		int over, base = 10;
		const uint8_t *s;
		int64_t v;
		NEED(name[3] == 'o' ? 3 : 1);
		s = cstr(av[0].u, &l, n);
		if (name[3] == 'o')
			base = (int)(int64_t)av[2].u;
		if (base != 0 && (base < 2 || base > 36))
			mstop(RUN_UB, n, "strtol: base %d", base);
		v = cparse_long(s, l, base, &used, &over);
		COST(5 + 3 * used);
		if (name[0] == 'a') {
			if (over || (name[3] == 'i' && (v < INT32_MIN || v >
			    INT32_MAX)))
				mstop(RUN_UB, n, "%s of a value it cannot represent "
				    "(C11 7.22.1p1)", name);
			return mvi((uint64_t)v);
		}
		if (av[1].u)
			mstore(av[1].u, ct_ptr(ct_basic(CT_CHAR)),
			    mvi(ptr_add(av[0].u, used, n)), n);
		if (over) {
			if (!M.errno_read)
				mstop(RUN_NOERR, n, "strtol out of range: an error "
				    "the program does not check for (errno is never "
				    "read)%s", "");
			mstore(ADDR(global_obj(M.sym_errno, n), 0), ct_basic(CT_INT),
			    mvi(34), n);
		}
		return mvi((uint64_t)v);
	}
	if (!strncmp(name, "is", 2) || !strcmp(name, "toupper") ||
	    !strcmp(name, "tolower")) {
		int64_t c = (int64_t)av[0].u;
		int r;
		NEED(1);
		if (c != -1 && (c < 0 || c > 255))
			mstop(RUN_UB, n, "%s of a value that is neither EOF nor an "
			    "unsigned char (C11 7.4p1)", name);
		COST(C_ALU * 2);
		if (c == -1)
			return mvi(!strncmp(name, "to", 2) ? (uint64_t)-1 : 0);
		/* the "C" locale */
		if (!strcmp(name, "isdigit")) r = c >= '0' && c <= '9';
		else if (!strcmp(name, "isalpha")) r = isalpha((int)c) && c < 128;
		else if (!strcmp(name, "isalnum")) r = isalnum((int)c) && c < 128;
		else if (!strcmp(name, "isspace")) r = c == ' ' || (c >= 9 && c <= 13);
		else if (!strcmp(name, "isupper")) r = c >= 'A' && c <= 'Z';
		else if (!strcmp(name, "islower")) r = c >= 'a' && c <= 'z';
		else if (!strcmp(name, "isxdigit")) r = isxdigit((int)c) && c < 128;
		else if (!strcmp(name, "isprint")) r = c >= 32 && c < 127;
		else if (!strcmp(name, "ispunct")) r = ispunct((int)c) && c < 128;
		else if (!strcmp(name, "toupper"))
			return mvi((uint64_t)(c >= 'a' && c <= 'z' ? c - 32 : c));
		else if (!strcmp(name, "tolower"))
			return mvi((uint64_t)(c >= 'A' && c <= 'Z' ? c + 32 : c));
		else
			goto unknown;
		return mvi((uint64_t)r);
	}
	if (!strcmp(name, "exit")) {
		NEED(1);
		mend(END_EXIT, (int64_t)av[0].u, 1);
	}
	if (!strcmp(name, "abort"))
		mend(END_ABORT, 0, 0);
	{
		/* math.h: the correctly rounded ones (IEEE 754 requires it) */
		static const char *const m1[] = {"sqrt", "fabs", "floor", "ceil",
		    "trunc", "round", "sqrtf", "fabsf", "floorf", "ceilf",
		    "truncf", "roundf", NULL};
		int k;
		for (k = 0; m1[k]; k++)
			if (!strcmp(name, m1[k])) {
				double x = ARGS(0).d, r;
				int fl = name[strlen(name) - 1] == 'f';
				NEED(1);
				switch (k % 6) {
				case 0: r = sqrt(x); break;
				case 1: r = fabs(x); break;
				case 2: r = floor(x); break;
				case 3: r = ceil(x); break;
				case 4: r = trunc(x); break;
				default: r = round(x); break;
				}
				COST(k % 6 == 0 ? 15 : 2);
				return mvd(fl ? (double)(float)r : r);
			}
		if (!strcmp(name, "fmin") || !strcmp(name, "fmax") ||
		    !strcmp(name, "fminf") || !strcmp(name, "fmaxf")) {
			double r;
			NEED(2);
			r = name[2] == 'i' ? fmin(av[0].d, av[1].d) : fmax(av[0].d,
			    av[1].d);
			COST(2);
			return mvd(name[4] == 'f' ? (double)(float)r : r);
		}
		if (!strcmp(name, "fma") || !strcmp(name, "fmaf")) {
			NEED(3);
			COST(4);
			if (name[3] == 'f')
				return mvd(fmaf((float)av[0].d, (float)av[1].d,
				    (float)av[2].d));
			return mvd(fma(av[0].d, av[1].d, av[2].d));
		}
	}
unknown:
	mstop(RUN_REFUSE, n, "calls %s, which is outside the translation unit "
	    "and has no model (the whitelist: add `model PROTO = EXPR` or "
	    "`order PROTO` to the contract)", name);
	return mvi(0);
}

static struct mv
call_defined(uint32_t s, uint32_t fn, struct mv *av, uint32_t *at_, int na,
    uint32_t n)
{
	uint32_t np = AM.d[fn], k, save_fbase = M.fbase, save_fn = cur_fn,
	    save_seek = M.seek;
	uint32_t rt = CT.base[SM.ty[s]], save_frame, no_entry;
	uint64_t save_vstack;
	int pure_enter = 0, r, pushed = 0;
	struct mv ret;

	if ((uint32_t)na != np)
		mstop(RUN_REFUSE, n, "a call of %s with %d arguments (variadic "
		    "functions of the unit are not modelled)",
		    sym_str(SM.name[s]), na);
	if (M.depth >= 200)
		mstop(RUN_REFUSE, n, "calls nested deeper than 200%s", "");
	if (!M.inpure && M.contract_file != NOTOK &&
	    M.u->tk.file[AM.t0[fn]] == M.contract_file) {
		pure_enter = 1;
		M.inpure = 1;
		M.pure_floor = M.no;
		snprintf(M.purefn, sizeof M.purefn, "%s", sym_str(SM.name[s]));
	}
	M.fbase = M.nl;
	save_vstack = M.vstack;
	save_frame = M.frame;
	M.frame = ++M.nframe;
	no_entry = M.no;
	if (OB.on && !pure_enter && !M.inpure && M.contract_file != NOTOK - 1 &&
	    M.u->tk.file[AM.t0[fn]] == 0) {
		int fi;
		for (fi = 0; fi < OB.nfn && OB.fsym[fi] != s; fi++)
			;
		if (fi == OB.nfn && fi < OB_FNS) {
			OB.fsym[fi] = s;
			OB.na[fi] = (int)np;
			OB.nfn++;
			for (k = 0; k < 4; k++)
				OB.lo[fi][k] = INT64_MAX, OB.hi[fi][k] = INT64_MIN;
		}
		if (fi < OB.nfn) {
			OB.calls[fi]++;
			if (np > 4 || tcls(rt) != TC_INT)
				OB.nonint[fi] = 1;
			int sp = -1, nsp = 0, others = 1;
			for (k = 0; k < np && np <= 4; k++) {
				uint32_t pt = SM.ty[AM.lst[AM.c[fn] + k]];
				if (is_charptr(pt))
					sp = (int)k, nsp++;
				else if (tcls(pt) != TC_INT)
					others = 0;
			}
			if (np >= 1 && np <= 4 && nsp == 1 && others &&
			    tcls(rt) == TC_INT) {
				/* its string, read without stopping the run */
				uint64_t a = av[sp].u;
				OB.spos[fi] = (uint8_t)sp;
				uint32_t ob = AOBJ(a), off = AOFF(a), q;
				int ok = a && ob < M.no && M.o[ob].kind != MO_DEAD &&
				    M.o[ob].kind != MO_FUNC && !M.o[ob].opaque, cmin = 256,
				    cmax = -1;
				for (q = 0; ok; q++) {
					uint8_t ch;
					if (off + q >= M.o[ob].size ||
					    !M.ini[M.o[ob].off + off + q]) {
						ok = 0;
						break;
					}
					ch = M.heap[M.o[ob].off + off + q];
					if (!ch)
						break;
					cmin = ch < cmin ? ch : cmin;
					cmax = ch > cmax ? ch : cmax;
				}
				if (!ok)
					OB.sfn[fi] = 2;
				else {
					if (!OB.sfn[fi]) {
						OB.sfn[fi] = 1;
						OB.slmin[fi] = OB.slmax[fi] = (int)q;
						OB.scmin[fi] = 256;
						OB.scmax[fi] = -1;
					}
					if (OB.sfn[fi] == 1) {
						OB.slmin[fi] = (int)q < OB.slmin[fi] ? (int)q :
						    OB.slmin[fi];
						OB.slmax[fi] = (int)q > OB.slmax[fi] ? (int)q :
						    OB.slmax[fi];
						OB.scmin[fi] = cmin < OB.scmin[fi] ? cmin :
						    OB.scmin[fi];
						OB.scmax[fi] = cmax > OB.scmax[fi] ? cmax :
						    OB.scmax[fi];
					}
				}
			} else if (np >= 1)
				OB.sfn[fi] = 2;
			for (k = 0; k < np && k < 4; k++) {
				uint32_t pt = SM.ty[AM.lst[AM.c[fn] + k]];
				int64_t v;
				if (tcls(pt) != TC_INT) {
					OB.nonint[fi] = 1;
					continue;
				}
				v = (int64_t)conv(av[k], at_[k], pt, n).u;
				if (!ct_is_signed(pt) && CT.size[pt] == 8 &&
				    (int64_t)v < 0)
					OB.nonint[fi] = 1;
				OB.lo[fi][k] = v < OB.lo[fi][k] ? v : OB.lo[fi][k];
				OB.hi[fi][k] = v > OB.hi[fi][k] ? v : OB.hi[fi][k];
			}
			if (OB.nstk < 64) {
				OB.stk[OB.nstk] = fi;
				OB.floor[OB.nstk++] = M.no;
				pushed = 1;
			}
		}
	}
	for (k = 0; k < np; k++) {
		uint32_t ps = AM.lst[AM.c[fn] + k];
		uint32_t ob = local_obj(ps);
		store_to(ADDR(ob, 0), SM.ty[ps], av[k], at_[k], n);
	}
	cur_fn = fn;
	M.seek = 0;
	M.ret = mvi(0);
	M.depth++;
	/* a call; a small static function (up to 4 statements) is inlined */
	if (!(SM.stclass[s] == 's' && AM.kind[AM.a[fn]] == CA_BLOCK &&
	    AM.b[AM.a[fn]] <= 4))
		COST(2 * C_ALU + 2);
	r = exec(AM.a[fn]);
	while (r == S_GOTO) {
		uint32_t lab = find_label(AM.a[fn], M.gotolab);
		if (!lab)
			mstop(RUN_REFUSE, n, "a goto to a label not found%s", "");
		M.seek = lab;
		r = exec(AM.a[fn]);
		if (M.seek)
			mstop(RUN_REFUSE, n, "a goto into a statement not "
			    "modelled%s", "");
	}
	M.depth--;
	ret = M.ret;
	if (r != S_RET && tcls(rt) != TC_VOID) {
		if (!strcmp(sym_str(SM.name[s]), "main"))
			ret = mvi(0);	/* C11 5.1.2.2.3 */
		else if (n && AM.kind[M.par[n]] != CA_EXPR)
			mstop(RUN_UB, n, "the value of %s is used but it ends "
			    "without return (C11 6.9.1p12)", sym_str(SM.name[s]));
	}
	for (k = M.fbase; k < M.nl; k++)
		M.o[M.lobj[k]].kind = MO_DEAD;
	if (OB.on)
		for (k = no_entry; k < M.no; k++)
			if (M.o[k].kind == MO_HEAP && M.o[k].frame == M.frame &&
			    M.o[k].site)
				OB.outlives[M.o[k].site - 1] = 1;
	if (pushed)
		OB.nstk--;
	M.vstack = save_vstack;
	M.frame = save_frame;
	M.nl = M.fbase;
	M.fbase = save_fbase;
	cur_fn = save_fn;
	M.seek = save_seek;
	if (pure_enter)
		M.inpure = 0;
	return ret;
}

static struct mv
call(uint32_t n)
{
	uint32_t cal = strip_icast(AM.a[n]), s, nargs = AM.c[n], k;
	struct mv av[64];
	uint32_t at_[64];
	const char *name;
	const struct mc_fn *f;

	if (nargs > 64)
		mstop(RUN_REFUSE, n, "a call with more than 64 arguments%s", "");
	if (AM.kind[cal] == CA_ID && SM.kind[AM.iv[cal]] == CS_FUNC)
		s = (uint32_t)AM.iv[cal];
	else {
		struct mv v = eval(cal);
		uint32_t ob = AOBJ(v.u);
		if (v.u == 0 || ob >= M.no || M.o[ob].kind != MO_FUNC)
			mstop(RUN_UB, n, "a call through a pointer that is not a "
			    "function%s", "");
		s = M.o[ob].sym;
	}
	for (k = 0; k < nargs; k++) {
		uint32_t a = AM.lst[AM.b[n] + k];
		av[k] = eval(a);
		at_[k] = M.dty[a];
	}
	name = sym_str(SM.name[s]);
	f = contract_fn(M.c, name);
	if (f && f->kind == MF_ORDER)
		return hole(n, s, f, av, at_, (int)nargs);
	{
		struct mv r;
		if (SM.decl[s] && AM.kind[SM.decl[s]] == CA_FUNC)
			r = call_defined(s, SM.decl[s], av, at_, (int)nargs, n);
		else
			r = builtin(n, name, av, at_, (int)nargs);
		if (OB.on && !M.inpure)
			ob_call(n, r);
		return r;
	}
}

/* ================================================================
 * The unit, the domain, the runs
 * ================================================================ */

static void
setpar(uint32_t c, uint32_t p)
{
	if (c && c < AM.n)
		M.par[c] = p;
}

static uint32_t
callee_sym(uint32_t n)
{
	uint32_t c = strip_icast(AM.a[n]);

	if (AM.kind[c] == CA_ID && SM.kind[AM.iv[c]] == CS_FUNC)
		return (uint32_t)AM.iv[c];
	return NOTOK;
}

static int
null_const(uint32_t n)
{
	n = strip_icast(n);
	while (AM.kind[n] == CA_CAST)
		n = AM.a[n];
	return (AM.kind[n] == CA_NUM || AM.kind[n] == CA_CHARLIT) &&
	    AM.iv[n] == 0;
}

/* a condition context: n's value is tested against zero */
static int
tested(uint32_t n)
{
	uint32_t p = M.par[n];

	switch (AM.kind[p]) {
	case CA_LNOT:
		return 1;
	case CA_BIN:
		return (AM.iv[p] == CO_EQ || AM.iv[p] == CO_NE) &&
		    null_const(AM.a[p] == n ? AM.b[p] : AM.a[p]);
	case CA_IF: case CA_WHILE:
		return AM.a[p] == n;
	case CA_DO:
		return AM.b[p] == n;
	case CA_FOR:
		return AM.b[p] == n;
	case CA_COND: case CA_LAND: case CA_LOR:
		return AM.a[p] == n || (AM.kind[p] != CA_COND && AM.b[p] == n);
	case CA_CAST:
		return tested(p);
	}
	return 0;
}

/* the line where an allocation's result is compared with null, or 0:
 * an error checked for is one the program expects */
static uint32_t
alloc_checked(uint32_t call)
{
	uint32_t n = call, p, v = NOTOK, k;

	while (AM.kind[M.par[n]] == CA_CAST)
		n = M.par[n];
	if (tested(n))
		return M.u->tk.line[AM.t0[call]];
	p = M.par[n];
	if (AM.kind[p] == CA_ASSIGN && AM.b[p] == n &&
	    AM.kind[AM.a[p]] == CA_ID) {
		if (tested(p))
			return M.u->tk.line[AM.t0[call]];
		v = (uint32_t)AM.iv[AM.a[p]];
	} else if (AM.kind[p] == CA_DECL && AM.a[p] == n)
		v = (uint32_t)AM.iv[p];
	if (v == NOTOK)
		return 0;
	/* the next statement of the block that mentions v: a test of it
	 * there is a check of this allocation (a later reuse of v, as a
	 * loop's cursor, is not) */
	{
		uint32_t st = p, blk, j, m;
		while (st && M.par[st] && AM.kind[M.par[st]] != CA_BLOCK)
			st = M.par[st];
		blk = M.par[st];
		if (!blk || AM.kind[blk] != CA_BLOCK)
			return 0;
		for (j = 0; j < AM.b[blk] && AM.lst[AM.a[blk] + j] != st; j++)
			;
		for (j++; j < AM.b[blk]; j++) {
			uint32_t s2 = AM.lst[AM.a[blk] + j];
			int mention = 0, test = 0;
			for (m = 1; m < AM.n; m++) {
				uint32_t q;
				if (AM.kind[m] != CA_ID || (uint32_t)AM.iv[m] != v)
					continue;
				for (q = m; q && q != s2; q = M.par[q])
					;
				if (q != s2)
					continue;
				mention = 1;
				if (tested(m))
					test = (int)M.u->tk.line[AM.t0[m]];
			}
			if (mention)
				return (uint32_t)test;
		}
	}
	(void)k;
	return 0;
}

/* the stride of an index in the loop's index: c*i + d, i*c, i<<k; 0
 * when it is not of that shape (a gather) */
static int64_t
index_stride(nid e, int islot)
{
	int64_t m = 0;

	while (N.op[e] == O_CAST)
		e = N.a[e];
	if ((N.op[e] == O_ADD || N.op[e] == O_SUB) && N.op[N.b[e]] == O_CONST)
		e = N.a[e];
	else if (N.op[e] == O_ADD && N.op[N.a[e]] == O_CONST)
		e = N.b[e];
	while (N.op[e] == O_CAST)
		e = N.a[e];
	if (N.op[e] == O_VAR)
		return N.ki[e] == islot ? 1 : 0;
	if (N.op[e] == O_MUL || N.op[e] == O_SHL) {
		nid a = N.a[e], b = N.b[e];
		while (N.op[a] == O_CAST)
			a = N.a[a];
		if (N.op[a] == O_CONST && N.op[e] == O_MUL) {
			nid t = a;
			a = b;
			b = t;
			while (N.op[a] == O_CAST)
				a = N.a[a];
		}
		if (N.op[a] != O_VAR || N.ki[a] != islot || N.op[b] != O_CONST)
			return 0;
		m = N.op[e] == O_SHL ? (N.ki[b] >= 0 && N.ki[b] < 16 ?
		    1LL << N.ki[b] : 0) : N.ki[b];
		return m > 0 ? m : 0;
	}
	return 0;
}

/* the index is the loop's index plus a constant (a unit stride) */
static int
unit_stride(nid e, int islot)
{
	while (N.op[e] == O_CAST)
		e = N.a[e];
	if (N.op[e] == O_VAR)
		return N.ki[e] == islot;
	if (N.op[e] == O_ADD || N.op[e] == O_SUB) {
		nid a = N.a[e], b = N.b[e];
		while (N.op[a] == O_CAST)
			a = N.a[a];
		while (N.op[b] == O_CAST)
			b = N.b[b] ? N.b[b] : N.a[b];
		return (N.op[a] == O_VAR && N.ki[a] == islot && N.op[b] == O_CONST) ||
		    (N.op[e] == O_ADD && N.op[b] == O_VAR && N.ki[b] == islot &&
		    N.op[a] == O_CONST);
	}
	return 0;
}

/*
 * The loops a compiler would vectorise: those cfront's own vectoriser
 * takes (cf_extract_loop: counted, loads and stores in order, no calls,
 * no early exits), with every access at a unit stride and no float
 * reduction (not reassociated without -ffast-math); their lanes: the
 * target's vector bytes (32 with AVX2, 16 with SSE2) over the widest
 * element.  A model of the auto-vectoriser, not a proof of it.
 */
static void
vector_loops(struct cf_unit *u)
{
	uint32_t n;
	int vb = M.t && (M.t->feat & CF_F(CF_AVX2)) ? 32 : 16;
	struct cf_loop *l = xmalloc(sizeof *l);
	struct cf_iter *it = xmalloc(sizeof *it);

	uint8_t *acc_cls = xcalloc(AM.n + 1, 1);

	free(M.vlanes);
	free(M.vacc);
	M.vlanes = xcalloc(AM.n + 1, 1);
	M.vacc = xcalloc(AM.n + 1, 1);
	for (n = 1; n < AM.n; n++) {
		const char *why;
		uint32_t fn;
		int k, es = 1, ok = 1;
		if (AM.kind[n] != CA_FOR || u->tk.file[AM.t0[n]] != 0)
			continue;
		for (fn = M.par[n]; fn && AM.kind[fn] != CA_FUNC; fn = M.par[fn])
			;
		if (!fn || !cf_extract_loop(u, fn, n, l, it, &why))
			continue;
		if (l->step != 1 || l->nload + l->nstore == 0)
			continue;
		/* each access: a unit stride, a small stride (interleaved
		 * loads and stores, shuffled), or a gather (loads; a scatter
		 * store only with AVX-512) */
		for (k = 0; k < l->nload + l->nstore && ok; k++) {
			int isst = k >= l->nload;
			struct cf_mem *m = isst ? &l->store[k - l->nload] : &l->load[k];
			uint32_t node = isst ? it->store[k - l->nload].node :
			    it->load[k].node;
			int64_t st = index_stride(m->index, l->islot);
			uint8_t cls = st == 1 ? 1 : st >= 2 && st <= 8 ? (uint8_t)st :
			    255;
			if (isst && (m->guard || (cls == 255 && !(M.t &&
			    (M.t->feat & CF_F(CF_AVX512F))))))
				ok = 0;
			es = m->esize > es ? m->esize : es;
			if (node && node < AM.n)
				acc_cls[node] = cls;
		}
		for (k = 0; k < l->nred && ok; k++)
			ok = TYK(N.ty[l->rnext[k]]) != K_FLOAT;
		if (getenv("UCAS_VEC")) {
			fprintf(stderr, "vec: line %u: %s, %d loads %d stores, classes",
			    u->tk.line[AM.t0[n]], ok ? "vectorised" : "scalar", l->nload,
			    l->nstore);
			for (k = 0; k < l->nload + l->nstore; k++) {
				uint32_t node = k >= l->nload ? it->store[k - l->nload].node :
				    it->load[k].node;
				fprintf(stderr, " %d", node < AM.n ? acc_cls[node] : -1);
			}
			fprintf(stderr, "\n");
		}
		if (ok && vb / es > 1) {
			M.vlanes[n] = (uint8_t)(vb / es > 64 ? 64 : vb / es);
			for (k = 0; k < l->nload + l->nstore; k++) {
				int isst = k >= l->nload;
				uint32_t node = isst ? it->store[k - l->nload].node :
				    it->load[k].node;
				if (node && node < AM.n)
					M.vacc[node] = acc_cls[node];
			}
		}
	}
	free(l);
	free(it);
	free(acc_cls);
}

static int
prepare(struct cf_unit *u, const struct mc_contract *c, char *err,
    size_t en)
{
	uint32_t n, k, nstr = 0;
	int f;

	M.u = u;
	M.c = c;
	free(M.dty);
	free(M.par);
	free(M.strix);
	free(M.stroff);
	free(M.strlen_);
	free(M.gobj);
	free(M.sobj);
	sb_clear(&M.strb);
	free(M.chk);
	M.chk = xcalloc(AM.n + 1, sizeof *M.chk);
	M.dty = xcalloc(AM.n + 1, sizeof *M.dty);
	M.par = xcalloc(AM.n + 1, sizeof *M.par);
	M.strix = xcalloc(AM.n + 1, sizeof *M.strix);
	for (n = 1; n < AM.n; n++) {
		uint32_t t = AM.ty[n];
		if (t < CT.n && CT.kind[t] == CT_ARRAY)
			M.dty[n] = ct_ptr(CT.base[t]);
		else if (t < CT.n && CT.kind[t] == CT_FUNC)
			M.dty[n] = ct_ptr(t);
		else
			M.dty[n] = t < CT.n ? ct_unqual(t) : 0;
		if (AM.kind[n] == CA_STR)
			nstr++;
	}
	for (n = 1; n < AM.n; n++) {
		switch (AM.kind[n]) {
		case CA_CALL:
			setpar(AM.a[n], n);
			for (k = 0; k < AM.c[n]; k++)
				setpar(AM.lst[AM.b[n] + k], n);
			break;
		case CA_INIT: case CA_BLOCK:
			for (k = 0; k < AM.b[n]; k++)
				setpar(AM.lst[AM.a[n] + k], n);
			break;
		case CA_INDEX: case CA_BIN: case CA_LAND: case CA_LOR:
		case CA_ASSIGN: case CA_COMMA: case CA_WHILE: case CA_DO:
		case CA_SWITCH:
			setpar(AM.a[n], n);
			setpar(AM.b[n], n);
			break;
		case CA_COND: case CA_IF:
			setpar(AM.a[n], n);
			setpar(AM.b[n], n);
			setpar(AM.c[n], n);
			break;
		case CA_FOR:
			setpar(AM.a[n], n);
			setpar(AM.b[n], n);
			setpar(AM.c[n], n);
			setpar(AM.d[n], n);
			break;
		case CA_MEMBER: case CA_ARROW: case CA_POSTINC: case CA_POSTDEC:
		case CA_PREINC: case CA_PREDEC: case CA_ADDR: case CA_DEREF:
		case CA_PLUS: case CA_NEG: case CA_BNOT: case CA_LNOT: case CA_CAST:
		case CA_COMPOUND: case CA_EXPR: case CA_RETURN: case CA_LABEL:
		case CA_CASE: case CA_DEFAULT: case CA_DECL: case CA_FUNC:
			setpar(AM.a[n], n);
			break;
		}
	}
	M.nstr = 0;
	M.stroff = xcalloc(nstr + 1, sizeof *M.stroff);
	M.strlen_ = xcalloc(nstr + 1, sizeof *M.strlen_);
	sb_puts(&M.strb, "");
	for (n = 1; n < AM.n; n++)
		if (AM.kind[n] == CA_STR) {
			size_t o = M.strb.n;
			decode_str(n, &M.strb);
			M.stroff[M.nstr] = (uint32_t)o;
			M.strlen_[M.nstr] = (uint32_t)(M.strb.n - o);
			M.strix[n] = ++M.nstr;
		}
	M.sobj = xcalloc(M.nstr + 1, sizeof *M.sobj);
	M.gobj = xcalloc(SM.n + 1, sizeof *M.gobj);
	M.ngt = 0;
	M.static_ok = 0;
	M.contract_file = NOTOK;
	for (f = 0; f < u->nfiles; f++)
		if (u->fname[f] && !strcmp(u->fname[f], "<contract>"))
			M.contract_file = (uint32_t)f;
	M.sym_errno = M.sym_stdout = M.sym_stderr = NOTOK;
	for (k = 0; k < SM.n; k++) {
		const char *nm = sym_str(SM.name[k]);
		if (SM.kind[k] != CS_GLOBAL)
			continue;
		if (!strcmp(nm, "errno"))
			M.sym_errno = k;
		else if (!strcmp(nm, "stdout"))
			M.sym_stdout = k;
		else if (!strcmp(nm, "stderr"))
			M.sym_stderr = k;
	}
	vector_loops(u);
	M.errno_read = 0;
	for (n = 1; n < AM.n; n++) {
		uint32_t p = M.par[n];
		if (AM.kind[n] == CA_ID && (uint32_t)AM.iv[n] == M.sym_errno &&
		    !(AM.kind[p] == CA_ASSIGN && AM.a[p] == n && AM.iv[p] == '='))
			M.errno_read = 1;
		if (AM.kind[n] == CA_CALL && (k = callee_sym(n)) != NOTOK) {
			const char *nm = sym_str(SM.name[k]);
			uint32_t line;
			/* refused when it runs (run_point's builtin): only an
			 * allocation the entry reaches matters */
			if ((!strcmp(nm, "malloc") || !strcmp(nm, "calloc") ||
			    !strcmp(nm, "realloc")) && !SM.decl[k] &&
			    (line = alloc_checked(n)) != 0 && !contract_ok(c, nm))
				M.chk[n] = line;
		}
	}
	return 1;
}

static void static_region(void);
static int type_box(uint32_t t, int64_t *lo, int64_t *hi);

/* ---- the domain ---- */

struct mc_dim {
	int in;			/* the contract input */
	uint64_t count;
	uint64_t stride;
};
static struct {
	int nd;
	struct mc_dim d[MC_MAXIN];
	uint64_t total;
	int argc_in;		/* the dimension of argc, or -1 */
	uint32_t entry;		/* the entry's symbol */
	uint32_t fn;		/* its CA_FUNC */
	int ismain;
	int pin[MC_MAXARG + 8];	/* per parameter: its input, -1 none */
	int np;
	uint64_t mult;		/* the runs' order: i * mult mod total */
	/* sampled: the domain is too large to enumerate (or has floats):
	 * total sample points, the even ones fitted, all validated */
	int sampled;
	double real_total;	/* the domain's size (inf with floats) */
} D;

static uint64_t
mc_hash(uint64_t x)
{
	x += 0x9E3779B97F4A7C15ULL;
	x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
	x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
	return x ^ (x >> 31);
}

static uint64_t
mc_gcd(uint64_t a, uint64_t b)
{
	while (b) {
		uint64_t t = a % b;
		a = b;
		b = t;
	}
	return a;
}

/* the i-th run: in order for main (each run a process of its own),
 * scrambled for a function (called again and again, warm) */
static uint64_t
point_at(uint64_t i)
{
	if (D.ismain || D.total < 3)
		return i;
	return (uint64_t)(((unsigned __int128)i * D.mult) % D.total);
}

static uint64_t
str_count(const struct mc_input *in)
{
	uint64_t t = 0, p = 1, r = (uint64_t)(in->chi - in->clo + 1);
	int64_t L;

	for (L = 0; L <= in->hi; L++) {
		if (L >= in->lo)
			t += p;
		if (p > (1ULL << 40) / r)
			return 1ULL << 41;
		p *= r;
	}
	return t;
}

/* the idx-th string of the input's domain: shorter first, then the
 * characters as digits, the first one fastest */
static uint32_t
str_of(const struct mc_input *in, uint64_t idx, char *buf)
{
	uint64_t r = (uint64_t)(in->chi - in->clo + 1), p = 1;
	int64_t L;
	uint32_t k;

	for (L = 0; L < in->lo; L++)
		p *= r;
	for (L = in->lo; L <= in->hi; L++) {
		if (idx < p)
			break;
		idx -= p;
		p *= r;
	}
	for (k = 0; k < (uint32_t)L; k++) {
		buf[k] = (char)(in->clo + idx % r);
		idx /= r;
	}
	buf[L] = 0;
	return (uint32_t)L;
}

static void
point_vals(uint64_t p, int64_t *iv)
{
	int k;

	for (k = 0; k < M.c->nin; k++)
		iv[k] = 0;
	if (D.sampled) {
		/* the corners first (each input at its ends), then a hash */
		uint64_t ncorner = D.nd < 8 ? 1ULL << D.nd : 256;
		for (k = 0; k < D.nd; k++) {
			const struct mc_input *in = &M.c->in[D.d[k].in];
			uint64_t h = mc_hash(p * 64 + (uint64_t)k);
			int corner = p < ncorner, hi = corner && ((p >> k) & 1);
			if (in->kind == MI_FLT) {
				double v;
				if (corner)
					v = hi ? in->fhi : in->flo;
				else if (h % 16 == 0 && in->flo <= 0 && in->fhi >= 0)
					v = 0.0;
				else
					v = in->flo + (in->fhi - in->flo) *
					    ((double)(h >> 11) / 9007199254740992.0);
				memcpy(&iv[D.d[k].in], &v, sizeof v);
			} else {
				uint64_t i = corner ? (hi ? D.d[k].count - 1 : 0) :
				    h % D.d[k].count;
				iv[D.d[k].in] = in->kind == MI_INT ? in->lo + (int64_t)i :
				    (int64_t)i;
			}
		}
		return;
	}
	for (k = 0; k < D.nd; k++) {
		const struct mc_input *in = &M.c->in[D.d[k].in];
		uint64_t i = (p / D.d[k].stride) % D.d[k].count;
		iv[D.d[k].in] = in->kind == MI_INT ? in->lo + (int64_t)i :
		    (int64_t)i;
	}
}

/* a point where argv[K] is past argc: only its first string */
static int
point_redundant(const int64_t *iv)
{
	int k;

	if (D.argc_in < 0)
		return 0;
	for (k = 0; k < M.c->nin; k++)
		if (M.c->in[k].argv >= 0 && M.c->in[k].argv >= iv[D.argc_in] &&
		    iv[k] != 0)
			return 1;
	return 0;
}

static int
domain(uint32_t entry, char *err, size_t en)
{
	uint32_t fn = SM.decl[entry], np = AM.d[fn], k;
	int i, used[MC_MAXIN];
	const char *ename = sym_str(SM.name[entry]);

	memset(&D, 0, sizeof D);
	memset(used, 0, sizeof used);
	D.entry = entry;
	D.fn = fn;
	D.ismain = !strcmp(ename, "main");
	D.argc_in = -1;
	D.np = (int)np;
	if (np > MC_MAXARG + 8) {
		snprintf(err, en, "%s has more than %d parameters", ename,
		    MC_MAXARG + 8);
		return 0;
	}
	for (k = 0; k < np; k++) {
		uint32_t ps = AM.lst[AM.c[fn] + k];
		const char *pn = sym_str(SM.name[ps]);
		int ix = -1;
		D.pin[k] = -1;
		if (D.ismain && k == 0)
			(void)(input_named("argc", &ix) || input_named(pn, &ix));
		else if (!(D.ismain && k == 1))
			(void)input_named(pn, &ix);
		if (ix >= 0) {
			const struct mc_input *in = &M.c->in[ix];
			uint32_t pt = SM.ty[ps];
			if (in->kind == MI_FLT && tcls(pt) != TC_FLT && tcls(pt) !=
			    TC_DBL) {
				snprintf(err, en, "input %s is a float but the "
				    "parameter is a %s", in->name, tname(pt));
				return 0;
			}
			if (in->kind == MI_INT && tcls(pt) != TC_INT) {
				snprintf(err, en, "input %s is an integer but the "
				    "parameter is a %s", in->name, tname(pt));
				return 0;
			}
			if (in->kind == MI_STR && !is_charptr(pt)) {
				snprintf(err, en, "input %s is a string but the "
				    "parameter is a %s", in->name, tname(pt));
				return 0;
			}
			D.pin[k] = ix;
			used[ix] = 1;
			if (D.ismain && k == 0)
				D.argc_in = ix;
		}
	}
	for (i = 0; i < M.c->nin; i++) {
		const struct mc_input *in = &M.c->in[i];
		if (in->argv >= 0) {
			if (!D.ismain || np < 2) {
				snprintf(err, en, "input %s: the entry %s takes no argv",
				    in->name, ename);
				return 0;
			}
			used[i] = 1;
		} else if (!used[i]) {
			uint32_t s, id = sym_cstr(in->name);
			for (s = 0; s < SM.n; s++)
				if (SM.name[s] == id && SM.kind[s] == CS_GLOBAL)
					break;
			if (s == SM.n || in->kind == MI_STR ||
			    (in->kind == MI_INT && tcls(SM.ty[s]) != TC_INT) ||
			    (in->kind == MI_FLT && tcls(SM.ty[s]) != TC_FLT &&
			    tcls(SM.ty[s]) != TC_DBL)) {
				snprintf(err, en, "input %s names no parameter of %s and "
				    "no global of its kind", in->name, ename);
				return 0;
			}
			used[i] = 1;
		}
	}
	D.total = 1;
	D.sampled = 0;
	D.real_total = 1;
	for (i = 0; i < M.c->nin; i++) {
		const struct mc_input *in = &M.c->in[i];
		uint64_t cnt = in->kind == MI_INT ? (uint64_t)(in->hi - in->lo) + 1 :
		    in->kind == MI_FLT ? (1ULL << 41) : str_count(in);
		D.real_total *= in->kind == MI_FLT ? INFINITY : (double)cnt;
		D.d[D.nd].in = i;
		D.d[D.nd].count = cnt;
		D.d[D.nd].stride = D.total;
		D.nd++;
		/* every input is a dimension; past 2^40 the total only says
		 * "too many" (the domain is then sampled) */
		if (D.total > (1ULL << 40) || cnt > (1ULL << 40) ||
		    D.total > (1ULL << 40) / cnt)
			D.total = 1ULL << 41;
		else
			D.total *= cnt;
	}
	if (D.total > (uint64_t)M.c->points) {
		/* too many to run them all: a sample, the corners in it; the
		 * proof is then a test (applied only with approx) */
		int j;
		D.sampled = 1;
		for (j = 0; j < D.nd; j++)
			if (D.d[j].count > (1ULL << 40))
				D.d[j].count = 1ULL << 40;
		D.total = (uint64_t)(M.c->points < 8192 ? M.c->points : 8192);
	}
	static_region();
	D.mult = 0x9E3779B97F4A7C15ULL % (D.total ? D.total : 1);
	while (D.total > 2 && (D.mult < 2 || mc_gcd(D.mult, D.total) != 1))
		D.mult++;
	uarch_reset();
	return 1;
}

static void
static_region(void)
{
	uint32_t n, s, k;

	M.static_ok = 0;
	for (k = 0; k < M.ngt; k++)
		M.gobj[M.gtouch[k]] = 0;
	M.ngt = 0;
	memset(M.sobj, 0, (M.nstr + 1) * sizeof *M.sobj);
	M.no = 0;
	M.nh = 0;
	M.vstatic = 0;
	(void)obj_new(0, MO_DEAD);
	M.file_out = obj_new(0, MO_FILE);
	M.file_err = obj_new(0, MO_FILE);
	M.nocost = 1;
	M.steps = 0;
	M.maxsteps = 1L << 40;
	M.inpure = 0;
	M.ev0 = EV.n;
	if (setjmp(M.jb)) {
		M.nocost = 0;
		EV.n = M.ev0;
		for (k = 0; k < M.ngt; k++)
			M.gobj[M.gtouch[k]] = 0;
		M.ngt = 0;
		return;
	}
	for (n = 1; n < AM.n; n++)
		if (AM.kind[n] == CA_STR)
			(void)str_obj(n);
	for (s = 0; s < SM.n; s++)
		if (SM.kind[s] == CS_GLOBAL && is_const_ty(SM.ty[s]) &&
		    SM.decl[s] && AM.kind[SM.decl[s]] == CA_DECL &&
		    AM.a[SM.decl[s]] && input_named(sym_str(SM.name[s]), NULL) ==
		    NULL)
			(void)global_obj(s, 0);
	M.nocost = 0;
	for (k = 0; k < M.ngt; k++)
		if (!is_const_ty(SM.ty[M.gtouch[k]]) &&
		    SM.kind[M.gtouch[k]] != CS_FUNC) {
			/* a const object refers to one the runs may change */
			for (k = 0; k < M.ngt; k++)
				M.gobj[M.gtouch[k]] = 0;
			M.ngt = 0;
			return;
		}
	M.nstatic_o = M.no;
	M.nstatic_h = M.nh;
	M.vstatic0 = M.vstatic;
	M.nstatic_gt = M.ngt;
	M.static_ok = 1;
}

/* the run at point p */
static int
run_point(uint64_t p)
{
	int64_t iv[MC_MAXIN];
	uint32_t nva = VA.n, k, fn = D.fn;
	size_t nby = BY.n;
	struct mv av[MC_MAXARG + 8];
	uint32_t at_[MC_MAXARG + 8];
	uint32_t opq[MC_MAXARG + 8];
	int na = D.np;

	point_vals(p, iv);
	M.ival = iv;
	if (D.ismain)
		uarch_reset();
	if (M.static_ok) {
		for (k = M.nstatic_gt; k < M.ngt; k++)
			M.gobj[M.gtouch[k]] = 0;
		M.ngt = M.nstatic_gt;
		M.no = M.nstatic_o;
		M.nh = M.nstatic_h;
		M.vstatic = M.vstatic0;
	} else {
		M.vstatic = 0;
		for (k = 0; k < M.ngt; k++)
			M.gobj[M.gtouch[k]] = 0;
		M.ngt = 0;
		memset(M.sobj, 0, (M.nstr + 1) * sizeof *M.sobj);
		M.no = 0;
		M.nh = 0;
		(void)obj_new(0, MO_DEAD);	/* object 0: null */
	}
	M.nl = M.fbase = 0;
	memset(M.vslab, 0, sizeof M.vslab);
	M.vheap = 1ULL << 40;
	M.vstack = 2ULL << 40;
	M.depth = 0;
	M.seek = 0;
	M.steps = 0;
	M.maxsteps = M.c->steps;
	M.cost = 0;
	M.vscale = 1;
	M.inpure = 0;
	M.ev0 = EV.n;
	M.status = RUN_OK;
	M.why[0] = 0;
	cur_fn = fn;
	if (setjmp(M.jb)) {
		if (M.status != RUN_OK) {
			EV.n = M.ev0;
			VA.n = nva;
			BY.n = nby;
		}
		return M.status;
	}
	if (!M.static_ok) {
		M.file_out = obj_new(0, MO_FILE);
		M.file_err = obj_new(0, MO_FILE);
	}
	for (k = 0; k < (uint32_t)na; k++) {
		uint32_t ps = AM.lst[AM.c[fn] + k], pt = SM.ty[ps];
		int ix = D.pin[k];
		opq[k] = 0;
		at_[k] = ct_unqual(pt);
		av[k] = mvi(0);
		if (D.ismain && k == 1) {
			/* argv: argc + 1 pointers, the strings the contract
			 * bounds, the others opaque */
			int argc = D.argc_in >= 0 ? (int)iv[D.argc_in] : 1, j;
			uint32_t arr = obj_new((uint32_t)(argc + 1) * 8, MO_VAR);
			if (argc < 0)
				mstop(RUN_UB, 0, "argc is negative%s", "");
			for (j = 0; j <= argc; j++) {
				uint64_t sp = 0;
				if (j < argc) {
					int si;
					char buf[80];
					uint32_t ob;
					const struct mc_input *in;
					snprintf(buf, sizeof buf, "argv[%d]", j);
					in = input_named(buf, &si);
					if (in) {
						uint32_t l = str_of(in, (uint64_t)iv[si], buf);
						ob = obj_new(l + 1, MO_VAR);
						memcpy(M.heap + M.o[ob].off, buf, l + 1);
						memset(M.ini + M.o[ob].off, 1, l + 1);
					} else {
						ob = obj_new(1, MO_VAR);
						M.o[ob].opaque = 1;
						snprintf(M.o[ob].what, sizeof M.o[ob].what,
						    "argv[%d]", j);
					}
					sp = ADDR(ob, 0);
				}
				memcpy(M.heap + M.o[arr].off + 8 * j, &sp, 8);
				memset(M.ini + M.o[arr].off + 8 * j, 1, 8);
			}
			if (D.argc_in < 0) {
				M.o[arr].opaque = 1;
				snprintf(M.o[arr].what, sizeof M.o[arr].what,
				    "argv (argc has no bound)");
			}
			av[k] = mvi(ADDR(arr, 0));
			continue;
		}
		if (ix < 0) {
			opq[k] = 1;
			continue;
		}
		if (M.c->in[ix].kind == MI_INT)
			av[k] = conv(mvi((uint64_t)iv[ix]), ct_basic(CT_LONG), pt, 0);
		else if (M.c->in[ix].kind == MI_FLT) {
			double d;
			memcpy(&d, &iv[ix], sizeof d);
			av[k] = conv(mvd(d), ct_basic(CT_DOUBLE), pt, 0);
		} else {
			char buf[80];
			uint32_t l = str_of(&M.c->in[ix], (uint64_t)iv[ix], buf), ob;
			ob = obj_new(l + 1, MO_VAR);
			memcpy(M.heap + M.o[ob].off, buf, l + 1);
			memset(M.ini + M.o[ob].off, 1, l + 1);
			av[k] = mvi(ADDR(ob, 0));
		}
	}
	/* the entry's frame, by hand: opaque parameters stay opaque */
	{
		uint32_t rt = CT.base[SM.ty[D.entry]];
		struct mv r;
		M.fbase = 0;
		for (k = 0; k < (uint32_t)na; k++) {
			uint32_t ps = AM.lst[AM.c[fn] + k], ob = local_obj(ps);
			if (opq[k]) {
				M.o[ob].opaque = 1;
				snprintf(M.o[ob].what, sizeof M.o[ob].what,
				    "the parameter %s", sym_str(SM.name[ps]));
			} else
				store_to(ADDR(ob, 0), SM.ty[ps], av[k], at_[k], 0);
		}
		M.ret = mvi(0);
		M.depth = 1;
		M.frame = ++M.nframe;	/* a frame of its own each run */
		{
			int r2 = exec(AM.a[fn]);
			while (r2 == S_GOTO) {
				uint32_t lab = find_label(AM.a[fn], M.gotolab);
				if (!lab)
					mstop(RUN_REFUSE, 0, "a goto to a label not "
					    "found%s", "");
				M.seek = lab;
				r2 = exec(AM.a[fn]);
			}
			r = M.ret;
			if (r2 != S_RET && tcls(rt) != TC_VOID) {
				if (!D.ismain)
					mstop(RUN_UB, 0, "%s ends without return and "
					    "its value is the output (C11 6.9.1p12)",
					    sym_str(SM.name[D.entry]));
				r = mvi(0);
			}
		}
		if (getenv("UCAS_METER"))
			fprintf(stderr, "meter: %.1f cycles; L1 %ld L2 %ld L3 %ld mem %ld; "
			    "branch misses %ld; steps %ld\n", M.cost, UA.hits[0],
			    UA.hits[1], UA.hits[2], UA.hits[3], UA.bmiss, M.steps);
		if (tcls(rt) == TC_INT)
			mend(END_RET, (int64_t)r.u, 1);
		if (tcls(rt) == TC_VOID)
			mend(END_RET, 0, 0);
		mstop(RUN_REFUSE, 0, "%s returns a %s (integers and void are "
		    "modelled)", sym_str(SM.name[D.entry]), tname(rt));
	}
	return RUN_OK;
}

/* the input of point p, as text */
static void
point_text(uint64_t p, char *b, size_t n)
{
	int64_t iv[MC_MAXIN];
	int k;
	size_t o = 0;

	point_vals(p, iv);
	b[0] = 0;
	for (k = 0; k < D.nd && o < n; k++) {
		const struct mc_input *in = &M.c->in[D.d[k].in];
		if (in->kind == MI_INT)
			o += (size_t)snprintf(b + o, n - o, "%s%s = %lld", k ? ", " :
			    "", in->name, (long long)iv[D.d[k].in]);
		else if (in->kind == MI_FLT) {
			double d;
			memcpy(&d, &iv[D.d[k].in], sizeof d);
			o += (size_t)snprintf(b + o, n - o, "%s%s = %.17g", k ? ", " :
			    "", in->name, d);
		} else {
			char s[80];
			str_of(in, (uint64_t)iv[D.d[k].in], s);
			o += (size_t)snprintf(b + o, n - o, "%s%s = \"%s\"", k ? ", " :
			    "", in->name, s);
		}
	}
	if (D.nd == 0)
		snprintf(b, n, "(no inputs)");
}

/* ================================================================
 * The rewrite: groups of behaviour, fitted values, C
 * ================================================================ */

static struct mc_p {
	uint8_t *st;
	uint32_t *ev0, *nev;
	int *grp;
	double cost;		/* summed over the runs that count */
	long nok, nub, nnoerr, nskip;
	char ub_ex[300], noerr_ex[300];
} P;

/* features: what the new program computes from its inputs */
/* FT_SEQ: the string equals one of the program's literals (lit); FT_SCH:
 * its character lit (-1 past its end) */
enum { FT_INT, FT_SLEN, FT_SDEC, FT_SIDX, FT_SEQ, FT_SCH, FT_FLAT };
#define MC_MAXFT 48
static struct {
	int kind, in, lit;
	int64_t *v;		/* per point */
	uint8_t *def;		/* per point: defined */
	int used;
} FT[MC_MAXFT];
static int nft;

static int
dec_value(const char *s, int64_t *v)
{
	int neg = *s == '-', k = 0;
	int64_t x = 0;

	s += neg;
	if (!*s)
		return 0;
	for (; *s; s++, k++) {
		if (!isdigit((unsigned char)*s) || k >= 18)
			return 0;
		x = x * 10 + (*s - '0');
	}
	*v = neg ? -x : x;
	return 1;
}

static void
features(void)
{
	uint64_t p;
	int k, f;

	for (f = 0; f < nft; f++) {
		free(FT[f].v);
		free(FT[f].def);
	}
	nft = 0;
	for (k = 0; k < D.nd; k++) {
		const struct mc_input *in = &M.c->in[D.d[k].in];
		if (in->kind == MI_FLT)
			continue;
		if (in->kind == MI_INT)
			FT[nft++].kind = FT_INT, FT[nft - 1].in = D.d[k].in;
		else {
			FT[nft].kind = FT_SLEN, FT[nft++].in = D.d[k].in;
			FT[nft].kind = FT_SDEC, FT[nft++].in = D.d[k].in;
			FT[nft].kind = FT_SIDX, FT[nft++].in = D.d[k].in;
			{
				/* the literals of the unit it could equal, and its
				 * first characters */
				uint32_t l;
				int nl = 0, j;
				for (j = 0; j < 3 && j < in->hi && nft < MC_MAXFT - 24; j++) {
					FT[nft].kind = FT_SCH;
					FT[nft].lit = j;
					FT[nft++].in = D.d[k].in;
				}
				for (l = 0; l < M.nstr && nl < 16 && nft < MC_MAXFT - 2;
				    l++) {
					uint32_t q, len = M.strlen_[l], dup = 0;
					const char *t = M.strb.p + M.stroff[l];
					int okc = len >= in->lo && len <= in->hi;
					for (q = 0; q < len && okc; q++)
						okc = (unsigned char)t[q] >= in->clo &&
						    (unsigned char)t[q] <= in->chi;
					for (q = 0; q < l && okc && !dup; q++)
						dup = M.strlen_[q] == len && !memcmp(M.strb.p +
						    M.stroff[q], t, len);
					if (!okc || dup)
						continue;
					FT[nft].kind = FT_SEQ;
					FT[nft].lit = (int)l;
					FT[nft++].in = D.d[k].in;
					nl++;
				}
			}
		}
	}
	FT[nft].kind = FT_FLAT, FT[nft++].in = -1;
	for (f = 0; f < nft; f++) {
		FT[f].v = xcalloc(D.total, sizeof *FT[f].v);
		FT[f].def = xcalloc(D.total, 1);
		FT[f].used = 0;
	}
	for (p = 0; p < D.total; p++) {
		int64_t iv[MC_MAXIN];
		point_vals(p, iv);
		for (f = 0; f < nft; f++) {
			const struct mc_input *in = FT[f].in >= 0 ?
			    &M.c->in[FT[f].in] : NULL;
			char s[80];
			int64_t v = 0;
			int def = 1;
			uint64_t si = 0;
			if (in && in->kind == MI_STR) {
				si = (uint64_t)iv[FT[f].in];
				/* argv[K] past argc: the first string, as the
				 * emitted guard computes */
				if (in->argv >= 0 && D.argc_in >= 0 &&
				    in->argv >= iv[D.argc_in])
					si = 0;
				str_of(in, si, s);
			}
			switch (FT[f].kind) {
			case FT_INT: v = iv[FT[f].in]; break;
			case FT_SLEN: v = (int64_t)strlen(s); break;
			case FT_SDEC: def = dec_value(s, &v); break;
			case FT_SIDX: v = (int64_t)si; break;
			case FT_FLAT: v = (int64_t)p; break;
			case FT_SEQ:
				v = strlen(s) == M.strlen_[FT[f].lit] && !memcmp(s,
				    M.strb.p + M.stroff[FT[f].lit], strlen(s));
				break;
			case FT_SCH:
				v = FT[f].lit < (int)strlen(s) ?
				    (unsigned char)s[FT[f].lit] : -1;
				break;
			}
			if (FT[f].kind == FT_FLAT && D.sampled)
				def = 0;
			FT[f].v[p] = v;
			FT[f].def[p] = (uint8_t)def;
		}
	}
}

/* a fitted integer: of the points of a group */
enum { FI_CONST, FI_AFF1, FI_AFF2, FI_QUAD1, FI_TAB1, FI_TABX, FI_CHAIN,
    FI_TREE, FI_BITMASK, FI_PACKTAB };
struct mfit {
	int kind, f1, f2;
	int64_t c0, c1, c2;	/* y = c1*f1 + c2*f2 + c0 (AFF2), c2*f1^2 +
				 * c1*f1 + c0 (QUAD1) */
	int tab;		/* tables */
	int64_t tlo;
	uint64_t mask;		/* FI_BITMASK / FI_PACKTAB: packed 64-bit LUT */
	int bshift;		/* FI_PACKTAB: 1 (2-bit) or 2 (4-bit) */
	int64_t v0, v1;		/* FI_BITMASK: two values; FI_PACKTAB: base, slot mask */
	int nchain;		/* FI_CHAIN: f1 < cut[k] ? val[k] : ... */
	int64_t cut[8], val[9];
	int tree;		/* FI_TREE: its root in TR */
};

/*
 * Decision trees: a split f < t at each node, a simple fit at each leaf
 * (L. Breiman, J. H. Friedman, R. A. Olshen, C. J. Stone,
 * "Classification and Regression Trees", Wadsworth, 1984; J. R. Quinlan,
 * "Induction of decision trees", Machine Learning 1(1), 81-106, 1986):
 * the split is the one whose children's values have the least entropy.
 */
#define MC_MAXTR 512
static struct {
	int f, l, r, leaf;
	int64_t t;
	struct mfit m;
} TR[MC_MAXTR];
static int ntr;
static int mc_prefer_tab;	/* tables before deep trees */

/* the tables of the rewrite */
#define MC_MAXTAB 64
static struct {
	int str;		/* strings (bytes) */
	int64_t *iv;
	uint32_t *boff, *blen;
	uint32_t n;
} TB[MC_MAXTAB];
static int ntb;

static int
tab_new(int str, uint32_t n)
{
	if (ntb == MC_MAXTAB)
		return -1;
	TB[ntb].str = str;
	TB[ntb].n = n;
	TB[ntb].iv = str ? NULL : xcalloc(n ? n : 1, sizeof *TB[ntb].iv);
	TB[ntb].boff = str ? xcalloc(n ? n : 1, sizeof *TB[ntb].boff) : NULL;
	TB[ntb].blen = str ? xcalloc(n ? n : 1, sizeof *TB[ntb].blen) : NULL;
	return ntb++;
}

static int
fits64(__int128 v)
{
	return v >= -((__int128)1 << 62) && v <= ((__int128)1 << 62);
}

static int
check_fit(const struct mfit *m, const uint64_t *pts, const int64_t *y,
    uint32_t n)
{
	uint32_t i;

	for (i = 0; i < n; i++) {
		uint64_t p = pts[i];
		__int128 f1 = m->f1 >= 0 ? FT[m->f1].v[p] : 0,
		    f2 = m->f2 >= 0 ? FT[m->f2].v[p] : 0, r;
		if ((m->f1 >= 0 && !FT[m->f1].def[p]) ||
		    (m->f2 >= 0 && !FT[m->f2].def[p]))
			return 0;
		switch (m->kind) {
		case FI_AFF1: r = m->c1 * f1 + m->c0; break;
		case FI_AFF2: r = m->c1 * f1 + m->c2 * f2 + m->c0; break;
		case FI_QUAD1: r = m->c2 * f1 * f1 + m->c1 * f1 + m->c0; break;
		default: return 0;
		}
		if (!fits64(m->c2 * f1 * f1) || !fits64(m->c1 * f1) ||
		    !fits64(m->c2 * f2) || r != y[i])
			return 0;
	}
	return 1;
}

static int
feat_ok(int f, const uint64_t *pts, uint32_t n)
{
	uint32_t i;

	if (FT[f].kind == FT_FLAT)
		return 0;
	for (i = 0; i < n; i++)
		if (!FT[f].def[pts[i]])
			return 0;
	return 1;
}

static int fit_simple(const uint64_t *pts, const int64_t *y, uint32_t n,
    struct mfit *m);

struct tsort {
	int64_t f, y;
	uint64_t p;
};

static int
cmp_ts(const void *a, const void *b)
{
	const struct tsort *x = a, *z = b;

	if (x->f != z->f)
		return x->f < z->f ? -1 : 1;
	return x->y < z->y ? -1 : x->y > z->y;
}

static int
cmp_i64(const void *a, const void *b)
{
	int64_t x = *(const int64_t *)a, z = *(const int64_t *)b;

	return x < z ? -1 : x > z;
}

/* the entropy (in bits, times n) of the values y (sorted copy) */
static double
entropy_n(int64_t *ys, uint32_t n)
{
	uint32_t i, j;
	double h = 0;

	qsort(ys, n, sizeof *ys, cmp_i64);
	for (i = 0; i < n; i = j) {
		for (j = i; j < n && ys[j] == ys[i]; j++)
			;
		h -= (double)(j - i) * log2((double)(j - i) / n);
	}
	return h;
}

static int
tree_build(const uint64_t *pts, const int64_t *y, uint32_t n, int depth,
    int *leaves)
{
	int node, f, bf = -1;
	int64_t bt = 0;
	double best = 1e300;
	struct tsort *ts;
	int64_t *yl, *yr;
	uint32_t i, nl, nr;
	uint64_t *pl, *pr;
	int64_t *vl, *vr;

	if (ntr == MC_MAXTR)
		return -1;
	node = ntr++;
	TR[node].leaf = 1;
	if (fit_simple(pts, y, n, &TR[node].m))
		return ++*leaves > 32 ? -1 : node;
	if (depth >= 8)
		return -1;
	ts = xmalloc(n * sizeof *ts);
	yl = xmalloc(n * sizeof *yl);
	yr = xmalloc(n * sizeof *yr);
	for (f = 0; f < nft; f++) {
		uint32_t k, tried = 0;
		if (!feat_ok(f, pts, n))
			continue;
		for (i = 0; i < n; i++) {
			ts[i].f = FT[f].v[pts[i]];
			ts[i].y = y[i];
			ts[i].p = pts[i];
		}
		qsort(ts, n, sizeof *ts, cmp_ts);
		/* the cuts where the value changes between neighbours */
		for (k = 1; k < n && tried < 48; k++) {
			double h;
			uint32_t a;
			if (ts[k].f == ts[k - 1].f || ts[k].y == ts[k - 1].y)
				continue;
			tried++;
			for (a = 0; a < k; a++)
				yl[a] = ts[a].y;
			for (a = k; a < n; a++)
				yr[a - k] = ts[a].y;
			h = entropy_n(yl, k) + entropy_n(yr, n - k);
			if (h < best) {
				best = h;
				bf = f;
				bt = ts[k].f;
			}
		}
	}
	free(ts);
	free(yl);
	free(yr);
	if (bf < 0)
		return -1;
	TR[node].leaf = 0;
	TR[node].f = bf;
	TR[node].t = bt;
	pl = xmalloc(n * sizeof *pl);
	pr = xmalloc(n * sizeof *pr);
	vl = xmalloc(n * sizeof *vl);
	vr = xmalloc(n * sizeof *vr);
	for (i = nl = nr = 0; i < n; i++)
		if (FT[bf].v[pts[i]] < bt)
			pl[nl] = pts[i], vl[nl++] = y[i];
		else
			pr[nr] = pts[i], vr[nr++] = y[i];
	TR[node].l = tree_build(pl, vl, nl, depth + 1, leaves);
	TR[node].r = TR[node].l < 0 ? -1 : tree_build(pr, vr, nr, depth + 1,
	    leaves);
	free(pl);
	free(pr);
	free(vl);
	free(vr);
	return TR[node].l < 0 || TR[node].r < 0 ? -1 : node;
}

static int
tree_depth(int t)
{
	int a, b;

	if (t < 0 || TR[t].leaf)
		return 0;
	a = tree_depth(TR[t].l);
	b = tree_depth(TR[t].r);
	return 1 + (a > b ? a : b);
}

/* a feature over a range of at most 4096 values */
static int
tab1_possible(const uint64_t *pts, const int64_t *y, uint32_t n)
{
	int f, bad;
	uint32_t i;

	for (f = 0; f < nft; f++) {
		int64_t lo = INT64_MAX, hi = INT64_MIN, *val;
		uint8_t *seen;
		if (!feat_ok(f, pts, n))
			continue;
		for (i = 0; i < n; i++) {
			int64_t v = FT[f].v[pts[i]];
			lo = v < lo ? v : lo;
			hi = v > hi ? v : hi;
		}
		if ((uint64_t)(hi - lo) >= 4096)
			continue;
		seen = xcalloc((size_t)(hi - lo + 1), 1);
		val = xcalloc((size_t)(hi - lo + 1), sizeof *val);
		for (i = 0, bad = 0; i < n && !bad; i++) {
			uint64_t k = (uint64_t)(FT[f].v[pts[i]] - lo);
			bad = seen[k] && val[k] != y[i];
			seen[k] = 1;
			val[k] = y[i];
		}
		free(seen);
		free(val);
		if (!bad)
			return 1;
	}
	return 0;
}

/* y over the points pts: the cheapest form that fits every point; fl:
 * 1 range tests, 2 trees, 4 tables */
static int
fit_core(const uint64_t *pts, const int64_t *y, uint32_t n, struct mfit *m,
    int fl)
{
	int allow_chain = fl & 1;
	uint32_t i, j;
	int f, g;

	memset(m, 0, sizeof *m);
	m->f1 = m->f2 = -1;
	for (i = 1; i < n && y[i] == y[0]; i++)
		;
	if (i >= n) {
		m->kind = FI_CONST;
		m->c0 = n ? y[0] : 0;
		return 1;
	}
	/* affine in one feature */
	for (f = 0; f < nft; f++) {
		int64_t fa, fb;
		if (!feat_ok(f, pts, n))
			continue;
		fa = FT[f].v[pts[0]];
		for (j = 1; j < n && FT[f].v[pts[j]] == fa; j++)
			;
		if (j >= n)
			continue;
		fb = FT[f].v[pts[j]];
		if ((y[j] - y[0]) % (fb - fa))
			continue;
		m->kind = FI_AFF1;
		m->f1 = f;
		m->c1 = (y[j] - y[0]) / (fb - fa);
		m->c0 = y[0] - m->c1 * fa;
		if (check_fit(m, pts, y, n))
			return 1;
	}
	/* a range test: y changes at a few cuts of one feature */
	if (allow_chain && mc_prefer_tab != 2)
		for (f = 0; f < nft; f++) {
			int64_t lo = INT64_MAX, hi = INT64_MIN, v;
			int64_t *byv;
			uint8_t *seen;
			uint64_t span;
			int nc = 0, bad = 0;
			if (!feat_ok(f, pts, n))
				continue;
			for (i = 0; i < n; i++) {
				v = FT[f].v[pts[i]];
				lo = v < lo ? v : lo;
				hi = v > hi ? v : hi;
			}
			span = (uint64_t)(hi - lo) + 1;
			if (span > (1u << 20))
				continue;
			byv = xcalloc(span, sizeof *byv);
			seen = xcalloc(span, 1);
			for (i = 0; i < n && !bad; i++) {
				uint64_t k = (uint64_t)(FT[f].v[pts[i]] - lo);
				if (seen[k] && byv[k] != y[i])
					bad = 1;
				seen[k] = 1;
				byv[k] = y[i];
			}
			if (!bad) {
				int64_t cur = 0;
				int have = 0;
				uint64_t k;
				for (k = 0; k < span && !bad; k++) {
					if (!seen[k])
						continue;
					if (!have) {
						cur = byv[k];
						m->val[0] = cur;
						have = 1;
					} else if (byv[k] != cur) {
						if (nc == 8) {
							bad = 1;
							break;
						}
						m->cut[nc] = lo + (int64_t)k;
						m->val[++nc] = cur = byv[k];
					}
				}
			}
			free(byv);
			free(seen);
			if (!bad && nc <= 4) {
				m->kind = FI_CHAIN;
				m->f1 = f;
				m->nchain = nc;
				return 1;
			}
		}
	/* affine in two features: three points, Cramer's rule */
	for (f = 0; f < nft; f++)
		for (g = f + 1; g < nft; g++) {
			uint32_t a = 0, b = NOTOK, c = NOTOK;
			__int128 det, x1, x2, x3, y1, y2, y3, e1, e2;
			if (!feat_ok(f, pts, n) || !feat_ok(g, pts, n))
				continue;
			for (i = 1; i < n && b == NOTOK; i++)
				if (FT[f].v[pts[i]] != FT[f].v[pts[a]] ||
				    FT[g].v[pts[i]] != FT[g].v[pts[a]])
					b = i;
			if (b == NOTOK)
				continue;
			for (i = 1; i < n && c == NOTOK; i++) {
				__int128 d1 = FT[f].v[pts[b]] - FT[f].v[pts[a]],
				    d2 = FT[g].v[pts[b]] - FT[g].v[pts[a]],
				    e3 = FT[f].v[pts[i]] - FT[f].v[pts[a]],
				    e4 = FT[g].v[pts[i]] - FT[g].v[pts[a]];
				if (d1 * e4 - d2 * e3 != 0)
					c = i;
			}
			if (c == NOTOK)
				continue;
			x1 = FT[f].v[pts[b]] - FT[f].v[pts[a]];
			x2 = FT[g].v[pts[b]] - FT[g].v[pts[a]];
			x3 = FT[f].v[pts[c]] - FT[f].v[pts[a]];
			y3 = FT[g].v[pts[c]] - FT[g].v[pts[a]];
			y1 = y[b] - y[a];
			y2 = y[c] - y[a];
			det = x1 * y3 - x2 * x3;
			e1 = y1 * y3 - x2 * y2;
			e2 = x1 * y2 - x3 * y1;
			if (det == 0 || e1 % det || e2 % det)
				continue;
			m->kind = FI_AFF2;
			m->f1 = f;
			m->f2 = g;
			m->c1 = (int64_t)(e1 / det);
			m->c2 = (int64_t)(e2 / det);
			m->c0 = y[a] - m->c1 * FT[f].v[pts[a]] - m->c2 *
			    FT[g].v[pts[a]];
			if (check_fit(m, pts, y, n))
				return 1;
		}
	/* quadratic in one feature */
	for (f = 0; f < nft; f++) {
		uint32_t a = 0, b = NOTOK, c = NOTOK;
		__int128 xa, xb, xc, ya, yb, yc, den, na, nb;
		if (!feat_ok(f, pts, n))
			continue;
		for (i = 1; i < n; i++) {
			int64_t v = FT[f].v[pts[i]];
			if (b == NOTOK && v != FT[f].v[pts[a]])
				b = i;
			else if (b != NOTOK && v != FT[f].v[pts[a]] &&
			    v != FT[f].v[pts[b]]) {
				c = i;
				break;
			}
		}
		if (c == NOTOK)
			continue;
		xa = FT[f].v[pts[a]], xb = FT[f].v[pts[b]], xc = FT[f].v[pts[c]];
		ya = y[a], yb = y[b], yc = y[c];
		den = (xa - xb) * (xa - xc) * (xb - xc);
		na = xc * (yb - ya) + xb * (ya - yc) + xa * (yc - yb);
		nb = xc * xc * (ya - yb) + xb * xb * (yc - ya) + xa * xa * (yb - yc);
		if (den == 0 || na % den || nb % den)
			continue;
		m->kind = FI_QUAD1;
		m->f1 = f;
		m->c2 = (int64_t)(na / den);
		m->c1 = (int64_t)(nb / den);
		m->c0 = (int64_t)(ya - m->c2 * xa * xa - m->c1 * xa);
		if (check_fit(m, pts, y, n))
			return 1;
	}
	if (!(fl & 6))
		return 0;
	/* a decision tree over the features, simple fits at its leaves */
	if (fl & 2) {
		int save = ntr, leaves = 0, root = tree_build(pts, y, n, 0, &leaves);
		/* a deep tree is a chain of data-dependent branches: one load
		 * from a table over a feature is cheaper (below) */
		if (root >= 0 && mc_prefer_tab && tree_depth(root) > 2 && (fl & 4) &&
		    tab1_possible(pts, y, n)) {
			ntr = save;
			root = -1;
		}
		if (root >= 0) {
			m->kind = FI_TREE;
			m->tree = root;
			m->f1 = m->f2 = -1;
			return 1;
		}
		ntr = save;
	}
	if (!(fl & 4))
		return 0;
	/* packed 64-bit register-constant LUT (zero memory loads) */
	if (mc_prefer_tab == 2) {
		for (f = 0; f < nft; f++) {
			int64_t lo = INT64_MAX, hi = INT64_MIN;
			int64_t ymin = INT64_MAX, ymax = INT64_MIN;
			int64_t d0 = 0, d1 = 0, vals[64];
			uint8_t seen[64];
			int ndist = 0, bad = 0;
			uint64_t span;
			if (!feat_ok(f, pts, n))
				continue;
			for (i = 0; i < n; i++) {
				int64_t v = FT[f].v[pts[i]];
				lo = v < lo ? v : lo;
				hi = v > hi ? v : hi;
			}
			if (hi < lo || (uint64_t)(hi - lo) >= 64)
				continue;
			span = (uint64_t)(hi - lo) + 1;
			memset(seen, 0, sizeof seen);
			memset(vals, 0, sizeof vals);
			for (i = 0; i < n && !bad; i++) {
				uint64_t k = (uint64_t)(FT[f].v[pts[i]] - lo);
				int64_t yv = y[i];
				if (seen[k] && vals[k] != yv) {
					bad = 1;
					break;
				}
				seen[k] = 1;
				vals[k] = yv;
				ymin = yv < ymin ? yv : ymin;
				ymax = yv > ymax ? yv : ymax;
				if (ndist == 0) {
					d0 = yv;
					ndist = 1;
				} else if (ndist == 1 && yv != d0) {
					d1 = yv;
					ndist = 2;
				} else if (ndist == 2 && yv != d0 && yv != d1)
					ndist = 3;
			}
			if (bad || ndist < 2)
				continue;
			if (ndist == 2) {
				uint64_t mask = 0;
				uint64_t k;
				if (d0 > d1) {
					int64_t tmp = d0;
					d0 = d1;
					d1 = tmp;
				}
				for (k = 0; k < span; k++)
					if (seen[k] && vals[k] == d1)
						mask |= 1ULL << k;
				m->kind = FI_BITMASK;
				m->f1 = f;
				m->tlo = lo;
				m->mask = mask;
				m->bshift = 0;
				m->v0 = d0;
				m->v1 = d1;
				return 1;
			}
			if ((uint64_t)(ymax - ymin) <= 3 && span <= 32) {
				uint64_t mask = 0, k;
				for (k = 0; k < span; k++)
					if (seen[k])
						mask |= (uint64_t)(vals[k] - ymin) << (2 * k);
				m->kind = FI_PACKTAB;
				m->f1 = f;
				m->tlo = lo;
				m->mask = mask;
				m->bshift = 1;
				m->v0 = ymin;
				m->v1 = 3;
				return 1;
			}
			if ((uint64_t)(ymax - ymin) <= 15 && span <= 16) {
				uint64_t mask = 0, k;
				for (k = 0; k < span; k++)
					if (seen[k])
						mask |= (uint64_t)(vals[k] - ymin) << (4 * k);
				m->kind = FI_PACKTAB;
				m->f1 = f;
				m->tlo = lo;
				m->mask = mask;
				m->bshift = 2;
				m->v0 = ymin;
				m->v1 = 15;
				return 1;
			}
		}
	}
	/* a table over one feature */
	for (f = 0; f < nft; f++) {
		int64_t lo = INT64_MAX, hi = INT64_MIN;
		int bad = 0, t;
		uint8_t *seen;
		if (!feat_ok(f, pts, n))
			continue;
		for (i = 0; i < n; i++) {
			int64_t v = FT[f].v[pts[i]];
			lo = v < lo ? v : lo;
			hi = v > hi ? v : hi;
		}
		if ((uint64_t)(hi - lo) >= 4096)
			continue;
		t = tab_new(0, (uint32_t)(hi - lo + 1));
		if (t < 0)
			return 0;
		seen = xcalloc((size_t)(hi - lo + 1), 1);
		for (i = 0; i < n && !bad; i++) {
			uint64_t k = (uint64_t)(FT[f].v[pts[i]] - lo);
			if (seen[k] && TB[t].iv[k] != y[i])
				bad = 1;
			seen[k] = 1;
			TB[t].iv[k] = y[i];
		}
		free(seen);
		if (bad) {
			free(TB[t].iv);
			ntb--;
			continue;
		}
		m->kind = FI_TAB1;
		m->f1 = f;
		m->tab = t;
		m->tlo = lo;
		return 1;
	}
	/* a table over the whole input (not of a sample) */
	if (!D.sampled) {
		int t = tab_new(0, (uint32_t)D.total);
		if (t < 0)
			return 0;
		for (i = 0; i < n; i++)
			TB[t].iv[pts[i]] = y[i];
		m->kind = FI_TABX;
		m->f1 = nft - 1;
		m->tab = t;
		return 1;
	}
	return 0;
}

static int
fit_int(const uint64_t *pts, const int64_t *y, uint32_t n, struct mfit *m,
    int allow_chain)
{
	return fit_core(pts, y, n, m, (allow_chain ? 1 : 0) | 2 | 4);
}

static int
fit_simple(const uint64_t *pts, const int64_t *y, uint32_t n, struct mfit *m)
{
	return fit_core(pts, y, n, m, 1);
}

/* ---- the output's strings: text and decimal numbers ---- */

#define MC_MAXSEG 16
struct mseg {
	int nseg;
	uint8_t isnum[MC_MAXSEG];
	uint32_t off[MC_MAXSEG], len[MC_MAXSEG];	/* in BY */
	int64_t num[MC_MAXSEG];
};

/* isnum: 0 text, 1 a decimal number (num), 2 input num's string */
static int
segment(uint32_t off, uint32_t len, struct mseg *s)
{
	const uint8_t *b = BY.p + off;
	uint32_t i = 0, t0 = 0;

	while (i < len) {
		uint32_t d = i + (b[i] == '-'), e = d;
		while (e < len && isdigit(b[e]))
			e++;
		if (e > d && e - d <= 18 && (e - d == 1 || b[d] != '0') &&
		    !(d > i && e - d == 1 && b[d] == '0') &&
		    !(i > 0 && isdigit(b[i - 1]))) {
			int64_t v = 0;
			uint32_t k;
			if (i > t0) {
				if (s->nseg == MC_MAXSEG)
					return 0;
				s->isnum[s->nseg] = 0;
				s->off[s->nseg] = off + t0;
				s->len[s->nseg++] = i - t0;
			}
			for (k = d; k < e; k++)
				v = v * 10 + (b[k] - '0');
			if (s->nseg == MC_MAXSEG)
				return 0;
			s->isnum[s->nseg] = 1;
			s->num[s->nseg++] = d > i ? -v : v;
			i = t0 = e;
			continue;
		}
		if (b[i] == 0)
			return 0;	/* a null: no format string */
		i++;
	}
	if (i > t0) {
		if (s->nseg == MC_MAXSEG)
			return 0;
		s->isnum[s->nseg] = 0;
		s->off[s->nseg] = off + t0;
		s->len[s->nseg++] = i - t0;
	}
	return 1;
}

/* ---- C text ---- */

static void
c_lit(struct sbuf *o, const uint8_t *p, uint32_t n)
{
	uint32_t k, col = 0;

	sb_putc(o, '"');
	for (k = 0; k < n; k++) {
		int c = p[k];
		if (col > 70 && k + 1 < n) {
			sb_puts(o, "\"\n\t    \"");
			col = 0;
		}
		if (c == '"' || c == '\\')
			sb_printf(o, "\\%c", c), col += 2;
		else if (c == '\n')
			sb_puts(o, "\\n"), col += 2;
		else if (c == '\t')
			sb_puts(o, "\\t"), col += 2;
		else if (c < 32 || c >= 127)
			sb_printf(o, "\\%03o", c), col += 4;
		else if (c == '?' && k + 1 < n && p[k + 1] == '?')
			sb_puts(o, "?\"\"");	/* no trigraphs */
		else
			sb_putc(o, c), col++;
	}
	sb_putc(o, '"');
}

static const char *argc_name, *argv_name;

static void
str_expr(struct sbuf *o, const struct mc_input *in, int ix)
{
	int k;

	if (in->argv >= 0) {
		sb_printf(o, "%s[%d]", argv_name, in->argv);
		return;
	}
	for (k = 0; k < D.np; k++)
		if (D.pin[k] == ix) {
			sb_puts(o, sym_str(SM.name[AM.lst[AM.c[D.fn] + k]]));
			return;
		}
	sb_puts(o, in->name);
}

/* the C expression of feature f, as a long */
static void
feat_c(struct sbuf *o, int f)
{
	const struct mc_input *in = FT[f].in >= 0 ? &M.c->in[FT[f].in] : NULL;
	int k;

	if (FT[f].kind == FT_FLAT) {
		int any = 0;
		sb_puts(o, "(long)(");
		for (k = 0; k < D.nd; k++) {
			const struct mc_input *q = &M.c->in[D.d[k].in];
			int g;
			if (D.d[k].count == 1)
				continue;
			for (g = 0; g < nft; g++)
				if (FT[g].in == D.d[k].in && FT[g].kind ==
				    (q->kind == MI_INT ? FT_INT : FT_SIDX))
					break;
			if (any)
				sb_puts(o, " + ");
			any = 1;
			sb_printf(o, "%lluUL * (unsigned long)(ucas_f%d", (unsigned long
			    long)D.d[k].stride, g);
			if (q->kind == MI_INT)
				sb_printf(o, " - (%lldL)", (long long)q->lo);
			sb_puts(o, ")");
			FT[g].used = 1;
		}
		if (!any)
			sb_puts(o, "0");
		sb_puts(o, ")");
		return;
	}
	if (in->kind == MI_INT) {
		if (in->argv < 0 && D.ismain && D.argc_in == FT[f].in)
			sb_printf(o, "(long)%s", argc_name);
		else {
			sb_puts(o, "(long)");
			str_expr(o, in, FT[f].in);
		}
		return;
	}
	{
		struct sbuf s = {0};
		int64_t v0 = FT[f].kind == FT_SLEN ? in->lo : 0;
		char buf[80];
		str_expr(&s, in, FT[f].in);
		if (FT[f].kind == FT_SDEC) {
			str_of(in, 0, buf);
			if (!dec_value(buf, &v0))
				v0 = 0;
		}
		if (in->argv >= 0 && D.argc_in >= 0)
			sb_printf(o, "(%s > %d ? ", argc_name, in->argv);
		if (FT[f].kind == FT_SCH) {
			/* past the end: -1, as the feature says */
			char b0[80];
			str_of(in, 0, b0);
			v0 = FT[f].lit < (int)strlen(b0) ? (unsigned char)b0[FT[f].lit] :
			    -1;
		}
		if (FT[f].kind == FT_SEQ) {
			str_of(in, 0, buf);
			v0 = strlen(buf) == M.strlen_[FT[f].lit] && !memcmp(buf,
			    M.strb.p + M.stroff[FT[f].lit], strlen(buf));
		}
		switch (FT[f].kind) {
		case FT_SEQ:
			sb_printf(o, "ucas_m_streq(%s, ", s.p);
			c_lit(o, (const uint8_t *)M.strb.p + M.stroff[FT[f].lit],
			    M.strlen_[FT[f].lit]);
			sb_puts(o, ")");
			break;
		case FT_SCH:
			sb_printf(o, "ucas_m_sch(%s, %d)", s.p, FT[f].lit);
			break;
		case FT_SLEN:
			sb_printf(o, "ucas_m_slen(%s)", s.p);
			break;
		case FT_SDEC:
			sb_printf(o, "ucas_m_sdec(%s)", s.p);
			break;
		default:
			sb_printf(o, "ucas_m_sidx(%s, %lld, %d, %d)", s.p,
			    (long long)in->lo, in->chi - in->clo + 1, in->clo);
		}
		if (in->argv >= 0 && D.argc_in >= 0)
			sb_printf(o, " : %lldL)", (long long)v0);
		free(s.p);
	}
}

static void fit_c(struct sbuf *o, const struct mfit *m);

static void
tree_c(struct sbuf *o, int t)
{
	if (TR[t].leaf) {
		fit_c(o, &TR[t].m);
		return;
	}
	FT[TR[t].f].used = 1;
	sb_printf(o, "(ucas_f%d < %lldL ? ", TR[t].f, (long long)TR[t].t);
	tree_c(o, TR[t].l);
	sb_puts(o, " : ");
	tree_c(o, TR[t].r);
	sb_puts(o, ")");
}

static void
fit_c(struct sbuf *o, const struct mfit *m)
{
	int k;

	if (m->f1 >= 0)
		FT[m->f1].used = 1;
	if (m->f2 >= 0)
		FT[m->f2].used = 1;
	switch (m->kind) {
	case FI_CONST:
		sb_printf(o, "%lldL", (long long)m->c0);
		break;
	case FI_AFF1:
		if (m->c1 == 1)
			sb_printf(o, "(ucas_f%d + %lldL)", m->f1, (long long)m->c0);
		else
			sb_printf(o, "(%lldL * ucas_f%d + %lldL)", (long long)m->c1,
			    m->f1, (long long)m->c0);
		break;
	case FI_AFF2:
		sb_printf(o, "(%lldL * ucas_f%d + %lldL * ucas_f%d + %lldL)",
		    (long long)m->c1, m->f1, (long long)m->c2, m->f2,
		    (long long)m->c0);
		break;
	case FI_QUAD1:
		sb_printf(o, "((%lldL * ucas_f%d + %lldL) * ucas_f%d + %lldL)",
		    (long long)m->c2, m->f1, (long long)m->c1, m->f1,
		    (long long)m->c0);
		break;
	case FI_CHAIN:
		sb_puts(o, "(");
		for (k = 0; k < m->nchain; k++)
			sb_printf(o, "ucas_f%d < %lldL ? %lldL : ", m->f1,
			    (long long)m->cut[k], (long long)m->val[k]);
		sb_printf(o, "%lldL)", (long long)m->val[m->nchain]);
		break;
	case FI_BITMASK:
		if (m->v0 == 0 && m->v1 == 1)
			sb_printf(o, "(long)((0x%llxUL >> (unsigned)(ucas_f%d - %lldL)) & 1UL)",
			    (unsigned long long)m->mask, m->f1, (long long)m->tlo);
		else
			sb_printf(o, "(((0x%llxUL >> (unsigned)(ucas_f%d - %lldL)) & 1UL) ? %lldL : %lldL)",
			    (unsigned long long)m->mask, m->f1, (long long)m->tlo,
			    (long long)m->v1, (long long)m->v0);
		break;
	case FI_PACKTAB:
		if (m->v0 == 0)
			sb_printf(o, "(long)((0x%llxUL >> (((unsigned)(ucas_f%d - %lldL)) << %d)) & %lldUL)",
			    (unsigned long long)m->mask, m->f1, (long long)m->tlo,
			    m->bshift, (long long)m->v1);
		else
			sb_printf(o, "((long)((0x%llxUL >> (((unsigned)(ucas_f%d - %lldL)) << %d)) & %lldUL) + %lldL)",
			    (unsigned long long)m->mask, m->f1, (long long)m->tlo,
			    m->bshift, (long long)m->v1, (long long)m->v0);
		break;
	case FI_TAB1:
		sb_printf(o, "(long)ucas_t%d[ucas_f%d - %lldL]", m->tab, m->f1,
		    (long long)m->tlo);
		break;
	case FI_TABX:
		sb_printf(o, "(long)ucas_t%d[ucas_f%d]", m->tab, nft - 1);
		break;
	case FI_TREE:
		tree_c(o, m->tree);
		break;
	}
}

static const char *
int_ctype(int64_t lo, int64_t hi)
{
	if (lo >= 0 && hi <= 255)
		return "unsigned char";
	if (lo >= -128 && hi <= 127)
		return "signed char";
	if (lo >= 0 && hi <= 65535)
		return "unsigned short";
	if (lo >= -32768 && hi <= 32767)
		return "short";
	if (lo >= INT32_MIN && hi <= INT32_MAX)
		return "int";
	return "long";
}

static void
tables_c(struct sbuf *o)
{
	int t;
	uint32_t k;

	for (t = 0; t < ntb; t++) {
		if (TB[t].str) {
			int nul = 0;
			for (k = 0; k < TB[t].n; k++)
				nul |= memchr(BY.p + TB[t].boff[k], 0, TB[t].blen[k])
				    != NULL;
			sb_printf(o, "static const char *const ucas_t%d[%u] = {\n",
			    t, TB[t].n);
			for (k = 0; k < TB[t].n; k++) {
				sb_puts(o, "\t");
				c_lit(o, BY.p + TB[t].boff[k], TB[t].blen[k]);
				sb_puts(o, k + 1 < TB[t].n ? ",\n" : "\n");
			}
			sb_puts(o, "};\n");
			if (nul || 1) {
				int64_t hi = 0;
				for (k = 0; k < TB[t].n; k++)
					hi = TB[t].blen[k] > hi ? TB[t].blen[k] : hi;
				sb_printf(o, "static const %s ucas_l%d[%u] = {",
				    int_ctype(0, hi), t, TB[t].n);
				for (k = 0; k < TB[t].n; k++)
					sb_printf(o, "%s%u", k % 16 ? ", " : k ? ",\n\t" :
					    "\n\t", TB[t].blen[k]);
				sb_puts(o, "\n};\n");
			}
		} else {
			int64_t lo = INT64_MAX, hi = INT64_MIN;
			for (k = 0; k < TB[t].n; k++) {
				lo = TB[t].iv[k] < lo ? TB[t].iv[k] : lo;
				hi = TB[t].iv[k] > hi ? TB[t].iv[k] : hi;
			}
			sb_printf(o, "static const %s ucas_t%d[%u] = {", int_ctype(lo,
			    hi), t, TB[t].n);
			for (k = 0; k < TB[t].n; k++)
				sb_printf(o, "%s%lld", k % 16 ? ", " : k ? ",\n\t" : "\n\t",
				    (long long)TB[t].iv[k]);
			sb_puts(o, "\n};\n");
		}
	}
}

static int mc_pfx;	/* the entry's number: its tables' names */
const char *cf_macro_baseline;

/* the table names carry the entry's number */
static void
fix_names(struct sbuf *o)
{
	struct sbuf r = {0};
	size_t k;

	sb_puts(&r, "");
	for (k = 0; k < o->n; k++) {
		if (!strncmp(o->p + k, "ucas_t", 6) && isdigit((unsigned char)
		    o->p[k + 6])) {
			sb_printf(&r, "ucas%d_t", mc_pfx);
			k += 5;
			continue;
		}
		if (!strncmp(o->p + k, "ucas_l", 6) && isdigit((unsigned char)
		    o->p[k + 6])) {
			sb_printf(&r, "ucas%d_l", mc_pfx);
			k += 5;
			continue;
		}
		sb_putc(&r, o->p[k]);
	}
	free(o->p);
	*o = r;
}

/* the same string at every point? */
static int
bytes_eq(uint32_t a, uint32_t b)
{
	return VA.blen[a] == VA.blen[b] && !memcmp(BY.p + VA.boff[a],
	    BY.p + VA.boff[b], VA.blen[a]);
}

/* a table of strings: over one feature, or over the whole input */
static int
str_table(const uint64_t *pts, const uint32_t *vals, uint32_t n, int *tab,
    int *feat, int64_t *lo)
{
	int f, t;
	uint32_t i;

	for (f = 0; f < nft; f++) {
		int64_t l = INT64_MAX, h = INT64_MIN;
		int bad = 0;
		uint32_t *first;
		if (!feat_ok(f, pts, n))
			continue;
		for (i = 0; i < n; i++) {
			int64_t v = FT[f].v[pts[i]];
			l = v < l ? v : l;
			h = v > h ? v : h;
		}
		if ((uint64_t)(h - l) >= 4096)
			continue;
		first = xcalloc((size_t)(h - l + 1), sizeof *first);
		for (i = 0; i < n && !bad; i++) {
			uint64_t k = (uint64_t)(FT[f].v[pts[i]] - l);
			if (first[k] && !bytes_eq(first[k] - 1, vals[i]))
				bad = 1;
			if (!first[k])
				first[k] = vals[i] + 1;
		}
		if (!bad) {
			t = tab_new(1, (uint32_t)(h - l + 1));
			if (t < 0) {
				free(first);
				return 0;
			}
			for (i = 0; i < TB[t].n; i++)
				if (first[i]) {
					TB[t].boff[i] = VA.boff[first[i] - 1];
					TB[t].blen[i] = VA.blen[first[i] - 1];
				}
			free(first);
			*tab = t;
			*feat = f;
			*lo = l;
			return 1;
		}
		free(first);
	}
	if (D.sampled)
		return 0;
	t = tab_new(1, (uint32_t)D.total);
	if (t < 0)
		return 0;
	for (i = 0; i < n; i++) {
		TB[t].boff[pts[i]] = VA.boff[vals[i]];
		TB[t].blen[pts[i]] = VA.blen[vals[i]];
	}
	*tab = t;
	*feat = nft - 1;
	*lo = 0;
	return 1;
}

static void
lit_escaped_pct(struct sbuf *o, uint32_t off, uint32_t len)
{
	uint8_t *tmp = xmalloc(2 * (size_t)len + 1);
	uint32_t k, m = 0;

	for (k = 0; k < len; k++) {
		tmp[m++] = BY.p[off + k];
		if (BY.p[off + k] == '%')
			tmp[m++] = '%';
	}
	c_lit(o, tmp, m);
	free(tmp);
}

static const char *
stream_name(int fd)
{
	return fd == 2 ? "stderr" : "stdout";
}

/* input ix's string at point p (an argv[K] past argc: none) */
static int
pt_str(int ix, uint64_t p, char *buf)
{
	int64_t iv[MC_MAXIN];
	const struct mc_input *in = &M.c->in[ix];

	point_vals(p, iv);
	if (in->argv >= 0 && D.argc_in >= 0 && in->argv >= iv[D.argc_in])
		return 0;
	str_of(in, (uint64_t)iv[ix], buf);
	return 1;
}

/*
 * An output that is a fixed text around one of the input strings (an
 * echo, "unknown command %s"): printf with %s, as in programming by
 * example's substring expressions (Gulwani, POPL 2011)
 */
static int
template_c(struct sbuf *o, const uint64_t *pts, const uint32_t *col,
    uint32_t n, int fd)
{
	int ix;

	for (ix = 0; ix < M.c->nin; ix++) {
		uint32_t i, pre = 0, suf = 0;
		int ok = M.c->in[ix].kind == MI_STR;
		for (i = 0; i < n && ok; i++) {
			char buf[80];
			const uint8_t *b = BY.p + VA.boff[col[i]];
			uint32_t bl = VA.blen[col[i]], L, k;
			if (!pt_str(ix, pts[i], buf) || (L = (uint32_t)strlen(buf)) == 0) {
				ok = 0;
				break;
			}
			for (k = 0; k + L <= bl && memcmp(b + k, buf, L); k++)
				;
			if (k + L > bl) {
				ok = 0;
				break;
			}
			if (i == 0) {
				pre = k;
				suf = bl - k - L;
			} else if (k != pre || bl - k - L != suf ||
			    memcmp(b, BY.p + VA.boff[col[0]], pre) ||
			    memcmp(b + k + L, BY.p + VA.boff[col[0]] + VA.blen[col[0]] -
			    suf, suf))
				ok = 0;
		}
		if (!ok)
			continue;
		{
			struct sbuf fm = {0}, se = {0};
			uint32_t b0 = VA.boff[col[0]], bl0 = VA.blen[col[0]];
			uint8_t *tmp = xmalloc(2 * (size_t)(pre + suf) + 3);
			uint32_t k, m = 0;
			if (memchr(BY.p + b0, 0, bl0)) {
				free(tmp);
				continue;
			}
			for (k = 0; k < pre; k++) {
				tmp[m++] = BY.p[b0 + k];
				if (BY.p[b0 + k] == '%')
					tmp[m++] = '%';
			}
			tmp[m++] = '%';
			tmp[m++] = 's';
			for (k = bl0 - suf; k < bl0; k++) {
				tmp[m++] = BY.p[b0 + k];
				if (BY.p[b0 + k] == '%')
					tmp[m++] = '%';
			}
			c_lit(&fm, tmp, m);
			free(tmp);
			str_expr(&se, &M.c->in[ix], ix);
			if (fd == 1)
				sb_printf(o, "\tprintf(%s, %s);\n", fm.p, se.p);
			else
				sb_printf(o, "\tfprintf(%s, %s, %s);\n", stream_name(fd), fm.p,
				    se.p);
			free(fm.p);
			free(se.p);
			return 1;
		}
	}
	return 0;
}

static int pt_str(int ix, uint64_t p, char *buf);

/* an output value at point p as text, numbers and an input's string
 * (the first one found in it) */
static int
tok_value(uint32_t v, uint64_t p, struct mseg *s)
{
	uint32_t off = VA.boff[v], len = VA.blen[v], k, L;
	int ix;
	char buf[80];

	s->nseg = 0;
	for (ix = 0; ix < M.c->nin; ix++) {
		if (M.c->in[ix].kind != MI_STR || !pt_str(ix, p, buf) ||
		    (L = (uint32_t)strlen(buf)) == 0)
			continue;
		for (k = 0; k + L <= len && memcmp(BY.p + off + k, buf, L); k++)
			;
		if (k + L > len)
			continue;
		if (!segment(off, k, s) || s->nseg == MC_MAXSEG)
			return 0;
		s->isnum[s->nseg] = 2;
		s->num[s->nseg++] = ix;
		return segment(off + k + L, len - k - L, s);
	}
	return segment(off, len, s);
}

/* the statements of one group: its points pts (the first one's trace
 * is the shape) */
static int
group_c(struct sbuf *o, const uint64_t *pts, uint32_t n, int nret_void,
    uint32_t rt, char *why, size_t wn)
{
	uint32_t e0 = P.ev0[pts[0]], ne = P.nev[pts[0]], j, i, v;
	int64_t *y = xmalloc(n * sizeof *y);
	uint32_t *col = xmalloc(n * sizeof *col);
	struct mseg *sg = xmalloc(n * sizeof *sg);
	struct mfit m;

	for (j = 0; j < ne; j++) {
		uint32_t ev = e0 + j;
		int kind = EV.kind[ev];
		if (kind == EV_OUT) {
			uint32_t v0 = EV.v0[ev];
			int same = 1, shape = 1;
			for (i = 0; i < n; i++) {
				col[i] = EV.v0[P.ev0[pts[i]] + j];
				same &= bytes_eq(col[i], v0);
			}
			if (same) {
				int nul = memchr(BY.p + VA.boff[v0], 0, VA.blen[v0]) !=
				    NULL;
				if (nul) {
					sb_puts(o, "\tfwrite(");
					c_lit(o, BY.p + VA.boff[v0], VA.blen[v0]);
					sb_printf(o, ", 1, %u, %s);\n", VA.blen[v0],
					    stream_name(EV.fd[ev]));
				} else {
					sb_puts(o, "\tfputs(");
					c_lit(o, BY.p + VA.boff[v0], VA.blen[v0]);
					sb_printf(o, ", %s);\n", stream_name(EV.fd[ev]));
				}
				continue;
			}
			for (i = 0; i < n && shape; i++) {
				if (!tok_value(col[i], pts[i], &sg[i]))
					shape = 0;
				else if (i && sg[i].nseg != sg[0].nseg)
					shape = 0;
				else if (i) {
					int s;
					for (s = 0; s < sg[0].nseg && shape; s++)
						if (sg[i].isnum[s] != sg[0].isnum[s] ||
						    (sg[0].isnum[s] == 2 && sg[i].num[s] !=
						    sg[0].num[s]) ||
						    (!sg[0].isnum[s] && (sg[i].len[s] !=
						    sg[0].len[s] || memcmp(BY.p + sg[i].off[s],
						    BY.p + sg[0].off[s], sg[0].len[s]))))
							shape = 0;
				}
			}
			if (shape) {
				struct sbuf fm = {0}, args = {0};
				int s, nnum = 0;
				sb_puts(&fm, "");
				sb_puts(&args, "");
				for (s = 0; s < sg[0].nseg; s++) {
					if (!sg[0].isnum[s])
						continue;
					nnum++;
				}
				{
					/* the format: the text with %ld for each number */
					uint8_t *tmp;
					size_t tn = 0, cap = 64;
					tmp = xmalloc(cap);
					for (s = 0; s < sg[0].nseg; s++) {
						size_t need = sg[0].isnum[s] ? 3 :
						    2 * (size_t)sg[0].len[s];
						uint32_t k;
						while (tn + need + 1 > cap)
							cap *= 2, tmp = xrealloc(tmp, cap);
						if (sg[0].isnum[s]) {
							memcpy(tmp + tn, sg[0].isnum[s] == 1 ? "%ld" :
							    "%s", sg[0].isnum[s] == 1 ? 3 : 2);
							tn += sg[0].isnum[s] == 1 ? 3 : 2;
							continue;
						}
						for (k = 0; k < sg[0].len[s]; k++) {
							uint8_t c = BY.p[sg[0].off[s] + k];
							tmp[tn++] = c;
							if (c == '%')
								tmp[tn++] = '%';
						}
					}
					c_lit(&fm, tmp, (uint32_t)tn);
					free(tmp);
				}
				for (s = 0; s < sg[0].nseg; s++) {
					if (!sg[0].isnum[s])
						continue;
					if (sg[0].isnum[s] == 2) {
						sb_puts(&args, ", ");
						str_expr(&args, &M.c->in[sg[0].num[s]],
						    (int)sg[0].num[s]);
						continue;
					}
					for (i = 0; i < n; i++)
						y[i] = sg[i].num[s];
					if (!fit_int(pts, y, n, &m, 1)) {
						snprintf(why, wn, "more than %d tables",
						    MC_MAXTAB);
						goto bad;
					}
					sb_puts(&args, ", ");
					fit_c(&args, &m);
				}
				if (EV.fd[ev] == 1)
					sb_printf(o, "\tprintf(%s%s);\n", fm.p, args.p);
				else
					sb_printf(o, "\tfprintf(%s, %s%s);\n",
					    stream_name(EV.fd[ev]), fm.p, args.p);
				free(fm.p);
				free(args.p);
				(void)nnum;
				continue;
			}
			{
				int t, f;
				int64_t lo;
				struct sbuf ix = {0};
				if (!str_table(pts, col, n, &t, &f, &lo)) {
					snprintf(why, wn, "more than %d tables", MC_MAXTAB);
					goto bad;
				}
				FT[f].used = 1;
				if (FT[f].kind == FT_FLAT)
					sb_printf(&ix, "ucas_f%d", f);
				else
					sb_printf(&ix, "ucas_f%d - %lldL", f, (long long)lo);
				sb_printf(o, "\tfwrite(ucas_t%d[%s], 1, ucas_l%d[%s], %s);\n",
				    t, ix.p, t, ix.p, stream_name(EV.fd[ev]));
				free(ix.p);
			}
			continue;
		}
		if (kind == EV_HOLE) {
			uint32_t s = func_named(sym_str(EV.name[ev])), ft = SM.ty[s],
			    na = EV.nv[ev];
			sb_printf(o, "\t(void)%s(", sym_str(EV.name[ev]));
			for (v = 0; v < na; v++) {
				uint32_t pt = v < CT.nf[ft] ? CT.fty[CT.fst[ft] + v] :
				    ct_basic(CT_LONG);
				int isb = VA.isb[EV.v0[ev] + v], same = 1;
				if (v)
					sb_puts(o, ", ");
				for (i = 0; i < n; i++) {
					col[i] = EV.v0[P.ev0[pts[i]] + j] + v;
					y[i] = VA.iv[col[i]];
					if (isb)
						same &= bytes_eq(col[i], col[0]);
				}
				if (!isb) {
					struct sbuf ts = {0};
					if (!fit_int(pts, y, n, &m, 1)) {
						snprintf(why, wn, "more than %d tables",
						    MC_MAXTAB);
						goto bad;
					}
					ct_str(&ts, ct_unqual(pt), "");
					sb_printf(o, "(%s)", ts.p);
					free(ts.p);
					fit_c(o, &m);
				} else if (same)
					c_lit(o, BY.p + VA.boff[col[0]], VA.blen[col[0]]);
				else {
					int t, f;
					int64_t lo;
					if (!str_table(pts, col, n, &t, &f, &lo)) {
						snprintf(why, wn, "more than %d tables",
						    MC_MAXTAB);
						goto bad;
					}
					FT[f].used = 1;
					if (FT[f].kind == FT_FLAT)
						sb_printf(o, "ucas_t%d[ucas_f%d]", t, f);
					else
						sb_printf(o, "ucas_t%d[ucas_f%d - %lldL]", t, f,
						    (long long)lo);
				}
			}
			sb_puts(o, ");\n");
			continue;
		}
		/* the end */
		{
			int how = EV.fd[ev], hasv = EV.nv[ev] > 0;
			struct sbuf ts = {0};
			if (how == END_ABORT) {
				sb_puts(o, "\tabort();\n");
				continue;
			}
			if (!hasv) {
				sb_puts(o, nret_void ? "\treturn;\n" : "\treturn 0;\n");
				continue;
			}
			for (i = 0; i < n; i++)
				y[i] = VA.iv[EV.v0[P.ev0[pts[i]] + j]];
			if (!fit_int(pts, y, n, &m, 1)) {
				snprintf(why, wn, "more than %d tables", MC_MAXTAB);
				goto bad;
			}
			if (how == END_EXIT && !D.ismain) {
				sb_puts(o, "\texit((int)");
				fit_c(o, &m);
				sb_puts(o, ");\n");
				continue;
			}
			ct_str(&ts, ct_unqual(rt), "");
			sb_printf(o, "\treturn (%s)", ts.p);
			free(ts.p);
			fit_c(o, &m);
			sb_puts(o, ";\n");
		}
	}
	free(y);
	free(col);
	free(sg);
	return 1;
bad:
	free(y);
	free(col);
	free(sg);
	return 0;
}

static const char mc_helpers[] =
    "#ifndef UCAS_MACRO_HELPERS\n"
    "#define UCAS_MACRO_HELPERS\n"
    "static long ucas_m_slen(const char *s) { long n = 0; while (s[n]) n++;"
    " return n; }\n"
    "static long ucas_m_sdec(const char *s) { long v = 0; int g = *s == '-';"
    " s += g; while (*s) v = v * 10 + (*s++ - '0'); return g ? -v : v; }\n"
    "static long ucas_m_sidx(const char *s, long lmin, long r, int clo)\n"
    "{\n\tlong n = ucas_m_slen(s), b = 0, p = 1, ix = 0, k;\n"
    "\tfor (k = 0; k < n; k++) { if (k >= lmin) b += p; p *= r; }\n"
    "\tfor (k = n - 1; k >= 0; k--) ix = ix * r + "
    "((unsigned char)s[k] - clo);\n\treturn b + ix;\n}\n"
    "static long ucas_m_streq(const char *a, const char *b) { while (*a && "
    "*a == *b) a++, b++; return *a == *b; }\n"
    "static long ucas_m_sch(const char *s, int k) { int j; for (j = 0; j < k; "
    "j++) if (!s[j]) return -1; return s[k] ? (unsigned char)s[k] : -1; }\n"
    "#endif\n";

/*
 * The new body of the entry: o gets the tables and helpers (before the
 * function) in pre, the body in body.  why: when it cannot.
 */
static int
synth(struct sbuf *pre, struct sbuf *body, struct sbuf *sum, char *why,
    size_t wn)
{
	uint64_t p, *gp = NULL;
	uint32_t ng = 0, k;
	char **sig = NULL;
	uint32_t *gn = NULL;
	struct sbuf s = {0}, cases = {0}, decl = {0};
	struct mfit gsel;
	uint32_t rt = CT.base[SM.ty[D.entry]];
	int nret_void = tcls(rt) == TC_VOID, f, strh = 0;
	uint64_t *pts;
	int64_t *gy;
	uint32_t nok = 0, i;

	ntb = 0;
	ntr = 0;
	P.grp = xcalloc(D.total, sizeof *P.grp);
	pts = xmalloc(D.total * sizeof *pts);
	gy = xmalloc(D.total * sizeof *gy);
	/* the groups: the shape of a trace (its events, the hole called,
	 * how it ends, which values are strings), not its values */
	for (p = 0; p < D.total; p++) {
		uint32_t e;
		if (P.st[p] != RUN_OK || (D.sampled && (p & 1) && p >= 256))
			continue;	/* sampled: the odd ones are held out */
		sb_clear(&s);
		sb_puts(&s, "");
		for (e = P.ev0[p]; e < P.ev0[p] + P.nev[p]; e++) {
			sb_printf(&s, "%d.%d.%u.%u:", EV.kind[e], EV.fd[e], EV.name[e],
			    EV.nv[e]);
			for (k = 0; k < EV.nv[e]; k++)
				sb_putc(&s, '0' + VA.isb[EV.v0[e] + k]);
			if (EV.kind[e] == EV_OUT) {
				/* the skeleton: text, numbers and echoed inputs */
				struct mseg sk;
				int q;
				if (!tok_value(EV.v0[e], p, &sk))
					sb_puts(&s, "raw");
				else
					for (q = 0; q < sk.nseg; q++)
						if (sk.isnum[q] == 1)
							sb_puts(&s, "\001#");
						else if (sk.isnum[q] == 2)
							sb_printf(&s, "\002%d", (int)sk.num[q]);
						else {
							uint32_t z;
							sb_putc(&s, 3);
							for (z = 0; z < sk.len[q]; z++)
								sb_putc(&s, BY.p[sk.off[q] + z] ?
								    BY.p[sk.off[q] + z] : 4);
						}
			}
			sb_putc(&s, ';');
		}
		for (k = 0; k < ng && strcmp(sig[k], s.p); k++)
			;
		if (k == ng) {
			if (ng == 64) {
				snprintf(why, wn, "more than 64 kinds of behaviour (the "
				    "traces' shapes)");
				goto fail;
			}
			sig = xrealloc(sig, (ng + 1) * sizeof *sig);
			gn = xrealloc(gn, (ng + 1) * sizeof *gn);
			sig[ng] = strdup(s.p);
			gn[ng] = 0;
			ng++;
		}
		P.grp[p] = (int)k;
		gn[k]++;
		pts[nok] = p;
		gy[nok++] = k;
	}
	if (nok == 0) {
		snprintf(why, wn, "every input is outside the domain (undefined "
		    "behaviour or an error not checked for), e.g. %s",
		    P.nub ? P.ub_ex : P.noerr_ex);
		goto fail;
	}
	/* the group of an input */
	if (ng > 1 && !fit_int(pts, gy, nok, &gsel, 1)) {
		snprintf(why, wn, "more than %d tables", MC_MAXTAB);
		goto fail;
	}
	gp = xmalloc(D.total * sizeof *gp);
	sb_puts(&cases, "");
	for (k = 0; k < ng; k++) {
		uint32_t n = 0;
		for (i = 0; i < nok; i++)
			if (P.grp[pts[i]] == (int)k)
				gp[n++] = pts[i];
		if (ng > 1)
			sb_printf(&cases, k + 1 < ng ? "\tcase %u: {\n" : "\tdefault: {\n",
			    k);
		if (!group_c(&cases, gp, n, nret_void, rt, why, wn))
			goto fail;
		if (ng > 1)
			sb_puts(&cases, "\t}\n");
	}
	/* the features used, and those the flat index needs */
	if (ng > 1)
		fit_c(&s, &gsel);
	if (FT[nft - 1].used) {
		struct sbuf d = {0};
		feat_c(&d, nft - 1);
		free(d.p);
	}
	sb_puts(&decl, "");
	for (f = 0; f < nft; f++)
		if (FT[f].used) {
			sb_printf(&decl, "\tlong ucas_f%d = ", f);
			feat_c(&decl, f);
			sb_puts(&decl, ";\n");
			if (FT[f].kind != FT_INT && FT[f].kind != FT_FLAT)
				strh = 1;
		}
	sb_puts(pre, "");
	if (strh)
		sb_puts(pre, mc_helpers);
	tables_c(pre);
	sb_puts(body, "{\n");
	sb_printf(body, "\t/* ucas macro rewrite: %u inputs, %u behaviour%s; "
	    "see the report */\n", nok, ng,
	    ng == 1 ? "" : "s");
	sb_puts(body, decl.p);
	if (ng > 1) {
		sb_puts(body, "\tswitch ((int)");
		sb_clear(&s);
		sb_puts(&s, "");
		fit_c(&s, &gsel);
		sb_printf(body, "%s) {\n", s.p);
		sb_puts(body, cases.p);
		sb_puts(body, "\t}\n");
	} else
		sb_puts(body, cases.p);
	sb_puts(body, "}\n");
	fix_names(pre);
	fix_names(body);
	sb_printf(sum, "%u behaviour%s over %u inputs", ng, ng == 1 ? "" : "s",
	    nok);
	if (ntb)
		sb_printf(sum, ", %d table%s", ntb, ntb == 1 ? "" : "s");
	{
		static const char *const fk[] = {"constant", "affine", "affine in "
		    "two inputs", "quadratic", "a table", "a table over the whole "
		    "input", "a range test", "a decision tree", "a bitmask",
		    "a packed register table"};
		if (ng > 1)
			sb_printf(sum, "; the behaviour chosen by %s", fk[gsel.kind]);
	}
	for (k = 0; k < ng; k++)
		free(sig[k]);
	free(sig);
	free(gn);
	free(gp);
	free(pts);
	free(gy);
	free(s.p);
	free(cases.p);
	free(decl.p);
	return 1;
fail:
	for (k = 0; k < ng; k++)
		free(sig[k]);
	free(sig);
	free(gn);
	free(gp);
	free(pts);
	free(gy);
	free(s.p);
	free(cases.p);
	free(decl.p);
	return 0;
}

/* ================================================================
 * The driver
 * ================================================================ */

static int
trace_eq(uint64_t p, uint32_t e1)
{
	uint32_t a = P.ev0[p], n = P.nev[p], k, v;

	if (EV.n - e1 != n)
		return 0;
	for (k = 0; k < n; k++) {
		uint32_t x = a + k, y = e1 + k;
		if (EV.kind[x] != EV.kind[y] || EV.fd[x] != EV.fd[y] ||
		    EV.name[x] != EV.name[y] || EV.nv[x] != EV.nv[y])
			return 0;
		for (v = 0; v < EV.nv[x]; v++) {
			uint32_t va = EV.v0[x] + v, vb = EV.v0[y] + v;
			if (VA.isb[va] != VA.isb[vb])
				return 0;
			if (VA.isb[va] ? !bytes_eq(va, vb) : VA.iv[va] != VA.iv[vb])
				return 0;
		}
	}
	return 1;
}

static void
trace_text(uint64_t p, struct sbuf *o)
{
	uint32_t e, v;

	for (e = P.ev0[p]; e < P.ev0[p] + P.nev[p]; e++) {
		if (EV.kind[e] == EV_OUT) {
			sb_printf(o, "%s ", stream_name(EV.fd[e]));
			c_lit(o, BY.p + VA.boff[EV.v0[e]], VA.blen[EV.v0[e]] > 60 ? 60 :
			    VA.blen[EV.v0[e]]);
		} else if (EV.kind[e] == EV_HOLE) {
			sb_printf(o, "%s(", sym_str(EV.name[e]));
			for (v = 0; v < EV.nv[e]; v++) {
				uint32_t x = EV.v0[e] + v;
				if (v)
					sb_puts(o, ", ");
				if (VA.isb[x])
					c_lit(o, BY.p + VA.boff[x], VA.blen[x]);
				else
					sb_printf(o, "%lld", (long long)VA.iv[x]);
			}
			sb_puts(o, ")");
		} else if (EV.fd[e] == END_ABORT)
			sb_puts(o, "abort");
		else if (EV.nv[e])
			sb_printf(o, "%s %lld", EV.fd[e] == END_EXIT ? "exit" : "return",
			    (long long)VA.iv[EV.v0[e]]);
		else
			sb_puts(o, "return");
		if (e + 1 < P.ev0[p] + P.nev[p])
			sb_puts(o, "; ");
	}
}

static int
load_unit(struct cf_unit *u, const char *src, const char *path,
    const struct cf_opts *o, const char *tail, char *why, size_t wn)
{
	int ok;

	const struct cf_target *plain = cf_target_find("x86-64");

	memset(u, 0, sizeof *u);
	cf_pp_tail = tail;
	cf_pp_incdir = o->incdir;
	/* preprocessed for plain x86-64: intrinsics stay behind their
	 * feature macros and the portable fallbacks are what runs (the
	 * meter prices with o->t's numbers all the same) */
	ok = cf_preprocess(u, path, src, plain ? plain : o->t) && cf_parse(u);
	cf_pp_tail = NULL;
	cf_pp_incdir = NULL;
	if (!ok)
		snprintf(why, wn, "%s", u->err.p ? u->err.p : "a syntax error");
	return ok;
}

static uint32_t
entry_sym(struct cf_unit *u, const char *name)
{
	int k;

	for (k = 0; k < u->nfn; k++) {
		uint32_t fn = u->fns[k], s = (uint32_t)u->A.iv[fn];
		if (!strcmp(sym_str(u->S.name[s]), name) &&
		    u->tk.file[u->A.t0[fn]] == 0)
			return s;
	}
	return NOTOK;
}

static void
reset_tables(void)
{
	EV.n = 0;
	VA.n = 0;
	BY.n = 0;
	free(P.st);
	free(P.ev0);
	free(P.nev);
	free(P.grp);
	memset(&P, 0, sizeof P);
}

/* one entry */
static void
macro_entry(const char *src, const char *path, const struct cf_opts *o,
    const struct mc_contract *c, const char *ename, struct cf_macro *r)
{
	struct cf_unit u, u2;
	uint32_t s, fn, from, to, bfrom, bto;
	uint64_t p, pi;
	struct sbuf pre = {0}, body = {0}, sum = {0}, nt = {0};
	clock_t t0 = clock();
	double budget = o->budget > 0 ? o->budget : 10;
	int k;

	memset(r, 0, sizeof *r);
	snprintf(r->entry, sizeof r->entry, "%s", ename);
	if (!load_unit(&u, src, path, o, c->tail.p, r->why, sizeof r->why))
		return;
	s = entry_sym(&u, ename);
	if (s == NOTOK) {
		snprintf(r->why, sizeof r->why, "no function %s in this file", ename);
		cf_unit_free(&u);
		return;
	}
	fn = u.S.decl[s];
	r->line = (int)u.tk.line[u.A.t0[fn]];
	M.t = o->t;
	M.wrapv = o->wrapv;
	entry_is_main = !strcmp(ename, "main");
	if (!prepare(&u, c, r->why, sizeof r->why) ||
	    !domain(s, r->why, sizeof r->why)) {
		cf_unit_free(&u);
		return;
	}
	if (!cf_span(&u, fn, &from, &to) || !cf_tspan(&u, u.A.t0[u.A.a[fn]],
	    u.A.t0[u.A.a[fn]], &bfrom, &bto)) {
		snprintf(r->why, sizeof r->why, "%s is not one piece of the main "
		    "file (macros)", ename);
		cf_unit_free(&u);
		return;
	}
	argc_name = argv_name = "";
	if (D.ismain && D.np >= 1)
		argc_name = sym_str(u.S.name[u.A.lst[u.A.c[fn]]]);
	if (D.ismain && D.np >= 2)
		argv_name = sym_str(u.S.name[u.A.lst[u.A.c[fn] + 1]]);
	reset_tables();
	P.st = xcalloc(D.total, 1);
	P.ev0 = xcalloc(D.total, sizeof *P.ev0);
	P.nev = xcalloc(D.total, sizeof *P.nev);
	for (pi = 0; pi < D.total; pi++) {
		p = point_at(pi);
		int64_t iv[MC_MAXIN];
		int st;
		point_vals(p, iv);
		M.ival = iv;
		if (point_redundant(iv)) {
			P.st[p] = RUN_UB + 16;	/* not an input of its own */
			P.nskip++;
			continue;
		}
		P.ev0[p] = EV.n;
		st = run_point(p);
		P.st[p] = (uint8_t)st;
		P.nev[p] = EV.n - P.ev0[p];
		if (st == RUN_OK) {
			P.nok++;
			P.cost += M.cost;
		} else if (st == RUN_UB || st == RUN_NOERR) {
			long *cnt = st == RUN_UB ? &P.nub : &P.nnoerr;
			char *ex = st == RUN_UB ? P.ub_ex : P.noerr_ex;
			if ((*cnt)++ == 0) {
				char in[200];
				point_text(p, in, sizeof in);
				snprintf(ex, 300, "%s (line %u) at %s", M.why, M.why_line,
				    in);
			}
		} else {
			char in[200];
			point_text(p, in, sizeof in);
			snprintf(r->why, sizeof r->why, "%s (line %u, at %s)", M.why,
			    M.why_line, in);
			goto out;
		}
		if ((double)(clock() - t0) / CLOCKS_PER_SEC > budget) {
			snprintf(r->why, sizeof r->why, "the runs took more than the "
			    "budget (%.0f s) after %llu of %llu inputs", budget,
			    (unsigned long long)p + 1, (unsigned long long)D.total);
			goto out;
		}
	}
	r->points = (long)P.nok;
	r->sampled = D.sampled;
	r->domain = D.real_total;
	r->nub = P.nub;
	r->nnoerr = P.nnoerr;
	if (P.nub)
		r->ub_example = strdup(P.ub_ex);
	if (P.nnoerr)
		r->noerr_example = strdup(P.noerr_ex);
	r->cost0 = P.nok ? P.cost / P.nok : 0;
	if (P.nok) {
		/* an example of what the program does */
		struct sbuf ex = {0};
		for (p = 0; p < D.total && P.st[p] != RUN_OK; p++)
			;
		{
			char in[200];
			point_text(p, in, sizeof in);
			sb_printf(&ex, "%s: ", in);
		}
		trace_text(p, &ex);
		r->example = ex.p;
	}
	features();
	mc_pfx = o->macro_index;
	/* three syntheses: decision trees as deep as they come, tables
	 * preferred to deep trees, and packed 64-bit register-constant LUTs;
	 * each validated, the meter picks */
	{
		int variant, have = 0;
		double best = 0;
		char why0[400] = "";
		for (variant = 0; variant < 3; variant++) {
			char why2[300];
			double cost = 0;
			uint32_t s2;
			int bad = 0;
			if (variant && (!prepare(&u, c, why2, sizeof why2) ||
			    !domain(s, why2, sizeof why2)))
				break;
			mc_prefer_tab = variant;
			sb_clear(&pre);
			sb_clear(&body);
			sb_clear(&sum);
			sb_clear(&nt);
			sb_puts(&sum, "");
			for (k = 0; k < ntb; k++) {
				free(TB[k].iv);
				free(TB[k].boff);
				free(TB[k].blen);
			}
			ntb = 0;
			for (k = 0; k < nft; k++)
				FT[k].used = 0;
			if (!synth(&pre, &body, &sum, why0, sizeof why0))
				continue;
			/* the new program: the entry's header, the new body */
			sb_puts(&nt, "");
			sb_printf(&nt, "%.*s", (int)from, u.ftext[0]);
			sb_puts(&nt, pre.p);
			sb_printf(&nt, "%.*s", (int)(bfrom - from), u.ftext[0] + from);
			sb_puts(&nt, body.p);
			sb_puts(&nt, u.ftext[0] + to);
			/* translation validation: the new program, run on every
			 * input of the domain, gives the same trace (the inputs
			 * the original has UB or an unchecked error on are free) */
			if (!load_unit(&u2, nt.p, path, o, c->tail.p, why2,
			    sizeof why2)) {
				snprintf(why0, sizeof why0, "internal: the rewrite does "
				    "not parse: %s", why2);
				continue;
			}
			s2 = entry_sym(&u2, ename);
			if (s2 == NOTOK || !prepare(&u2, c, why2, sizeof why2) ||
			    !domain(s2, why2, sizeof why2)) {
				snprintf(why0, sizeof why0, "internal: the rewrite: %s",
				    s2 == NOTOK ? "no entry" : why2);
				cf_unit_free(&u2);
				continue;
			}
			for (pi = 0; pi < D.total && !bad; pi++) {
				p = point_at(pi);
				uint32_t e1 = EV.n, v1 = VA.n;
				size_t b1 = BY.n;
				int st, eq;
				if (P.st[p] != RUN_OK)
					continue;
				st = run_point(p);
				eq = st == RUN_OK && trace_eq(p, e1);
				cost += M.cost;
				EV.n = e1;
				VA.n = v1;
				BY.n = b1;
				if (!eq) {
					char in[200];
					point_text(p, in, sizeof in);
					snprintf(why0, sizeof why0, "internal: the rewrite "
					    "differs at %s%s%s", in, st != RUN_OK ? ": " : "",
					    st != RUN_OK ? M.why : "");
					bad = 1;
				}
			}
			cf_unit_free(&u2);
			if (bad)
				continue;
			cost = P.nok ? cost / P.nok : 0;
			if (have && cost >= best)
				continue;
			have = 1;
			best = cost;
			free(r->func);
			free(r->summary);
			free(r->text);
			{
				struct sbuf fx = {0};
				sb_puts(&fx, pre.p);
				sb_printf(&fx, "%.*s", (int)(bfrom - from), u.ftext[0] +
				    from);
				sb_puts(&fx, body.p);
				r->func = fx.p;
			}
			r->summary = strdup(sum.p);
			r->text = strdup(nt.p);
		}
		mc_prefer_tab = 0;
		if (!have) {
			snprintf(r->why, sizeof r->why, "%s", why0);
			goto out;
		}
		r->cost1 = best;
		r->from = from;
		r->to = to;
	}
	/* what c optimize alone makes of it, priced the same way */
	r->costn = r->cost0;
	if (cf_macro_baseline && cf_macro_baseline[0]) {
		char why2[300];
		double cost = 0;
		uint32_t s2;
		int okb = 1;
		if (load_unit(&u2, cf_macro_baseline, path, o, c->tail.p, why2,
		    sizeof why2)) {
			s2 = entry_sym(&u2, ename);
			if (s2 != NOTOK && prepare(&u2, c, why2, sizeof why2) &&
			    domain(s2, why2, sizeof why2)) {
				for (pi = 0; pi < D.total && okb; pi++) {
					p = point_at(pi);
					uint32_t e1 = EV.n, v1 = VA.n;
					size_t b1 = BY.n;
					if (P.st[p] != RUN_OK)
						continue;
					okb = run_point(p) == RUN_OK && trace_eq(p, e1);
					cost += M.cost;
					EV.n = e1;
					VA.n = v1;
					BY.n = b1;
				}
				if (okb && P.nok) {
					r->costn = cost / P.nok;
					r->baseline = 1;
				}
			}
			cf_unit_free(&u2);
		}
	}
	if (getenv("UCAS_MACRO_DUMP")) {
		FILE *fp = fopen(getenv("UCAS_MACRO_DUMP"), "w");
		if (fp) {
			fputs(r->text, fp);
			fclose(fp);
		}
	}
	r->ok = 1;
out:
	for (k = 0; k < nft; k++) {
		free(FT[k].v);
		free(FT[k].def);
		FT[k].v = NULL;
		FT[k].def = NULL;
	}
	nft = 0;
	for (k = 0; k < ntb; k++) {
		free(TB[k].iv);
		free(TB[k].boff);
		free(TB[k].blen);
	}
	ntb = 0;
	free(pre.p);
	free(body.p);
	free(sum.p);
	free(nt.p);
	cf_unit_free(&u);
}

/* the entries: the contract's, else main, else (with a contract) each
 * function of the file whose parameters all have inputs */
int
cf_macro(const char *src, const char *path, const struct cf_opts *o,
    struct cf_macro *r, int max)
{
	struct mc_contract c;
	struct cf_unit u;
	char ents[MC_MAXENT][64];
	int ne = 0, k, n = 0;
	struct cf_opts oo = *o;

	if (!contract_parse(&c, o->contract ? o->contract : "")) {
		memset(&r[0], 0, sizeof r[0]);
		snprintf(r[0].why, sizeof r[0].why, "%s", c.err);
		r[0].contract_error = 1;
		sb_clear(&c.tail);
		return 1;
	}
	if (o->mpoints > 0)
		c.points = o->mpoints;
	/* assume NAME LO HI: integer inputs too */
	for (k = 0; k < o->nassume && c.nin < MC_MAXIN; k++) {
		int j;
		for (j = 0; j < c.nin && strcmp(c.in[j].name, o->assume[k].name); j++)
			;
		if (j < c.nin)
			continue;
		memset(&c.in[c.nin], 0, sizeof c.in[0]);
		snprintf(c.in[c.nin].name, sizeof c.in[0].name, "%s",
		    o->assume[k].name);
		c.in[c.nin].kind = MI_INT;
		c.in[c.nin].lo = o->assume[k].lo;
		c.in[c.nin].hi = o->assume[k].hi;
		c.in[c.nin].argv = -1;
		c.nin++;
	}
	for (k = 0; k < c.nent; k++)
		snprintf(ents[ne++], sizeof ents[0], "%s", c.ent[k]);
	if (ne == 0) {
		char why[300];
		if (!load_unit(&u, src, path, o, c.tail.p, why, sizeof why)) {
			memset(&r[0], 0, sizeof r[0]);
			snprintf(r[0].why, sizeof r[0].why, "%s", why);
			sb_clear(&c.tail);
			return 1;
		}
		if (entry_sym(&u, "main") != NOTOK)
			snprintf(ents[ne++], sizeof ents[0], "main");
		else
			/* each function whose inputs are all bounded: by the
			 * contract, or by their types (the whitelist: an input
			 * with no bound is any value of its type, and a char or
			 * a short has few) */
			for (k = 0; k < u.nfn && ne < MC_MAXENT; k++) {
				uint32_t fn = u.fns[k], s = (uint32_t)u.A.iv[fn], j;
				int all = 1, typed = 0;
				uint64_t tot = 1;
				if (u.tk.file[u.A.t0[fn]] != 0)
					continue;
				for (j = 0; j < u.A.d[fn] && all; j++) {
					uint32_t ps = u.A.lst[u.A.c[fn] + j];
					const char *pn = sym_str(u.S.name[ps]);
					int64_t lo, hi;
					int q;
					for (q = 0; q < c.nin && strcmp(c.in[q].name, pn); q++)
						;
					if (q < c.nin)
						continue;
					if (!type_box(u.S.ty[ps], &lo, &hi)) {
						all = 0;
						break;
					}
					typed = 1;
					tot *= (uint64_t)(hi - lo) + 1;
				}
				if (all && tot <= (uint64_t)c.points &&
				    (typed || u.A.d[fn] == 0 || c.nin > 0))
					snprintf(ents[ne++], sizeof ents[0], "%s",
					    sym_str(u.S.name[s]));
			}
		cf_unit_free(&u);
	}
	if (ne == 0) {
		memset(&r[0], 0, sizeof r[0]);
		snprintf(r[0].why, sizeof r[0].why, "no entry: no main, and no "
		    "function whose parameters all have inputs in the contract");
		r[0].no_entry = 1;
		sb_clear(&c.tail);
		return 1;
	}
	for (k = 0; k < ne && n < max; k++) {
		struct mc_contract ce = c;
		/* inputs that name another entry's parameters are not this
		 * one's: keep the argv ones, the globals, and its own */
		oo.macro_index = k;
		ce.nin = 0;
		{
			struct cf_unit uu;
			char why[300];
			int j;
			if (!load_unit(&uu, src, path, o, c.tail.p, why, sizeof why))
				break;
			{
				uint32_t s = entry_sym(&uu, ents[k]);
				for (j = 0; j < c.nin; j++) {
					int keep = c.in[j].argv >= 0 || !strcmp(c.in[j].name,
					    "argc"), q;
					uint32_t g, id = sym_cstr(c.in[j].name);
					if (s != NOTOK) {
						uint32_t fn = uu.S.decl[s];
						for (q = 0; q < (int)uu.A.d[fn]; q++)
							if (uu.S.name[uu.A.lst[uu.A.c[fn] + q]] == id)
								keep = 1;
					}
					for (g = 0; g < uu.S.n && !keep; g++)
						if (uu.S.name[g] == id && uu.S.kind[g] == CS_GLOBAL)
							keep = 1;
					if (keep)
						ce.in[ce.nin++] = c.in[j];
				}
				/* the parameters the contract does not bound: their
				 * types do */
				if (s != NOTOK) {
					uint32_t fn = uu.S.decl[s];
					for (j = 0; j < (int)uu.A.d[fn] && ce.nin < MC_MAXIN; j++) {
						uint32_t ps = uu.A.lst[uu.A.c[fn] + j];
						const char *pn = sym_str(uu.S.name[ps]);
						int q;
						int64_t lo, hi;
						for (q = 0; q < ce.nin && strcmp(ce.in[q].name, pn);
						    q++)
							;
						if (q < ce.nin || (strcmp(ents[k], "main") == 0) ||
						    !type_box(uu.S.ty[ps], &lo, &hi))
							continue;
						memset(&ce.in[ce.nin], 0, sizeof ce.in[0]);
						snprintf(ce.in[ce.nin].name, sizeof ce.in[0].name,
						    "%s", pn);
						ce.in[ce.nin].kind = MI_INT;
						ce.in[ce.nin].lo = lo;
						ce.in[ce.nin].hi = hi;
						ce.in[ce.nin].argv = -1;
						ce.nin++;
					}
				}
			}
			cf_unit_free(&uu);
		}
		macro_entry(src, path, &oo, &ce, ents[k], &r[n]);
		n++;
	}
	reset_tables();
	sb_clear(&c.tail);
	return n;
}

void
cf_macro_free(struct cf_macro *r, int n)
{
	int k;

	for (k = 0; k < n; k++) {
		free(r[k].text);
		free(r[k].func);
		free(r[k].summary);
		free(r[k].example);
		free(r[k].ub_example);
		free(r[k].noerr_example);
	}
}

/* the contract's models as C (for c optimize's own load: the lowering
 * then inlines them); 0 and err on a bad contract */
int
cf_contract_tail(const char *text, struct sbuf *tail, char *err, size_t n)
{
	struct mc_contract c;

	if (!contract_parse(&c, text ? text : "")) {
		snprintf(err, n, "%s", c.err);
		sb_clear(&c.tail);
		return 0;
	}
	*tail = c.tail;
	return 1;
}

#include "cf_arch.inc"
