/* SPDX-License-Identifier: GPL-3.0-or-later */
/*
 * cfront: targets, costs, proofs and the rewrite pipeline.
 *
 * Per function: if the whole function lowers to one value of its
 * parameters (cf_lower_func), that value is optimised and, when a proved
 * form is cheaper on the target, the body is replaced by it.  Otherwise
 * each maximal pure integer expression in the body is lowered on its own
 * (its variables and loads are the inputs) and optimised in place.
 *
 * Candidates, each checked against the original value on its whole
 * domain (enumerated when small, else sampled and then proved by SAT;
 * "sampled, not proved" is never applied):
 *   - the value is a constant, or one of its inputs;
 *   - bit idioms of one input: popcount, clz, ctz, bit length,
 *     x & -x, x & (x - 1), parity, abs, x != 0 ...;
 *   - a switch-like value of one input (a chain of x == c tests) as a
 *     range check and a table, a bit mask or a linear function;
 *   - a value of one small input as a table;
 *   - a sub-value of small inputs (SUBTABLE_MAX points together) read from
 *     a table of its values wherever it appears, each input's range
 *     trimmed to where the sub-value is defined (a C array's bound);
 *   - a ?: inside an arm that the outer ?: decides; two one-sided clamps
 *     under a ?: as one clamp of the ?: where neither arm misses its other
 *     side; two sums with a common term as the term plus a ?: of the rest,
 *     that ?: read from a table in the same step when it is a sub-value of
 *     small inputs;
 *   - dropping an operation that never bites (a mask, clamp, min, max,
 *     ?: or conversion replaced by an operand);
 *   - divisions: 64-bit ones whose operands fit in 32 bits narrowed,
 *     signed ones of a non-negative dividend made unsigned, division by
 *     a constant on a bounded dividend as one multiply and shift;
 *   - more candidates from the x86 side (cf_add_cand_hook).
 * The cheapest proved candidate under the target's cost model wins.
 */
#include <math.h>
#include <setjmp.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "cfront.h"

/* ---- targets ---- */

#define V2 (CF_F(CF_SSE2) | CF_F(CF_SSE3) | CF_F(CF_SSSE3) | CF_F(CF_SSE41) | \
    CF_F(CF_SSE42) | CF_F(CF_POPCNT))
#define V3 (V2 | CF_F(CF_AVX) | CF_F(CF_AVX2) | CF_F(CF_BMI1) | \
    CF_F(CF_BMI2) | CF_F(CF_FMA) | CF_F(CF_LZCNT) | CF_F(CF_MOVBE))
#define V4 (V3 | CF_F(CF_AVX512F) | CF_F(CF_AVX512BW) | CF_F(CF_AVX512DQ) | \
    CF_F(CF_AVX512VL))
/* every named core since Westmere / Bulldozer has pclmulqdq and AES-NI
 * (the x86-64-vN levels do not require them) */
#define PA (CF_F(CF_PCLMUL) | CF_F(CF_AES))

/*
 * Default scalar numbers (cycles, a blend of latency and reciprocal
 * throughput): Agner Fog's instruction tables and uops.info for the
 * divisions (32/64-bit DIV: Skylake 26/35-88, Ice Lake and later 12/15,
 * Zen 3/4 10-14/14-18); the x86 side's model replaces these.
 */
static struct cf_target targets[32] = {
	{"x86-64", "x86-64", CF_F(CF_SSE2), "baseline x86-64 (SSE2)",
	    1, 3, 26, 40, 1, 12, 4, 15},
	{"x86-64-v2", "x86-64-v2", V2, "SSE4.2, POPCNT", 1, 3, 26, 40, 1, 12,
	    4, 15},
	{"x86-64-v3", "x86-64-v3", V3, "AVX2, BMI1/2, FMA, LZCNT", 1, 3, 26,
	    40, 1, 12, 4, 15},
	{"x86-64-v4", "x86-64-v4", V4, "AVX-512 F/BW/DQ/VL", 1, 3, 14, 18, 1,
	    12, 4, 15},
	{"skylake", "skylake", V3 | PA, "Intel Skylake / Coffee Lake client",
	    1, 3, 26, 42, 1, 12, 4, 16},
	{"skylake-avx512", "skylake-avx512", V4 | PA, "Intel Skylake-SP/X",
	    1, 3, 26, 42, 1, 12, 4, 16},
	{"icelake", "icelake-client", V4 | PA | CF_F(CF_AVX512VBMI) |
	    CF_F(CF_AVX512VPOPCNTDQ) | CF_F(CF_GFNI), "Intel Ice Lake client",
	    1, 3, 12, 15, 1, 12, 5, 16},
	{"alderlake", "alderlake", V3 | PA | CF_F(CF_GFNI), "Intel Alder Lake / "
	    "Raptor Lake P-core (Golden Cove)", 1, 3, 12, 15, 1, 12, 5, 17},
	{"raptorlake", "raptorlake", V3 | PA | CF_F(CF_GFNI), "Intel Raptor Lake "
	    "P-core", 1, 3, 12, 15, 1, 12, 5, 17},
	{"sapphirerapids", "sapphirerapids", V4 | PA | CF_F(CF_AVX512VBMI) |
	    CF_F(CF_AVX512VPOPCNTDQ) | CF_F(CF_GFNI), "Intel Sapphire Rapids "
	    "(Golden Cove)", 1, 3, 12, 15, 1, 12, 5, 17},
	{"zen3", "znver3", V3 | PA, "AMD Zen 3", 1, 3, 10, 14, 1, 12, 4, 13},
	{"zen4", "znver4", V4 | PA | CF_F(CF_AVX512VBMI) | CF_F(CF_AVX512VPOPCNTDQ) |
	    CF_F(CF_GFNI), "AMD Zen 4", 1, 3, 10, 14, 1, 12, 4, 13},
	{NULL, NULL, 0, NULL, 0, 0, 0, 0, 0, 0, 0, 0}
};

const struct cf_target *
cf_target_find(const char *name)
{
	int k;

	for (k = 0; targets[k].name; k++)
		if (!strcmp(targets[k].name, name) ||
		    !strcmp(targets[k].march, name))
			return &targets[k];
	if (!strcmp(name, "goldencove"))
		return cf_target_find("alderlake");
	if (!strcmp(name, "native") || !strcmp(name, "coffeelake"))
		return cf_target_find("skylake");
	return NULL;
}

const struct cf_target *
cf_target_nth(int i)
{
	int k;

	for (k = 0; targets[k].name; k++)
		if (k == i)
			return &targets[k];
	return NULL;
}

const struct cf_target *
cf_target_default(void)
{
	return cf_target_find("x86-64-v3");
}

void
cf_target_register(const struct cf_target *t)
{
	int k;

	for (k = 0; targets[k].name; k++)
		if (!strcmp(targets[k].name, t->name)) {
			targets[k] = *t;
			return;
		}
	if (k < 31) {
		targets[k] = *t;
		memset(&targets[k + 1], 0, sizeof targets[k + 1]);
	}
}

static const char *const feat_names[CF_NFEAT][2] = {
	{"sse2", "__SSE2__"}, {"sse3", "__SSE3__"}, {"ssse3", "__SSSE3__"},
	{"sse4.1", "__SSE4_1__"}, {"sse4.2", "__SSE4_2__"},
	{"popcnt", "__POPCNT__"}, {"lzcnt", "__LZCNT__"}, {"bmi", "__BMI__"},
	{"bmi2", "__BMI2__"}, {"avx", "__AVX__"}, {"avx2", "__AVX2__"},
	{"fma", "__FMA__"}, {"avx512f", "__AVX512F__"},
	{"avx512bw", "__AVX512BW__"}, {"avx512dq", "__AVX512DQ__"},
	{"avx512vl", "__AVX512VL__"}, {"avx512vbmi", "__AVX512VBMI__"},
	{"avx512vpopcntdq", "__AVX512VPOPCNTDQ__"}, {"gfni", "__GFNI__"},
	{"pclmul", "__PCLMUL__"}, {"aes", "__AES__"}, {"movbe", "__MOVBE__"},
	{"adx", "__ADX__"}
};

const char *
cf_feat_macro(int f)
{
	return f >= 0 && f < CF_NFEAT ? feat_names[f][1] : "";
}

const char *
cf_feat_name(int f)
{
	return f >= 0 && f < CF_NFEAT ? feat_names[f][0] : "";
}

/* ---- hooks ---- */

static cf_cost_fn cost_hook;
int cf_sched_cost;
static cf_cand_fn cand_hooks[8];
static int ncand_hooks;
static cf_value_fn value_hooks[8];
static int nvalue_hooks;
static cf_vec_fn vec_hook;
static cf_loop_fn loop_hook;

void
cf_add_value_hook(cf_value_fn f)
{
	if (nvalue_hooks < 8)
		value_hooks[nvalue_hooks++] = f;
}

void
cf_set_loop_hook(cf_loop_fn f)
{
	loop_hook = f;
}

static const char *const eng_names[CF_ENG_N] = {
	"find", "gates", "alg", "ring", "dio", "gf2", "loops", "bound",
	"synth"
};

const char *
cf_engine_name(int k)
{
	return k >= 0 && k < CF_ENG_N ? eng_names[k] : "?";
}

int
cf_engine_find(const char *name)
{
	int k;

	for (k = 0; k < CF_ENG_N; k++)
		if (!strcmp(eng_names[k], name))
			return k;
	return -1;
}

void
cf_set_cost_hook(cf_cost_fn f)
{
	cost_hook = f;
}

void
cf_add_cand_hook(cf_cand_fn f)
{
	if (ncand_hooks < 8)
		cand_hooks[ncand_hooks++] = f;
}

void
cf_set_vectoriser(cf_vec_fn f)
{
	vec_hook = f;
}

void
cf_cand_add(struct cf_cands *cs, nid sem, const char *text,
    const char *fallback, uint64_t feat, double cost, const char *what)
{
	struct cf_cand *c;

	if (sem == 0)
		return;
	if (cs->n == cs->cap) {
		cs->cap = cs->cap ? cs->cap * 2 : 32;
		cs->c = xrealloc(cs->c, (size_t)cs->cap * sizeof *cs->c);
	}
	c = &cs->c[cs->n++];
	c->sem = sem;
	c->text = text ? strdup(text) : NULL;
	c->fallback = fallback ? strdup(fallback) : NULL;
	c->feat = feat;
	c->cost = cost;
	snprintf(c->what, sizeof c->what, "%s", what ? what : "");
	c->lemma[0] = 0;
	c->derived = 0;
	c->engine[0] = 0;
	c->cert_kind[0] = 0;
	c->cert[0] = 0;
	c->fixcost = 0;
	c->table = 0;
	c->ord = cs->n - 1;
}

void
cf_cand_cert(struct cf_cands *cs, const char *engine, const char *kind,
    const char *fmt, ...)
{
	va_list ap;
	struct cf_cand *c;

	if (cs->n == 0)
		return;
	c = &cs->c[cs->n - 1];
	snprintf(c->engine, sizeof c->engine, "%s", engine ? engine : "");
	snprintf(c->cert_kind, sizeof c->cert_kind, "%s", kind ? kind : "");
	va_start(ap, fmt);
	vsnprintf(c->cert, sizeof c->cert, fmt, ap);
	va_end(ap);
}

static void
last_lemma(struct cf_cands *cs, nid sem, const char *fmt, ...)
{
	va_list ap;

	if (sem == 0 || cs->n == 0 || cs->c[cs->n - 1].sem != sem)
		return;
	va_start(ap, fmt);
	vsnprintf(cs->c[cs->n - 1].lemma, sizeof cs->c[cs->n - 1].lemma, fmt,
	    ap);
	va_end(ap);
}

static void
cands_free(struct cf_cands *cs)
{
	int k;

	for (k = 0; k < cs->n; k++) {
		free((char *)cs->c[k].text);
		free((char *)cs->c[k].fallback);
	}
	free(cs->c);
	memset(cs, 0, sizeof *cs);
}

const char *
cf_proof_name(int k)
{
	static const char *const n[] = {"not proved", "exhaustive", "sat",
	    "algebra", "induction", "structural", "lanes", "tested",
	    "approximation"};

	return k >= 0 && k <= CF_PROOF_APPROX ? n[k] : "?";
}

/* ---- costs ---- */

static double
op_cost(const struct cf_target *t, nid n)
{
	int op = N.op[n], w = TYW(N.ty[n]);
	nid b = N.b[n];

	/* SSE scalar floats (Agner Fog, Skylake .. Zen 4): add, mul 4;
	 * divss 11, divsd 13-14; conversions 4-5; ucomiss 3 */
	if (TYK(N.ty[n]) == K_FLOAT || (N.a[n] && op != O_TABLE &&
	    op != O_CONST && op != O_VAR && TYK(N.ty[N.a[n]]) == K_FLOAT)) {
		switch (op) {
		case O_CONST:
		case O_VAR:
		case O_UNDEF:
			return 0;
		case O_DIV:
			return w == 32 ? 11 : 14;
		case O_SEL:
			return t->c_alu * 1.5;
		case O_NEG:
			return 1;
		}
		if (opinfo[op].fl & OF_CMP)
			return 3;
		return 4;
	}

	switch (op) {
	case O_CONST:
	case O_VAR:
	case O_TABLE:
	case O_UNDEF:
		return 0;
	case O_CAST:
		/* a zero/sign extension or a truncation: often free */
		return 0.25;
	case O_ADD: case O_SUB: case O_AND: case O_OR: case O_XOR:
	case O_NOT: case O_NEG: case O_SHL: case O_SHR: case O_LNOT:
	case O_EQ: case O_NE: case O_LT: case O_LE: case O_GT: case O_GE:
		return t->c_alu;
	case O_LAND:
	case O_LOR:
		return t->c_alu;
	case O_SEL:
		return t->c_alu * 1.5;
	case O_MIN:
	case O_MAX:
	case O_ABS:
	case O_SIGN:
		return t->c_alu * 2;
	case O_MUL:
		return t->c_mul;
	case O_DIV:
	case O_MOD:
		if (is_const(b)) {
			int64_t d = N.ki[b];
			if (d > 0 && (d & (d - 1)) == 0)
				return TYK(N.ty[n]) == K_SINT ? 3 : 1;
			return t->c_mul + 3;	/* the compiler's magic number */
		}
		return w > 32 ? t->c_div64 : t->c_div32;
	case O_POPCNT:
		return (t->feat & CF_F(CF_POPCNT)) ? t->c_bitcnt_hw :
		    t->c_bitcnt_sw;
	case O_CLZ:
		return (t->feat & CF_F(CF_LZCNT)) ? t->c_bitcnt_hw :
		    t->c_bitcnt_hw + 2;
	case O_CTZ:
		return (t->feat & CF_F(CF_BMI1)) ? t->c_bitcnt_hw :
		    t->c_bitcnt_hw + 2;
	case O_INDEX:
		return t->c_load;
	}
	return 8;
}

/* "seen" stamps: one per node, a generation per walk (calloc'ing the
 * whole node table per walk costs more than the walk once the table
 * has grown, as the synthesis makes it) */
static uint32_t *mk_stamp, mk_cap, mk_gen;

static void
mark_begin(void)
{
	if (N.n + 1 > mk_cap) {
		uint32_t nc = (N.n + 1) * 2;
		mk_stamp = xrealloc(mk_stamp, (size_t)nc * sizeof *mk_stamp);
		memset(mk_stamp + mk_cap, 0, (size_t)(nc - mk_cap) *
		    sizeof *mk_stamp);
		mk_cap = nc;
	}
	if (++mk_gen == 0) {
		memset(mk_stamp, 0, (size_t)mk_cap * sizeof *mk_stamp);
		mk_gen = 1;
	}
}

/* 1 the first time n is met in this walk */
static int
mark_new(nid n)
{
	if (mk_stamp[n] == mk_gen)
		return 0;
	mk_stamp[n] = mk_gen;
	return 1;
}

double
cf_cost_default(const struct cf_target *t, nid root)
{
	nid *st = xmalloc((N.n + 1) * sizeof *st);
	uint32_t sp = 0;
	double c = 0;

	mark_begin();
	st[sp++] = root;
	while (sp) {
		nid n = st[--sp];
		if (n == 0 || !mark_new(n))
			continue;
		c += op_cost(t, n);
		if (N.op[n] == O_CONST || N.op[n] == O_VAR || N.op[n] == O_TABLE)
			continue;
		if (N.op[n] == O_INDEX) {
			st[sp++] = N.b[n];
			continue;
		}
		if (N.a[n])
			st[sp++] = N.a[n];
		if (N.b[n])
			st[sp++] = N.b[n];
		if (N.c[n] && (N.op[n] == O_SEL || N.op[n] == O_FMA))
			st[sp++] = N.c[n];
	}
	free(st);
	return c;
}

double
cf_cost(const struct cf_target *t, nid root)
{
	if (cost_hook)
		return cost_hook(t, root);
	return cf_cost_default(t, root);
}

/* ---- the run's state ---- */

static struct {
	const struct cf_opts *o;
	struct cf_result *r;
	struct cf_unit *u;
	clock_t t0;
	double deadline;	/* seconds of CPU from t0 */
	char fname[64];
	int nproofs;
	uint32_t fnstart;
	int intrinsics;		/* a vectorised loop: <immintrin.h> */
	uint32_t vecproved;	/* the last loop the vectoriser proved */
} R;

static double
elapsed(void)
{
	return (double)(clock() - R.t0) / CLOCKS_PER_SEC;
}

static int
out_of_time(void)
{
	return elapsed() > R.deadline;
}

static unsigned run_id;

unsigned
cf_run_id(void)
{
	return run_id;
}

const struct cf_opts *
cf_run_opts(void)
{
	return R.o;
}

struct cf_unit *
cf_run_unit(void)
{
	return R.u;
}

double
cf_run_elapsed(void)
{
	return elapsed();
}

int
cf_engine_on(int k)
{
	return R.o && (R.o->engines == 0 || (R.o->engines >> k & 1));
}

/* ---- proofs ---- */

#define QPTS 512

/* cand agrees with f's body on a sample (a quick filter) */
static int
quick_ok(const struct func *f, nid cand)
{
	struct diter d;
	struct plan p;
	nid roots[3];
	int64_t *in_i = xcalloc((size_t)MAXP * CH, sizeof *in_i);
	double *in_r = xcalloc((size_t)MAXP * CH, sizeof *in_r);
	uint32_t np, i;
	int ok = 1;

	roots[0] = f->body;
	roots[1] = mk_cast(N.ty[f->body], cand);
	roots[2] = f->where ? f->where : f->body;
	plan_build(&p, roots, 3, 0);
	diter_init(&d, f, QPTS, 2, QPTS);
	while (ok && (np = diter_next(&d, in_i, in_r)) != 0) {
		uint8_t v[CH];
		plan_run(&p, np, in_i, in_r);
		valid_mask(&p, f->where ? p.root[2] : NOTOK, np, v);
		for (i = 0; i < np; i++) {
			if (!v[i] || (COLF(&p, p.root[0])[i] & F_UNDEF))
				continue;
			if (COLF(&p, p.root[1])[i] & F_UNDEF) {
				ok = 0;
				break;
			}
			if (TY_FP(N.ty[f->body])) {
				/* IEEE values: the same bits (both NaN, or equal
				 * with the same sign: -0 is not +0) */
				double x = COLR(&p, p.root[0])[i];
				double y = COLR(&p, p.root[1])[i];
				if (!((isnan(x) && isnan(y)) || (x == y &&
				    !signbit(x) == !signbit(y)))) {
					ok = 0;
					break;
				}
			} else if (COLI(&p, p.root[0])[i] != COLI(&p, p.root[1])[i]) {
				ok = 0;
				break;
			}
		}
	}
	plan_free(&p);
	free(in_i);
	free(in_r);
	return ok;
}

struct proof {
	int kind;		/* CF_PROOF_* */
	char text[160];
};

/* proof memo: the same value/candidate pair is often offered by more than
 * one generator (and again in a later round).  Re-deciding it repeats the
 * sample and, worse, a full SAT call.  Key on the semantic node ids, which
 * are unique for a node table; the target matters because cost gating and
 * float handling differ. */
struct pmentry {
	nid e, cand;
	unsigned dom;
	const struct cf_target *t;
	int res;
	struct proof pf;
};
static struct pmentry *pmem;
static int pmn, pmcap;
/* a proof also depends on the domain: cf_value_func puts v->where and the
 * leaves' assumed/call-site ranges into the function passed to SAT.  Hash
 * those into the key so equal nodes under different domains never collide. */
static unsigned
pmdom(const struct cf_value *v)
{
	unsigned h = 2166136261u;
	int k;

	h = (h ^ (unsigned)v->where) * 16777619u;
	h = (h ^ (unsigned)v->nleaf) * 16777619u;
	for (k = 0; k < v->nleaf; k++) {
		if (!v->leaf[k].ranged)
			continue;
		h = (h ^ (unsigned)(k + 1)) * 16777619u;
		h = (h ^ (unsigned)v->leaf[k].lo) * 16777619u;
		h = (h ^ (unsigned)((uint64_t)v->leaf[k].lo >> 32)) * 16777619u;
		h = (h ^ (unsigned)v->leaf[k].hi) * 16777619u;
		h = (h ^ (unsigned)((uint64_t)v->leaf[k].hi >> 32)) * 16777619u;
	}
	return h;
}
static unsigned
pmhash(nid e, nid cand, unsigned dom)
{
	return (e * 1000003u + cand * 9176u + dom) & 0xffffffu;
}
static struct pmentry *
pmlookup(nid e, nid cand, unsigned dom)
{
	unsigned h = pmhash(e, cand, dom);
	int i;

	if (!pmcap)
		return NULL;
	for (i = 0; i < 4; i++) {
		struct pmentry *p = &pmem[(h + i) & (pmcap - 1)];
		if (p->e == e && p->cand == cand && p->dom == dom &&
		    p->t == R.o->t)
			return p->e ? p : NULL;
	}
	return NULL;
}
static void
pmstore(nid e, nid cand, unsigned dom, int res, const struct proof *pf)
{
	unsigned h;
	int i;

	if (pmcap == 0 || pmn * 10 >= pmcap * 7) {
		int oc = pmcap, j;
		pmcap = pmcap ? pmcap * 2 : 1024;
		pmem = xrealloc(pmem, (size_t)pmcap * sizeof *pmem);
		memset(pmem + oc, 0, (size_t)(pmcap - oc) * sizeof *pmem);
		for (j = 0; j < oc; j++) {
			struct pmentry q = pmem[j];
			if (!q.e) continue;
			memset(&pmem[j], 0, sizeof pmem[j]);
			h = pmhash(q.e, q.cand, q.dom);
			while (pmem[(h++) & (pmcap - 1)].e)
				;
			pmem[(h - 1) & (pmcap - 1)] = q;
		}
	}
	h = pmhash(e, cand, dom);
	while (pmem[h & (pmcap - 1)].e)
		h++;
	{
		struct pmentry *p = &pmem[h & (pmcap - 1)];
		p->e = e; p->cand = cand; p->dom = dom; p->t = R.o->t;
		p->res = res; p->pf = *pf;
		pmn++;
	}
}

/* cand refines the value: on every input where it is defined */
static int
prove(const struct cf_value *v, nid cand, struct proof *pf)
{
	struct func f;
	struct eqproof pr;
	struct sbuf w = {0}, how = {0};
	struct pmentry *m;
	unsigned dom = pmdom(v);
	int bad, res;

	cf_value_func(v, &f);
	pf->kind = CF_PROOF_NONE;
	pf->text[0] = 0;
	/* A repeated (value, candidate, domain) triple is decided once:
	 * generators and later rounds offer the same semantic nodes, and
	 * re-running SAT for them is pure waste.  "Out of time" is never
	 * cached. */
	if ((m = pmlookup(v->e, cand, dom)) != 0) {
		*pf = m->pf;
		return m->res;
	}
	/* An empty domain (e.g. an always-out-of-range float-to-int cast)
	 * refines vacuously: proving a rewrite there says nothing about what
	 * the original does on any real input, and the emitted C would not
	 * match clang.  Do not claim a proof in that case. */
	if (f.where && const_is(f.where, 0)) {
		snprintf(pf->text, sizeof pf->text,
		    "undefined everywhere (empty domain)");
		res = 0;
		goto done;
	}
	if (!quick_ok(&f, cand)) {
		snprintf(pf->text, sizeof pf->text, "differs on a sample");
		res = 0;
		goto done;
	}
	if (out_of_time()) {
		snprintf(pf->text, sizeof pf->text, "out of time");
		return 0;	/* time dependent: deliberately not cached */
	}
	R.nproofs++;
	bad = equiv_decide(&f, v->e, cand, &w, &pr);
	eqproof_text(&how, &pr);
	if (bad)
		snprintf(pf->text, sizeof pf->text, "differs: %s", w.p ? w.p : "");
	else if (pr.how == EQ_EXHAUSTIVE) {
		pf->kind = CF_PROOF_EXHAUSTIVE;
		snprintf(pf->text, sizeof pf->text, "exhaustive: %llu inputs",
		    (unsigned long long)pr.points);
	} else if (pr.how == EQ_SAT) {
		pf->kind = CF_PROOF_SAT;
		snprintf(pf->text, sizeof pf->text, "%s", how.p);
	} else
		snprintf(pf->text, sizeof pf->text, "%s", how.p);
	free(w.p);
	free(how.p);
	if (!bad && pf->kind == CF_PROOF_NONE)
		res = 2;	/* sampled: no difference, no proof */
	else
		res = !bad && pf->kind != CF_PROOF_NONE;
done:
	pmstore(v->e, cand, dom, res, pf);
	return res;
}

/* ---- rewriting helpers ---- */

static nid
safe_replace(nid root, nid from, nid to)
{
	jmp_buf saved;
	nid r = 0;

	memcpy(saved, fail_jmp, sizeof saved);
	note_mute++;
	if (setjmp(fail_jmp) == 0)
		r = xreplace(root, from, to);
	note_mute--;
	memcpy(fail_jmp, saved, sizeof saved);
	notes_drop();
	return r;
}

static nid
safe_cast(ty_t t, nid a)
{
	jmp_buf saved;
	nid r = 0;

	memcpy(saved, fail_jmp, sizeof saved);
	note_mute++;
	if (setjmp(fail_jmp) == 0)
		r = mk_cast(t, a);
	note_mute--;
	memcpy(fail_jmp, saved, sizeof saved);
	return r;
}

static int
cmp_nid_asc(const void *a, const void *b)
{
	nid x = *(const nid *)a, y = *(const nid *)b;

	return x < y ? -1 : x > y;
}

/* the nodes reachable from root, in id order */
static uint32_t
reach(nid root, nid **out)
{
	nid *st = xmalloc((N.n + 1) * sizeof *st), *r;
	uint32_t sp = 0, n = 0, k, nn = 0, ncap = 256;
	nid *got = xmalloc(ncap * sizeof *got);

	mark_begin();
	st[sp++] = root;
	while (sp) {
		nid x = st[--sp];
		if (x == 0 || !mark_new(x))
			continue;
		if (nn == ncap) {
			ncap *= 2;
			got = xrealloc(got, ncap * sizeof *got);
		}
		got[nn++] = x;
		if (N.op[x] == O_CONST || N.op[x] == O_VAR || N.op[x] == O_TABLE)
			continue;
		if (N.op[x] == O_INDEX) {
			st[sp++] = N.b[x];
			continue;
		}
		if (N.a[x]) st[sp++] = N.a[x];
		if (N.b[x]) st[sp++] = N.b[x];
		if (N.c[x] && (N.op[x] == O_SEL || N.op[x] == O_FMA))
			st[sp++] = N.c[x];
	}
	/* in id order */
	xsort(got, nn, sizeof *got, cmp_nid_asc);
	r = got;
	n = nn;
	(void)k;
	free(st);
	*out = r;
	return n;
}

/* the one input slot e depends on, or -1 */
static int
single_slot(nid e)
{
	uint64_t s = node_slots(e);
	int k;

	if (s == 0 || (s & (s - 1)))
		return -1;
	for (k = 0; k < 64; k++)
		if (s >> k & 1)
			return k;
	return -1;
}

/* the leaf node of slot k */
static nid
leaf_node(const struct cf_value *v, int k)
{
	return mk_var((uint32_t)k, sym_intern(v->leaf[k].text,
	    strlen(v->leaf[k].text)), ct_to_ucas(v->leaf[k].cty));
}

/* values of e at x = lo..hi of slot k (other inputs absent); undefined
 * points give 0 and *undef counts them */
static int
eval_line(const struct cf_value *v, nid e, int k, int64_t lo, int64_t hi,
    int64_t *out, int *undef)
{
	struct plan p;
	int64_t *in_i = xcalloc((size_t)MAXP * CH, sizeof *in_i);
	double *in_r = xcalloc((size_t)MAXP * CH, sizeof *in_r);
	int64_t x = lo, x0;
	uint32_t i, np, loc;
	ty_t t = ct_to_ucas(v->leaf[k].cty);

	plan_build(&p, &e, 1, 0);
	loc = p.root[0];
	*undef = 0;
	while (x <= hi) {
		np = 0;
		x0 = x;
		while (np < CH) {
			in_i[(size_t)k * CH + np] = int_norm(t, x);
			np++;
			/* Stop before incrementing past hi: x++ at INT64_MAX
			 * would wrap to INT64_MIN and make x - np + i - lo a
			 * large negative index into the caller's out buffer. */
			if (x == hi)
				break;
			x++;
		}
		plan_run(&p, np, in_i, in_r);
		for (i = 0; i < np; i++) {
			if (COLF(&p, loc)[i] & F_UNDEF) {
				out[x0 - lo + i] = 0;
				(*undef)++;
			} else
				out[x0 - lo + i] = COLI(&p, loc)[i];
		}
		if (x == hi)
			break;
	}
	plan_free(&p);
	free(in_i);
	free(in_r);
	return 1;
}

/* values of e at every point of the grid of slots k[0..ns-1], slot k[j] from
 * lo[j] over span[j] values, the last slot varying fastest (other inputs
 * absent); undefined points give 0 (def[point] 0 where def is given) and
 * *undef counts them */
static void
eval_grid(const struct cf_value *v, nid e, int ns, const int *k,
    const int64_t *lo, const int64_t *span, int64_t total, int64_t *out,
    unsigned char *def, int *undef)
{
	struct plan p;
	int64_t *in_i = xcalloc((size_t)MAXP * CH, sizeof *in_i);
	double *in_r = xcalloc((size_t)MAXP * CH, sizeof *in_r);
	int64_t at = 0;
	uint32_t i, np, loc;
	int j;

	plan_build(&p, &e, 1, 0);
	loc = p.root[0];
	*undef = 0;
	while (at < total) {
		for (np = 0; np < CH && at + np < total; np++) {
			int64_t rest = at + np;
			for (j = ns - 1; j >= 0; j--) {
				ty_t t = ct_to_ucas(v->leaf[k[j]].cty);
				in_i[(size_t)k[j] * CH + np] = int_norm(t,
				    lo[j] + rest % span[j]);
				rest /= span[j];
			}
		}
		plan_run(&p, np, in_i, in_r);
		for (i = 0; i < np; i++) {
			int u = (COLF(&p, loc)[i] & F_UNDEF) != 0;
			out[at + i] = u ? 0 : COLI(&p, loc)[i];
			if (def)
				def[at + i] = (unsigned char)!u;
			*undef += u;
		}
		at += np;
	}
	plan_free(&p);
	free(in_i);
	free(in_r);
}

/* ---- candidate generators ---- */

static void
gen_basic(const struct cf_value *v, nid e, struct cf_cands *cs)
{
	ty_t t = N.ty[e];
	int k;

	/* a constant: the value at the first sample point */
	{
		struct plan p;
		int64_t in_i[MAXP * CH];
		double in_r[MAXP * CH];
		memset(in_i, 0, sizeof in_i);
		memset(in_r, 0, sizeof in_r);
		plan_build(&p, &e, 1, 0);
		plan_run(&p, 1, in_i, in_r);
		if (!(COLF(&p, p.root[0])[0] & F_UNDEF))
			cf_cand_add(cs, mk_const_i(t, COLI(&p, p.root[0])[0]),
			    NULL, NULL, 0, 0, "the value is a constant");
		plan_free(&p);
	}
	for (k = 0; k < v->nleaf; k++) {
		nid x = leaf_node(v, k), c;
		char w[96];
		if (!has_slot(e, k))
			continue;
		if ((c = safe_cast(t, x)) != 0) {
			snprintf(w, sizeof w, "the value is %s", v->leaf[k].text);
			cf_cand_add(cs, c, NULL, NULL, 0, 0, w);
		}
	}
}

static void
gen_idioms(const struct cf_value *v, nid e, struct cf_cands *cs)
{
	ty_t t = N.ty[e];
	int k, have0 = 0;
	int64_t at0 = 0;

	{
		/* the value with every input 0 */
		struct plan p;
		int64_t in_i[MAXP * CH];
		double in_r[MAXP * CH];
		memset(in_i, 0, sizeof in_i);
		memset(in_r, 0, sizeof in_r);
		plan_build(&p, &e, 1, 0);
		plan_run(&p, 1, in_i, in_r);
		if (!(COLF(&p, p.root[0])[0] & F_UNDEF)) {
			have0 = 1;
			at0 = COLI(&p, p.root[0])[0];
		}
		plan_free(&p);
	}

	for (k = 0; k < v->nleaf; k++) {
		nid x = leaf_node(v, k), ux, c;
		ty_t xt = N.ty[x];
		int w = TYW(xt);
		char d[96];
		const char *nm = v->leaf[k].text;
		if (!has_slot(e, k) || !TY_SIZED(xt) || xt == TY_BOOL)
			continue;
		ux = TYK(xt) == K_SINT ? mk_cast(TY(K_UINT, w), x) : x;
		struct {
			nid e;
			const char *f;
		} f[12];
		int nf = 0, j;
		f[nf].e = mk_un(O_POPCNT, ux); f[nf++].f = "popcount(%s)";
		f[nf].e = mk_un(O_CLZ, ux); f[nf++].f = "clz(%s)";
		f[nf].e = mk_un(O_CTZ, ux); f[nf++].f = "ctz(%s)";
		f[nf].e = mk_bin(O_SUB, mk_const_i(TY(K_UINT, w), w),
		    mk_un(O_CLZ, ux));
		f[nf++].f = "bit length of %s (width - clz)";
		f[nf].e = mk_bin(O_SUB, mk_const_i(TY(K_UINT, w), w - 1),
		    mk_un(O_CLZ, ux));
		f[nf++].f = "floor(log2(%s)) (width - 1 - clz)";
		f[nf].e = mk_bin(O_AND, mk_un(O_POPCNT, ux), mk_const_i(TY(K_UINT,
		    w), 1));
		f[nf++].f = "parity of %s";
		f[nf].e = mk_bin(O_AND, ux, mk_un(O_NEG, ux));
		f[nf++].f = "%s & -%s (lowest set bit)";
		f[nf].e = mk_bin(O_AND, ux, mk_bin(O_SUB, ux, mk_const_i(TY(K_UINT,
		    w), 1)));
		f[nf++].f = "%s & (%s - 1) (clear the lowest set bit)";
		f[nf].e = mk_bin(O_NE, x, mk_const_i(xt, 0));
		f[nf++].f = "%s != 0";
		if (TYK(xt) == K_SINT) {
			f[nf].e = mk_un(O_ABS, x);
			f[nf++].f = "abs(%s)";
		}
		for (j = 0; j < nf; j++) {
			if ((c = safe_cast(t, f[j].e)) == 0)
				continue;
			snprintf(d, sizeof d, f[j].f, nm, nm);
			cf_cand_add(cs, c, NULL, NULL, 0, 0, d);
			/* the loop forms often special-case 0 */
			if (have0 && j < 6) {
				char d2[96];
				nid z = mk_sel(mk_bin(O_EQ, x, mk_const_i(xt, 0)),
				    mk_const_i(t, at0), c);
				snprintf(d2, sizeof d2, "%.60s, %lld at 0", d,
				    (long long)at0);
				cf_cand_add(cs, z, NULL, NULL, 0, 0, d2);
			}
		}
	}
}

/* a value of one input with x == c tests: range check + table/mask/line */
static void
gen_switch(const struct cf_value *v, nid e, struct cf_cands *cs)
{
	int k = single_slot(e), undef, j, nvals = 0;
	nid *rn, x;
	uint32_t nr, i;
	int64_t lo = INT64_MAX, hi = INT64_MIN, span, *tab, out[8], d;
	ty_t t = N.ty[e], xt;
	int64_t probe[8];

	if (k < 0 || k >= v->nleaf || !TY_SIZED(t) || t == TY_BOOL)
		return;
	x = leaf_node(v, k);
	xt = N.ty[x];
	if (!TY_SIZED(xt) || xt == TY_BOOL)
		return;
	nr = reach(e, &rn);
	for (i = 0; i < nr; i++) {
		nid n = rn[i], a = N.a[n], b = N.b[n];
		int64_t c;
		if (N.op[n] != O_EQ && N.op[n] != O_NE)
			continue;
		if (!is_const(b) || !(a == x || (N.op[a] == O_CAST &&
		    N.a[a] == x)))
			continue;
		c = N.ki[b];
		if (N.op[a] == O_CAST && int_norm(xt, c) != c)
			continue;
		nvals++;
		if (c < lo)
			lo = c;
		if (c > hi)
			hi = c;
	}
	free(rn);
	if (nvals < 3 || hi - lo > 1023)
		return;
	span = hi - lo + 1;
	tab = xmalloc((size_t)span * sizeof *tab);
	eval_line(v, e, k, lo, hi, tab, &undef);
	/* the value outside [lo, hi]: must be one constant */
	{
		int64_t tmin = TYK(xt) == K_UINT ? 0 : (TYW(xt) >= 64 ? INT64_MIN :
		    -((int64_t)1 << (TYW(xt) - 1)));
		int64_t tmax = TYK(xt) == K_UINT ? (TYW(xt) >= 64 ? -1 :
		    (int64_t)((1ULL << TYW(xt)) - 1)) : (TYW(xt) >= 64 ? INT64_MAX :
		    ((int64_t)1 << (TYW(xt) - 1)) - 1);
		int np = 0, u2;
		if (lo > tmin)
			probe[np++] = lo - 1, probe[np++] = tmin;
		if (hi < tmax || (TYK(xt) == K_UINT && TYW(xt) >= 64))
			probe[np++] = hi + 1, probe[np++] = tmax;
		probe[np++] = int_norm(xt, (int64_t)0x5bd1e995);
		probe[np++] = int_norm(xt, (int64_t)0x7fffff17);
		d = 0;
		for (j = 0; j < np; j++) {
			if (probe[j] >= lo && probe[j] <= hi)
				continue;
			eval_line(v, e, k, probe[j], probe[j], &out[0], &u2);
			if (u2)
				continue;
			if (j == 0 || nvals == -1)
				d = out[0];
			if (out[0] != d) {
				free(tab);
				return;
			}
			nvals = -1;
		}
	}
	{
		/* the index: (unsigned)(x - lo), and the range check */
		ty_t ut = TYW(xt) > 32 ? TY(K_UINT, 64) : TY(K_UINT, 32);
		nid xi = mk_cast(ut, x), off, inr, idx, body, cand;
		int bits01 = 1, linear = 1;
		int64_t a1 = span > 1 ? tab[1] - tab[0] : 0;
		char w[96];
		off = mk_bin(O_SUB, xi, mk_const_i(ut, lo));
		inr = mk_bin(O_LE, off, mk_const_i(ut, span - 1));
		idx = mk_cast(TY(K_UINT, 64), off);
		for (j = 0; j < span; j++) {
			if (tab[j] != 0 && tab[j] != 1)
				bits01 = 0;
			if (tab[j] != tab[0] + a1 * j)
				linear = 0;
		}
		if (linear) {
			body = mk_cast(t, mk_bin(O_ADD, mk_bin(O_MUL,
			    mk_const_i(ut, a1), off), mk_const_i(ut, tab[0])));
			cand = mk_sel(inr, body, mk_const_i(t, d));
			snprintf(w, sizeof w, "switch on %s: a range check and "
			    "%lld*(x - %lld) + %lld", v->leaf[k].text, (long long)a1,
			    (long long)lo, (long long)tab[0]);
			cf_cand_add(cs, cand, NULL, NULL, 0, 0, w);
			if (d == tab[0] - a1 || d == tab[0] + a1 * span) {
				/* the line continues outside: no check at all? */
				cand = mk_cast(t, mk_bin(O_ADD, mk_bin(O_MUL,
				    mk_const_i(ut, a1), off), mk_const_i(ut, tab[0])));
				cf_cand_add(cs, cand, NULL, NULL, 0, 0, w);
			}
		}
		if (bits01 && span <= 64) {
			uint64_t m = 0;
			ty_t mt = span <= 32 ? TY(K_UINT, 32) : TY(K_UINT, 64);
			for (j = 0; j < span; j++)
				if (tab[j])
					m |= 1ULL << j;
			body = mk_cast(t, mk_bin(O_AND, mk_bin(O_SHR,
			    mk_const_i(mt, (int64_t)m), mk_cast(mt, off)),
			    mk_const_i(mt, 1)));
			cand = mk_sel(inr, body, mk_const_i(t, d));
			snprintf(w, sizeof w, "switch on %s: a range check and the "
			    "bit mask 0x%llx", v->leaf[k].text, (unsigned long long)m);
			cf_cand_add(cs, cand, NULL, NULL, 0, 0, w);
		}
		{
			nid *el = xmalloc((size_t)span * sizeof *el);
			for (j = 0; j < span; j++)
				el[j] = mk_const_i(t, tab[j]);
			body = mk_index(mk_table(el, (uint32_t)span), idx);
			free(el);
			cand = mk_sel(inr, body, mk_const_i(t, d));
			snprintf(w, sizeof w, "switch on %s: a range check and a "
			    "table of %lld", v->leaf[k].text, (long long)span);
			cf_cand_add(cs, cand, NULL, NULL, 0, 0, w);
		}
	}
	free(tab);
}

/* a value of one input with at most 256 values: a table */
static void
gen_table(const struct cf_value *v, nid e, struct cf_cands *cs)
{
	int k = single_slot(e), undef, j;
	int64_t lo, hi, *tab;
	ty_t t = N.ty[e], xt;
	nid x, *el, idx, c;
	char w[96];

	if (k < 0 || k >= v->nleaf || !TY_SIZED(t))
		return;
	x = leaf_node(v, k);
	xt = N.ty[x];
	if (v->leaf[k].ranged) {
		lo = v->leaf[k].lo;
		hi = v->leaf[k].hi;
	} else if (TYW(xt) <= 8 && TY_SIZED(xt)) {
		lo = TYK(xt) == K_SINT ? -128 : 0;
		hi = TYK(xt) == K_SINT ? 127 : (xt == TY_BOOL ? 1 : 255);
	} else
		return;
	if (hi < lo || (uint64_t)hi - (uint64_t)lo > 255)
		return;
	tab = xmalloc((size_t)(hi - lo + 1) * sizeof *tab);
	eval_line(v, e, k, lo, hi, tab, &undef);
	el = xmalloc((size_t)(hi - lo + 1) * sizeof *el);
	for (j = 0; j <= hi - lo; j++)
		el[j] = mk_const_i(t, tab[j]);
	idx = mk_cast(TY(K_SINT, 64), x);
	if (lo)
		idx = mk_bin(O_SUB, idx, mk_const_i(TY(K_SINT, 64), lo));
	c = mk_index(mk_table(el, (uint32_t)(hi - lo + 1)), idx);
	snprintf(w, sizeof w, "a table of %lld values indexed by %s",
	    (long long)(hi - lo + 1), v->leaf[k].text);
	cf_cand_add(cs, c, NULL, NULL, 0, 0, w);
	free(el);
	free(tab);
}

/*
 * A value of one bounded input that is a polynomial of degree <= 3 in it
 * (up to a point after which it stays constant, as a loop with a capped
 * trip count gives): Newton's forward differences are integers, so
 * f0 + D1 u + D2 u(u-1)/2 + D3 u(u-1)(u-2)/6 is exact in 64 bits.
 */
static void
gen_poly(const struct cf_value *v, nid e, struct cf_cands *cs)
{
	int k = single_slot(e), undef, deg, j;
	int64_t lo, hi, *tab, c, n;
	ty_t t = N.ty[e], xt, w = TY(K_SINT, 64);
	nid x;

	if (k < 0 || k >= v->nleaf || !TY_SIZED(t) || t == TY_BOOL)
		return;
	x = leaf_node(v, k);
	xt = N.ty[x];
	if (v->leaf[k].ranged) {
		lo = v->leaf[k].lo;
		hi = v->leaf[k].hi;
	} else if (TY_SIZED(xt) && TYW(xt) <= 16 && xt != TY_BOOL) {
		lo = TYK(xt) == K_SINT ? -((int64_t)1 << (TYW(xt) - 1)) : 0;
		hi = TYK(xt) == K_SINT ? ((int64_t)1 << (TYW(xt) - 1)) - 1 :
		    ((int64_t)1 << TYW(xt)) - 1;
	} else
		return;
	if (hi - lo > 65535 || hi - lo < 8)
		return;
	n = hi - lo + 1;
	tab = xmalloc((size_t)n * sizeof *tab);
	eval_line(v, e, k, lo, hi, tab, &undef);
	if (undef) {
		free(tab);
		return;
	}
	/* the plateau: tab[c..] all equal */
	for (c = n - 1; c > 0 && tab[c - 1] == tab[n - 1]; c--)
		;
	for (deg = 1; deg <= 3; deg++) {
		int64_t d[4], ok = 1;
		if (c < deg + 2)
			break;
		d[0] = tab[0];
		d[1] = tab[1] - tab[0];
		d[2] = tab[2] - 2 * tab[1] + tab[0];
		d[3] = tab[3] - 3 * tab[2] + 3 * tab[1] - tab[0];
		for (j = deg + 1; j <= 3; j++)
			d[j] = 0;
		for (j = 0; j <= c && ok; j++) {
			/* u = j: the polynomial at j, exactly */
			int64_t u = j, p = d[0] + d[1] * u + d[2] * (u * (u - 1) / 2) +
			    d[3] * (u * (u - 1) * (u - 2) / 6);
			if (int_norm(t, p) != tab[j])
				ok = 0;
		}
		if (ok) {
			nid u, r, u1, u2;
			char what[120];
			u = mk_cast(w, x);
			if (c < n - 1)
				u = mk_bin(O_MIN, u, mk_const_i(w, lo + c));
			if (lo)
				u = mk_bin(O_SUB, u, mk_const_i(w, lo));
			u1 = mk_bin(O_SUB, u, mk_const_i(w, 1));
			u2 = mk_bin(O_SUB, u, mk_const_i(w, 2));
			r = mk_const_i(w, d[0]);
			if (d[1])
				r = mk_bin(O_ADD, r, mk_bin(O_MUL, mk_const_i(w, d[1]), u));
			if (d[2])
				r = mk_bin(O_ADD, r, mk_bin(O_MUL, mk_const_i(w, d[2]),
				    mk_bin(O_DIV, mk_bin(O_MUL, u, u1), mk_const_i(w, 2))));
			if (d[3])
				r = mk_bin(O_ADD, r, mk_bin(O_MUL, mk_const_i(w, d[3]),
				    mk_bin(O_DIV, mk_bin(O_MUL, mk_bin(O_MUL, u, u1), u2),
				    mk_const_i(w, 6))));
			r = mk_cast(t, r);
			snprintf(what, sizeof what, "a polynomial of degree %d in %s%s",
			    deg, v->leaf[k].text, c < n - 1 ? " (capped: constant "
			    "from there on)" : "");
			cf_cand_add(cs, r, NULL, NULL, 0, 0, what);
			break;
		}
	}
	free(tab);
}

/* ---- local rewrites (one node at a time) ---- */

struct ivals {
	struct plan p;
	struct ival *iv;
	int ok;
};

static void
ivals_build(struct ivals *I, const struct cf_value *v, nid e)
{
	struct func f;

	cf_value_func(v, &f);
	plan_build(&I->p, &e, 1, 0);
	I->iv = xcalloc(I->p.n + 1, sizeof *I->iv);
	plan_ival(&I->p, &f, I->iv);
	I->ok = 1;
}

static void
ivals_free(struct ivals *I)
{
	plan_free(&I->p);
	free(I->iv);
}

static int
ival_of(struct ivals *I, nid n, int64_t *lo, int64_t *hi)
{
	uint32_t l = plan_loc(&I->p, n);

	/* a wrapped interval is the type's full range: still sound, except
	 * for u64, whose range int64 cannot hold */
	if (l == NOTOK || I->iv[l].top || (I->iv[l].wrap &&
	    TYK(N.ty[n]) == K_UINT && TYW(N.ty[n]) == 64) ||
	    I->iv[l].lo > I->iv[l].hi)
		return 0;
	*lo = I->iv[l].lo;
	*hi = I->iv[l].hi;
	return 1;
}

/* the smallest (M, s) with floor(x*M / 2^s) = floor(x/d) on [0, X] */
static int
magic(uint64_t d, uint64_t X, uint64_t *M, int *s, int *w32)
{
	int sh;

	for (sh = 0; sh < 64; sh++) {
		uint64_t p = 1ULL << sh, m = (p + d - 1) / d, e = m * d - p;
		if (p / d + 1 < m)	/* m overflowed */
			break;
		if (e != 0 && X > (p - 1) / e)
			continue;
		if (m != 0 && X > UINT64_MAX / m)
			continue;
		*M = m;
		*s = sh;
		*w32 = m == 0 || X <= 0xffffffffULL / m;
		return 1;
	}
	return 0;
}

/* ---- sub-values of small inputs; selects of clamps ---- */

static void cand_derived(struct cf_cands *cs, nid sem, const char *what,
    const char *lemma);
static void cand_table(struct cf_cands *cs, nid sem, const char *what,
    const char *lemma);

#define SUBTABLE_MAX 4096	/* points of a sub-value's table */

/* slot k's range where it is small: its known range or an 8-bit type's,
 * narrowed by its sound interval in e */
static int
small_slot(const struct cf_value *v, struct ivals *I, int k, int64_t *lo,
    int64_t *hi)
{
	nid x;
	ty_t xt;
	int64_t ilo, ihi;

	if (k < 0 || k >= v->nleaf)
		return 0;
	x = leaf_node(v, k);
	xt = N.ty[x];
	if (v->leaf[k].ranged) {
		*lo = v->leaf[k].lo;
		*hi = v->leaf[k].hi;
	} else if (TYW(xt) <= 8 && TY_SIZED(xt)) {
		*lo = TYK(xt) == K_SINT ? -128 : 0;
		*hi = TYK(xt) == K_SINT ? 127 : (xt == TY_BOOL ? 1 : 255);
	} else
		return 0;
	if (ival_of(I, x, &ilo, &ihi)) {
		if (ilo > *lo)
			*lo = ilo;
		if (ihi < *hi)
			*hi = ihi;
	}
	return *hi >= *lo && (uint64_t)*hi - (uint64_t)*lo < SUBTABLE_MAX;
}

/* the points of a sub-value with the slots s, or SUBTABLE_MAX + 1 where
 * one of them is not small */
static int64_t
subtable_points(const struct cf_value *v, struct ivals *I, uint64_t s)
{
	int64_t pts = 1, lo, hi;
	int k;

	for (k = 0; k < 64 && pts <= SUBTABLE_MAX; k++)
		if (s >> k & 1) {
			if (!small_slot(v, I, k, &lo, &hi))
				return SUBTABLE_MAX + 1;
			pts *= hi - lo + 1;
		}
	return pts;
}

/* a sub-value read from a table: its inputs (by name while they fit in a
 * report's line, else how many), the table's size, and how many of its
 * points the sub-value is undefined at (0 there) */
struct subtab {
	char names[32];
	int64_t n;
	int undef;
};

/*
 * n read from a table of its values: n's slots all small, the table its
 * value at each point of their grid, each slot's range trimmed to the
 * values where n is defined at some point (an index past a C array, which
 * the domain leaves out).  0 where it does not apply.
 */
static nid
subtable_of(const struct cf_value *v, struct ivals *I, nid n, struct subtab *T)
{
	uint64_t s = node_slots(n);
	int ks[CF_MAXLEAF], nk = 0, undef = 0, k, d, w;
	int64_t lo[CF_MAXLEAF], span[CF_MAXLEAF], mn[CF_MAXLEAF], mx[CF_MAXLEAF];
	int64_t total = 1, ntotal = 1, j, l, h, *tab, *ntab;
	unsigned char *def;
	ty_t t = N.ty[n], it = TY(K_SINT, 64);
	size_t len = 0;
	nid *el, idx = 0;

	if (!s || subtable_points(v, I, s) > SUBTABLE_MAX)
		return 0;
	for (k = 0; k < v->nleaf && k < 64; k++)
		if (s >> k & 1 && small_slot(v, I, k, &l, &h)) {
			ks[nk] = k;
			lo[nk] = l;
			span[nk] = h - l + 1;
			mn[nk] = INT64_MAX;
			mx[nk] = INT64_MIN;
			total *= span[nk];
			nk++;
		}
	T->names[0] = 0;
	for (d = 0; d < nk; d++) {
		w = snprintf(T->names + len, sizeof T->names - len, "%s%s",
		    d ? ", " : "", v->leaf[ks[d]].text);
		if (w < 0 || (size_t)w >= sizeof T->names - len) {
			snprintf(T->names, sizeof T->names, "%d inputs", nk);
			break;
		}
		len += (size_t)w;
	}
	tab = xmalloc((size_t)total * sizeof *tab);
	def = xmalloc((size_t)total);
	eval_grid(v, n, nk, ks, lo, span, total, tab, def, &undef);
	for (j = 0; j < total; j++) {
		int64_t rest = j;
		if (!def[j])
			continue;
		for (d = nk - 1; d >= 0; d--) {
			int64_t x = lo[d] + rest % span[d];
			rest /= span[d];
			if (x < mn[d])
				mn[d] = x;
			if (x > mx[d])
				mx[d] = x;
		}
	}
	if (undef == total) {
		free(tab);
		free(def);
		return 0;
	}
	for (d = 0; d < nk; d++)
		ntotal *= mx[d] - mn[d] + 1;
	ntab = xmalloc((size_t)ntotal * sizeof *ntab);
	undef = 0;
	for (j = 0; j < ntotal; j++) {
		int64_t rest = j, at = 0, stride = 1;
		for (d = nk - 1; d >= 0; d--) {
			int64_t nspan = mx[d] - mn[d] + 1, x = mn[d] + rest % nspan;
			rest /= nspan;
			at += (x - lo[d]) * stride;
			stride *= span[d];
		}
		ntab[j] = tab[at];
		undef += !def[at];
	}
	el = xmalloc((size_t)ntotal * sizeof *el);
	for (j = 0; j < ntotal; j++)
		el[j] = mk_const_i(t, ntab[j]);
	for (d = 0; d < nk; d++) {
		int64_t stride = 1;
		int m;
		nid term = mk_cast(it, leaf_node(v, ks[d]));
		for (m = d + 1; m < nk; m++)
			stride *= mx[m] - mn[m] + 1;
		if (mn[d])
			term = mk_bin(O_SUB, term, mk_const_i(it, mn[d]));
		if (stride > 1)
			term = mk_bin(O_MUL, term, mk_const_i(it, stride));
		idx = idx ? mk_bin(O_ADD, idx, term) : term;
	}
	T->n = ntotal;
	T->undef = undef;
	idx = mk_index(mk_table(el, (uint32_t)ntotal), idx);
	free(el);
	free(ntab);
	free(tab);
	free(def);
	return idx;
}

/* x's place in rn, which reach() gives in id order; nr where it has none */
static uint32_t
rn_find(const nid *rn, uint32_t nr, nid x)
{
	uint32_t lo = 0, hi = nr;

	while (lo < hi) {
		uint32_t m = lo + (hi - lo) / 2;
		if (rn[m] < x)
			lo = m + 1;
		else
			hi = m;
	}
	return lo < nr && rn[lo] == x ? lo : nr;
}

/*
 * A sub-value whose inputs are all small (SUBTABLE_MAX points together)
 * read from a table of its values, wherever it appears in e: only the
 * largest such sub-values (one inside another is left out), not an input,
 * a constant or the whole value of one input (gen_table's).  The table is
 * the sub-value evaluated at every point, so each is a derivation.
 */
static void
gen_subtable(const struct cf_value *v, nid e, struct cf_cands *cs,
    struct ivals *I)
{
	nid *rn;
	uint32_t nr = reach(e, &rn), i, j;
	unsigned char *ok = xcalloc(nr + 1, 1), *inside = xcalloc(nr + 1, 1);

	for (i = 0; i < nr; i++) {
		nid n = rn[i];
		uint64_t s = node_slots(n);
		int op = N.op[n];
		ty_t t = N.ty[n];
		if (!s || op == O_VAR || op == O_CONST || op == O_CAST ||
		    !TY_SIZED(t) || t == TY_BOOL || TY_FP(t))
			continue;
		if (n == e && !(s & (s - 1)))
			continue;
		if (subtable_points(v, I, s) <= SUBTABLE_MAX)
			ok[i] = 1;
	}
	/* operands come before their users: from the top down, what is under
	 * one that qualifies is inside it */
	for (i = nr; i-- > 0; ) {
		nid n = rn[i];
		int op = N.op[n];
		nid ch[3];
		uint32_t nch = 0;
		if (!ok[i] && !inside[i])
			continue;
		if (op == O_CONST || op == O_VAR || op == O_TABLE)
			continue;
		if (op == O_INDEX)
			ch[nch++] = N.b[n];
		else {
			ch[nch++] = N.a[n];
			ch[nch++] = N.b[n];
			if (op == O_SEL || op == O_FMA)
				ch[nch++] = N.c[n];
		}
		for (j = 0; j < nch; j++) {
			uint32_t k = ch[j] ? rn_find(rn, nr, ch[j]) : nr;
			if (k < nr)
				inside[k] = 1;
		}
	}
	for (i = 0; i < nr; i++) {
		char w[96], lem[120];
		struct subtab T;
		nid r;
		if (!ok[i] || inside[i])
			continue;
		r = subtable_of(v, I, rn[i], &T);
		if (!r)
			continue;
		snprintf(w, sizeof w, "a sub-value of %s as a table of %lld",
		    T.names, (long long)T.n);
		snprintf(lem, sizeof lem, "by construction: the table is the value "
		    "at each of its %lld points (%d of them undefined, as 0)",
		    (long long)T.n, T.undef);
		cand_table(cs, safe_replace(e, rn[i], r), w, lem);
	}
	free(ok);
	free(inside);
	free(rn);
}

/* c without the i32(b) != 0 a C condition of an int puts around a bool b */
static nid
cond_core(nid c)
{
	while (N.op[c] == O_NE && const_is(N.b[c], 0) &&
	    N.op[N.a[c]] == O_CAST && N.ty[N.a[N.a[c]]] == TY_BOOL)
		c = N.a[N.a[c]];
	return c;
}

/* 1 where condition b is c, -1 where it is c's negation, else 0 */
static int
cond_rel(nid c, nid b)
{
	static const int neg[6][2] = {{O_EQ, O_NE}, {O_NE, O_EQ}, {O_LT, O_GE},
	    {O_GE, O_LT}, {O_GT, O_LE}, {O_LE, O_GT}};
	int k;

	c = cond_core(c);
	b = cond_core(b);
	if (c == b)
		return 1;
	if ((N.op[b] == O_LNOT && cond_core(N.a[b]) == c) ||
	    (N.op[c] == O_LNOT && cond_core(N.a[c]) == b))
		return -1;
	/* a comparison and its complement, of integers: with a NaN both a < b
	 * and a >= b are false */
	for (k = 0; k < 6; k++)
		if (N.op[c] == neg[k][0] && N.op[b] == neg[k][1] &&
		    N.a[c] == N.a[b] && N.b[c] == N.b[b] &&
		    TY_ISINT(N.ty[N.a[c]]))
			return -1;
	return 0;
}

/* x with each ?: on c or its negation replaced by the arm c's value
 * (truth) takes: x is an arm of a ?: on c */
static nid
decide_sels(nid x, nid c, int truth)
{
	int round;

	for (round = 0; round < 16; round++) {
		nid *sub, m = 0;
		uint32_t ns = reach(x, &sub), q;
		int rel = 0;
		for (q = 0; q < ns && !m; q++)
			if (N.op[sub[q]] == O_SEL &&
			    (rel = cond_rel(c, N.a[sub[q]])) != 0)
				m = sub[q];
		free(sub);
		if (!m)
			break;
		{
			nid t = safe_replace(x, m, (rel == 1) == truth ? N.b[m] :
			    N.c[m]);
			if (!t || t == x)
				break;
			x = t;
		}
	}
	return x;
}

/* z as a one-sided clamp of a constant: min(x, k) (*ismax 0) or max(x, k),
 * as O_MIN/O_MAX or as x < k ? x : k and its kin */
static int
clamp_of(nid z, nid *x, int64_t *k, int *ismax)
{
	int op = N.op[z];

	if ((op == O_MIN || op == O_MAX) && TY_ISINT(N.ty[z])) {
		nid a = N.a[z], b = N.b[z];
		if (is_const(a)) {
			nid t = a;
			a = b;
			b = t;
		}
		if (!is_const(b))
			return 0;
		*x = a;
		*k = N.ki[b];
		*ismax = op == O_MAX;
		return 1;
	}
	if (op == O_SEL && TY_ISINT(N.ty[z])) {
		nid c = cond_core(N.a[z]), p = N.b[z], q = N.c[z];
		int co = N.op[c];
		if (!(co == O_LT || co == O_LE || co == O_GT || co == O_GE))
			return 0;
		/* p < k ? p : k, p > k ? p : k (and <=, >=) */
		if (N.a[c] == p && N.b[c] == q && is_const(q)) {
			*x = p;
			*k = N.ki[q];
			*ismax = co == O_GT || co == O_GE;
			return 1;
		}
		/* p < k ? k : p is max(p, k); p > k ? k : p is min(p, k) */
		if (N.a[c] == q && N.b[c] == p && is_const(p)) {
			*x = q;
			*k = N.ki[p];
			*ismax = co == O_LT || co == O_LE;
			return 1;
		}
	}
	return 0;
}

/* the rest of x after its term a, sign-applied: x = a + rest */
static int
common_rest(nid x, nid a, nid *rest)
{
	if (N.op[x] == O_ADD && N.a[x] == a) {
		*rest = N.b[x];
		return 1;
	}
	if (N.op[x] == O_ADD && N.b[x] == a) {
		*rest = N.a[x];
		return 1;
	}
	if (N.op[x] == O_SUB && N.a[x] == a) {
		*rest = mk_un(O_NEG, N.b[x]);
		return 1;
	}
	return 0;
}

/*
 * A ?: n of e: the ?: inside its arms that its own condition decides; two
 * one-sided clamps as one clamp of the ?: of what they clamp, where each
 * arm's missing side never bites; two sums with a common term as that term
 * plus the ?: of the rest.
 */
static void
gen_sel(const struct cf_value *v, nid e, nid n, struct ivals *I,
    struct cf_cands *cs, int allow_table)
{
	nid c = N.a[n], x = N.b[n], y = N.c[n], x2, y2, X, Y, r, a;
	int64_t kx, ky, lo, hi;
	int mx, my, k;
	char lem[120];

	x2 = decide_sels(x, c, 1);
	y2 = decide_sels(y, c, 0);
	if (x2 != x || y2 != y)
		cand_derived(cs, safe_replace(e, n, mk_sel(c, x2, y2)),
		    "a ?: in an arm that the outer ?: decides", "in each arm, a ?: "
		    "on the outer condition or its negation takes the side that "
		    "arm's condition gives");
	if (clamp_of(x, &X, &kx, &mx) && clamp_of(y, &Y, &ky, &my) &&
	    mx != my && N.ty[X] == N.ty[Y]) {
		int64_t H = mx ? ky : kx, L = mx ? kx : ky;
		nid hiarm = mx ? Y : X, loarm = mx ? X : Y;	/* min's, max's */
		ty_t t = N.ty[X];
		/* constants and intervals as int64_t: not of a u64 */
		if (H >= L && (TYK(t) == K_SINT || TYW(t) < 64)) {
			r = mk_bin(O_MAX, mk_bin(O_MIN, mk_sel(c, X, Y),
			    mk_const_i(t, H)), mk_const_i(t, L));
			r = safe_replace(e, n, safe_cast(N.ty[n], r));
			/* a lemma that names the intervals fits its line for types
			 * up to 32 bits; a wider clamp is proved like any other form */
			if (TYW(t) <= 32 && ival_of(I, hiarm, &lo, &hi) && lo >= L &&
			    ival_of(I, loarm, &kx, &ky) && ky <= H) {
				snprintf(lem, sizeof lem, "the min's operand in [%lld, %lld] >= "
				    "%lld, the max's in [%lld, %lld] <= %lld",
				    (long long)lo, (long long)hi, (long long)L,
				    (long long)kx, (long long)ky, (long long)H);
				cand_derived(cs, r, "a ?: of two one-sided clamps as one "
				    "clamp", lem);
			} else
				cf_cand_add(cs, r, NULL, NULL, 0, 0,
				    "a ?: of two one-sided clamps as one clamp");
		}
	}
	for (k = 0; k < 2; k++) {
		nid rx, ry;
		if (N.op[x] != O_ADD && N.op[x] != O_SUB)
			break;
		a = k ? N.b[x] : N.a[x];
		if (k && N.op[x] == O_SUB)
			break;
		if (common_rest(x, a, &rx) && common_rest(y, a, &ry) &&
		    N.ty[rx] == N.ty[ry]) {
			nid sel = mk_sel(c, rx, ry), tab;
			struct subtab T;
			r = mk_bin(O_ADD, a, sel);
			cand_derived(cs, safe_replace(e, n, r), "a ?: of two sums with "
			    "a common term as the term plus a ?:", "mod 2^w: c ? a + b : "
			    "a + d = a + (c ? b : d), a - b = a + -b");
			/* the ?: of the rest of small inputs alone: read from a table
			 * in the same step, as the factoring alone is no cheaper */
			if (allow_table && (tab = subtable_of(v, I, sel, &T)) != 0) {
				char what[96];
				snprintf(what, sizeof what, "two sums under a ?: as their "
				    "common term plus a table of %lld (%s)", (long long)T.n,
				    T.names);
				snprintf(lem, sizeof lem, "mod 2^w: c ? a + b : a + d = a + "
				    "(c ? b : d), a - b = a + -b; the rest is the table at its "
				    "%lld points (%d undefined)", (long long)T.n, T.undef);
				cand_table(cs, safe_replace(e, n, mk_bin(O_ADD, a, tab)),
				    what, lem);
			}
			break;
		}
	}
}

static void
gen_local(const struct cf_value *v, nid e, struct cf_cands *cs,
    int allow_table)
{
	nid *rn;
	uint32_t nr, i;
	struct ivals I;
	char w[120];

	ivals_build(&I, v, e);
	if (allow_table)
		gen_subtable(v, e, cs, &I);
	nr = reach(e, &rn);
	for (i = 0; i < nr; i++) {
		nid n = rn[i], a = N.a[n], b = N.b[n], r;
		int op = N.op[n];
		ty_t t = N.ty[n];
		int64_t alo, ahi, blo, bhi;
		if (op == O_SEL && TY_ISINT(t))
			gen_sel(v, e, n, &I, cs, allow_table);
		if (!TY_SIZED(t) || t == TY_BOOL)
			goto drops;
		if ((op == O_DIV || op == O_MOD) && ival_of(&I, a, &alo, &ahi) &&
		    alo >= 0) {
			int have_b = ival_of(&I, b, &blo, &bhi);
			/* 64-bit operands that fit in 32 bits */
			if (TYW(t) == 64 && have_b && blo >= 0 &&
			    (uint64_t)ahi <= 0xffffffffULL &&
			    (uint64_t)bhi <= 0xffffffffULL && !is_const(b)) {
				ty_t u = TY(K_UINT, 32);
				r = mk_cast(t, mk_bin(op, mk_cast(u, a), mk_cast(u, b)));
				snprintf(w, sizeof w, "a 64-bit %s on values below 2^32 "
				    "done in 32 bits", op == O_DIV ? "division" :
				    "remainder");
				r = safe_replace(e, n, r);
				cf_cand_add(cs, r, NULL, NULL, 0, 0, w);
				last_lemma(cs, r, "intervals: dividend in [%lld, %lld], "
				    "divisor in [%lld, %lld], so the 32-bit %s is exact",
				    (long long)alo, (long long)ahi, (long long)blo,
				    (long long)bhi, op == O_DIV ? "quotient" : "remainder");
			}
			/* signed with a non-negative dividend and divisor */
			if (TYK(t) == K_SINT && have_b && blo > 0) {
				ty_t u = TY(K_UINT, TYW(t));
				r = mk_cast(t, mk_bin(op, mk_cast(u, a), mk_cast(u, b)));
				snprintf(w, sizeof w, "a signed %s of non-negative values "
				    "done unsigned", op == O_DIV ? "division" :
				    "remainder");
				r = safe_replace(e, n, r);
				cf_cand_add(cs, r, NULL, NULL, 0, 0, w);
				last_lemma(cs, r, "intervals: dividend in [%lld, %lld], "
				    "divisor in [%lld, %lld]: signed and unsigned agree",
				    (long long)alo, (long long)ahi, (long long)blo,
				    (long long)bhi);
			}
			/* a constant divisor on a bounded dividend */
			if (is_const(b) && N.ki[b] > 1 && (N.ki[b] & (N.ki[b] - 1)) &&
			    TYW(t) <= 64) {
				uint64_t M;
				int s, w32;
				if (magic((uint64_t)N.ki[b], (uint64_t)ahi, &M, &s,
				    &w32)) {
					ty_t u = w32 ? TY(K_UINT, 32) : TY(K_UINT, 64);
					nid q = mk_bin(O_SHR, mk_bin(O_MUL, mk_cast(u, a),
					    mk_const_i(u, (int64_t)M)), mk_const_i(u, s));
					if (op == O_MOD)
						q = mk_bin(O_SUB, mk_cast(u, a), mk_bin(O_MUL, q,
						    mk_const_i(u, N.ki[b])));
					r = mk_cast(t, q);
					snprintf(w, sizeof w, "x %s %lld for x <= %lld: "
					    "(x * %llu) >> %d in %d bits", op == O_DIV ?
					    "/" : "%", (long long)N.ki[b], (long long)ahi,
					    (unsigned long long)M, s, w32 ? 32 : 64);
					r = safe_replace(e, n, r);
					cf_cand_add(cs, r, NULL, NULL, 0, 0, w);
					last_lemma(cs, r, "interval: x in [%lld, %lld]; "
					    "e = M*d - 2^s = %llu and e*%lld < 2^%d, so "
					    "(x*M) >> s = x/d", (long long)alo, (long long)ahi,
					    (unsigned long long)(M * (uint64_t)N.ki[b] -
					    (1ULL << s)), (long long)ahi, s);
				}
			}
		}
drops:
		/* drop an operation: replace it by an operand */
		if (op == O_SEL) {
			cf_cand_add(cs, safe_replace(e, n, N.b[n]), NULL, NULL, 0, 0,
			    "a ?: that always takes its first arm");
			cf_cand_add(cs, safe_replace(e, n, N.c[n]), NULL, NULL, 0, 0,
			    "a ?: that always takes its second arm");
		} else if (op == O_CAST && TY_ISINT(N.ty[a]) && TY_SIZED(N.ty[a])) {
			cf_cand_add(cs, safe_replace(e, n, safe_cast(t, a)), NULL,
			    NULL, 0, 0, "a conversion that never changes the value");
		} else if (op == O_AND || op == O_OR || op == O_MIN ||
		    op == O_MAX || op == O_LAND || op == O_LOR) {
			const char *nm = op == O_AND ? "a mask" : op == O_OR ? "an or" :
			    op == O_MIN ? "a min (clamp)" : op == O_MAX ?
			    "a max (clamp)" : "a logical test";
			snprintf(w, sizeof w, "%s that never bites", nm);
			cf_cand_add(cs, safe_replace(e, n, a), NULL, NULL, 0, 0, w);
			cf_cand_add(cs, safe_replace(e, n, b), NULL, NULL, 0, 0, w);
		}
	}
	free(rn);
	ivals_free(&I);
}

/* ---- IEEE floats: rewrites proved by derivation ---- */

static void
cand_derived(struct cf_cands *cs, nid sem, const char *what,
    const char *lemma)
{
	if (sem == 0)
		return;
	cf_cand_add(cs, sem, NULL, NULL, 0, 0, what);
	snprintf(cs->c[cs->n - 1].lemma, sizeof cs->c[cs->n - 1].lemma, "%s",
	    lemma);
	cs->c[cs->n - 1].derived = 1;
}

/* a derived form that reads a table */
static void
cand_table(struct cf_cands *cs, nid sem, const char *what, const char *lemma)
{
	int n = cs->n;

	cand_derived(cs, sem, what, lemma);
	if (cs->n > n)
		cs->c[n].table = 1;
}

/* x as an f32 value: x itself (f32), (double)y of an f32 y, or a double
 * constant that is an f32 value; else 0 */
static nid
as_f32(nid x)
{
	if (N.ty[x] == TY_F32)
		return x;
	if (N.ty[x] != TY_F64)
		return 0;
	if (N.op[x] == O_CAST && N.ty[N.a[x]] == TY_F32)
		return N.a[x];
	if (is_const(x) && !isnan(N.kr[x]) && (double)(float)N.kr[x] == N.kr[x])
		return mk_cast(TY_F32, x);
	return 0;
}

/* |x| <= 2^p for every value of the integer x (by its type) */
static int
int_fits(nid x, int p)
{
	ty_t t = N.ty[x];

	if (!TY_SIZED(t))
		return 0;
	return TYK(t) == K_UINT || t == TY_BOOL ? TYW(t) <= p : TYW(t) <= p + 1;
}

static void
gen_float(const struct cf_value *v, nid e, struct cf_cands *cs)
{
	nid *rn;
	uint32_t nr, i;
	char w[120];

	(void)v;
	nr = reach(e, &rn);
	for (i = 0; i < nr; i++) {
		nid n = rn[i], a = N.a[n], b = N.b[n], x, y;
		int op = N.op[n];
		ty_t t = N.ty[n];
		/* (float)((double)x op (double)y) = x op y in float */
		if (op == O_CAST && t == TY_F32 && N.ty[a] == TY_F64 &&
		    (N.op[a] == O_ADD || N.op[a] == O_SUB || N.op[a] == O_MUL ||
		    N.op[a] == O_DIV) && (x = as_f32(N.a[a])) != 0 &&
		    (y = as_f32(N.b[a])) != 0) {
			snprintf(w, sizeof w, "a float %s done in double: in float",
			    N.op[a] == O_ADD ? "sum" : N.op[a] == O_SUB ?
			    "difference" : N.op[a] == O_MUL ? "product" :
			    "quotient");
			cand_derived(cs, safe_replace(e, n, mk_bin(N.op[a], x, y)), w,
			    "double rounding is innocuous: 53 >= 2*24 + 2, so "
			    "float(double(x) op double(y)) = x op y for + - * / "
			    "(Figueroa 1995)");
		}
		/* (float)(double)x = x */
		if (op == O_CAST && t == TY_F32 && N.op[a] == O_CAST &&
		    N.ty[a] == TY_F64 && N.ty[N.a[a]] == TY_F32)
			cand_derived(cs, safe_replace(e, n, N.a[a]), "float to double "
			    "and back", "every float is a double: the round trip is "
			    "the identity (NaN stays NaN)");
		/* x / 2^k = x * 2^-k */
		if (op == O_DIV && TYK(t) == K_FLOAT && is_const(b) &&
		    !isnan(N.kr[b]) && N.kr[b] != 0 && !isinf(N.kr[b])) {
			int ex;
			double m = frexp(fabs(N.kr[b]), &ex), r = 1.0 / N.kr[b];
			int ok = m == 0.5 && (TYW(t) == 64 ? (r != 0 && !isinf(r)) :
			    ((double)(float)r == r && r != 0 && !isinf((float)r)));
			if (ok) {
				nid k = TYW(t) == 32 ? mk_cast(TY_F32, mk_const_r(r)) :
				    mk_cast(TY_F64, mk_const_r(r));
				snprintf(w, sizeof w, "x / %g as x * %g", N.kr[b], r);
				cand_derived(cs, safe_replace(e, n, mk_bin(O_MUL, a, k)), w,
				    "x / 2^k and x * 2^-k round the same real number "
				    "once (2^-k is exact), the same on 0, inf, NaN");
			}
		}
		/* (int)(float)x = x when x is exact in the float */
		if (op == O_CAST && TY_SIZED(t) && t != TY_BOOL &&
		    TYK(N.ty[a]) == K_FLOAT && N.op[a] == O_CAST &&
		    TY_SIZED(N.ty[N.a[a]]) && int_fits(N.a[a], TYW(N.ty[a]) == 32 ?
		    24 : 53)) {
			cand_derived(cs, safe_replace(e, n, mk_cast(t, N.a[a])),
			    "an integer through a float and back",
			    "|x| <= 2^p (p = 24 or 53): the conversion to the float "
			    "is exact and truncating it gives x back");
		}
		/* (float)x < (float)y = x < y when both are exact */
		if ((opinfo[op].fl & OF_CMP) && TYK(N.ty[a]) == K_FLOAT) {
			int p = TYW(N.ty[a]) == 32 ? 24 : 53;
			ty_t w64 = TY(K_SINT, 64);
			nid xa = 0, xb = 0;
			if (N.op[a] == O_CAST && TY_SIZED(N.ty[N.a[a]]) &&
			    int_fits(N.a[a], p) && TYW(N.ty[N.a[a]]) <= 32)
				xa = mk_cast(w64, N.a[a]);
			if (N.op[b] == O_CAST && TY_SIZED(N.ty[N.a[b]]) &&
			    int_fits(N.a[b], p) && TYW(N.ty[N.a[b]]) <= 32)
				xb = mk_cast(w64, N.a[b]);
			else if (is_const(b) && N.kr[b] == floor(N.kr[b]) &&
			    fabs(N.kr[b]) < 0x1p53)
				xb = mk_const_i(w64, (int64_t)N.kr[b]);
			if (xa && xb)
				cand_derived(cs, safe_replace(e, n, mk_bin(op, xa, xb)),
				    "a comparison of integers made in a float",
				    "both sides are integers exact in the float: "
				    "conversion is exact and order-preserving");
		}
	}
	free(rn);
}

/* ---- the driver for one value ---- */

struct step {
	char what[120];
	struct proof pf;
	double before, after;
	char engine[16];
	char cert_kind[32];
	char cert[240];
};

static int
cmp_cand(const void *x, const void *y)
{
	const struct cf_cand *a = x, *b = y;

	if (a->cost != b->cost)
		return a->cost < b->cost ? -1 : 1;
	if (a->table != b->table)
		return a->table - b->table;
	if (a->sem != b->sem)
		return (int)a->sem - (int)b->sem;
	return a->ord - b->ord;
}

/*
 * The cheapest proved form of v->e.  Global candidates first, then local
 * rewrites until none helps.  Steps are recorded.
 */
static nid
optimize_value(struct cf_value *v, struct step *steps, int *nsteps, int max,
    int allow_table)
{
	const struct cf_target *t = R.o->t;
	nid cur = v->e;
	double ccur = cf_cost(t, cur);
	int round, k;

	*nsteps = 0;
	for (round = 0; round < 12 && *nsteps < max && !out_of_time(); round++) {
		struct cf_cands cs = {0};
		int took = 0;
		if (TY_FP(N.ty[cur])) {
			/* a float value: only derived rewrites (the proof
			 * engines compare floats by value, not by bits) */
			gen_float(v, cur, &cs);
		} else if (round == 0) {
			gen_basic(v, cur, &cs);
			gen_idioms(v, cur, &cs);
			gen_switch(v, cur, &cs);
			if (allow_table)
				gen_table(v, cur, &cs);
			gen_poly(v, cur, &cs);
			for (k = 0; k < ncand_hooks; k++) {
				const char *lt[CF_MAXLEAF];
				int j;
				for (j = 0; j < v->nleaf; j++)
					lt[j] = v->leaf[j].text;
				cand_hooks[k](t, cur, v->nleaf, lt, &cs);
			}
		}
		if (round == 0 || (*nsteps > 0 && steps[*nsteps - 1].engine[0] &&
		    round < 3))
			for (k = 0; k < nvalue_hooks; k++)
				value_hooks[k](t, v, cur, &cs);
		if (!TY_FP(N.ty[cur])) {
			gen_local(v, cur, &cs, allow_table);
			gen_float(v, cur, &cs);
		}
		for (k = 0; k < cs.n; k++)
			if (!cs.c[k].fixcost)
				cs.c[k].cost = cf_cost(t, cs.c[k].sem);
		/* the same form from two generators: the one with an engine's
		 * certificate is kept (it says more), except a plain search
		 * result (find) duplicating cfront's own */
		for (k = 0; k < cs.n; k++) {
			int j;
			if (strcmp(cs.c[k].cert_kind, "search"))
				continue;
			for (j = 0; j < cs.n; j++)
				if (j != k && cs.c[j].sem == cs.c[k].sem && !cs.c[j].engine[0])
					cs.c[k].cost = 1e30;
		}
		for (k = 0; k < cs.n; k++) {
			int j;
			if (!cs.c[k].engine[0] || !strcmp(cs.c[k].cert_kind, "search"))
				continue;
			for (j = 0; j < cs.n; j++)
				if (j != k && cs.c[j].sem == cs.c[k].sem &&
				    !cs.c[j].engine[0] && !cs.c[j].text &&
				    !cs.c[k].text)
					cs.c[j].cost = 1e30;
		}
		if (R.o->trace)
			printf("  trace: %s round %d: %d candidates, cost %.1f\n",
			    R.fname, round, cs.n, ccur);
		xsort(cs.c, (size_t)cs.n, sizeof *cs.c, cmp_cand);
		for (k = 0; k < cs.n && !out_of_time(); k++) {
			struct proof pf;
			if (cs.c[k].cost >= ccur - 0.01 || (cs.c[k].sem == cur &&
			    !cs.c[k].text)) {
				if (R.o->trace && cs.c[k].engine[0] && cs.c[k].cost < 1e29)
					printf("  trace:   %s: %s (cost %.1f): not cheaper "
					    "than %.1f\n", cs.c[k].engine, cs.c[k].what,
					    cs.c[k].cost, ccur);
				continue;
			}
			int pr;
			if (TY_FP(N.ty[cur])) {
				/* the derivation is the proof; the sample is a
				 * check of the derivation's premises */
				struct func f;
				cf_value_func(v, &f);
				pr = cs.c[k].derived && quick_ok(&f, cs.c[k].sem) ? 2 : 0;
				pf.kind = CF_PROOF_NONE;
				snprintf(pf.text, sizeof pf.text, "%s", pr ? "" :
				    "differs on a sample");
			} else
				pr = prove(v, cs.c[k].sem, &pf);
			if (pr == 2 && cs.c[k].derived) {
				pf.kind = CF_PROOF_ALGEBRA;
				snprintf(pf.text, sizeof pf.text, "derivation: %s",
				    cs.c[k].lemma);
				pr = 1;
			} else if (pr == 2 && cs.c[k].lemma[0]) {
				char t[160];
				snprintf(t, sizeof t, "%s; sampled inputs agree (SAT "
				    "gave up)", cs.c[k].lemma);
				pf.kind = CF_PROOF_ALGEBRA;
				snprintf(pf.text, sizeof pf.text, "%s", t);
				pr = 1;
			}
			if (pr != 1) {
				if (R.o->trace)
					printf("  trace:   %s%s%s (cost %.1f): %s\n",
					    cs.c[k].engine, cs.c[k].engine[0] ? ": " : "",
					    cs.c[k].what, cs.c[k].cost, pf.text);
				continue;
			}
			snprintf(steps[*nsteps].what, sizeof steps[*nsteps].what, "%s",
			    cs.c[k].what);
			snprintf(steps[*nsteps].engine, sizeof steps[*nsteps].engine,
			    "%s", cs.c[k].engine);
			snprintf(steps[*nsteps].cert_kind,
			    sizeof steps[*nsteps].cert_kind, "%s", cs.c[k].cert_kind);
			snprintf(steps[*nsteps].cert, sizeof steps[*nsteps].cert, "%s",
			    cs.c[k].cert);
			if (cs.c[k].text)
				cf_emit_override(cs.c[k].sem, cs.c[k].text, cs.c[k].feat,
				    cur);
			steps[*nsteps].pf = pf;
			steps[*nsteps].before = ccur;
			steps[*nsteps].after = cs.c[k].cost;
			(*nsteps)++;
			cur = cs.c[k].sem;
			ccur = cs.c[k].cost;
			took = 1;
			break;
		}
		cands_free(&cs);
		if (!took)
			break;
		/* an intrinsic's form is final: rewriting its semantics
		 * further would lose the instruction */
		if (*nsteps > 0 && steps[*nsteps - 1].engine[0] &&
		    !strncmp(steps[*nsteps - 1].what, "intrinsic", 9))
			break;
	}
	return cur;
}

/* ---- output: replacements in the main file ---- */

struct repl {
	uint32_t from, to;
	char *text;
	uint32_t fnstart;	/* helpers go before this offset */
};

static struct repl *reps;
static int nreps, repcap;

static void
add_repl(uint32_t from, uint32_t to, const char *text, uint32_t fnstart)
{
	if (nreps == repcap) {
		repcap = repcap ? repcap * 2 : 16;
		reps = xrealloc(reps, (size_t)repcap * sizeof *reps);
	}
	reps[nreps].from = from;
	reps[nreps].to = to;
	reps[nreps].text = strdup(text);
	reps[nreps].fnstart = fnstart;
	nreps++;
}

static struct cf_rewrite *
add_rw(const char *kind, int line)
{
	struct cf_result *r = R.r;
	struct cf_rewrite *w;

	if (r->nrw == r->rwcap) {
		r->rwcap = r->rwcap ? r->rwcap * 2 : 16;
		r->rw = xrealloc(r->rw, (size_t)r->rwcap * sizeof *r->rw);
	}
	w = &r->rw[r->nrw++];
	memset(w, 0, sizeof *w);
	snprintf(w->func, sizeof w->func, "%s", R.fname);
	snprintf(w->kind, sizeof w->kind, "%s", kind);
	w->line = line;
	return w;
}

struct cf_rewrite *
cf_run_rewrite(const char *kind, int line)
{
	return add_rw(kind, line);
}

void
cf_run_replace(uint32_t from, uint32_t to, const char *text)
{
	add_repl(from, to, text, R.fnstart);
}

static void
apply_assumptions(struct cf_value *v)
{
	int k, j;

	for (k = 0; k < v->nleaf; k++)
		for (j = 0; j < R.o->nassume; j++)
			if (!strcmp(v->leaf[k].text, R.o->assume[j].name)) {
				v->leaf[k].ranged = 1;
				v->leaf[k].lo = R.o->assume[j].lo;
				v->leaf[k].hi = R.o->assume[j].hi;
			}
}

/* ---- call-site domains ---- */

/*
 * A static function whose address never escapes is only entered through
 * the calls in this file, so each parameter ranges over the union of
 * what those calls pass (each argument lowered and bounded by sound
 * interval arithmetic over its own inputs' types).  As in the function
 * level of simplify, the domain comes from the call sites; the rewrites
 * are proved over it.
 */
struct csdom {
	int n;			/* call sites seen */
	uint8_t known[MAXP];
	int64_t lo[MAXP], hi[MAXP];
};
static struct csdom *csd;

static void
cs_walk(struct cf_unit *u, uint32_t caller, uint32_t n, uint8_t *escape)
{
	uint32_t k;
	int kind;

	if (n == 0 || n >= u->A.n)
		return;
	kind = u->A.kind[n];
	if (kind == CA_ID) {
		uint32_t s = (uint32_t)u->A.iv[n];
		if (u->S.kind[s] == CS_FUNC)
			escape[s] = 1;	/* a function used as a value */
		return;
	}
	if (kind == CA_CALL) {
		uint32_t callee = u->A.a[n], s, fn, j;
		while (u->A.kind[callee] == CA_CAST && u->A.iv[callee] == 1)
			callee = u->A.a[callee];
		for (k = 0; k < u->A.c[n]; k++)
			cs_walk(u, caller, u->A.lst[u->A.b[n] + k], escape);
		if (u->A.kind[callee] != CA_ID) {
			cs_walk(u, caller, callee, escape);
			return;
		}
		s = (uint32_t)u->A.iv[callee];
		fn = u->S.decl[s];
		if (u->S.kind[s] != CS_FUNC || fn == 0 || u->A.kind[fn] != CA_FUNC)
			return;
		for (j = 0; j < (uint32_t)u->nfn && u->fns[j] != fn; j++)
			;
		if (j == (uint32_t)u->nfn || u->A.c[n] != u->A.d[fn] ||
		    u->A.d[fn] > MAXP)
			return;
		{
			struct csdom *d = &csd[j];
			for (k = 0; k < u->A.c[n]; k++) {
				struct cf_value v;
				uint32_t a = u->A.lst[u->A.b[n] + k];
				int64_t lo = 0, hi = 0;
				int ok = 0;
				if (cf_lower_expr(u, caller, a, &v)) {
					struct ivals I;
					ivals_build(&I, &v, v.e);
					ok = ival_of(&I, v.e, &lo, &hi);
					ivals_free(&I);
				} else
					free((char *)v.why);
				if (!ok) {
					d->known[k] = 2;	/* unknown at some site */
					continue;
				}
				if (d->known[k] == 0) {
					d->known[k] = 1;
					d->lo[k] = lo;
					d->hi[k] = hi;
				} else if (d->known[k] == 1) {
					if (lo < d->lo[k])
						d->lo[k] = lo;
					if (hi > d->hi[k])
						d->hi[k] = hi;
				}
			}
			d->n++;
		}
		return;
	}
	if (kind == CA_BLOCK || kind == CA_INIT) {
		for (k = 0; k < u->A.b[n]; k++)
			cs_walk(u, caller, u->A.lst[u->A.a[n] + k], escape);
		return;
	}
	if (kind == CA_NUM || kind == CA_FNUM || kind == CA_CHARLIT ||
	    kind == CA_STR || kind == CA_BREAK || kind == CA_CONTINUE ||
	    kind == CA_GOTO || kind == CA_EMPTY || kind == CA_TYPEDEF)
		return;
	if (kind == CA_DECL) {
		cs_walk(u, caller, u->A.a[n], escape);
		return;
	}
	if (kind == CA_MEMBER || kind == CA_ARROW || kind == CA_CASE ||
	    kind == CA_DEFAULT || kind == CA_LABEL || kind == CA_SIZEOF_E ||
	    kind == CA_CAST || kind == CA_COMPOUND) {
		cs_walk(u, caller, u->A.a[n], escape);
		return;
	}
	cs_walk(u, caller, u->A.a[n], escape);
	cs_walk(u, caller, u->A.b[n], escape);
	cs_walk(u, caller, u->A.c[n], escape);
	if (kind == CA_FOR)
		cs_walk(u, caller, u->A.d[n], escape);
}

static void
callsite_domains(struct cf_unit *u)
{
	uint8_t *escape = xcalloc(u->S.n + 1, 1);
	int k;

	free(csd);
	csd = xcalloc((size_t)u->nfn + 1, sizeof *csd);
	for (k = 0; k < u->nfn; k++)
		cs_walk(u, u->fns[k], u->A.a[u->fns[k]], escape);
	/* global initializers can take a function's address too */
	for (k = 0; k < (int)u->A.d[0]; k++) {
		uint32_t n = u->A.lst[u->top + k];
		if (u->A.kind[n] != CA_FUNC)
			cs_walk(u, 0, n, escape);
	}
	for (k = 0; k < u->nfn; k++) {
		uint32_t s = (uint32_t)u->A.iv[u->fns[k]];
		if (u->S.stclass[s] != 's' || escape[s] || csd[k].n == 0)
			csd[k].n = 0;	/* entered from outside: no domain */
	}
	free(escape);
}

static int cur_fn_index;

static void
apply_callsites(struct cf_value *v, int whole)
{
	struct cf_unit *u = R.u;
	uint32_t fn = u->fns[cur_fn_index], k;
	const struct csdom *d = &csd[cur_fn_index];
	int j;

	if (d->n == 0)
		return;
	for (k = 0; k < u->A.d[fn] && k < MAXP; k++) {
		uint32_t ps = u->A.lst[u->A.c[fn] + k];
		const char *nm = sym_str(u->S.name[ps]);
		if (d->known[k] != 1 || (!whole && u->S.assigned[ps]))
			continue;
		for (j = 0; j < v->nleaf; j++)
			if (!strcmp(v->leaf[j].text, nm) && !v->leaf[j].ranged) {
				ty_t t = ct_to_ucas(v->leaf[j].cty);
				int64_t lo = int_norm(t, d->lo[k]), hi = int_norm(t,
				    d->hi[k]);
				if (lo != d->lo[k] || hi != d->hi[k] || lo > hi)
					continue;
				v->leaf[j].ranged = 1;
				v->leaf[j].lo = lo;
				v->leaf[j].hi = hi;
				v->leaf[j].from_calls = 1;
			}
	}
}

static void
record_steps(const struct step *s, int ns, nid from, nid to, int line,
    const char *before_c, const char *after_c, int applied)
{
	int k, best = CF_PROOF_SAT;
	struct cf_rewrite *w;
	struct sbuf what = {0};

	for (k = 0; k < ns; k++) {
		int rep = 1;
		while (k + rep < ns && !strcmp(s[k + rep].what, s[k].what))
			rep++;
		sb_printf(&what, "%s%s", k ? "; " : "", s[k].what);
		if (rep > 1)
			sb_printf(&what, " (x%d)", rep);
		k += rep - 1;
		if (s[k].pf.kind == CF_PROOF_EXHAUSTIVE && best != CF_PROOF_SAT)
			best = CF_PROOF_EXHAUSTIVE;
	}
	w = add_rw(ns ? s[0].what : "rewrite", line);
	(void)from;
	(void)to;
	w->before = strdup(before_c);
	w->after = strdup(after_c);
	/* the last step is proved against the original, so it is the proof */
	w->proof = ns ? s[ns - 1].pf.kind : CF_PROOF_NONE;
	snprintf(w->proof_text, sizeof w->proof_text, "%s", ns ?
	    s[ns - 1].pf.text : "");
	w->cost_before = ns ? s[0].before : 0;
	w->cost_after = ns ? s[ns - 1].after : 0;
	w->applied = applied;
	if (ns > 1) {
		free(w->before);
		w->before = strdup(before_c);
		snprintf(w->kind, sizeof w->kind, "%d steps", ns);
	}
	w->steps = what.p ? strdup(what.p) : NULL;
	free(what.p);
	(void)best;
	/* the engines that found the steps, with their certificates */
	{
		struct sbuf c = {0};
		for (k = 0; k < ns; k++) {
			if (!s[k].engine[0])
				continue;
			if (!w->engine[0]) {
				snprintf(w->engine, sizeof w->engine, "%s", s[k].engine);
				snprintf(w->cert_kind, sizeof w->cert_kind, "%s",
				    s[k].cert_kind);
			} else if (!strstr(w->engine, s[k].engine) &&
			    strlen(w->engine) + strlen(s[k].engine) + 2 <
			    sizeof w->engine) {
				strcat(w->engine, "+");
				strcat(w->engine, s[k].engine);
			}
			if (s[k].cert[0])
				sb_printf(&c, "%s%s%s%s", c.n ? "; " : "", s[k].cert_kind,
				    s[k].cert_kind[0] ? ": " : "", s[k].cert);
		}
		w->cert = c.p;
	}
}

/* the inputs' ranges that did not come from their types */
static void
note_domain(const struct cf_value *v)
{
	struct cf_rewrite *w;
	char buf[160];
	size_t l;
	int j, any = 0;

	if (R.r->nrw == 0)
		return;
	w = &R.r->rw[R.r->nrw - 1];
	buf[0] = 0;
	for (j = 0; j < v->nleaf; j++) {
		if (!v->leaf[j].ranged)
			continue;
		l = strlen(buf);
		snprintf(buf + l, sizeof buf - l, "%s%s in [%lld, %lld] (%s)",
		    any++ ? ", " : "", v->leaf[j].text, (long long)v->leaf[j].lo,
		    (long long)v->leaf[j].hi, v->leaf[j].from_calls ?
		    "from the call sites" : "assumed");
	}
	if (any) {
		free(w->domain);
		w->domain = strdup(buf);
	}
}

static uint32_t
fn_line(uint32_t n)
{
	return R.u->tk.line[R.u->A.t0[n]];
}

/* a loop anywhere in the statement */
static int
has_loop(uint32_t n)
{
	struct cf_unit *u = R.u;
	uint32_t k;

	if (n == 0 || n >= u->A.n)
		return 0;
	switch (u->A.kind[n]) {
	case CA_WHILE:
	case CA_DO:
	case CA_FOR:
		return 1;
	case CA_BLOCK:
		for (k = 0; k < u->A.b[n]; k++)
			if (has_loop(u->A.lst[u->A.a[n] + k]))
				return 1;
		return 0;
	case CA_IF:
		return has_loop(u->A.b[n]) || has_loop(u->A.c[n]);
	case CA_SWITCH:
		return has_loop(u->A.b[n]);
	case CA_CASE:
	case CA_DEFAULT:
	case CA_LABEL:
		return has_loop(u->A.a[n]);
	}
	return 0;
}

#define CF_MAXUNROLLED 96

/* the whole function: one value */
static int
whole_function(uint32_t fn, struct cf_emit *em)
{
	struct cf_unit *u = R.u;
	struct cf_value v;
	struct step steps[16];
	int ns;
	nid best;
	uint32_t body = u->A.a[fn], from, to, ffrom, fto, s = (uint32_t)u->A.iv[fn];
	struct sbuf out = {0}, before = {0};

	if (!cf_lower_func(u, fn, &v, !R.o->wrapv)) {
		struct cf_rewrite *w = add_rw("not lowered", fn_line(fn));
		w->before = strdup("");
		w->after = strdup("");
		snprintf(w->proof_text, sizeof w->proof_text, "%s", v.why ?
		    v.why : "?");
		w->applied = 0;
		w->info = 1;
		free((char *)v.why);
		return 0;
	}
	apply_assumptions(&v);
	apply_callsites(&v, 1);
	memset(steps, 0, sizeof steps);
	best = optimize_value(&v, steps + (v.closed[0] != 0), &ns, 15, 1);
	if (v.closed[0]) {
		/* the lowering summed loops in closed form: that is the first
		 * step, proved by its derivation (cf_lower.c, closed_for) */
		int ext = strstr(v.closed, "geometric") != NULL ||
		    strstr(v.closed, "degree 3") || strstr(v.closed, "degree 4") ||
		    strstr(v.closed, "degree 5") || strstr(v.closed, "degree 6") ||
		    strstr(v.closed, "degree 7");
		snprintf(steps[0].what, sizeof steps[0].what, "loop in closed "
		    "form: %.100s", v.closed);
		steps[0].pf.kind = CF_PROOF_INDUCTION;
		snprintf(steps[0].pf.text, sizeof steps[0].pf.text, "%s", ext ?
		    "sums by forward differences and C(T,k), geometric sums by "
		    "r^T, exact mod 2^w" : "sum of a "
		    "polynomial of degree <= 2 by forward differences and "
		    "C(T,k), exact mod 2^w");
		if (ext) {
			snprintf(steps[0].engine, sizeof steps[0].engine, "loops");
			snprintf(steps[0].cert_kind, sizeof steps[0].cert_kind,
			    "derivation");
			snprintf(steps[0].cert, sizeof steps[0].cert, "%.239s",
			    v.closed_why);
		}
		steps[0].before = v.iter_cost;
		steps[0].after = cf_cost(R.o->t, v.e);
		if (ns > 0)
			steps[1].before = steps[0].after;
		ns++;
	}
	if (!cf_span(u, body, &from, &to) || !cf_span(u, fn, &ffrom, &fto))
		return 1;
	sb_printf(&before, "%.*s", (int)(to - from), u->ftext[0] + from);
	if ((best == v.e && !v.closed[0]) || ns == 0) {
		struct cf_rewrite *w = add_rw("no cheaper form", fn_line(fn));
		w->before = strdup("");
		w->after = strdup("");
		snprintf(w->proof_text, sizeof w->proof_text, "lowered: %d "
		    "inputs, cost %.1f", v.nleaf, cf_cost(R.o->t, v.e));
		w->info = 1;
		free(before.p);
		return 1;
	}
	if (has_loop(body)) {
		/* a loop that unrolled into a long straight-line form is not
		 * worth replacing: the proved form is the loop itself, unrolled */
		nid *rn;
		uint32_t nr = reach(best, &rn);
		free(rn);
		if (nr > CF_MAXUNROLLED) {
			struct cf_rewrite *w = add_rw("kept the loop", fn_line(fn));
			w->before = strdup("");
			w->after = strdup("");
			snprintf(w->proof_text, sizeof w->proof_text, "the cheapest "
			    "proved form is the loop unrolled (%u operations)", nr);
			w->info = 1;
			free(before.p);
			return 1;
		}
	}
	if (!cf_emit_body(em, &v, best, CT.base[u->S.ty[s]], &out)) {
		struct cf_rewrite *w = add_rw("not emitted", fn_line(fn));
		w->before = strdup("");
		w->after = strdup("");
		snprintf(w->proof_text, sizeof w->proof_text, "the C emitter "
		    "cannot print the form without UB");
		w->info = 1;
		free(before.p);
		return 1;
	}
	record_steps(steps, ns, v.e, best, (int)fn_line(fn), before.p, out.p, 1);
	if (v.closed[0]) {
		struct cf_rewrite *w = &R.r->rw[R.r->nrw - 1];
		char pt[160];
		w->proof = CF_PROOF_INDUCTION;
		if (ns > 1)
			snprintf(pt, sizeof pt, "closed form: forward differences, "
			    "C(T,k) mod 2^64; then %.100s", steps[ns - 1].pf.text);
		else
			snprintf(pt, sizeof pt, "%s", steps[0].pf.text);
		snprintf(w->proof_text, sizeof w->proof_text, "%s", pt);
		w->cost_note = strdup("(before: per iteration of the loop)");
	}
	note_domain(&v);
	add_repl(from, to, out.p, ffrom);
	if (!v.closed[0]) {
		/* (a loop's cost per call is not known) */
		R.r->cost_before += steps[0].before;
		R.r->cost_after += steps[ns - 1].after;
	}
	free(out.p);
	free(before.p);
	return 1;
}

/* ---- expressions inside functions that do not lower whole ---- */

static void visit_stmt(uint32_t fn, uint32_t n, struct cf_emit *em);

static int
is_expr_kind(int k)
{
	return k <= CA_INIT;
}

static int try_widemul_expr(uint32_t fn, uint32_t n);

static void
visit_expr(uint32_t fn, uint32_t n, struct cf_emit *em)
{
	struct cf_unit *u = R.u;
	struct cf_value v;
	uint32_t k;
	int kind;

	if (n == 0 || out_of_time())
		return;
	kind = u->A.kind[n];
	if (!is_expr_kind(kind))
		return;
	if (R.o->macro && try_widemul_expr(fn, n))
		return;
	v.why = NULL;	/* freed below, also when nothing was lowered */
	if (ct_is_lowered(u->A.ty[n]) && kind != CA_ID && kind != CA_NUM &&
	    kind != CA_FNUM &&
	    kind != CA_CHARLIT && kind != CA_ASSIGN && kind != CA_CALL &&
	    cf_lower_expr(u, fn, n, &v)) {
		struct step steps[16];
		int ns;
		nid best;
		uint32_t from, to;
		/* too small to bother: a size test, on the per-op table
		 * whatever prices the candidates */
		if (cf_cost_default(R.o->t, v.e) <= 1.5 || !cf_span(u, n, &from, &to))
			return;
		apply_assumptions(&v);
		apply_callsites(&v, 0);
		best = optimize_value(&v, steps, &ns, 16, 0);
		if (best != v.e && ns > 0) {
			struct sbuf out = {0}, before = {0};
			if (cf_emit_expr(em, &v, best, u->A.ty[n], &out)) {
				sb_printf(&before, "%.*s", (int)(to - from),
				    u->ftext[0] + from);
				record_steps(steps, ns, v.e, best,
				    (int)u->tk.line[u->A.t0[n]], before.p, out.p, 1);
				note_domain(&v);
				{
					struct sbuf par = {0};
					sb_printf(&par, "(%s)", out.p);
					add_repl(from, to, par.p, R.fnstart);
					free(par.p);
				}
				R.r->cost_before += steps[0].before;
				R.r->cost_after += steps[ns - 1].after;
			}
			free(out.p);
			free(before.p);
		}
		return;
	}
	if (v.why)
		free((char *)v.why);
	switch (kind) {
	case CA_CALL:
		for (k = 0; k < u->A.c[n]; k++)
			visit_expr(fn, u->A.lst[u->A.b[n] + k], em);
		return;
	case CA_INIT:
		for (k = 0; k < u->A.b[n]; k++)
			visit_expr(fn, u->A.lst[u->A.a[n] + k], em);
		return;
	case CA_COND:
		visit_expr(fn, u->A.c[n], em);
		/* fall through */
	case CA_BIN: case CA_LAND: case CA_LOR: case CA_COMMA: case CA_ASSIGN:
	case CA_INDEX:
		visit_expr(fn, u->A.a[n], em);
		visit_expr(fn, u->A.b[n], em);
		return;
	case CA_MEMBER: case CA_ARROW: case CA_POSTINC: case CA_POSTDEC:
	case CA_PREINC: case CA_PREDEC: case CA_ADDR: case CA_DEREF: case CA_PLUS:
	case CA_NEG: case CA_BNOT: case CA_LNOT: case CA_CAST:
		visit_expr(fn, u->A.a[n], em);
		return;
	}
}

/* ---- loops: the vectoriser's IR, strlen scans, element-wise bodies ---- */

/* the C type of a ucas integer type */
static uint32_t
ct_of_ty(ty_t t)
{
	int w = TYW(t);

	if (t == TY_BOOL)
		return ct_basic(CT_BOOL);
	if (TYK(t) == K_FLOAT)
		return ct_basic(w == 32 ? CT_FLOAT : CT_DOUBLE);
	if (TYK(t) == K_UINT)
		return ct_basic(w <= 8 ? CT_UCHAR : w <= 16 ? CT_USHORT : w <= 32 ?
		    CT_UINT : CT_ULONG);
	return ct_basic(w <= 8 ? CT_SCHAR : w <= 16 ? CT_SHORT : w <= 32 ?
	    CT_INT : CT_LONG);
}

/* e as C, its leaves printed as text[] */
static int
emit_over(struct cf_emit *em, int nleaf, const char *const *text,
    const ty_t *ty, nid e, uint32_t cty, struct sbuf *out)
{
	struct cf_value v;
	int k;

	memset(&v, 0, sizeof v);
	v.nleaf = nleaf;
	for (k = 0; k < nleaf && k < CF_MAXLEAF; k++) {
		snprintf(v.leaf[k].text, sizeof v.leaf[k].text, "%s", text[k]);
		v.leaf[k].cty = ct_of_ty(ty[k]);
	}
	v.e = e;
	return cf_emit_expr(em, &v, e, cty, out);
}

void
cf_loop_print(const struct cf_loop *l, struct sbuf *b)
{
	int k;

	sb_printf(b, "for %s = %s while %s < %s step %lld (index %s, slot %d)\n",
	    l->iname, l->lo_text, l->iname, l->hi_text, (long long)l->step,
	    ty_str(l->ity), l->islot);
	for (k = 0; k < l->nbase; k++)
		sb_printf(b, "  array %s: %s, %s\n", l->base[k], l->readonly[k] ?
		    "read only" : "written", l->noalias[k] ? "no alias "
		    "(restrict or a distinct array)" : "may alias");
	for (k = 0; k < l->nload; k++)
		sb_printf(b, "  load  %s[%s] -> leaf %d (%s, %d bytes, after %d "
		    "stores)\n", l->base[l->load[k].base], shared_str(l->load[k].index,
		    200), l->load[k].slot, ty_str(l->load[k].ety), l->load[k].esize,
		    l->load[k].epoch);
	for (k = 0; k < l->nstore; k++) {
		sb_printf(b, "  store %s[%s] = %s (%s, after %d stores)",
		    l->base[l->store[k].base], shared_str(l->store[k].index, 200),
		    shared_str(l->store[k].value, 400), ty_str(l->store[k].ety),
		    l->store[k].epoch);
		if (l->store[k].guard)
			sb_printf(b, " when %s", shared_str(l->store[k].guard, 200));
		sb_puts(b, "\n");
	}
	for (k = 0; k < l->nred; k++)
		sb_printf(b, "  reduction %s = %s (leaf %d)\n", l->rname[k],
		    shared_str(l->rnext[k], 400), l->rslot[k]);
	sb_puts(b, "  leaves:");
	for (k = 0; k < l->nleaf; k++)
		sb_printf(b, " %d %s: %s%s", k, l->leaf[k], ty_str(l->leafty[k]),
		    k + 1 < l->nleaf ? "," : "");
	sb_puts(b, "\n");
}

/*
 * The stub vectoriser: the loop rebuilt from its IR as scalar C (each
 * load into a temporary, in the order of the stores; reductions through
 * temporaries).  It vectorises nothing; it shows that the IR is the
 * loop, and `check` compares it with the original.
 */
int
cf_vec_stub(const struct cf_loop *l, const struct cf_target *t,
    struct cf_loopout *out)
{
	struct cf_emit em;
	const char *text[NSLOT];
	char ld[CF_MAXMEM][16];
	int k, e, j, maxep = 0, ok = 1;
	double c = 0;

	(void)t;
	memset(&em, 0, sizeof em);
	em.t = t;
	for (k = 0; k < l->nleaf; k++)
		text[k] = l->leaf[k];
	for (k = 0; k < l->nload; k++) {
		snprintf(ld[k], sizeof ld[k], "cf_ld%d", k);
		text[l->load[k].slot] = ld[k];
	}
	for (k = 0; k < l->nstore; k++)
		if (l->store[k].epoch > maxep)
			maxep = l->store[k].epoch;
	sb_printf(&out->text, "for (%s", l->init_text);
	if (out->text.n && out->text.p[out->text.n - 1] != ';')
		sb_puts(&out->text, ";");
	sb_printf(&out->text, " %s < (%s); %s += %lld) {\n", l->iname,
	    l->hi_text, l->iname, (long long)l->step);
	for (e = 0; e <= maxep + 1 && ok; e++) {
		for (k = 0; k < l->nload && ok; k++) {
			struct sbuf ix = {0};
			if (l->load[k].epoch != e)
				continue;
			ok = emit_over(&em, l->nleaf, text, l->leafty,
			    l->load[k].index, ct_basic(TYK(N.ty[l->load[k].index]) ==
			    K_UINT ? CT_ULONG : CT_LONG), &ix);
			sb_printf(&out->text, "\t\tconst %s %s = (%s)[%s];\n",
			    TYK(l->load[k].ety) == K_FLOAT ? (l->load[k].esize == 4 ?
			    "float" : "double") :
			    ty_str(l->load[k].ety)[0] == 'u' ? (l->load[k].esize == 1 ?
			    "uint8_t" : l->load[k].esize == 2 ? "uint16_t" :
			    l->load[k].esize == 4 ? "uint32_t" : "uint64_t") :
			    (l->load[k].esize == 1 ? "int8_t" : l->load[k].esize == 2 ?
			    "int16_t" : l->load[k].esize == 4 ? "int32_t" : "int64_t"),
			    ld[k], l->base[l->load[k].base], ix.p ? ix.p : "0");
			free(ix.p);
		}
		for (k = 0; k < l->nstore && ok; k++) {
			struct sbuf ix = {0}, v = {0};
			if (l->store[k].epoch != e)
				continue;
			ok = emit_over(&em, l->nleaf, text, l->leafty,
			    l->store[k].index, ct_basic(TYK(N.ty[l->store[k].index]) ==
			    K_UINT ? CT_ULONG : CT_LONG), &ix) &&
			    emit_over(&em, l->nleaf, text, l->leafty, l->store[k].value,
			    ct_of_ty(l->store[k].ety), &v);
			if (ok && l->store[k].guard) {
				/* the value is computed only when the store is done */
				struct sbuf g = {0};
				ok = emit_over(&em, l->nleaf, text, l->leafty,
				    l->store[k].guard, ct_basic(CT_INT), &g);
				sb_printf(&out->text, "\t\tif (%s)\n\t", g.p ? g.p : "0");
				free(g.p);
			}
			sb_printf(&out->text, "\t\t(%s)[%s] = %s;\n",
			    l->base[l->store[k].base], ix.p ? ix.p : "0", v.p ? v.p : "0");
			c += cf_cost(t, l->store[k].value);
			free(ix.p);
			free(v.p);
		}
	}
	for (j = 0; j < l->nred && ok; j++) {
		struct sbuf v = {0};
		ty_t rt = N.ty[l->rnext[j]];
		ok = emit_over(&em, l->nleaf, text, l->leafty, l->rnext[j],
		    ct_of_ty(rt), &v);
		sb_printf(&out->text, "\t\tconst %s cf_rn%d = %s;\n",
		    TYK(rt) == K_FLOAT ? (TYW(rt) == 32 ? "float" : "double") :
		    TYK(rt) == K_UINT ? (TYW(rt) <= 8 ? "uint8_t" : TYW(rt) <= 16 ?
		    "uint16_t" : TYW(rt) <= 32 ? "uint32_t" : "uint64_t") :
		    (TYW(rt) <= 8 ? "int8_t" : TYW(rt) <= 16 ? "int16_t" :
		    TYW(rt) <= 32 ? "int32_t" : "int64_t"), j, v.p ? v.p : "0");
		c += cf_cost(t, l->rnext[j]);
		free(v.p);
	}
	for (j = 0; j < l->nred && ok; j++)
		sb_printf(&out->text, "\t\t%s = cf_rn%d;\n", l->rname[j], j);
	sb_puts(&out->text, "\t}");
	if (!ok || em.helpers.n) {
		/* a helper (popcount, a table) would need the file's prologue */
		free(em.helpers.p);
		return 0;
	}
	snprintf(out->what, sizeof out->what, "stub vectoriser: the loop "
	    "rebuilt from its IR (%d loads, %d stores, %d reductions)",
	    l->nload, l->nstore, l->nred);
	out->proof = CF_PROOF_STRUCT;
	out->cost_before = c;
	out->cost_after = c;
	return 1;
}

static void
free_loop(struct cf_loop *l)
{
	free((char *)l->lo_text);
	free((char *)l->hi_text);
	free((char *)l->init_text);
	l->lo_text = l->hi_text = l->init_text = NULL;
}

/* the vectoriser (cfront-x86, or the stub) on a for loop */
static int
try_vectorise(uint32_t fn, uint32_t n, struct cf_emit *em)
{
	struct cf_unit *u = R.u;
	struct cf_loop l;
	struct cf_iter it;
	struct cf_loopout o;
	const char *why;
	cf_vec_fn f = R.o->vecstub ? cf_vec_stub : vec_hook;
	uint32_t from, to;
	int r;

	char bnote[96];

	if (R.o->novec && !R.o->vecstub)
		return 0;
	if (f == NULL || !cf_span(u, n, &from, &to))
		return 0;
	if (!cf_extract_loop(u, fn, n, &l, &it, &why)) {
		if (R.o->vecstub) {
			struct cf_rewrite *w = add_rw("not vectorised",
			    (int)fn_line(n));
			w->before = strdup("");
			w->after = strdup("");
			snprintf(w->proof_text, sizeof w->proof_text, "%s",
			    why ? why : "?");
			w->info = 1;
		}
		free_loop(&l);
		return 0;
	}
	memset(&o, 0, sizeof o);
	l.reassoc = R.o->reassoc;
	r = f(&l, R.o->t, &o);
	if (r && f != cf_vec_stub)
		R.vecproved = n;
	if (!r && o.what[0] && f != cf_vec_stub) {
		/* the vectoriser says why not */
		struct cf_rewrite *w = add_rw("not vectorised", (int)fn_line(n));
		w->before = strdup("");
		w->after = strdup("");
		snprintf(w->proof_text, sizeof w->proof_text, "%s", o.what);
		w->info = 1;
	}
	if (r && f != cf_vec_stub && !R.o->vectorize) {
		/* proved, but not applied by default: clang -O2 vectorises
		 * such loops itself, and no model here says honestly how
		 * fast its code is; bench measures, vectorize applies */
		struct cf_rewrite *w = add_rw("proposed, not applied",
		    (int)fn_line(n));
		w->before = strdup("");
		w->after = strdup("");
		w->code = strdup(o.text.p ? o.text.p : "");
		snprintf(w->proof_text, sizeof w->proof_text, "%s; proof: lanes "
		    "(each lane of each store proved equal to the scalar body); "
		    "clang -O2 vectorises such loops itself: 'bench' measures "
		    "against it, 'vectorize' applies", o.what);
		w->info = 1;
		r = 0;
	} else if (r && f != cf_vec_stub) {
		int q;
		for (q = 0; q < R.o->nvveto; q++)
			if (!strcmp(R.o->vveto[q], R.fname))
				break;
		if (q < R.o->nvveto) {
			struct cf_rewrite *w;
			int b2;
			for (b2 = 0; b2 < R.o->nbapply; b2++)
				if (!strcmp(R.o->bapply[b2], R.fname))
					break;
			if (b2 < R.o->nbapply) {
				/* bench chose the loop-body rewrite instead */
				w = add_rw("proved, not applied", (int)fn_line(n));
				w->before = strdup("");
				w->after = strdup("");
				snprintf(w->proof_text, sizeof w->proof_text, "the "
				    "loop-body rewrite measured faster (bench); %s",
				    o.what);
				w->info = 1;
				free(o.text.p);
				free_loop(&l);
				return 0;
			}
			w = add_rw("proved, not applied",
			    (int)fn_line(n));
			w->before = strdup("");
			w->after = strdup("");
			w->code = strdup(o.text.p ? o.text.p : "");
			{
				int b3;
				snprintf(bnote, sizeof bnote, "a scalar body rewrite would "
				    "undo that");
				for (b3 = 0; b3 < R.o->nbveto; b3++)
					if (!strcmp(R.o->bveto[b3], R.fname) &&
					    R.o->bveto_c[b3][0] >= 0)
						snprintf(bnote, sizeof bnote, "its loop-body rewrite "
						    "measured %.2f vs %.2f", R.o->bveto_c[b3][0],
						    R.o->bveto_c[b3][1]);
			}
			if (R.o->vveto_c[q][0] < 0)
				snprintf(w->proof_text, sizeof w->proof_text, "bench "
				    "could not time it (the harness cannot make its "
				    "parameters), so it is not known to beat clang's own "
				    "code; %s", o.what);
			else
				snprintf(w->proof_text, sizeof w->proof_text, "clang's own "
				    "vectorisation is as fast or faster (%.2f vs %.2f "
				    "cycles/element, bench: not faster by 5%% in every "
				    "run); the loop is kept as written (clang vectorises it; "
				    "%s); %s", R.o->vveto_c[q][0], R.o->vveto_c[q][1],
				    bnote, o.what);
			w->info = 1;
			free(o.text.p);
			free_loop(&l);
			return R.o->vveto_c[q][0] >= 0;	/* measured: leave it */
		}
	}
	if (r) {
		struct cf_rewrite *w = add_rw("vectorised", (int)fn_line(n));
		struct sbuf before = {0};
		sb_printf(&before, "%.*s", (int)(to - from), u->ftext[0] + from);
		w->before = before.p ? before.p : strdup("");
		w->after = strdup(o.text.p ? o.text.p : "");
		w->steps = strdup(o.what);
		w->proof = o.proof;
		snprintf(w->proof_text, sizeof w->proof_text, "%s",
		    o.proof == CF_PROOF_STRUCT ? "the loop as its IR states it, "
		    "statement for statement" : o.proof == CF_PROOF_LANES ?
		    "lane semantics of each intrinsic, per lane" :
		    o.proof == CF_PROOF_TESTED ? "lane semantics of each "
		    "intrinsic, per lane; the float reduction reassociated "
		    "(option reassoc): its rounding differs from C's order, "
		    "not proved" : "the vectoriser's claim");
		w->cost_before = o.cost_before;
		w->cost_after = o.cost_after;
		w->applied = 1;
		add_repl(from, to, o.text.p ? o.text.p : "", R.fnstart);
		R.r->cost_before += o.cost_before;
		R.r->cost_after += o.cost_after;
		if (o.proof == CF_PROOF_LANES)
			R.intrinsics = 1;
		{
			/* float code: each operation rounded on its own, as
			 * the proofs assume (no fused a*b + c) */
			int q;
			for (q = 0; q < l.nload; q++)
				if (TYK(l.load[q].ety) == K_FLOAT)
					em->floats = 1;
			for (q = 0; q < l.nstore; q++)
				if (TYK(l.store[q].ety) == K_FLOAT)
					em->floats = 1;
		}
	}
	free(o.text.p);
	free_loop(&l);
	return r;
}

/* n++, ++n, n += 1 or n = n + 1 on a variable: its symbol */
static int
inc_of(uint32_t e, uint32_t *sym)
{
	struct cf_ast *A = &R.u->A;
	uint32_t l, r;

	while (e && A->kind[e] == CA_CAST && A->iv[e] == 1)
		e = A->a[e];
	if (e == 0)
		return 0;
	if (A->kind[e] == CA_POSTINC || A->kind[e] == CA_PREINC)
		l = A->a[e];
	else if (A->kind[e] == CA_ASSIGN && A->iv[e] == '+') {
		r = A->b[e];
		while (A->kind[r] == CA_CAST && A->iv[r] == 1)
			r = A->a[r];
		if (A->kind[r] != CA_NUM || A->iv[r] != 1)
			return 0;
		l = A->a[e];
	} else if (A->kind[e] == CA_ASSIGN && A->iv[e] == '=') {
		uint32_t a, b;
		r = A->b[e];
		while (A->kind[r] == CA_CAST && A->iv[r] == 1)
			r = A->a[r];
		if (A->kind[r] != CA_BIN || A->iv[r] != '+')
			return 0;
		a = A->a[r];
		b = A->b[r];
		while (A->kind[a] == CA_CAST && A->iv[a] == 1)
			a = A->a[a];
		while (A->kind[b] == CA_CAST && A->iv[b] == 1)
			b = A->a[b];
		l = A->a[e];
		if (A->kind[b] != CA_NUM || A->iv[b] != 1 || A->kind[a] != CA_ID ||
		    A->kind[l] != CA_ID || A->iv[a] != A->iv[l])
			return 0;
	} else
		return 0;
	while (A->kind[l] == CA_CAST && A->iv[l] == 1)
		l = A->a[l];
	if (A->kind[l] != CA_ID)
		return 0;
	*sym = (uint32_t)A->iv[l];
	return 1;
}

static int
char_type(uint32_t t)
{
	int k = CT.kind[ct_unqual(t)];

	return (k == CT_CHAR || k == CT_SCHAR || k == CT_UCHAR) &&
	    !(CT.qual[t] & CQ_VOLATILE);
}

/* a variable usable as a scan's counter or pointer */
static int
plain_var(uint32_t s)
{
	struct cf_unit *u = R.u;

	return (u->S.kind[s] == CS_LOCAL || u->S.kind[s] == CS_PARAM) &&
	    !u->S.addr_taken[s] && !(CT.qual[u->S.ty[s]] & CQ_VOLATILE) &&
	    !cf_is_macro(u, u->S.name[s]);
}

/*
 * strlen-style scans: while (s[n]) n++;  while (*p) p++;  (or != 0,
 * != '\0', and the same as a for with an empty body) become
 * n += strlen(s + n) and p += strlen(p).
 */
static int
try_strlen(uint32_t fn, uint32_t n, struct cf_emit *em)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t cond, body, step = 0, init = 0, x, ctr = 0, ptr = 0, from, to,
	    k, fs, ft;
	struct sbuf out = {0}, before = {0};
	struct cf_rewrite *w;
	int index_form;

	(void)fn;
	if (A->kind[n] == CA_WHILE) {
		cond = A->a[n];
		body = A->b[n];
	} else if (A->kind[n] == CA_FOR) {
		init = A->a[n];
		cond = A->b[n];
		step = A->c[n];
		body = A->d[n];
	} else
		return 0;
	if (cond == 0)
		return 0;
	/* the counter's increment: the body, or the for's step */
	if (step) {
		if (!(A->kind[body] == CA_EMPTY || (A->kind[body] == CA_BLOCK &&
		    A->b[body] == 0)) || !inc_of(step, &ctr))
			return 0;
		if (init && A->kind[init] != CA_EXPR)
			return 0;
	} else {
		uint32_t b = body;
		if (A->kind[b] == CA_BLOCK && A->b[b] == 1)
			b = A->lst[A->a[b]];
		if (A->kind[b] != CA_EXPR || !inc_of(A->a[b], &ctr))
			return 0;
	}
	/* the condition: x, x != 0 or 0 != x, x a char load */
	x = cond;
	while (A->kind[x] == CA_CAST && A->iv[x] == 1)
		x = A->a[x];
	if (A->kind[x] == CA_BIN && A->iv[x] == CO_NE) {
		uint32_t a = A->a[x], b = A->b[x];
		while (A->kind[a] == CA_CAST && A->iv[a] == 1)
			a = A->a[a];
		while (A->kind[b] == CA_CAST && A->iv[b] == 1)
			b = A->a[b];
		if ((A->kind[b] == CA_NUM || A->kind[b] == CA_CHARLIT) &&
		    A->iv[b] == 0)
			x = a;
		else if ((A->kind[a] == CA_NUM || A->kind[a] == CA_CHARLIT) &&
		    A->iv[a] == 0)
			x = b;
		else
			return 0;
	}
	if (!char_type(A->ty[x]))
		return 0;
	if (A->kind[x] == CA_INDEX) {
		uint32_t b = A->a[x], i = A->b[x];
		while (A->kind[b] == CA_CAST && A->iv[b] == 1)
			b = A->a[b];
		while (A->kind[i] == CA_CAST && A->iv[i] == 1)
			i = A->a[i];
		if (A->kind[b] != CA_ID || A->kind[i] != CA_ID ||
		    (uint32_t)A->iv[i] != ctr)
			return 0;
		ptr = (uint32_t)A->iv[b];
		index_form = 1;
	} else if (A->kind[x] == CA_DEREF) {
		uint32_t p = A->a[x];
		while (A->kind[p] == CA_CAST && A->iv[p] == 1)
			p = A->a[p];
		if (A->kind[p] != CA_ID || (uint32_t)A->iv[p] != ctr)
			return 0;
		ptr = ctr;
		index_form = 0;
	} else
		return 0;
	if (!plain_var(ctr) || (index_form && ptr == ctr))
		return 0;
	if (index_form) {
		uint32_t t = u->S.ty[ctr];
		/* a 64-bit counter, or a signed one (overflow is UB): an
		 * unsigned 32-bit counter would wrap and rescan */
		if (!ct_is_int(t) || (CT.size[ct_unqual(t)] < 8 && !ct_is_signed(t)) ||
		    (CT.kind[ct_unqual(u->S.ty[ptr])] != CT_PTR &&
		    CT.kind[ct_unqual(u->S.ty[ptr])] != CT_ARRAY) ||
		    cf_is_macro(u, u->S.name[ptr]))
			return 0;
	} else if (CT.kind[ct_unqual(u->S.ty[ctr])] != CT_PTR)
		return 0;
	/* strlen must be the library's */
	for (k = 0; k < u->S.n; k++)
		if (u->S.kind[k] == CS_FUNC && !strcmp(sym_str(u->S.name[k]),
		    "strlen") && u->S.decl[k] && A->kind[u->S.decl[k]] == CA_FUNC)
			return 0;
	if (cf_is_macro(u, sym_cstr("strlen")) || !cf_span(u, n, &from, &to))
		return 0;
	if (init) {
		if (!cf_span(u, A->a[init], &fs, &ft))
			return 0;
		sb_printf(&out, "{ %.*s; ", (int)(ft - fs), u->ftext[0] + fs);
	}
	if (index_form)
		sb_printf(&out, "%s += strlen((const char *)%s + %s);",
		    sym_str(u->S.name[ctr]), sym_str(u->S.name[ptr]),
		    sym_str(u->S.name[ctr]));
	else
		sb_printf(&out, "%s += strlen((const char *)%s);",
		    sym_str(u->S.name[ctr]), sym_str(u->S.name[ctr]));
	if (init)
		sb_puts(&out, " }");
	sb_printf(&before, "%.*s", (int)(to - from), u->ftext[0] + from);
	em->need_string = 1;
	w = add_rw("strlen", (int)fn_line(n));
	w->before = before.p;
	w->after = strdup(out.p);
	w->steps = strdup(index_form ? "a scan for the terminating zero: "
	    "n += strlen(s + n)" : "a scan for the terminating zero: "
	    "p += strlen(p)");
	w->proof = CF_PROOF_STRUCT;
	snprintf(w->proof_text, sizeof w->proof_text, "C99 7.21.6.3: strlen "
	    "counts the characters before the first null; the loop steps over "
	    "exactly those, reading the same bytes%s", index_form &&
	    CT.size[ct_unqual(u->S.ty[ctr])] < 8 ? " (a signed counter past "
	    "its maximum is UB)" : "");
	w->cost_before = 2 * R.o->t->c_alu + R.o->t->c_load;
	w->cost_after = 0;
	w->applied = 1;
	snprintf(w->kind, sizeof w->kind, "strlen");
	w->cost_note = strdup("a byte loop -> the C library's strlen");
	add_repl(from, to, out.p, R.fnstart);
	free(out.p);
	return 1;
}

/*
 * A loop whose body only stores, each value a pure function of what the
 * same iteration loaded (image loops): each stored value is optimised
 * and proved as a value of those loads; loads and stores keep their
 * addresses and their order (a load read before a store that it is now
 * used after is kept in a temporary at its place), so the rewrite holds
 * whatever the arrays alias.
 */
/* e leaves a lookup indexed by data in the loop (a table) */
static int
blocks_vec(nid e)
{
	uint8_t *seen = xcalloc(N.n, 1);
	nid *st = xmalloc(N.n * sizeof *st);
	int sp = 0, r = 0;

	st[sp++] = e;
	while (sp && !r) {
		nid x = st[--sp];
		if (x == 0 || seen[x])
			continue;
		seen[x] = 1;
		if (N.op[x] == O_INDEX || N.op[x] == O_TABLE)
			r = 1;
		else if (N.op[x] != O_CONST && N.op[x] != O_VAR) {
			st[sp++] = N.a[x];
			if (N.b[x])
				st[sp++] = N.b[x];
			if (N.c[x])
				st[sp++] = N.c[x];
		}
	}
	free(seen);
	free(st);
	return r;
}

static int
try_body(uint32_t fn, uint32_t n, struct cf_emit *em)
{
	struct cf_unit *u = R.u;
	/* cf_lower_iter keeps the caller's extra expressions (it.nx, it.x):
	 * none here */
	struct cf_iter it = {0};
	uint32_t body = u->A.kind[n] == CA_FOR ? u->A.d[n] : u->A.b[n], from, to;
	nid best[CF_MAXMEM];
	struct step steps[CF_MAXMEM][16];
	int ns[CF_MAXMEM], k, j, any = 0, worst = CF_PROOF_EXHAUSTIVE;
	double cb = 0, ca = 0;
	struct sbuf out = {0}, what = {0}, before = {0};
	uint8_t temp[CF_MAXMEM];
	char tname[CF_MAXMEM][16];
	const char *text[CF_MAXLEAF];
	ty_t lty[CF_MAXLEAF];
	struct cf_rewrite *w;
	size_t saved_hn;
	uint64_t saved_used;
	int saved_ntab, blocking = 0;

	if (!cf_span(u, body, &from, &to) || (u->A.kind[body] != CA_BLOCK &&
	    (u->A.kind[body] != CA_EXPR || to == from ||
	    u->ftext[0][to - 1] != ';')))
		return 0;
	if (!cf_lower_iter(u, fn, n, 0, &it)) {
		free((char *)it.v.why);
		return 0;
	}
	if (it.nset || it.nstore == 0)
		return 0;
	/* addresses read only variables the body does not write */
	for (k = 0; k < it.nload + it.nstore; k++) {
		nid ix = k < it.nload ? it.load[k].index :
		    it.store[k - it.nload].index;
		for (j = 0; j < it.v.nleaf; j++)
			if (has_slot(ix, j) && it.leafload[j] >= 0)
				return 0;
	}
	for (k = 0; k < it.nstore; k++) {
		struct cf_value v = it.v;
		v.e = it.store[k].value;
		v.where = it.v.where;
		apply_assumptions(&v);
		best[k] = optimize_value(&v, steps[k], &ns[k], 16, 1);
		cb += cf_cost(R.o->t, v.e);
		if (best[k] != v.e && ns[k] > 0) {
			any = 1;
			ca += steps[k][ns[k] - 1].after;
			if (steps[k][ns[k] - 1].pf.kind == CF_PROOF_SAT ||
			    worst == CF_PROOF_SAT)
				worst = steps[k][ns[k] - 1].pf.kind == CF_PROOF_ALGEBRA ?
				    CF_PROOF_ALGEBRA : CF_PROOF_SAT;
			else if (steps[k][ns[k] - 1].pf.kind != CF_PROOF_EXHAUSTIVE)
				worst = steps[k][ns[k] - 1].pf.kind;
			sb_printf(&what, "%sstore %d: ", what.n ? "; " : "", k);
			for (j = 0; j < ns[k]; j++)
				sb_printf(&what, "%s%s", j ? ", " : "", steps[k][j].what);
		} else {
			best[k] = v.e;
			ca += cf_cost(R.o->t, v.e);
		}
	}
	if (!any)
		return 0;
	/* temporaries: loads used by a store after an earlier store */
	memset(temp, 0, sizeof temp);
	for (j = 0; j < it.nload; j++)
		snprintf(tname[j], sizeof tname[j], "cf_ld%d", j);
	for (k = 0; k < it.nstore; k++)
		for (j = 0; j < it.nload; j++)
			if (has_slot(best[k], it.load[j].slot) &&
			    it.load[j].epoch < it.store[k].epoch)
				temp[j] = 1;
	/* the emitter's state, to undo a rewrite that is not applied */
	saved_hn = em->helpers.n;
	saved_used = em->used;
	saved_ntab = em->ntab;
	sb_puts(&out, "{\n");
	for (k = 0; k < it.nstore; k++) {
		struct sbuf v = {0};
		uint32_t a, b;
		for (j = 0; j < it.nload; j++) {
			char lt[96];
			struct sbuf d = {0};
			if (!temp[j] || it.load[j].epoch != it.store[k].epoch)
				continue;
			snprintf(lt, sizeof lt, "%s", it.v.leaf[it.load[j].slot].text);
			ct_str(&d, it.load[j].cty, tname[j]);
			sb_printf(&out, "\t\tconst %s = %s;\n", d.p, lt);
			free(d.p);
		}
		for (j = 0; j < it.v.nleaf; j++) {
			int ld = it.leafload[j];
			text[j] = ld >= 0 && temp[ld] ? tname[ld] : it.v.leaf[j].text;
			lty[j] = ct_to_ucas(it.v.leaf[j].cty);
		}
		if (!emit_over(em, it.v.nleaf, text, lty, best[k], it.store[k].cty,
		    &v) || !cf_span(u, it.store[k].node, &a, &b)) {
			free(v.p);
			free(out.p);
			free(what.p);
			return 0;
		}
		sb_printf(&out, "\t\t%.*s = %s;\n", (int)(b - a), u->ftext[0] + a,
		    v.p);
		free(v.p);
	}
	sb_puts(&out, "\t}");
	sb_printf(&before, "%.*s", (int)(to - from), u->ftext[0] + from);
	/*
	 * A rewrite that blocks vectorisation (a table indexed by data, a
	 * helper function: anything that leaves a lookup or a call in the
	 * body) on a loop the vectoriser proves (so clang vectorises the
	 * original too) can make the code slower: proposed, not applied,
	 * unless bench measured it faster.
	 */
	for (k = 0; k < it.nstore; k++)
		if (best[k] != it.store[k].value && blocks_vec(best[k]))
			blocking = 1;
	if (em->helpers.n != saved_hn)
		blocking = 1;
	if (blocking && !R.o->bodyall) {
		int q, chosen = 0, vetoed = -1;
		for (q = 0; q < R.o->nbapply; q++)
			if (!strcmp(R.o->bapply[q], R.fname))
				chosen = 1;
		for (q = 0; q < R.o->nbveto; q++)
			if (!strcmp(R.o->bveto[q], R.fname))
				vetoed = q;
		if (!chosen && (R.o->bjudged || R.vecproved == n)) {
			int kk;
			for (kk = 0; kk < it.nstore && best[kk] == it.store[kk].value;
			    kk++)
				;
			w = add_rw("proved, not applied", (int)fn_line(n));
			w->before = before.p;
			w->after = strdup("");
			w->code = strdup(out.p);
			if (vetoed >= 0 && R.o->bveto_c[vetoed][0] >= 0)
				snprintf(w->proof_text, sizeof w->proof_text, "clang's "
				    "own vectorisation is as fast or faster (%.2f vs %.2f "
				    "cycles/element, bench: not faster by 5%% in every "
				    "run); loop body: %s", R.o->bveto_c[vetoed][0],
				    R.o->bveto_c[vetoed][1], what.p ? what.p : "");
			else if (R.o->bjudged)
				snprintf(w->proof_text, sizeof w->proof_text, "not "
				    "measured faster than clang's own code (bench); loop "
				    "body: %s", what.p ? what.p : "");
			else {
				free(w->before);
				w->before = strdup("");
				snprintf(w->kind, sizeof w->kind, "proposed, not applied");
				snprintf(w->proof_text, sizeof w->proof_text, "loop body: "
				    "%s (proved: %.100s); it leaves a table lookup or a "
				    "call in a loop clang vectorises as written, which can "
				    "be much slower: 'bench' measures it", what.p ?
				    what.p : "", steps[kk][ns[kk] - 1].pf.text);
			}
			w->info = 1;
			/* undo the emitter's tables and helpers */
			em->helpers.n = saved_hn;
			if (em->helpers.p)
				em->helpers.p[saved_hn] = 0;
			em->used = saved_used;
			em->ntab = saved_ntab;
			free(out.p);
			free(what.p);
			return 0;
		}
	}
	w = add_rw("loop body", (int)fn_line(n));
	w->before = before.p;
	w->after = strdup(out.p);
	w->steps = what.p;
	w->proof = worst;
	for (k = 0; k < it.nstore && best[k] == it.store[k].value; k++)
		;
	snprintf(w->proof_text, sizeof w->proof_text, "%.112s; per stored "
	    "value, over the loads", steps[k][ns[k] - 1].pf.text);
	w->cost_before = cb;
	w->cost_after = ca;
	w->applied = 1;
	w->cost_note = strdup("per element (loads and stores kept, in order)");
	add_repl(from, to, out.p, R.fnstart);
	R.r->cost_before += cb;
	R.r->cost_after += ca;
	free(out.p);
	return 1;
}

/*
 * Unswitching (with macro): a loop that decides, at every iteration, on
 * a variable it never changes (a switch on it, or a call of a function of
 * this file that switches on or compares the parameter it is passed to)
 * is copied once per value it is compared with, that value in place of
 * the variable in the copy, inside a switch on the variable; the
 * original loop is the default.  A loop of an interpreter over one
 * operation per column (plan_run's scalar_int(op, ...)) then calls the
 * operation's own case, which the compiler inlines and folds.  Partial
 * evaluation (Futamura 1971; Jones, Gomard, Sestoft 1993) of the loop on
 * each value of its selector.
 */
#define UNSW_MAXV 48		/* values of one selector: the copies */
#define UNSW_MAXTOK 30000	/* tokens of all the copies together */

struct unsw {
	uint32_t sym;
	int64_t v[UNSW_MAXV];
	int nv, over, dispatch;
	int pw, puns;		/* the selector's promoted type: the switch's */
};

static uint32_t
unsw_strip(uint32_t n)
{
	struct cf_ast *A = &R.u->A;

	while (n && A->kind[n] == CA_CAST && A->iv[n] == 1)
		n = A->a[n];
	return n;
}

/* n is the variable s, read */
static int
unsw_is(uint32_t n, uint32_t s)
{
	n = unsw_strip(n);
	return n && R.u->A.kind[n] == CA_ID && (uint32_t)R.u->A.iv[n] == s;
}

/* an integer constant as written: a number, a character, an enum
 * constant (the parser's numbers), negated */
static int
unsw_const(uint32_t n, int64_t *v)
{
	struct cf_ast *A = &R.u->A;
	int neg = 0;

	n = unsw_strip(n);
	if (n && A->kind[n] == CA_NEG) {
		neg = 1;
		n = unsw_strip(A->a[n]);
	}
	if (!n || (A->kind[n] != CA_NUM && A->kind[n] != CA_CHARLIT) ||
	    !ct_is_int(A->ty[n]))
		return 0;
	*v = neg ? (int64_t)(0 - (uint64_t)A->iv[n]) : A->iv[n];
	return 1;
}

static void
unsw_add(struct unsw *U, int64_t v)
{
	int k;

	/* as the switch converts its case (C99 6.8.4.2p5): two constants
	 * that convert to one value are one case */
	if (U->pw < 64) {
		uint64_t m = ((uint64_t)1 << U->pw) - 1, x = (uint64_t)v & m;
		if (!U->puns && (x >> (U->pw - 1)) & 1)
			x |= ~m;
		v = (int64_t)x;
	}
	for (k = 0; k < U->nv; k++)
		if (U->v[k] == v)
			return;
	if (U->nv == UNSW_MAXV) {
		U->over = 1;
		return;
	}
	U->v[U->nv++] = v;
}

/* the node is inside the token range [t0, t1] */
static int
unsw_in(uint32_t n, uint32_t t0, uint32_t t1)
{
	return R.u->A.t0[n] >= t0 && R.u->A.t1[n] <= t1;
}

/* the AST's nodes by first token, so the nodes of a statement are one
 * slice of it (a node that starts inside a statement ends inside it) */
static uint32_t *unsw_ord, unsw_nord;
static const struct cf_unit *unsw_unit;

static int
cmp_t0(const void *x, const void *y)
{
	uint32_t a = R.u->A.t0[*(const uint32_t *)x],
	    b = R.u->A.t0[*(const uint32_t *)y];

	return a < b ? -1 : a > b;
}

/* [*lo, *hi): the slice of unsw_ord whose nodes start in [t0, t1] */
static void
unsw_slice(uint32_t t0, uint32_t t1, uint32_t *lo, uint32_t *hi)
{
	struct cf_ast *A = &R.u->A;
	uint32_t a = 0, b = unsw_nord;

	if (unsw_unit != R.u || unsw_nord != A->n - 1) {
		uint32_t n;
		free(unsw_ord);
		unsw_nord = A->n - 1;
		unsw_ord = xmalloc(((size_t)unsw_nord + 1) * sizeof *unsw_ord);
		for (n = 1; n < A->n; n++)
			unsw_ord[n - 1] = n;
		xsort(unsw_ord, unsw_nord, sizeof *unsw_ord, cmp_t0);
		unsw_unit = R.u;
	}
	while (a < b) {		/* the first that starts at t0 or later */
		uint32_t m = a + (b - a) / 2;
		if (A->t0[unsw_ord[m]] < t0)
			a = m + 1;
		else
			b = m;
	}
	*lo = a;
	b = unsw_nord;
	while (a < b) {		/* the first that starts after t1 */
		uint32_t m = a + (b - a) / 2;
		if (A->t0[unsw_ord[m]] <= t1)
			a = m + 1;
		else
			b = m;
	}
	*hi = a;
}

/* the case n belongs to the switch sw, not to one nested inside it */
static int
unsw_own_case(uint32_t sw, uint32_t n)
{
	struct cf_ast *A = &R.u->A;
	uint32_t b = A->b[sw], lo, hi, i;

	if (!unsw_in(n, A->t0[b], A->t1[b]))
		return 0;
	unsw_slice(A->t0[b], A->t1[b], &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t q = unsw_ord[i];
		if (q != sw && A->kind[q] == CA_SWITCH && unsw_in(q, A->t0[b],
		    A->t1[b]) && unsw_in(n, A->t0[A->b[q]], A->t1[A->b[q]]))
			return 0;
	}
	return 1;
}

/* the values s is compared with in [t0, t1]: the cases of the switches on
 * it, and == and != with a constant; *sw: a switch on it was seen; *cmp:
 * any constant comparison or truth test was seen */
static void
unsw_values(uint32_t s, uint32_t t0, uint32_t t1, struct unsw *U, int *sw,
    int *cmp)
{
	struct cf_ast *A = &R.u->A;
	uint32_t lo, hi, i, j, l2, h2;

	unsw_slice(t0, t1, &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t n = unsw_ord[i];
		int64_t v;
		if (!unsw_in(n, t0, t1))
			continue;
		if (A->kind[n] == CA_SWITCH && unsw_is(A->a[n], s)) {
			uint32_t b = A->b[n];
			*sw = 1;
			unsw_slice(A->t0[b], A->t1[b], &l2, &h2);
			for (j = l2; j < h2; j++)
				if (A->kind[unsw_ord[j]] == CA_CASE &&
				    unsw_own_case(n, unsw_ord[j]))
					unsw_add(U, A->iv[unsw_ord[j]]);
		} else if (A->kind[n] == CA_BIN && (A->iv[n] == CO_EQ ||
		    A->iv[n] == CO_NE)) {
			if (unsw_is(A->a[n], s) && unsw_const(A->b[n], &v)) {
				*cmp = 1;
				unsw_add(U, v);
			} else if (unsw_is(A->b[n], s) && unsw_const(A->a[n], &v)) {
				*cmp = 1;
				unsw_add(U, v);
			}
		} else if ((A->kind[n] == CA_COND || A->kind[n] == CA_IF ||
		    A->kind[n] == CA_LNOT) && unsw_is(A->a[n], s)) {
			*cmp = 1;
			unsw_add(U, 0);	/* read as a truth value */
		}
	}
}

/* s is written in [t0, t1]: assigned, incremented, decremented or its
 * address taken */
static int
unsw_written(uint32_t s, uint32_t t0, uint32_t t1)
{
	struct cf_ast *A = &R.u->A;
	uint32_t lo, hi, i;

	unsw_slice(t0, t1, &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t n = unsw_ord[i];
		int k = A->kind[n];
		if ((k == CA_ASSIGN || k == CA_POSTINC || k == CA_POSTDEC ||
		    k == CA_PREINC || k == CA_PREDEC || k == CA_ADDR) &&
		    unsw_in(n, t0, t1) && unsw_is(A->a[n], s))
			return 1;
	}
	return 0;
}

/* a function of this file whose parameter k selects (transitively up to
 * depth 3): a switch on it or a comparison with a constant, and it is never
 * written there; its values go to U */
static int
unsw_callee_rec(uint32_t call, uint32_t k, struct unsw *U, uint32_t *seen,
    int depth)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t callee = unsw_strip(A->a[call]), s, fn, ps, lo, hi, i, q;
	int sw = 0, cmp = 0, j, sub = 0;

	if (depth >= 3 || A->kind[callee] != CA_ID)
		return 0;
	s = (uint32_t)A->iv[callee];
	fn = u->S.decl[s];
	if (u->S.kind[s] != CS_FUNC || fn == 0 || A->kind[fn] != CA_FUNC ||
	    k >= A->d[fn])
		return 0;
	for (j = 0; j < depth; j++)
		if (seen[j] == fn)
			return 0;
	seen[depth] = fn;
	ps = A->lst[A->c[fn] + k];
	if (u->S.addr_taken[ps] || unsw_written(ps, A->t0[fn], A->t1[fn]))
		return 0;
	unsw_values(ps, A->t0[fn], A->t1[fn], U, &sw, &cmp);
	unsw_slice(A->t0[fn], A->t1[fn], &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t c = unsw_ord[i];
		if (A->kind[c] != CA_CALL || !unsw_in(c, A->t0[fn], A->t1[fn]))
			continue;
		for (q = 0; q < A->c[c]; q++)
			if (unsw_is(A->lst[A->b[c] + q], ps) &&
			    unsw_callee_rec(c, q, U, seen, depth + 1))
				sub = 1;
	}
	return sw || cmp || sub;
}

static int
unsw_callee(uint32_t call, uint32_t k, struct unsw *U)
{
	uint32_t seen[4];

	return unsw_callee_rec(call, k, U, seen, 0);
}

/* the loop can be copied: no label, no case of a switch outside it, no
 * static local (each copy would have its own) */
static int
unsw_copyable(uint32_t loop)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t t0 = A->t0[loop], t1 = A->t1[loop], lo, hi, i, q;

	unsw_slice(t0, t1, &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t n = unsw_ord[i];
		int k = A->kind[n], inside = 0;
		if (!unsw_in(n, t0, t1))
			continue;
		if (k == CA_LABEL)
			return 0;
		if (k == CA_DECL && u->S.kind[A->iv[n]] == CS_LOCAL &&
		    u->S.stclass[A->iv[n]] == 's')
			return 0;
		if (k != CA_CASE && k != CA_DEFAULT)
			continue;
		for (q = lo; q < hi && !inside; q++)
			inside = A->kind[unsw_ord[q]] == CA_SWITCH &&
			    unsw_in(unsw_ord[q], t0, t1) && unsw_in(n,
			    A->t0[A->b[unsw_ord[q]]], A->t1[A->b[unsw_ord[q]]]);
		if (!inside)
			return 0;
	}
	return 1;
}

/* the C name of an integer type, for the casts of the constants */
static int
unsw_tyname(uint32_t t, struct sbuf *b)
{
	ty_t ut;

	t = ct_unqual(t);
	if (CT.kind[t] == CT_BOOL) {
		sb_puts(b, "_Bool");
		return 1;
	}
	ut = ct_to_ucas(t);
	if (!ct_is_int(t) || ut == 0 || TYW(ut) > 64)
		return 0;
	if (CT.kind[t] == CT_SBITINT || CT.kind[t] == CT_UBITINT)
		sb_printf(b, "%s_BitInt(%d)", TYK(ut) == K_UINT ? "unsigned " :
		    "", TYW(ut));
	else
		sb_printf(b, "%s%s", TYK(ut) == K_UINT ? "unsigned " : "",
		    TYW(ut) == 8 ? "char" : TYW(ut) == 16 ? "short" :
		    TYW(ut) == 32 ? "int" : "long long");
	if (TYW(ut) == 8 && TYK(ut) == K_SINT)
		sb_clear(b), sb_puts(b, "signed char");
	return 1;
}

static void
unsw_lit(struct sbuf *b, int64_t v)
{
	if (v >= INT32_MIN && v <= INT32_MAX)
		sb_printf(b, "%lld", (long long)v);
	else if (v == INT64_MIN)
		sb_puts(b, "(-9223372036854775807LL - 1)");
	else
		sb_printf(b, "%lldLL", (long long)v);
}

static int
cmp_u32(const void *x, const void *y)
{
	uint32_t a = *(const uint32_t *)x, b = *(const uint32_t *)y;

	return a < b ? -1 : a > b;
}

static int
unsw_select(uint32_t fn, uint32_t loop, struct unsw *Ub)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t t0 = A->t0[loop], t1 = A->t1[loop], lo, hi, i, n;
	int hasgoto = 0;

	unsw_slice(A->t0[fn], A->t1[fn], &lo, &hi);
	for (i = lo; i < hi; i++)
		if (A->kind[unsw_ord[i]] == CA_LABEL ||
		    A->kind[unsw_ord[i]] == CA_GOTO)
			hasgoto = 1;
	memset(Ub, 0, sizeof *Ub);
	unsw_slice(t0, t1, &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t s, d, c, q, i2, l2, h2;
		int sw = 0, cmp = 0;
		struct unsw U;
		n = unsw_ord[i];
		if (A->kind[n] != CA_ID || !unsw_in(n, t0, t1))
			continue;
		s = (uint32_t)A->iv[n];
		if (s == Ub->sym && Ub->nv)
			continue;
		d = u->S.decl[s];
		if ((u->S.kind[s] != CS_PARAM && u->S.kind[s] != CS_LOCAL) ||
		    u->S.addr_taken[s] || (CT.qual[u->S.ty[s]] & CQ_VOLATILE) ||
		    !ct_is_int(u->S.ty[s]) || cf_is_macro(u, u->S.name[s]))
			continue;
		if (u->S.kind[s] == CS_LOCAL && (hasgoto || d == 0 ||
		    A->kind[d] != CA_DECL || A->a[d] == 0 || A->t1[d] >= t0 ||
		    u->S.stclass[s] == 's'))
			continue;
		if (unsw_written(s, t0, t1))
			continue;
		memset(&U, 0, sizeof U);
		U.sym = s;
		{
			ty_t pt = ct_to_ucas(ct_promote(u->S.ty[s]));
			if (pt == 0 || TYW(pt) > 64)
				continue;
			U.pw = TYW(pt);
			U.puns = TYK(pt) == K_UINT;
		}
		unsw_values(s, t0, t1, &U, &sw, &cmp);
		U.dispatch = sw;
		unsw_slice(t0, t1, &l2, &h2);
		for (i2 = l2; i2 < h2; i2++) {
			c = unsw_ord[i2];
			if (A->kind[c] != CA_CALL || !unsw_in(c, t0, t1))
				continue;
			for (q = 0; q < A->c[c]; q++)
				if (unsw_is(A->lst[A->b[c] + q], s) &&
				    unsw_callee(c, q, &U))
					U.dispatch = 1;
		}
		if (U.dispatch && !U.over && U.nv > Ub->nv)
			*Ub = U;
	}
	if (Ub->nv == 0)
		return 0;
	if ((uint64_t)(t1 - t0 + 1) * (uint64_t)(Ub->nv + 1) > UNSW_MAXTOK) {
		if (R.o->trace)
			printf("trace: unswitch (line %u): %d copies of %u tokens: "
			    "over the %d tokens a loop may grow to\n", fn_line(loop),
			    Ub->nv + 1, t1 - t0 + 1, UNSW_MAXTOK);
		return 0;
	}
	return 1;
}

static int
try_unswitch(uint32_t fn, uint32_t loop, struct cf_emit *em)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t t0 = A->t0[loop], t1 = A->t1[loop], n, from, to, best = NOTOK;
	uint32_t lo, hi, i;
	uint32_t *use = NULL;
	struct unsw Ub;
	struct sbuf out = {0}, ty = {0}, before = {0};
	struct cf_rewrite *w;
	int nuse = 0, k, j;
	char why[200];

	(void)em;
	if (!R.o->macro || !cf_span(u, loop, &from, &to) ||
	    !unsw_copyable(loop))
		return 0;
	if (!unsw_select(fn, loop, &Ub))
		return 0;
	if (!unsw_tyname(u->S.ty[Ub.sym], &ty))
		return 0;
	/* the reads of the selector that are text of their own */
	unsw_slice(t0, t1, &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t f, t;
		n = unsw_ord[i];
		if (A->kind[n] != CA_ID || (uint32_t)A->iv[n] != Ub.sym ||
		    !unsw_in(n, t0, t1) || !cf_span(u, n, &f, &t) || f < from ||
		    t > to)
			continue;
		use = xrealloc(use, (size_t)(nuse + 1) * 2 * sizeof *use);
		use[2 * nuse] = f;
		use[2 * nuse + 1] = t;
		nuse++;
	}
	/* by start: two reads never overlap */
	xsort(use, (size_t)nuse, 2 * sizeof *use, cmp_u32);
	best = Ub.sym;
	sb_printf(&out, "switch (%s) {\n", sym_str(u->S.name[best]));
	for (k = 0; k <= Ub.nv; k++) {
		uint32_t pos = from;
		if (k < Ub.nv) {
			sb_puts(&out, "case ");
			unsw_lit(&out, Ub.v[k]);
			sb_puts(&out, ": {\n");
			for (j = 0; j < nuse; j++) {
				sb_printf(&out, "%.*s((%s)", (int)(use[2 * j] - pos),
				    u->ftext[0] + pos, ty.p);
				unsw_lit(&out, Ub.v[k]);
				sb_puts(&out, ")");
				pos = use[2 * j + 1];
			}
		} else
			sb_puts(&out, "default: {\n");
		sb_printf(&out, "%.*s\n} break;\n", (int)(to - pos),
		    u->ftext[0] + pos);
	}
	sb_puts(&out, "}");
	sb_printf(&before, "%.*s", (int)(to - from), u->ftext[0] + from);
	w = add_rw("unswitch", (int)fn_line(loop));
	w->before = before.p;
	w->after = strdup(out.p);
	snprintf(why, sizeof why, "the loop copied for each of the %d values "
	    "%s selects on, %s replaced by the value in its copy; the original "
	    "loop for any other value", Ub.nv, sym_str(u->S.name[best]),
	    sym_str(u->S.name[best]));
	w->steps = strdup(why);
	w->proof = CF_PROOF_STRUCT;
	snprintf(w->proof_text, sizeof w->proof_text, "%s is a %s the loop "
	    "never writes and whose address is never taken: in the copy for a "
	    "value it equals that value at every read (C99 6.8.4.2: the switch "
	    "enters the copy whose case equals it), and the default is the "
	    "loop as it was", sym_str(u->S.name[best]),
	    u->S.kind[best] == CS_PARAM ? "parameter" : "local");
	w->cost_note = strdup("a decision per iteration -> one per loop");
	w->cost_before = w->cost_after = 0;
	w->applied = 1;
	add_repl(from, to, out.p, R.fnstart);
	free(out.p);
	free(ty.p);
	free(use);
	return 1;
}

#include "cf_mopt.inc"

static int mopt_loop_depth;

static void
visit_stmt(uint32_t fn, uint32_t n, struct cf_emit *em)
{
	struct cf_unit *u = R.u;
	uint32_t k;

	if (n == 0)
		return;
	switch (u->A.kind[n]) {
	case CA_BLOCK:
		if (R.o->macro)
			try_monotone_exit_block(fn, n);
		for (k = 0; k < u->A.b[n]; k++)
			visit_stmt(fn, u->A.lst[u->A.a[n] + k], em);
		return;
	case CA_EXPR:
	case CA_RETURN:
		visit_expr(fn, u->A.a[n], em);
		return;
	case CA_DECL:
		if (u->S.kind[u->A.iv[n]] == CS_LOCAL)
			visit_expr(fn, u->A.a[n], em);
		return;
	case CA_IF:
		visit_expr(fn, u->A.a[n], em);
		visit_stmt(fn, u->A.b[n], em);
		visit_stmt(fn, u->A.c[n], em);
		return;
	case CA_WHILE:
		if (loop_hook && loop_hook(R.u, fn, n, em))
			return;
		if (try_bitloop(fn, n) || try_strlen(fn, n, em) ||
		    try_unswitch(fn, n, em))
			return;
		visit_expr(fn, u->A.a[n], em);
		try_alloc_hoist(fn, n, mopt_loop_depth);
		mopt_loop_depth++;
		if (!try_body(fn, n, em))
			visit_stmt(fn, u->A.b[n], em);
		mopt_loop_depth--;
		return;
	case CA_DO:
		if (try_unswitch(fn, n, em))
			return;
		mopt_loop_depth++;
		visit_stmt(fn, u->A.a[n], em);
		mopt_loop_depth--;
		visit_expr(fn, u->A.b[n], em);
		return;
	case CA_FOR:
		if (loop_hook && loop_hook(R.u, fn, n, em))
			return;
		if (try_bitloop(fn, n) || try_strlen(fn, n, em) ||
		    try_vectorise(fn, n, em) || try_noalias_unsw(fn, n, em) ||
		    try_unswitch(fn, n, em) ||
		    try_trip_spec(fn, n, mopt_loop_depth))
			return;
		visit_stmt(fn, u->A.a[n], em);
		visit_expr(fn, u->A.b[n], em);
		visit_expr(fn, u->A.c[n], em);
		try_alloc_hoist(fn, n, mopt_loop_depth);
		mopt_loop_depth++;
		if (!try_body(fn, n, em))
			visit_stmt(fn, u->A.d[n], em);
		mopt_loop_depth--;
		try_gather_prefetch(fn, n);
		return;
	case CA_SWITCH:
		visit_expr(fn, u->A.a[n], em);
		visit_stmt(fn, u->A.b[n], em);
		return;
	case CA_CASE:
	case CA_DEFAULT:
	case CA_LABEL:
		visit_stmt(fn, u->A.a[n], em);
		return;
	}
}

static int
cmp_repl(const void *x, const void *y)
{
	const struct repl *a = x, *b = y;

	if (a->from != b->from)
		return a->from < b->from ? -1 : 1;
	return a->to < b->to ? -1 : a->to > b->to;
}

int
cf_optimize(struct cf_unit *u, const struct cf_opts *o, struct cf_result *r)
{
	struct cf_emit em;
	int k;
	uint32_t first = UINT32_MAX;
	const char *src = u->ftext[0];
	size_t pos = 0, len = strlen(src);

#ifdef CF_HAVE_X86
	{
		static int inited;
		if (!inited++)
			cfx86_init();
	}
#endif
	{
		static int binited;
		if (!binited++)
			cf_bridge_init();
	}
	cf_emit_reset();
	run_id++;
	memset(r, 0, sizeof *r);
	memset(&R, 0, sizeof R);
	memset(&em, 0, sizeof em);
	em.t = o->t;
	R.o = o;
	R.r = r;
	R.u = u;
	R.t0 = clock();
	R.deadline = o->budget > 0 ? o->budget : 10;
	mopt_need_stddef = 0;
	nreps = 0;
	callsite_domains(u);
	for (k = 0; k < u->nfn; k++) {
		uint32_t fn = u->fns[k], s = (uint32_t)u->A.iv[fn], ff, ft;
		int before = nreps;
		snprintf(R.fname, sizeof R.fname, "%s", sym_str(u->S.name[s]));
		if (u->tk.file[u->A.t0[fn]] != 0)
			continue;	/* from an included file */
		if (!cf_span(u, fn, &ff, &ft))
			continue;
		R.fnstart = ff;
		cur_fn_index = k;
		mopt_loop_depth = 0;
		if (!try_ovf_func(fn) && !try_narrow_ld_buf(fn) &&
		    (!whole_function(fn, &em) || nreps == before))
			if (nreps == before)
				visit_stmt(fn, u->A.a[fn], &em);
		if (nreps > before && ff < first)
			first = ff;
	}
	/* the output: the main file with the replacements, helpers before
	 * the first rewritten function */
	xsort(reps, (size_t)nreps, sizeof *reps, cmp_repl);
	sb_printf(&r->out, "/* optimised by ucas cfront for %s (%s); every "
	    "rewrite proved, see the report */\n", o->t->name, o->t->march);
	if (em.helpers.n || nreps) {
		int has_stdint = strstr(u->includes.p ? u->includes.p : "",
		    "<stdint.h>") != NULL || strstr(u->includes.p ?
		    u->includes.p : "", "<inttypes.h>") != NULL;
		if (!has_stdint)
			sb_puts(&r->out, "#include <stdint.h>\n");
		if (mopt_need_stddef && strstr(u->includes.p ? u->includes.p : "",
		    "<stddef.h>") == NULL)
			sb_puts(&r->out, "#include <stddef.h>\n");
	}
	if (R.intrinsics || em.intrin)
		sb_puts(&r->out, "#include <immintrin.h>\n");
	if (em.need_string && !strstr(u->includes.p ? u->includes.p : "",
	    "<string.h>"))
		sb_puts(&r->out, "#include <string.h>\n");
	if (em.floats)
		/* the proofs are about each operation rounded on its own: a
		 * compiler must not fuse a*b + c (C99 7.12.2) */
		sb_puts(&r->out, "#pragma STDC FP_CONTRACT OFF\n");
	for (k = 0; k < nreps; k++) {
		if (reps[k].from < pos)
			continue;	/* overlapping: the outer one won */
		if (reps[k].from >= first && pos <= first && em.helpers.n) {
			sb_printf(&r->out, "%.*s", (int)(first - pos), src + pos);
			sb_puts(&r->out, "#if defined(__POPCNT__) || "
			    "defined(__LZCNT__) || defined(__BMI__)\n"
			    "#include <immintrin.h>\n#endif\n");
			sb_puts(&r->out, em.helpers.p);
			pos = first;
		}
		sb_printf(&r->out, "%.*s", (int)(reps[k].from - pos), src + pos);
		sb_puts(&r->out, reps[k].text);
		pos = reps[k].to;
	}
	sb_printf(&r->out, "%.*s", (int)(len - pos), src + pos);
	for (k = 0; k < nreps; k++)
		free(reps[k].text);
	free(em.helpers.p);
	r->nproofs = R.nproofs;
	r->calls_only = xcalloc((size_t)u->nfn + 1, 1);
	for (k = 0; k < u->nfn; k++)
		r->calls_only[k] = csd[k].n > 0;
	r->seconds = elapsed();
	return 1;
}

void
cf_result_free(struct cf_result *r)
{
	int k;

	for (k = 0; k < r->nrw; k++) {
		free(r->rw[k].before);
		free(r->rw[k].after);
		free(r->rw[k].steps);
		free(r->rw[k].domain);
		free(r->rw[k].cost_note);
		free(r->rw[k].code);
	}
	free(r->rw);
	free(r->out.p);
	free(r->calls_only);
	memset(r, 0, sizeof *r);
}
