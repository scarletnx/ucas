/* SPDX-License-Identifier: GPL-3.0-or-later */
/*
 * cfront: architecture rewrites (macro.md, "Architecture rewrites").
 * Included by cf_macro.c: it drives the same interpreter.
 *
 * The macro rewrite replaces a whole entry by its traces; these keep
 * the program and change how it is built: how its data is represented,
 * where its memory lives, which of its functions are computations and
 * which are lookups.  Each is a source-to-source rewrite proposed from
 * what the runs observed (the interpreter's OB hooks), then validated
 * like the macro rewrite (every input of the contract, the traces
 * compared) or, where noted, proved for every input, and priced with
 * the same meter; the cheapest ones are applied, one after another,
 * while each pays (a greedy search over rewrites, as superoptimizers
 * search over instruction sequences: H. Massalin, "Superoptimizer: a
 * look at the smallest program", ASPLOS 1987; E. Schkufza, R. Sharma,
 * A. Aiken, "Stochastic superoptimization", ASPLOS 2013; R. Sasnauskas
 * et al., "Souper: a synthesizing superoptimizer", arXiv:1711.04422,
 * 2017; R. Bunel et al., "Learning to superoptimize programs",
 * arXiv:1611.01787, ICLR 2017).  Choosing among representations by a
 * cost model is data representation synthesis's question (P. Hawkins,
 * A. Aiken, K. Fisher, M. Rinard, M. Sagiv, "Data representation
 * synthesis", PLDI 2011), asked here of finished C.
 *
 *   tabulate   a pure function of the file whose calls take few
 *              integer arguments becomes a table over the box its
 *              arguments were seen in, the function itself outside it
 *              (memo functions: D. Michie, "'Memo' functions and
 *              machine learning", Nature 218, 19-22, 1968).  Every
 *              entry is the function's value, computed: exact for every
 *              input.
 *   re-encode  an enum's constants get the values that make the code
 *              that produces them cheapest: a classifier that maps
 *              characters to token kinds becomes `return c` when each
 *              kind is the code of its character (the state-assignment
 *              problem of logic synthesis: G. De Micheli, R. K.
 *              Brayton, A. Sangiovanni-Vincentelli, "Optimal state
 *              assignment for finite state machines", IEEE TCAD 4(3),
 *              1985; T. Villa, A. Sangiovanni-Vincentelli, "NOVA: state
 *              assignment of finite state machines for optimal
 *              two-level logic implementation", IEEE TCAD 9(9), 1990).
 *              Proved for every input when every use of the enum's
 *              values is nominal (compared for equality, switched on,
 *              stored, passed, returned: a bijective renaming then
 *              commutes with the program), else validated.
 *   stack      a malloc whose objects never outlive the frame that
 *              made them, of one size, one alive at a time, becomes a
 *              buffer in that frame and its free a no-op (escape
 *              analysis and stack allocation: J.-D. Choi, M. Gupta, M.
 *              Serrano, V. C. Sreedhar, S. Midkiff, "Escape analysis
 *              for Java", OOPSLA 1999), validated.
 */

static const char *
sbuf_tmp(const char *fmt, const char *a)
{
	static char b[160];

	snprintf(b, sizeof b, fmt, a);
	return b;
}

struct arch_cand {
	char *src;		/* the rewritten source */
	char what[300];
	int kind;		/* 0 tabulate, 1 re-encode, 2 stack */
	int proved_all;		/* proved for every input */
	int narr;		/* re-encode: arrays laid out anew */
};

static uint32_t
enclosing_fn(uint32_t n)
{
	while (n && AM.kind[n] != CA_FUNC)
		n = M.par[n];
	return n;
}

/* the main-file offsets of token t */
static int
tok_span(uint32_t t, uint32_t *from, uint32_t *to)
{
	if (t >= M.u->tk.n || M.u->tk.file[t] != 0 ||
	    (M.u->tk.fl[t] & CTF_MACRO))
		return 0;
	*from = M.u->tk.off[t];
	*to = M.u->tk.off[t] + M.u->tk.len[t];
	return 1;
}

/* text with [from, to) replaced */
static char *
splice(const char *text, uint32_t from, uint32_t to, const char *with)
{
	struct sbuf b = {0};

	sb_printf(&b, "%.*s", (int)from, text);
	sb_puts(&b, with);
	sb_puts(&b, text + to);
	return b.p;
}

/* several splices, given in increasing order and not overlapping */
struct arch_edit {
	uint32_t from, to;
	char *with;
};

static int
cmp_edit(const void *a, const void *b)
{
	const struct arch_edit *x = a, *y = b;

	return x->from < y->from ? -1 : x->from > y->from;
}

static char *
splice_n(const char *text, struct arch_edit *e, int n)
{
	struct sbuf b = {0};
	uint32_t pos = 0;
	int k;

	qsort(e, (size_t)n, sizeof *e, cmp_edit);
	sb_puts(&b, "");
	for (k = 0; k < n; k++) {
		if (e[k].from < pos) {
			free(b.p);
			return NULL;
		}
		sb_printf(&b, "%.*s", (int)(e[k].from - pos), text + pos);
		sb_puts(&b, e[k].with);
		pos = e[k].to;
	}
	sb_puts(&b, text + pos);
	return b.p;
}

/* ---- runs of a whole program ---- */

/* the reset run_point does, for a direct call */
static void
run_reset(void)
{
	uint32_t k;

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
		(void)obj_new(0, MO_DEAD);
		M.file_out = obj_new(0, MO_FILE);
		M.file_err = obj_new(0, MO_FILE);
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
	M.inpure = 0;
	M.ev0 = EV.n;
	M.status = RUN_OK;
	M.frame = 0;
	OB.nstk = 0;
}

/* s(args) on its own: RUN_OK and its value, when it is pure there (no
 * output, no writes it does not own, no reads of mutable globals) */
static int
call_direct(uint32_t s, const int64_t *args, int na, int64_t *out,
    double *cost)
{
	uint32_t fn = SM.decl[s], k, ev = EV.n, nva = VA.n;
	size_t nby = BY.n;
	struct mv av[8], r;
	uint32_t at_[8];
	int fi, was, st;

	for (fi = 0; fi < OB.nfn && OB.fsym[fi] != s; fi++)
		;
	if (fi == OB.nfn) {
		if (fi == OB_FNS)
			return RUN_REFUSE;
		OB.fsym[OB.nfn++] = s;
	}
	was = OB.impure[fi];
	OB.impure[fi] = 0;
	run_reset();
	if (setjmp(M.jb)) {
		st = M.status == RUN_OK ? RUN_REFUSE : M.status;	/* exit() */
		goto done;
	}
	for (k = 0; k < (uint32_t)na; k++) {
		uint32_t pt = SM.ty[AM.lst[AM.c[fn] + k]];
		at_[k] = ct_unqual(pt);
		av[k] = mvi(norm((uint64_t)args[k], pt));
	}
	OB.on = 1;
	OB.stk[0] = fi;
	OB.floor[0] = M.no;
	OB.nstk = 1;
	r = call_defined(s, fn, av, at_, na, 0);
	OB.nstk = 0;
	*out = (int64_t)r.u;
	*cost = M.cost;
	st = OB.impure[fi] || EV.n != ev ? RUN_REFUSE : RUN_OK;
done:
	OB.nstk = 0;
	OB.impure[fi] = (uint8_t)was;
	EV.n = ev;
	VA.n = nva;
	BY.n = nby;
	return st;
}

/*
 * src over the domain: record (the reference traces, P) or compare with
 * them; observe fills OB.  The mean cost, or -1 and why.
 */
static double
arch_runall(const char *src, const char *path, const struct cf_opts *o,
    const struct mc_contract *c, const char *ename, int record, int observe,
    struct cf_unit *keep, char *why, size_t wn)
{
	struct cf_unit ul, *up = keep ? keep : &ul;
	uint32_t s;
	uint64_t p, pi;
	double cost = 0;
	long n = 0;

	if (!load_unit(up, src, path, o, c->tail.p, why, wn))
		return -1;
	s = entry_sym(up, ename);
	entry_is_main = !strcmp(ename, "main");
	if (s == NOTOK || !prepare(up, c, why, wn) || !domain(s, why, wn)) {
		if (s == NOTOK)
			snprintf(why, wn, "no function %s", ename);
		cf_unit_free(up);
		return -1;
	}
	argc_name = argv_name = "";
	if (record) {
		reset_tables();
		P.st = xcalloc(D.total, 1);
		P.ev0 = xcalloc(D.total, sizeof *P.ev0);
		P.nev = xcalloc(D.total, sizeof *P.nev);
	}
	if (observe) {
		memset(&OB, 0, sizeof OB);
		OB.on = 1;
	}
	for (pi = 0; pi < D.total; pi++) {
		int64_t iv[MC_MAXIN];
		int st;
		uint32_t e1 = EV.n, v1 = VA.n;
		p = point_at(pi);
		size_t b1 = BY.n;
		point_vals(p, iv);
		M.ival = iv;
		if (record) {
			if (point_redundant(iv)) {
				P.st[p] = RUN_UB + 16;
				continue;
			}
			P.ev0[p] = EV.n;
			st = run_point(p);
			P.st[p] = (uint8_t)st;
			P.nev[p] = EV.n - P.ev0[p];
			if (st == RUN_OK) {
				P.nok++;
				cost += M.cost;
				n++;
			} else if (st == RUN_UB || st == RUN_NOERR)
				(st == RUN_UB ? P.nub++ : P.nnoerr++);
			else {
				char in[200];
				point_text(p, in, sizeof in);
				snprintf(why, wn, "%s (line %u, at %s)", M.why, M.why_line,
				    in);
				OB.on = 0;
				cf_unit_free(up);
				return -1;
			}
			continue;
		}
		if (P.st[p] != RUN_OK)
			continue;
		st = run_point(p);
		if (st != RUN_OK || !trace_eq(p, e1)) {
			char in[200];
			point_text(p, in, sizeof in);
			snprintf(why, wn, "differs at %s%s%s", in, st != RUN_OK ? ": " :
			    "", st != RUN_OK ? M.why : "");
			EV.n = e1;
			VA.n = v1;
			BY.n = b1;
			OB.on = 0;
			cf_unit_free(up);
			return -1;
		}
		cost += M.cost;
		n++;
		EV.n = e1;
		VA.n = v1;
		BY.n = b1;
	}
	OB.on = 0;
	if (!keep)
		cf_unit_free(up);
	return n ? cost / n : 0;
}

/* ---- tabulate: a pure function as a table over its arguments' box ---- */

static void
c_value_lit(struct sbuf *o, int64_t v)
{
	if (v == INT64_MIN)
		sb_puts(o, "(-9223372036854775807L - 1)");
	else
		sb_printf(o, "%lldL", (long long)v);
}

static int
prop_tabulate(const char *src, int fi, int64_t *lo, int64_t *hi,
    struct arch_cand *cd)
{
	uint32_t s = OB.fsym[fi], fn = SM.decl[s], np = AM.d[fn], k,
	    from, to, bf, bt, nt, i;
	uint64_t total = 1, x;
	int64_t *tab, vlo = INT64_MAX, vhi = INT64_MIN;
	uint8_t *ok;
	int nok = 0, any_unknown = 0;
	const char *name = sym_str(SM.name[s]);
	struct sbuf out = {0}, hdr = {0};
	uint32_t rt = CT.base[SM.ty[s]];

	if (np == 0 || np > 3 || !cf_span(M.u, fn, &from, &to) ||
	    !cf_tspan(M.u, AM.t0[AM.a[fn]], AM.t0[AM.a[fn]], &bf, &bt))
		return 0;
	for (k = 0; k < np; k++) {
		if (hi[k] < lo[k] || (uint64_t)(hi[k] - lo[k]) >= 65536)
			return 0;
		total *= (uint64_t)(hi[k] - lo[k]) + 1;
		if (total > 65536)
			return 0;
	}
	if (total < 2)
		return 0;
	tab = xcalloc(total, sizeof *tab);
	ok = xcalloc(total, 1);
	for (x = 0; x < total; x++) {
		int64_t a[4], v;
		uint64_t r = x;
		double cst;
		for (k = 0; k < np; k++) {
			uint64_t span = (uint64_t)(hi[k] - lo[k]) + 1;
			a[k] = lo[k] + (int64_t)(r % span);
			r /= span;
		}
		if (call_direct(s, a, (int)np, &v, &cst) == RUN_OK) {
			tab[x] = (int64_t)norm((uint64_t)v, rt);
			ok[x] = 1;
			nok++;
			vlo = tab[x] < vlo ? tab[x] : vlo;
			vhi = tab[x] > vhi ? tab[x] : vhi;
		} else
			any_unknown = 1;
	}
	if (nok == 0) {
		free(tab);
		free(ok);
		return 0;
	}
	/* the original, renamed and static */
	for (nt = AM.t0[fn]; nt < AM.t0[AM.a[fn]]; nt++)
		if (M.u->tk.kind[nt] == CK_ID && M.u->tk.sym[nt] == SM.name[s])
			break;
	if (nt == AM.t0[AM.a[fn]] || !tok_span(nt, &bt, &i)) {
		free(tab);
		free(ok);
		return 0;
	}
	sb_puts(&out, "");
	if (!strstr(sb_str(&hdr), "static")) {
		char h[512];
		snprintf(h, sizeof h, "%.*s", (int)(bf - from), M.u->ftext[0] + from);
		if (!strstr(h, "static"))
			sb_puts(&out, "static ");
	}
	sb_printf(&out, "%.*sucas_orig_%s%.*s", (int)(bt - from),
	    M.u->ftext[0] + from, name, (int)(to - i), M.u->ftext[0] + i);
	sb_printf(&out, "\n/* ucas: %s as a table over the box its arguments "
	    "were seen in (every entry its value, computed) */\n", name);
	sb_printf(&out, "static const %s ucas_memo_%s[%llu] = {", int_ctype(vlo,
	    vhi), name, (unsigned long long)total);
	for (x = 0; x < total; x++) {
		sb_puts(&out, x % 12 ? ", " : x ? ",\n\t" : "\n\t");
		c_value_lit(&out, tab[x]);
	}
	sb_puts(&out, "\n};\n");
	if (any_unknown) {
		sb_printf(&out, "static const unsigned char ucas_memok_%s[%llu] = {",
		    name, (unsigned long long)total);
		for (x = 0; x < total; x++)
			sb_printf(&out, "%s%d", x % 24 ? ", " : x ? ",\n\t" : "\n\t",
			    ok[x]);
		sb_puts(&out, "\n};\n");
	}
	sb_printf(&out, "%.*s{\n\tif (", (int)(bf - from), M.u->ftext[0] + from);
	for (k = 0; k < np; k++) {
		const char *pn = sym_str(SM.name[AM.lst[AM.c[fn] + k]]);
		sb_printf(&out, "%s(unsigned long)((long)%s - (%lldL)) <= %lluUL",
		    k ? " && " : "", pn, (long long)lo[k],
		    (unsigned long long)(hi[k] - lo[k]));
	}
	sb_puts(&out, ") {\n\t\tunsigned long ucas_i = 0");
	{
		uint64_t stride = 1;
		for (k = 0; k < np; k++) {
			const char *pn = sym_str(SM.name[AM.lst[AM.c[fn] + k]]);
			sb_printf(&out, " + %lluUL * (unsigned long)((long)%s - (%lldL))",
			    (unsigned long long)stride, pn, (long long)lo[k]);
			stride *= (uint64_t)(hi[k] - lo[k]) + 1;
		}
	}
	sb_puts(&out, ";\n");
	if (any_unknown)
		sb_printf(&out, "\t\tif (ucas_memok_%s[ucas_i])\n\t", name);
	sb_printf(&out, "\t\treturn ucas_memo_%s[ucas_i];\n\t}\n\treturn ucas_orig_%s(",
	    name, name);
	for (k = 0; k < np; k++)
		sb_printf(&out, "%s%s", k ? ", " : "",
		    sym_str(SM.name[AM.lst[AM.c[fn] + k]]));
	sb_puts(&out, ");\n}");
	cd->src = splice(src, from, to, out.p);
	cd->kind = 0;
	cd->proved_all = 1;
	snprintf(cd->what, sizeof cd->what, "tabulate %s: a table of %llu values "
	    "over", name, (unsigned long long)total);
	for (k = 0; k < np; k++) {
		size_t l = strlen(cd->what);
		snprintf(cd->what + l, sizeof cd->what - l, "%s %s in [%lld, %lld]",
		    k ? "," : "", sym_str(SM.name[AM.lst[AM.c[fn] + k]]),
		    (long long)lo[k], (long long)hi[k]);
	}
	if (any_unknown) {
		size_t l = strlen(cd->what);
		snprintf(cd->what + l, sizeof cd->what - l, " (%d computed, the "
		    "others by the function)", nok);
	}
	free(out.p);
	free(hdr.p);
	free(tab);
	free(ok);
	return 1;
}

/* ---- memo: direct-mapped L1 software cache for wide-domain pure functions ---- */

static int
prop_memo(const char *src, int fi, const int64_t *lo, const int64_t *hi,
    struct arch_cand *cd)
{
	uint32_t s = OB.fsym[fi], fn = SM.decl[s], np = AM.d[fn], k,
	    from, to, bf, bt, nt, i;
	uint64_t total = 1;
	const char *name = sym_str(SM.name[s]);
	struct sbuf out = {0}, rts = {0};
	uint32_t rt = CT.base[SM.ty[s]];

	if (np == 0 || np > 2 || tcls(rt) != TC_INT || OB.calls[fi] < 8 ||
	    !cf_span(M.u, fn, &from, &to) ||
	    !cf_tspan(M.u, AM.t0[AM.a[fn]], AM.t0[AM.a[fn]], &bf, &bt))
		return 0;
	/* only propose direct-mapped memo when the domain is too wide for a
	 * flat table (otherwise prop_tabulate already covers it) */
	for (k = 0; k < np; k++) {
		if (hi[k] < lo[k])
			return 0;
		if ((uint64_t)(hi[k] - lo[k]) >= 65536) {
			total = 65537;
			break;
		}
		total *= (uint64_t)(hi[k] - lo[k]) + 1;
		if (total > 65536)
			break;
	}
	if (total <= 65536)
		return 0;
	for (nt = AM.t0[fn]; nt < AM.t0[AM.a[fn]]; nt++)
		if (M.u->tk.kind[nt] == CK_ID && M.u->tk.sym[nt] == SM.name[s])
			break;
	if (nt == AM.t0[AM.a[fn]] || !tok_span(nt, &bt, &i))
		return 0;
	ct_str(&rts, ct_unqual(rt), "");
	sb_puts(&out, "");
	{
		char h[512];
		snprintf(h, sizeof h, "%.*s", (int)(bf - from), M.u->ftext[0] + from);
		if (!strstr(h, "static"))
			sb_puts(&out, "static ");
	}
	sb_printf(&out, "%.*sucas_orig_%s%.*s", (int)(bt - from),
	    M.u->ftext[0] + from, name, (int)(to - i), M.u->ftext[0] + i);
	sb_printf(&out, "\n/* ucas: 256-entry direct-mapped memo cache for %s */\n",
	    name);
	sb_printf(&out, "static struct { unsigned long k0%s; unsigned char ok; "
	    "%s v; } ucas_dmc_%s[256];\n", np == 2 ? ", k1" : "", rts.p, name);
	sb_printf(&out, "%.*s{\n", (int)(bf - from), M.u->ftext[0] + from);
	{
		const char *p0 = sym_str(SM.name[AM.lst[AM.c[fn]]]);
		if (np == 1) {
			sb_printf(&out, "\tunsigned long ucas_k0 = (unsigned long)(long)%s;\n", p0);
			sb_printf(&out, "\tunsigned ucas_h = (unsigned)((ucas_k0 * "
			    "0x9e3779b97f4a7c15UL) >> 56);\n");
			sb_printf(&out, "\tif (ucas_dmc_%s[ucas_h].ok && "
			    "ucas_dmc_%s[ucas_h].k0 == ucas_k0)\n", name, name);
			sb_printf(&out, "\t\treturn ucas_dmc_%s[ucas_h].v;\n", name);
			sb_printf(&out, "\t{\n\t\t%s ucas_r = ucas_orig_%s(%s);\n",
			    rts.p, name, p0);
			sb_printf(&out, "\t\tucas_dmc_%s[ucas_h].k0 = ucas_k0;\n", name);
			sb_printf(&out, "\t\tucas_dmc_%s[ucas_h].v = ucas_r;\n", name);
			sb_printf(&out, "\t\tucas_dmc_%s[ucas_h].ok = 1;\n", name);
			sb_puts(&out, "\t\treturn ucas_r;\n\t}\n}");
		} else {
			const char *p1 = sym_str(SM.name[AM.lst[AM.c[fn] + 1]]);
			sb_printf(&out, "\tunsigned long ucas_k0 = (unsigned long)(long)%s, "
			    "ucas_k1 = (unsigned long)(long)%s;\n", p0, p1);
			sb_printf(&out, "\tunsigned ucas_h = (unsigned)(((ucas_k0 * "
			    "0x9e3779b97f4a7c15UL) ^ (ucas_k1 * 0x517cc1b727220a95UL)) >> 56);\n");
			sb_printf(&out, "\tif (ucas_dmc_%s[ucas_h].ok && "
			    "ucas_dmc_%s[ucas_h].k0 == ucas_k0 && "
			    "ucas_dmc_%s[ucas_h].k1 == ucas_k1)\n", name, name, name);
			sb_printf(&out, "\t\treturn ucas_dmc_%s[ucas_h].v;\n", name);
			sb_printf(&out, "\t{\n\t\t%s ucas_r = ucas_orig_%s(%s, %s);\n",
			    rts.p, name, p0, p1);
			sb_printf(&out, "\t\tucas_dmc_%s[ucas_h].k0 = ucas_k0;\n", name);
			sb_printf(&out, "\t\tucas_dmc_%s[ucas_h].k1 = ucas_k1;\n", name);
			sb_printf(&out, "\t\tucas_dmc_%s[ucas_h].v = ucas_r;\n", name);
			sb_printf(&out, "\t\tucas_dmc_%s[ucas_h].ok = 1;\n", name);
			sb_puts(&out, "\t\treturn ucas_r;\n\t}\n}");
		}
	}
	cd->src = splice(src, from, to, out.p);
	cd->kind = 0;
	cd->proved_all = 1;
	snprintf(cd->what, sizeof cd->what, "memo %s: 256-entry direct-mapped cache",
	    name);
	free(out.p);
	free(rts.p);
	return 1;
}

/* ---- re-encode: an enum's constants ---- */

#define AR_MAXE 64
struct arch_enum {
	uint32_t lb, rb;	/* the tokens { and } */
	int n;
	uint32_t sym[AR_MAXE];	/* the constants (CS_ENUMC) */
	uint32_t tag;		/* the enum's tag, 0 none */
};

/* the enums of the main file, from its tokens */
static int
find_enums(struct arch_enum *e, int max)
{
	uint32_t t, ne = 0;

	for (t = 0; t + 2 < M.u->tk.n && (int)ne < max; t++) {
		uint32_t q, lb, tag = 0;
		struct arch_enum *x = &e[ne];
		size_t l;
		const char *tx;
		if (M.u->tk.file[t] != 0 || M.u->tk.kind[t] != CK_ID)
			continue;
		tx = cf_tok_text(M.u, t, &l);
		if (l != 4 || memcmp(tx, "enum", 4))
			continue;
		lb = t + 1;
		if (M.u->tk.kind[lb] == CK_ID)
			tag = M.u->tk.sym[lb], lb++;
		tx = cf_tok_text(M.u, lb, &l);
		if (l != 1 || tx[0] != '{' || M.u->tk.file[lb] != 0)
			continue;
		x->lb = lb;
		x->tag = tag;
		x->n = 0;
		for (q = lb + 1; q < M.u->tk.n; q++) {
			tx = cf_tok_text(M.u, q, &l);
			if (l == 1 && tx[0] == '}')
				break;
			if (M.u->tk.kind[q] == CK_ID && (q == lb + 1 ||
			    (cf_tok_text(M.u, q - 1, &l)[0] == ',' && l == 1))) {
				uint32_t s;
				for (s = 0; s < SM.n; s++)
					if (SM.kind[s] == CS_ENUMC && SM.name[s] ==
					    M.u->tk.sym[q])
						break;
				if (s == SM.n || x->n == AR_MAXE)
					break;
				x->sym[x->n++] = s;
			}
		}
		if (q >= M.u->tk.n || x->n == 0 || M.u->tk.file[q] != 0)
			continue;
		x->rb = q;
		ne++;
		t = q;
	}
	return (int)ne;
}

/* the enum constant a node is, written as its name: its index in e */
static int
enum_const_of(uint32_t n, const struct arch_enum *e)
{
	uint32_t t;
	int k;

	n = strip_icast(n);
	if (AM.kind[n] != CA_NUM)
		return -1;
	t = AM.t0[n];
	if (M.u->tk.kind[t] != CK_ID || AM.t1[n] != t)
		return -1;
	for (k = 0; k < e->n; k++)
		if (SM.name[e->sym[k]] == M.u->tk.sym[t])
			return k;
	return -1;
}

/* every return of fn returns one of e's constants, by name */
static int
returns_enum(uint32_t fn, const struct arch_enum *e)
{
	uint32_t n;
	int any = 0;

	for (n = 1; n < AM.n; n++)
		if (AM.kind[n] == CA_RETURN && enclosing_fn(n) == fn) {
			if (!AM.a[n] || enum_const_of(AM.a[n], e) < 0)
				return 0;
			any = 1;
		}
	return any;
}

static uint32_t enum_type(const struct arch_enum *e);

/* an expression whose value is one of e's (a constant of it, a value
 * of its type, a call of a function that returns only them) */
static int
enum_valued(uint32_t n, const struct arch_enum *e)
{
	uint32_t et = enum_type(e), cal;

	n = strip_icast(n);
	if (enum_const_of(n, e) >= 0)
		return 1;
	if (et != NOTOK && ct_unqual(AM.ty[n]) == et && AM.kind[n] != CA_CAST)
		return 1;
	if (AM.kind[n] == CA_CALL && (cal = callee_sym(n)) != NOTOK &&
	    SM.decl[cal] && AM.kind[SM.decl[cal]] == CA_FUNC &&
	    returns_enum(SM.decl[cal], e))
		return 1;
	if (AM.kind[n] == CA_COND)
		return enum_valued(AM.b[n], e) && enum_valued(AM.c[n], e);
	return 0;
}

static uint32_t
enum_type(const struct arch_enum *e)
{
	uint32_t t;

	if (!e->tag)
		return NOTOK;
	/* this unit's tag (CT is shared by every unit parsed) */
	for (t = 0; t < SM.n; t++)
		if (SM.kind[t] == CS_TYPEDEF && SM.name[t] == e->tag &&
		    CT.kind[SM.ty[t]] == CT_ENUM)
			return ct_unqual(SM.ty[t]);
	return NOTOK;
}

/* the case labels of switch sw are all e's constants, by name */
static int
cases_named(uint32_t sw, const struct arch_enum *e)
{
	uint32_t n;

	for (n = 1; n < AM.n; n++) {
		uint32_t p = M.par[n], t;
		int k, found = 0;
		if (AM.kind[n] != CA_CASE)
			continue;
		while (p && AM.kind[p] != CA_SWITCH)
			p = M.par[p];
		if (p != sw)
			continue;
		t = AM.t0[n] + 1;
		if (M.u->tk.kind[t] != CK_ID)
			return 0;
		for (k = 0; k < e->n; k++)
			found |= SM.name[e->sym[k]] == M.u->tk.sym[t];
		if (!found)
			return 0;
	}
	return 1;
}

/*
 * The global arrays of the file indexed only by e's values (every use
 * `a[v]` with v one of them), with an initializer of plain elements:
 * they are re-laid out with the enum (a'[new(k)] = a[old(k)]).
 */
#define AR_MAXA 16
static int
enum_arrays(const struct arch_enum *e, uint32_t *arr, int max)
{
	uint32_t g, n;
	int na = 0;

	for (g = 0; g < SM.n && na < max; g++) {
		uint32_t d = SM.decl[g], in, k;
		int ok = 1, used = 0;
		if (SM.kind[g] != CS_GLOBAL || CT.kind[SM.ty[g]] != CT_ARRAY || !d ||
		    AM.kind[d] != CA_DECL || !(in = AM.a[d]) ||
		    AM.kind[in] != CA_INIT || M.u->tk.file[AM.t0[d]] != 0)
			continue;
		for (k = 0; k < AM.b[in]; k++)
			if (AM.d[AM.lst[AM.a[in] + k]])
				ok = 0;
		for (n = 1; n < AM.n && ok; n++) {
			uint32_t p = M.par[n];
			if (AM.kind[n] != CA_ID || (uint32_t)AM.iv[n] != g)
				continue;
			if (AM.kind[p] != CA_INDEX || AM.a[p] != n ||
			    !enum_valued(AM.b[p], e))
				ok = 0;
			used = 1;
		}
		if (ok && used)
			arr[na++] = g;
	}
	return na;
}

/*
 * Every use of e's values is nominal: compared for equality with one
 * another, switched on (with cases named by e's constants), returned
 * from a function that returns only them, stored in or passed to its
 * type, or dropped.  A bijective renaming of the constants then
 * changes nothing the program can observe.
 */
static int
nominal_uses(const struct arch_enum *e, char *why, size_t wn)
{
	uint32_t n, et = enum_type(e), arr[AR_MAXA];
	int narr = enum_arrays(e, arr, AR_MAXA);

	for (n = 1; n < AM.n; n++) {
		uint32_t p, q = n;
		if (!enum_valued(n, e) || (AM.kind[n] == CA_CAST && AM.iv[n] == 1))
			continue;
		/* through implicit casts and ?: arms */
		for (p = M.par[q]; (AM.kind[p] == CA_CAST && AM.iv[p] == 1) ||
		    (AM.kind[p] == CA_COND && AM.a[p] != q && enum_valued(p, e));
		    q = p, p = M.par[p])
			;
		switch (AM.kind[p]) {
		case CA_BIN:
			if ((AM.iv[p] == CO_EQ || AM.iv[p] == CO_NE) &&
			    enum_valued(AM.a[p] == q ? AM.b[p] : AM.a[p], e))
				continue;
			break;
		case CA_SWITCH:
			if (AM.a[p] == q && cases_named(p, e))
				continue;
			break;
		case CA_RETURN:
			if (returns_enum(enclosing_fn(p), e) || (et != NOTOK &&
			    ct_unqual(CT.base[SM.ty[AM.iv[enclosing_fn(p)]]]) == et))
				continue;
			break;
		case CA_ASSIGN:
			if (AM.iv[p] == '=' && AM.b[p] == q && et != NOTOK &&
			    ct_unqual(AM.ty[AM.a[p]]) == et)
				continue;
			if (AM.iv[p] == '=' && AM.a[p] == q)
				continue;
			break;
		case CA_DECL:
			if (et != NOTOK && ct_unqual(SM.ty[AM.iv[p]]) == et)
				continue;
			break;
		case CA_CALL: {
			uint32_t cs = callee_sym(p), k;
			if (cs != NOTOK && SM.decl[cs] && AM.kind[SM.decl[cs]] ==
			    CA_FUNC && et != NOTOK)
				for (k = 0; k < AM.c[p]; k++)
					if (AM.lst[AM.b[p] + k] == q && ct_unqual(SM.ty[
					    AM.lst[AM.c[SM.decl[cs]] + k]]) == et)
						goto fine;
			break;
		}
		case CA_EXPR:
			continue;
		case CA_COMMA:
			if (AM.a[p] == q)
				continue;
			break;
		case CA_INDEX:
			if (AM.b[p] == q && AM.kind[AM.a[p]] == CA_ID) {
				int z;
				for (z = 0; z < narr; z++)
					if (arr[z] == (uint32_t)AM.iv[AM.a[p]])
						goto fine;
			}
			break;
		}
		snprintf(why, wn, "line %u uses a value of the enum as a number "
		    "(%s)", M.u->tk.line[AM.t0[p ? p : n]], AM.kind[p] == CA_BIN ?
		    "an arithmetic or ordering operator, or a comparison with a "
		    "value that is not the enum's" : AM.kind[p] == CA_INDEX ?
		    "an index" : AM.kind[p] == CA_CALL ? "an argument of another "
		    "type" : "a context that sees the number");
		return 0;
fine:
		;
	}
	return 1;
}

static void
char_or_num(struct sbuf *o, int64_t v)
{
	if (v >= 32 && v < 127 && v != '\'' && v != '\\')
		sb_printf(o, "'%c'", (int)v);
	else
		sb_printf(o, "%lld", (long long)v);
}

/* a classifier fn: one integer parameter over [lo, hi], every return
 * one of e's constants */
static int
prop_reencode(const char *src, const struct arch_enum *e, uint32_t s,
    int64_t lo, int64_t hi, int validated, struct arch_cand *cd, char *why,
    size_t wn)
{
	int64_t *val, *nv, x;
	int k, j, nsing = 0, *cnt;
	int64_t *pre;
	struct sbuf b = {0};
	uint32_t from, to, dummy;
	const char *fname = sym_str(SM.name[s]);

	if (hi - lo > 4095)
		return 0;
	val = xcalloc((size_t)e->n, sizeof *val);
	nv = xcalloc((size_t)e->n, sizeof *nv);
	cnt = xcalloc((size_t)e->n, sizeof *cnt);
	pre = xcalloc((size_t)e->n, sizeof *pre);
	for (k = 0; k < e->n; k++)
		val[k] = SM.val[e->sym[k]];
	for (x = lo; x <= hi; x++) {
		int64_t v;
		double cst;
		if (call_direct(s, &x, 1, &v, &cst) != RUN_OK)
			goto no;
		for (k = 0; k < e->n && val[k] != v; k++)
			;
		if (k == e->n)
			goto no;
		if (cnt[k]++ == 0)
			pre[k] = x;
	}
	/* a constant made by exactly one input gets that input's value;
	 * the others keep theirs, or the first free values above */
	for (k = 0; k < e->n; k++) {
		nv[k] = INT64_MIN;
		if (cnt[k] == 1) {
			nv[k] = pre[k];
			nsing++;
		}
	}
	if (nsing == 0)
		goto no;
	{
		int64_t next = hi + 1;
		for (k = 0; k < e->n; k++) {
			int clash = 0;
			if (nv[k] != INT64_MIN)
				continue;
			for (j = 0; j < e->n; j++)
				clash |= j != k && nv[j] == val[k];
			if (!clash) {
				nv[k] = val[k];
				continue;
			}
			for (;; next++) {
				for (j = 0, clash = 0; j < e->n; j++)
					clash |= nv[j] == next;
				if (!clash)
					break;
			}
			nv[k] = next++;
		}
	}
	for (k = 0; k < e->n && nv[k] == val[k]; k++)
		;
	if (k == e->n)
		goto no;
	for (k = 0; k < e->n; k++)
		if (nv[k] < 0 || nv[k] > INT32_MAX)
			goto no;	/* the enum's type stays unsigned int */
	if (!validated && !nominal_uses(e, why, wn))
		goto no;
	if (!tok_span(e->lb, &from, &dummy) || !tok_span(e->rb, &dummy, &to))
		goto no;
	sb_puts(&b, "{ ");
	for (k = 0; k < e->n; k++) {
		sb_printf(&b, "%s%s = ", k ? ", " : "", sym_str(SM.name[e->sym[k]]));
		char_or_num(&b, nv[k]);
	}
	sb_puts(&b, " }");
	{
		/* the enum, and the arrays indexed by it laid out anew */
		struct arch_edit ed[1 + 2 * AR_MAXA];
		uint32_t arr[AR_MAXA];
		int narr = enum_arrays(e, arr, AR_MAXA), ne = 0, z, bad = 0;
		int64_t top = 0;
		ed[ne].from = from;
		ed[ne].to = to;
		ed[ne++].with = strdup(b.p);
		for (k = 0; k < e->n; k++)
			top = nv[k] > top ? nv[k] : top;
		for (z = 0; z < narr && !bad; z++) {
			uint32_t d = SM.decl[arr[z]], in = AM.a[d], t, lbk = 0, rbk = 0,
			    f0, f1, i0, i1;
			struct sbuf it = {0};
			int64_t j;
			for (t = AM.t0[d]; t < AM.t0[in]; t++) {
				size_t l;
				const char *tx = cf_tok_text(M.u, t, &l);
				if (l == 1 && tx[0] == '[' && !lbk)
					lbk = t;
				else if (l == 1 && tx[0] == ']' && lbk && !rbk)
					rbk = t;
			}
			if (!lbk || !rbk || !tok_span(lbk, &dummy, &f0) ||
			    !tok_span(rbk, &f1, &dummy) || !cf_span(M.u, in, &i0, &i1)) {
				bad = 1;
				break;
			}
			{
				char sz[32];
				snprintf(sz, sizeof sz, "%lld", (long long)top + 1);
				ed[ne].from = f0;
				ed[ne].to = f1;
				ed[ne++].with = strdup(sz);
			}
			sb_puts(&it, "{");
			for (j = 0; j <= top; j++) {
				int src_ix = -1;
				for (k = 0; k < e->n; k++)
					if (nv[k] == j && val[k] >= 0 && val[k] < AM.b[in])
						src_ix = (int)val[k];
				sb_puts(&it, j ? ", " : " ");
				if (j % 8 == 7)
					sb_puts(&it, "\n\t");
				if (src_ix >= 0) {
					uint32_t el = AM.lst[AM.a[in] + src_ix], e0, e1;
					if (!cf_span(M.u, el, &e0, &e1)) {
						bad = 1;
						break;
					}
					sb_printf(&it, "%.*s", (int)(e1 - e0), M.u->ftext[0] + e0);
				} else
					sb_puts(&it, "0");
			}
			sb_puts(&it, " }");
			ed[ne].from = i0;
			ed[ne].to = i1;
			ed[ne++].with = it.p;
		}
		cd->src = bad ? NULL : splice_n(src, ed, ne);
		for (z = 0; z < ne; z++)
			free(ed[z].with);
		if (!cd->src)
			goto no;
		if (narr) {
			size_t l = strlen(cd->what);
			(void)l;
		}
		cd->narr = narr;
	}
	cd->kind = 1;
	cd->proved_all = !validated;
	snprintf(cd->what, sizeof cd->what, "re-encode the enum of %s: %d "
	    "constant%s take the code %s makes them from%s", sym_str(SM.name[
	    e->sym[0]]), nsing, nsing == 1 ? "" : "s", fname, cd->narr ?
	    " (the arrays indexed by it laid out anew)" : "");
	free(b.p);
	free(val);
	free(nv);
	free(cnt);
	free(pre);
	return 1;
no:
	free(b.p);
	free(val);
	free(nv);
	free(cnt);
	free(pre);
	return 0;
}

/* ---- stack: a malloc as a buffer of its frame ---- */

static int
prop_stack(const char *src, int k, struct arch_cand *cd)
{
	uint32_t n = OB.site[k], fn = enclosing_fn(n), from, to, bf, bt, j;
	struct arch_edit ed[OB_SITES * 2 + 2];
	int ne = 0, q;
	char buf[200];

	if (!fn || OB.varsize[k] || OB.outlives[k] || OB.resized[k] ||
	    OB.calloc_[k] || OB.multi[k] || OB.size[k] == 0 ||
	    OB.size[k] > 4096 || !cf_span(M.u, n, &from, &to) ||
	    !cf_tspan(M.u, AM.t0[AM.a[fn]], AM.t0[AM.a[fn]], &bf, &bt))
		return 0;
	for (j = 0; j < OB.nfree; j++)
		if (OB.freesite[j] == (uint32_t)k + 1 && OB.freebad[j])
			return 0;
	snprintf(buf, sizeof buf, "\n\tunion { long double ucas_a; void *ucas_p; "
	    "unsigned char ucas_b[%llu]; } ucas_hs%d;",
	    (unsigned long long)OB.size[k], k);
	ed[ne].from = bt;
	ed[ne].to = bt;
	ed[ne++].with = strdup(buf);
	snprintf(buf, sizeof buf, "((void *)ucas_hs%d.ucas_b)", k);
	ed[ne].from = from;
	ed[ne].to = to;
	ed[ne++].with = strdup(buf);
	for (j = 0; j < OB.nfree; j++) {
		uint32_t f0, f1;
		if (OB.freesite[j] != (uint32_t)k + 1)
			continue;
		if (enclosing_fn(OB.freen[j]) != fn ||
		    !cf_span(M.u, OB.freen[j], &f0, &f1))
			goto no;
		ed[ne].from = f0;
		ed[ne].to = f1;
		ed[ne++].with = strdup("(void)0");
	}
	cd->src = splice_n(src, ed, ne);
	if (!cd->src)
		goto no;
	cd->kind = 2;
	cd->proved_all = 0;
	snprintf(cd->what, sizeof cd->what, "stack: the malloc of %llu bytes at "
	    "line %u becomes a buffer of %s (its objects never outlive it)",
	    (unsigned long long)OB.size[k], M.u->tk.line[AM.t0[n]],
	    sym_str(SM.name[AM.iv[fn]]));
	for (q = 0; q < ne; q++)
		free(ed[q].with);
	return 1;
no:
	for (q = 0; q < ne; q++)
		free(ed[q].with);
	return 0;
}

/* ---- resynthesise: a pure function rebuilt by the macro synthesis ---- */

static const struct mc_input *resynth_in;	/* resynth2's inputs, else
						 * integer boxes */

/* the range of an integer type, when it has at most 65536 values */
static int
type_box(uint32_t t, int64_t *lo, int64_t *hi)
{
	unsigned sz = CT.size[t];

	if (tcls(t) != TC_INT || sz > 2)
		return 0;
	if (CT.kind[t] == CT_BOOL) {
		*lo = 0;
		*hi = 1;
	} else if (ct_is_signed(t)) {
		*lo = -(1LL << (sz * 8 - 1));
		*hi = (1LL << (sz * 8 - 1)) - 1;
	} else {
		*lo = 0;
		*hi = (1LL << (sz * 8)) - 1;
	}
	return 1;
}

/*
 * The function fname of src rebuilt as the macro rewrite builds an
 * entry, over its parameters' whole types (so for every input): the
 * new function's text replaces it.  The run's tables are kept aside
 * meanwhile.
 */
static char *
resynth2(const char *src, const char *path, const struct cf_opts *o,
    const struct mc_contract *base, const char *fname, int np,
    char pnames[][64], const int64_t *lo, const int64_t *hi, double *cost,
    double *cost0, double *costn, const char *baseline)
{
	struct mc_contract *cc = xmalloc(sizeof *cc);
	struct cf_macro mr;
	char *res = NULL;
	const char *bl = cf_macro_baseline;
	int k;
	struct mc_p sp = P;
	struct mc_ev se = EV;
	struct mc_va sv = VA;
	struct mc_by sb = BY;
	struct mc_ob *so = xmalloc(sizeof OB);

	memcpy(so, &OB, sizeof OB);
	*cc = *base;
	cc->nent = 1;
	snprintf(cc->ent[0], sizeof cc->ent[0], "%s", fname);
	cc->nin = 0;
	if (resynth_in) {
		/* given inputs (a string) */
		for (k = 0; k < np; k++)
			cc->in[cc->nin++] = resynth_in[k];
	} else
		for (k = 0; k < np; k++) {
			memset(&cc->in[k], 0, sizeof cc->in[k]);
			snprintf(cc->in[k].name, sizeof cc->in[k].name, "%s", pnames[k]);
			cc->in[k].kind = MI_INT;
			cc->in[k].lo = lo[k];
			cc->in[k].hi = hi[k];
			cc->in[k].argv = -1;
			cc->nin++;
		}
	cc->points = 65536;
	memset(&P, 0, sizeof P);
	memset(&EV, 0, sizeof EV);
	memset(&VA, 0, sizeof VA);
	memset(&BY, 0, sizeof BY);
	memset(&OB, 0, sizeof OB);
	cf_macro_baseline = baseline;
	macro_entry(src, path, o, cc, fname, &mr);
	cf_macro_baseline = bl;
	if (mr.ok) {
		res = splice(src, mr.from, mr.to, mr.func);
		*cost = mr.cost1;
		if (cost0)
			*cost0 = mr.cost0;
		if (costn)
			*costn = mr.costn;
	}
	cf_macro_free(&mr, 1);
	reset_tables();
	free(EV.kind);
	free(EV.fd);
	free(EV.name);
	free(EV.v0);
	free(EV.nv);
	free(VA.isb);
	free(VA.iv);
	free(VA.boff);
	free(VA.blen);
	free(BY.p);
	P = sp;
	EV = se;
	VA = sv;
	BY = sb;
	memcpy(&OB, so, sizeof OB);
	free(so);
	free(cc);
	return res;
}

static char *
resynth(const char *src, const char *path, const struct cf_opts *o,
    const struct mc_contract *base, const char *fname, int np,
    char pnames[][64], const int64_t *lo, const int64_t *hi, double *cost)
{
	return resynth2(src, path, o, base, fname, np, pnames, lo, hi, cost,
	    NULL, NULL, NULL);
}

/* the parameters of fn: names and whole-type boxes */
static int
fn_box(uint32_t fn, char pn[][64], int64_t *lo, int64_t *hi)
{
	uint32_t np = AM.d[fn], k;
	uint64_t tot = 1;

	if (np == 0 || np > 3 || tcls(CT.base[SM.ty[AM.iv[fn]]]) != TC_INT)
		return 0;
	for (k = 0; k < np; k++) {
		uint32_t ps = AM.lst[AM.c[fn] + k];
		if (!type_box(SM.ty[ps], &lo[k], &hi[k]))
			return 0;
		tot *= (uint64_t)(hi[k] - lo[k]) + 1;
		snprintf(pn[k], 64, "%s", sym_str(SM.name[ps]));
	}
	return tot <= 65536 ? (int)np : 0;
}

/* ---- hoist: a call that gives the same value all through a loop ---- */

/* the pure library functions: what they return depends on their
 * arguments and the memory they read (C11 7.24, 7.22, 7.4) */
static int
pure_libc(const char *nm)
{
	static const char *const p[] = {"strlen", "strcmp", "strncmp", "memcmp",
	    "strchr", "strrchr", "memchr", "abs", "labs", "atoi", "atol",
	    "isdigit", "isalpha", "isalnum", "isspace", "isupper", "islower",
	    "isxdigit", "isprint", "ispunct", "toupper", "tolower", "sqrt",
	    "fabs", "floor", "ceil", "sqrtf", "fabsf", NULL};
	int k;

	for (k = 0; p[k]; k++)
		if (!strcmp(p[k], nm))
			return 1;
	return 0;
}

static int
prop_hoist(const char *src, int k, struct arch_cand *cd)
{
	uint32_t n = OB.csn[k], cs = callee_sym(n), loop = 0, p, from, to, l0,
	    l1, j;
	const char *nm;
	struct arch_edit ed[3];
	struct sbuf decl = {0}, call = {0};
	int fi, q, ne = 0;

	if (OB.csvaries[k] || !OB.csagain[k] || cs == NOTOK)
		return 0;
	nm = sym_str(SM.name[cs]);
	if (SM.decl[cs] && AM.kind[SM.decl[cs]] == CA_FUNC) {
		for (fi = 0; fi < OB.nfn && OB.fsym[fi] != cs; fi++)
			;
		if (fi == OB.nfn || OB.impure[fi])
			return 0;
	} else if (!pure_libc(nm))
		return 0;
	if (tcls(M.dty[n]) != TC_INT && tcls(M.dty[n]) != TC_PTR &&
	    tcls(M.dty[n]) != TC_DBL)
		return 0;
	/* the outermost loop of its function it does not vary in: the
	 * innermost one here */
	for (p = M.par[n]; p && AM.kind[p] != CA_FUNC; p = M.par[p])
		if (AM.kind[p] == CA_FOR || AM.kind[p] == CA_WHILE ||
		    AM.kind[p] == CA_DO) {
			loop = p;
			break;
		}
	if (!loop || !cf_span(M.u, n, &from, &to) ||
	    !cf_span(M.u, loop, &l0, &l1))
		return 0;
	/* a for loop's first clause may declare what the call reads */
	if (AM.kind[loop] == CA_FOR && AM.a[loop] &&
	    AM.kind[AM.a[loop]] == CA_DECL)
		return 0;
	for (j = AM.t0[n]; j <= AM.t1[n]; j++)
		if (M.u->tk.kind[j] == CK_ID) {
			/* an argument names a local declared inside the loop */
			uint32_t s2;
			for (s2 = 0; s2 < SM.n; s2++)
				if (SM.name[s2] == M.u->tk.sym[j] && SM.kind[s2] ==
				    CS_LOCAL && SM.decl[s2] && M.u->tk.off[AM.t0[
				    SM.decl[s2]]] >= l0 && M.u->tk.off[AM.t0[
				    SM.decl[s2]]] < l1)
					return 0;
		}
	sb_printf(&call, "%.*s", (int)(to - from), M.u->ftext[0] + from);
	{
		char nmv[32];
		snprintf(nmv, sizeof nmv, "ucas_h%d", k);
		ct_str(&decl, M.dty[n], nmv);
	}
	{
		struct sbuf w = {0};
		sb_printf(&w, "{ %s = %s; ", decl.p, call.p);
		ed[ne].from = l0;
		ed[ne].to = l0;
		ed[ne++].with = w.p;
	}
	{
		char t[32];
		snprintf(t, sizeof t, "ucas_h%d", k);
		ed[ne].from = from;
		ed[ne].to = to;
		ed[ne++].with = strdup(t);
	}
	ed[ne].from = l1;
	ed[ne].to = l1;
	ed[ne++].with = strdup(" }");
	cd->src = splice_n(src, ed, ne);
	for (q = 0; q < ne; q++)
		free(ed[q].with);
	if (!cd->src) {
		free(decl.p);
		free(call.p);
		return 0;
	}
	cd->kind = 4;
	cd->proved_all = 0;
	snprintf(cd->what, sizeof cd->what, "hoist %s out of the loop at line "
	    "%u (it returned the same value all through each run of the loop)",
	    call.p, M.u->tk.line[AM.t0[loop]]);
	free(decl.p);
	free(call.p);
	return 1;
}

/* ---- narrow: an integer array to the type its values fit ---- */

/* every use of s is s[i] (it never decays to a pointer or is taken
 * whole), and its declaration declares only it */
static int
indexed_only(uint32_t s)
{
	uint32_t n, d = SM.decl[s];
	int used = 0;

	if (!d || AM.kind[d] != CA_DECL || (AM.kind[M.par[d]] == CA_BLOCK &&
	    AM.iv[M.par[d]] == 1) || M.u->tk.file[AM.t0[d]] != 0)
		return 0;
	for (n = 1; n < AM.n; n++) {
		uint32_t p = M.par[n];
		if (AM.kind[n] != CA_ID || (uint32_t)AM.iv[n] != s)
			continue;
		if (AM.kind[p] != CA_INDEX || AM.a[p] != n)
			return 0;
		used = 1;
	}
	return used;
}

/* the declaration's type words replaced by ty (storage and qualifiers
 * kept): its edit */
static int
retype_decl(uint32_t s, const char *ty, struct arch_edit *ed)
{
	uint32_t d = SM.decl[s], t, nt, f0, f1, dummy;
	struct sbuf w = {0};

	for (nt = AM.t0[d]; nt <= AM.t1[d]; nt++)
		if (M.u->tk.kind[nt] == CK_ID && M.u->tk.sym[nt] == SM.name[s])
			break;
	if (nt > AM.t1[d] || nt == AM.t0[d] || !tok_span(AM.t0[d], &f0, &dummy) ||
	    !tok_span(nt, &f1, &dummy))
		return 0;
	for (t = AM.t0[d]; t < nt; t++) {
		size_t l;
		const char *x = cf_tok_text(M.u, t, &l);
		if ((l == 6 && !memcmp(x, "static", 6)) || (l == 5 &&
		    !memcmp(x, "const", 5)) || (l == 8 && !memcmp(x, "volatile", 8)))
			sb_printf(&w, "%.*s ", (int)l, x);
		else if (M.u->tk.kind[t] != CK_ID)
			return 0;	/* a pointer or something else */
	}
	sb_printf(&w, "%s ", ty);
	ed->from = f0;
	ed->to = f1;
	ed->with = w.p;
	return 1;
}

static int
prop_narrow(const char *src, int k, struct arch_cand *cd)
{
	uint32_t s = OB.asym[k], ty = SM.ty[s], et, ob;
	int64_t lo = OB.amin[k], hi = OB.amax[k];
	const char *nt;
	struct arch_edit ed;
	unsigned nsz;

	if (CT.kind[ty] != CT_ARRAY || CT.count[ty] < 64)
		return 0;
	et = CT.base[ty];
	if (tcls(et) != TC_INT || CT.size[et] < 2 || CT.kind[et] == CT_ENUM ||
	    !indexed_only(s))
		return 0;
	if (SM.kind[s] == CS_GLOBAL) {
		/* statics start as zero; a const table's values are in its
		 * object */
		lo = lo < 0 ? lo : 0;
		hi = hi > 0 ? hi : 0;
		if ((ob = M.gobj[s]) != 0 && is_const_ty(ty)) {
			uint32_t i, es = CT.size[et];
			for (i = 0; i < (uint32_t)CT.count[ty]; i++) {
				uint64_t u = 0;
				int64_t x;
				memcpy(&u, M.heap + M.o[ob].off + i * es, es);
				x = (int64_t)norm(u, et);
				lo = x < lo ? x : lo;
				hi = x > hi ? x : hi;
			}
		} else if (is_const_ty(ty))
			return 0;
	}
	nt = int_ctype(lo, hi);
	nsz = !strcmp(nt, "unsigned char") || !strcmp(nt, "signed char") ? 1 :
	    strstr(nt, "short") ? 2 : 4;
	if (nsz >= CT.size[et])
		return 0;
	if (!retype_decl(s, nt, &ed))
		return 0;
	cd->src = splice(src, ed.from, ed.to, ed.with);
	free(ed.with);
	cd->kind = 5;
	cd->proved_all = 0;
	snprintf(cd->what, sizeof cd->what, "narrow %s (%u-byte elements) to %s: "
	    "its values stay in [%lld, %lld]", sym_str(SM.name[s]), CT.size[et],
	    nt, (long long)lo, (long long)hi);
	return 1;
}

/* ---- pack: an array of small integers in 1, 2 or 4 bits each ---- */

/* the helpers for k bits per element: shifts and masks only */
static void
pack_helpers(struct sbuf *o, int k)
{
	int ls = k == 1 ? 3 : k == 2 ? 2 : 1, lk = k == 1 ? 0 : k == 2 ? 1 : 2;
	unsigned m = (1u << k) - 1, im = (8u / (unsigned)k) - 1;

	sb_printf(o, "#ifndef UCAS_MACRO_PACK%d\n#define UCAS_MACRO_PACK%d\n", k, k);
	sb_printf(o, "static long ucas_pget%d(const unsigned char *b, long i, long lo)"
	    "\n{\n\treturn (long)((b[i >> %d] >> (((int)i & %u) << %d)) & %uu) + lo;"
	    "\n}\n", k, ls, im, lk, m);
	sb_printf(o, "static long ucas_pset%d(unsigned char *b, long i, long lo, "
	    "long v)\n{\n\tint sh = ((int)i & %u) << %d;\n"
	    "\tb[i >> %d] = (unsigned char)((b[i >> %d] & ~(%uu << sh)) | "
	    "((((unsigned)(v - lo)) & %uu) << sh));\n\treturn v;\n}\n#endif\n",
	    k, im, lk, ls, ls, m, m);
}

/* the reads and writes of the array: nested ones rewritten inside */
struct bedit {
	uint32_t from, to, i0, i1, r0, r1;	/* the access, its index, rhs */
	int write;	/* 0 read, 1 =, 2 op=, 3 ++, 4 -- */
	char op[4];
};
static struct bedit BE[512];
static int nbe, be_k;
static int64_t be_lo;
static const char *be_name, *be_src;

static void be_text(struct sbuf *o, uint32_t from, uint32_t to, int skip);

static void
be_get(struct sbuf *o, int k)
{
	sb_printf(o, "ucas_pget%d(%s, (long)(", be_k, be_name);
	be_text(o, BE[k].i0, BE[k].i1, k);
	sb_printf(o, "), %lldL)", (long long)be_lo);
}

static void
be_render(struct sbuf *o, int k)
{
	if (BE[k].write == 0) {
		be_get(o, k);
		return;
	}
	sb_printf(o, "ucas_pset%d(%s, (long)(", be_k, be_name);
	be_text(o, BE[k].i0, BE[k].i1, k);
	sb_printf(o, "), %lldL, ", (long long)be_lo);
	if (BE[k].write == 1) {
		sb_puts(o, "(long)(");
		be_text(o, BE[k].r0, BE[k].r1, k);
		sb_puts(o, ")");
	} else if (BE[k].write == 2) {
		be_get(o, k);
		sb_printf(o, " %s (long)(", BE[k].op);
		be_text(o, BE[k].r0, BE[k].r1, k);
		sb_puts(o, ")");
	} else {
		be_get(o, k);
		sb_puts(o, BE[k].write == 3 ? " + 1" : " - 1");
	}
	sb_puts(o, ")");
}

/* [from, to) of the source, the outermost accesses inside rewritten */
static void
be_text(struct sbuf *o, uint32_t from, uint32_t to, int skip)
{
	uint32_t pos = from;

	while (pos < to) {
		int k, best = -1;
		for (k = 0; k < nbe; k++)
			if (k != skip && BE[k].from >= pos && BE[k].to <= to &&
			    (best < 0 || BE[k].from < BE[best].from ||
			    (BE[k].from == BE[best].from && BE[k].to > BE[best].to)))
				best = k;
		if (best < 0) {
			sb_printf(o, "%.*s", (int)(to - pos), be_src + pos);
			return;
		}
		sb_printf(o, "%.*s", (int)(BE[best].from - pos), be_src + pos);
		be_render(o, best);
		pos = BE[best].to;
	}
}

/* n's subtree has an assignment, an increment or a call */
static int
has_effects(uint32_t n)
{
	uint32_t m, p;

	for (m = 1; m < AM.n; m++) {
		int k = AM.kind[m];
		if (k != CA_ASSIGN && k != CA_CALL && k != CA_POSTINC &&
		    k != CA_POSTDEC && k != CA_PREINC && k != CA_PREDEC)
			continue;
		for (p = m; p && p != n; p = M.par[p])
			;
		if (p == n)
			return 1;
	}
	return 0;
}

static const char *
op_text(int op)
{
	switch (op) {
	case '+': return "+";
	case '-': return "-";
	case '*': return "*";
	case '/': return "/";
	case '%': return "%";
	case '&': return "&";
	case '|': return "|";
	case '^': return "^";
	case CO_SHL: return "<<";
	case CO_SHR: return ">>";
	}
	return NULL;
}

static int
prop_bits(const char *src, int k, struct arch_cand *cd)
{
	uint32_t s = OB.asym[k], ty = SM.ty[s], et, n, d = SM.decl[s], at, a0,
	    dummy, nt, f0, f1;
	struct sbuf o = {0}, w = {0};
	int64_t cnt, lo = OB.amin[k], hi = OB.amax[k];
	int bk;

	if (CT.kind[ty] != CT_ARRAY || (cnt = CT.count[ty]) < 64 ||
	    is_const_ty(ty))
		return 0;
	et = CT.base[ty];
	if (tcls(et) != TC_INT || CT.kind[et] == CT_ENUM || !indexed_only(s) ||
	    AM.a[d])
		return 0;
	/* statics start as zero, so zero must stay their code (no bias) */
	if (SM.kind[s] == CS_GLOBAL) {
		if (lo < 0)
			return 0;
		lo = 0;
	}
	for (bk = 1; bk <= 4 && (uint64_t)(hi - lo) >= (1ULL << bk); bk *= 2)
		;
	if (bk > 4 || bk >= 8 * (int)CT.size[et])
		return 0;
	nbe = 0;
	for (n = 1; n < AM.n; n++) {
		uint32_t p, g, i0, i1, x0, x1;
		if (AM.kind[n] != CA_ID || (uint32_t)AM.iv[n] != s)
			continue;
		p = M.par[n];		/* the CA_INDEX */
		g = M.par[p];
		if (nbe == 512 || !cf_span(M.u, AM.b[p], &i0, &i1))
			return 0;
		BE[nbe].write = 0;
		if (AM.kind[g] == CA_ASSIGN && AM.a[g] == p) {
			if (!cf_span(M.u, g, &x0, &x1) ||
			    !cf_span(M.u, AM.b[g], &BE[nbe].r0, &BE[nbe].r1))
				return 0;
			if (AM.iv[g] == '=')
				BE[nbe].write = 1;
			else {
				const char *ot = op_text((int)AM.iv[g]);
				if (!ot || has_effects(AM.b[p]))
					return 0;
				snprintf(BE[nbe].op, sizeof BE[nbe].op, "%s", ot);
				BE[nbe].write = 2;
			}
		} else if (AM.kind[g] == CA_PREINC || AM.kind[g] == CA_PREDEC ||
		    ((AM.kind[g] == CA_POSTINC || AM.kind[g] == CA_POSTDEC) &&
		    (AM.kind[M.par[g]] == CA_EXPR || (AM.kind[M.par[g]] == CA_FOR &&
		    AM.c[M.par[g]] == g)))) {
			/* ++ (a post one only where its value is not used) */
			if (has_effects(AM.b[p]) || !cf_span(M.u, g, &x0, &x1))
				return 0;
			BE[nbe].write = AM.kind[g] == CA_PREINC ||
			    AM.kind[g] == CA_POSTINC ? 3 : 4;
		} else if (AM.kind[g] == CA_POSTINC || AM.kind[g] == CA_POSTDEC ||
		    AM.kind[g] == CA_ADDR) {
			return 0;
		} else if (!cf_span(M.u, p, &x0, &x1))
			return 0;
		BE[nbe].from = x0;
		BE[nbe].to = x1;
		BE[nbe].i0 = i0;
		BE[nbe].i1 = i1;
		nbe++;
	}
	/* the declaration: unsigned char NAME[bytes], storage kept */
	for (nt = AM.t0[d]; nt <= AM.t1[d]; nt++)
		if (M.u->tk.kind[nt] == CK_ID && M.u->tk.sym[nt] == SM.name[s])
			break;
	if (nt > AM.t1[d] || !cf_span(M.u, d, &f0, &f1) ||
	    !tok_span(AM.t0[d], &a0, &dummy))
		return 0;
	for (at = AM.t0[d]; at < nt; at++) {
		size_t l;
		const char *x = cf_tok_text(M.u, at, &l);
		if ((l == 6 && !memcmp(x, "static", 6)) || (l == 8 &&
		    !memcmp(x, "volatile", 8)))
			sb_printf(&w, "%.*s ", (int)l, x);
	}
	be_k = bk;
	be_lo = lo;
	/* the helpers at file scope: before the declaration, or before
	 * the function it is in */
	{
		uint32_t fn = enclosing_fn(d), h0 = f0, dm;
		long long bytes = (cnt * bk + 7) / 8;
		if (fn && !cf_span(M.u, fn, &h0, &dm))
			return 0;
		be_src = src;
		be_name = sym_str(SM.name[s]);
		sb_puts(&o, "");
		sb_printf(&o, "%.*s", (int)h0, src);
		pack_helpers(&o, bk);
		if (fn)
			be_text(&o, h0, f0, -1);
		sb_printf(&o, "%sunsigned char %s[%lld];", w.p ? w.p : "", be_name,
		    bytes);
		be_text(&o, f1, (uint32_t)strlen(src), -1);
		free(w.p);
		cd->src = o.p;
		cd->kind = 13;
		cd->proved_all = 0;
		snprintf(cd->what, sizeof cd->what, "pack: %s (%lld elements of %u "
		    "bytes, values in [%lld, %lld]) in %d bit%s each, %lld bytes",
		    be_name, (long long)cnt, CT.size[et], (long long)lo,
		    (long long)hi, bk, bk == 1 ? "" : "s", bytes);
	}
	return 1;
}

/* ---- soa: an array of structures as a structure of arrays ---- */

static int
prop_soa(const char *src, uint32_t s, struct arch_cand *cd)
{
	uint32_t ty = SM.ty[s], st, n, d = SM.decl[s], f, from, to;
	struct arch_edit ed[257];
	int ne = 0, z, ok = 1;
	struct sbuf decl = {0};
	const char *name = sym_str(SM.name[s]);

	if (CT.kind[ty] != CT_ARRAY || CT.count[ty] < 2)
		return 0;
	st = ct_unqual(CT.base[ty]);
	if (CT.kind[st] != CT_STRUCT || CT.nf[st] < 2 || !d ||
	    AM.kind[d] != CA_DECL || (AM.kind[M.par[d]] == CA_BLOCK &&
	    AM.iv[M.par[d]] == 1) || M.u->tk.file[AM.t0[d]] != 0 ||
	    !cf_span(M.u, d, &from, &to))
		return 0;
	/* an initializer: an element per struct, each in its own braces */
	if (AM.a[d]) {
		uint32_t in = AM.a[d], k2;
		if (AM.kind[in] != CA_INIT)
			return 0;
		for (k2 = 0; k2 < AM.b[in]; k2++) {
			uint32_t el = AM.lst[AM.a[in] + k2], q2;
			if (AM.kind[el] != CA_INIT || AM.d[el])
				return 0;
			for (q2 = 0; q2 < AM.b[el]; q2++)
				if (AM.d[AM.lst[AM.a[el] + q2]] ||
				    AM.kind[AM.lst[AM.a[el] + q2]] == CA_INIT)
					return 0;
		}
	}
	for (f = 0; f < CT.nf[st]; f++) {
		int c = tcls(CT.fty[CT.fst[st] + f]);
		if (c != TC_INT && c != TC_FLT && c != TC_DBL && c != TC_PTR)
			return 0;
	}
	/* every use: s[i].f */
	for (n = 1; n < AM.n && ok; n++) {
		uint32_t p, q, i0, i1, m0, m1;
		char nm[160];
		if (AM.kind[n] != CA_ID || (uint32_t)AM.iv[n] != s)
			continue;
		p = M.par[n];
		q = M.par[p];
		if (AM.kind[p] != CA_INDEX || AM.a[p] != n || AM.kind[q] !=
		    CA_MEMBER || AM.a[q] != p || ne >= 256 ||
		    !cf_span(M.u, AM.b[p], &i0, &i1) || !cf_span(M.u, q, &m0, &m1)) {
			ok = 0;
			break;
		}
		snprintf(nm, sizeof nm, "ucas_%s_%s[%.*s]", name,
		    sym_str(CT.fname[AM.iv[q]]), (int)(i1 - i0), M.u->ftext[0] + i0);
		ed[ne].from = m0;
		ed[ne].to = m1;
		ed[ne++].with = strdup(nm);
	}
	if (!ok || ne == 0) {
		for (z = 0; z < ne; z++)
			free(ed[z].with);
		return 0;
	}
	for (f = 0; f < CT.nf[st]; f++) {
		char nm[160];
		snprintf(nm, sizeof nm, "ucas_%s_%s", name,
		    sym_str(CT.fname[CT.fst[st] + f]));
		if (SM.stclass[s] == 's' || SM.kind[s] == CS_LOCAL)
			sb_puts(&decl, SM.stclass[s] == 's' ? "static " : "");
		else
			sb_puts(&decl, "static ");
		ct_str(&decl, ct_array(CT.fty[CT.fst[st] + f], CT.count[ty]), nm);
		if (AM.a[d]) {
			/* this field of each element (0 where it has none) */
			uint32_t in = AM.a[d], k2;
			sb_puts(&decl, " = {");
			for (k2 = 0; k2 < AM.b[in]; k2++) {
				uint32_t el = AM.lst[AM.a[in] + k2], e0, e1;
				sb_puts(&decl, k2 ? ", " : " ");
				if (f < AM.b[el] && cf_span(M.u, AM.lst[AM.a[el] + f], &e0,
				    &e1))
					sb_printf(&decl, "%.*s", (int)(e1 - e0),
					    M.u->ftext[0] + e0);
				else
					sb_puts(&decl, "0");
			}
			sb_puts(&decl, " }");
		}
		sb_puts(&decl, f + 1 < CT.nf[st] ? ";\n" : ";");
	}
	ed[ne].from = from;
	ed[ne].to = to;
	ed[ne++].with = decl.p;
	cd->src = splice_n(src, ed, ne);
	for (z = 0; z < ne; z++)
		free(ed[z].with);
	if (!cd->src)
		return 0;
	cd->kind = 6;
	cd->proved_all = 0;
	snprintf(cd->what, sizeof cd->what, "soa: %s (an array of %lld structs "
	    "used field by field) as %u arrays, one per field", name,
	    (long long)CT.count[ty], CT.nf[st]);
	return 1;
}

/* ---- dispatch: a function of one string, rebuilt over the strings it
 * was given, the original outside them ---- */

static const char mc_inbox[] =
    "#ifndef UCAS_MACRO_INBOX\n#define UCAS_MACRO_INBOX\n"
    "static int ucas_m_inbox(const char *s, int lmin, int lmax, int clo, "
    "int chi)\n{\n\tint n = 0;\n\tfor (; s[n]; n++)\n"
    "\t\tif (n >= lmax || (unsigned char)s[n] < clo || "
    "(unsigned char)s[n] > chi)\n\t\t\treturn 0;\n"
    "\treturn n >= lmin;\n}\n#endif\n";

static int
prop_dispatch(const char *src, const char *path, const struct cf_opts *o,
    const struct mc_contract *c, int fi, struct arch_cand *cd)
{
	uint32_t s = OB.fsym[fi], fn = SM.decl[s], from, to, bf, bt, nt, i0, i1,
	    ps, np = AM.d[fn], k;
	const char *name = sym_str(SM.name[s]);
	struct sbuf t1 = {0}, hdr = {0}, guard = {0}, args = {0};
	struct mc_input in, ins[4];
	char syn[96], orig[96], pn[64];
	int sp = OB.spos[fi];
	uint64_t total;
	double cst;
	char *res;
	int lmin = OB.slmin[fi], lmax = OB.slmax[fi], clo = OB.scmin[fi],
	    chi = OB.scmax[fi];

	if (OB.sfn[fi] != 1 || OB.impure[fi] || np < 1 || np > 4 ||
	    !cf_span(M.u, fn, &from, &to) ||
	    !cf_tspan(M.u, AM.t0[AM.a[fn]], AM.t0[AM.a[fn]], &bf, &bt))
		return 0;
	if (chi < clo) {
		clo = 'a';
		chi = 'a';	/* only empty strings */
	}
	memset(&in, 0, sizeof in);
	ps = AM.lst[AM.c[fn] + sp];
	snprintf(pn, sizeof pn, "%s", sym_str(SM.name[ps]));
	snprintf(in.name, sizeof in.name, "%s", pn);
	in.kind = MI_STR;
	in.lo = lmin;
	in.hi = lmax;
	in.clo = clo < 1 ? 1 : clo;
	in.chi = chi;
	in.argv = -1;
	if (lmax > 16 || str_count(&in) < 2)
		return 0;
	/* the other arguments: the ranges they were seen in */
	total = str_count(&in);
	for (k = 0; k < np; k++) {
		const char *an = sym_str(SM.name[AM.lst[AM.c[fn] + k]]);
		sb_printf(&args, "%s%s", k ? ", " : "", an);
		if ((int)k == sp) {
			ins[k] = in;
			continue;
		}
		if (OB.hi[fi][k] < OB.lo[fi][k])
			return 0;
		memset(&ins[k], 0, sizeof ins[k]);
		snprintf(ins[k].name, sizeof ins[k].name, "%s", an);
		ins[k].kind = MI_INT;
		ins[k].lo = OB.lo[fi][k];
		ins[k].hi = OB.hi[fi][k];
		ins[k].argv = -1;
		total *= (uint64_t)(ins[k].hi - ins[k].lo) + 1;
		if (total > (uint64_t)c->points) {
			free(args.p);
			return 0;
		}
		sb_printf(&guard, " && (unsigned long)((long)%s - (%lldL)) <= %lluUL",
		    an, (long long)ins[k].lo, (unsigned long long)(ins[k].hi -
		    ins[k].lo));
	}
	if (total > (uint64_t)c->points) {
		free(args.p);
		free(guard.p);
		return 0;
	}
	for (nt = AM.t0[fn]; nt < AM.t0[AM.a[fn]]; nt++)
		if (M.u->tk.kind[nt] == CK_ID && M.u->tk.sym[nt] == SM.name[s])
			break;
	if (nt == AM.t0[AM.a[fn]] || !tok_span(nt, &i0, &i1))
		return 0;
	snprintf(syn, sizeof syn, "ucas_syn_%s", name);
	snprintf(orig, sizeof orig, "ucas_orig_%s", name);
	if (func_named(syn) != NOTOK)
		return 0;
	/* the original twice, renamed, and the dispatcher under its name */
	sb_printf(&hdr, "%.*s", (int)(bf - from), M.u->ftext[0] + from);
	sb_printf(&t1, "%.*s", (int)from, src);
	sb_puts(&t1, mc_inbox);
	sb_printf(&t1, "%s%.*s%s%.*s\n", strstr(hdr.p, "static") ? "" :
	    "static ", (int)(i0 - from), src + from, orig, (int)(to - i1), src + i1);
	sb_printf(&t1, "%s%.*s%s%.*s\n", strstr(hdr.p, "static") ? "" :
	    "static ", (int)(i0 - from), src + from, syn, (int)(to - i1), src + i1);
	sb_printf(&t1, "%s{\n\tif (ucas_m_inbox(%s, %d, %d, %d, %d)%s)\n"
	    "\t\treturn %s(%s);\n\treturn %s(%s);\n}", hdr.p, pn, lmin, lmax,
	    in.clo, in.chi, guard.p ? guard.p : "", syn, args.p, orig, args.p);
	sb_puts(&t1, src + to);
	resynth_in = ins;
	res = resynth(t1.p, path, o, c, syn, (int)np, NULL, NULL, NULL, &cst);
	resynth_in = NULL;
	free(t1.p);
	free(hdr.p);
	free(guard.p);
	free(args.p);
	if (!res)
		return 0;
	cd->src = res;
	cd->kind = 7;
	cd->proved_all = 1;
	snprintf(cd->what, sizeof cd->what, "dispatch: %s rebuilt over the "
	    "strings of length %d..%d in [%d, %d]%s it was called with (exhaustive "
	    "there), the original for any other", name, lmin, lmax, in.clo,
	    in.chi, np > 1 ? " and the integer ranges" : "");
	return 1;
}

/* ---- struct layout: field types, bit-fields, field order ---- */

/*
 * Each from evidence, each validated and priced: never "reorder because
 * a rule says so" (a language that always packs, as Rust's default
 * layout may, can split fields used together across lines).  The
 * candidates: narrowed field types (bytes), bit-fields for fields of
 * small ranges, the order that packs (only when it shrinks the struct),
 * the hottest fields first, and fields grouped by affinity (how often
 * two are accessed close together on one object: T. M. Chilimbi, B.
 * Davidson, J. R. Larus, "Cache-conscious structure definition", PLDI
 * 1999; R. Hundt, S. Mannarswamy, D. Chakrabarti, "Practical structure
 * layout optimization and advice", CGO 2006).
 */

#define SL_MAXF 32
struct slayout {
	uint32_t st;		/* the struct type */
	uint32_t lb, rb;	/* its body's braces (tokens) */
	int nf;
	uint32_t f[SL_MAXF];	/* field indices, in declared order */
	int slot[SL_MAXF];	/* OB.fld slot, -1 never accessed */
	uint8_t fixed[SL_MAXF];	/* address taken: its type stays */
};

static int
ob_slot(uint32_t f)
{
	uint32_t k;

	for (k = 0; k < OB.nfld; k++)
		if (OB.fld[k] == f)
			return (int)k;
	return -1;
}

/* the body of struct st in the main file: its braces */
static int
struct_body(uint32_t st, uint32_t *lb, uint32_t *rb)
{
	uint32_t t, q;
	size_t l;

	for (t = 0; t + 2 < M.u->tk.n; t++) {
		const char *x = cf_tok_text(M.u, t, &l);
		uint32_t b = t + 1, s2;
		int depth = 0, ok;
		if (M.u->tk.file[t] != 0 || l != 6 || memcmp(x, "struct", 6))
			continue;
		if (M.u->tk.kind[b] == CK_ID) {
			if (!CT.tag[st] || M.u->tk.sym[b] != CT.tag[st])
				continue;
			b++;
		} else if (CT.tag[st])
			continue;
		x = cf_tok_text(M.u, b, &l);
		if (l != 1 || x[0] != '{')
			continue;
		for (q = b; q < M.u->tk.n; q++) {
			x = cf_tok_text(M.u, q, &l);
			if (l == 1 && x[0] == '{')
				depth++;
			else if (l == 1 && x[0] == '}' && --depth == 0)
				break;
			if (depth > 1)
				return 0;	/* a struct defined inside */
		}
		if (q >= M.u->tk.n)
			return 0;
		ok = 1;
		if (!CT.tag[st]) {
			/* typedef struct { ... } NAME: NAME's type is st */
			ok = 0;
			if (M.u->tk.kind[q + 1] == CK_ID)
				for (s2 = 0; s2 < SM.n; s2++)
					if (SM.kind[s2] == CS_TYPEDEF && SM.name[s2] ==
					    M.u->tk.sym[q + 1] && ct_unqual(SM.ty[s2]) == st)
						ok = 1;
		}
		if (!ok)
			continue;
		*lb = b;
		*rb = q;
		return 1;
	}
	return 0;
}

static int
slayout_get(uint32_t st, struct slayout *L)
{
	uint32_t k, n;

	memset(L, 0, sizeof *L);
	L->st = st;
	if (CT.kind[st] != CT_STRUCT || CT.nf[st] < 2 || CT.nf[st] > SL_MAXF ||
	    !struct_body(st, &L->lb, &L->rb))
		return 0;
	L->nf = (int)CT.nf[st];
	for (k = 0; k < CT.nf[st]; k++) {
		uint32_t f = CT.fst[st] + k, ft = CT.fty[f];
		struct sbuf t = {0};
		L->f[k] = f;
		L->slot[k] = ob_slot(f);
		/* a type that cannot be written back (an anonymous struct) */
		if ((CT.kind[ft] == CT_STRUCT || CT.kind[ft] == CT_UNION) &&
		    !CT.tag[ft]) {
			free(t.p);
			return 0;
		}
		free(t.p);
	}
	for (n = 1; n < AM.n; n++) {
		uint32_t a;
		if (AM.kind[n] != CA_ADDR)
			continue;
		a = strip_icast(AM.a[n]);
		if (AM.kind[a] == CA_MEMBER || AM.kind[a] == CA_ARROW)
			for (k = 0; k < (uint32_t)L->nf; k++)
				if (L->f[k] == (uint32_t)AM.iv[a])
					L->fixed[k] = 1;
	}
	return 1;
}

/* the positional initializers of st (with every element a struct's
 * own braces): their edits for the order ord (old index of each new
 * position) */
static int
reorder_inits(const struct slayout *L, const int *ord, struct arch_edit *ed,
    int *ne, int max)
{
	uint32_t n, k;

	for (n = 1; n < AM.n; n++) {
		uint32_t ty = AM.ty[n], i0, i1;
		struct sbuf b = {0};
		if (AM.kind[n] != CA_INIT)
			continue;
		if (CT.kind[ty] == CT_ARRAY && ct_unqual(CT.base[ty]) == L->st) {
			/* elements of an array of st: each its own braces */
			for (k = 0; k < AM.b[n]; k++)
				if (AM.kind[AM.lst[AM.a[n] + k]] != CA_INIT)
					return 0;
			continue;
		}
		if (ct_unqual(ty) != L->st)
			continue;
		if (*ne >= max || !cf_span(M.u, n, &i0, &i1))
			return 0;
		sb_puts(&b, "{ ");
		for (k = 0; k < (uint32_t)L->nf; k++) {
			int o = ord[k];
			if (k)
				sb_puts(&b, ", ");
			if ((uint32_t)o < AM.b[n]) {
				uint32_t el = AM.lst[AM.a[n] + o], e0, e1;
				if (AM.d[el] || !cf_span(M.u, el, &e0, &e1)) {
					free(b.p);
					return 0;
				}
				sb_printf(&b, "%.*s", (int)(e1 - e0), M.u->ftext[0] + e0);
			} else
				sb_puts(&b, "0");
		}
		sb_puts(&b, " }");
		ed[*ne].from = i0;
		ed[*ne].to = i1;
		ed[(*ne)++].with = b.p;
	}
	return 1;
}

static uint32_t
basic_of(const char *nm)
{
	if (!strcmp(nm, "unsigned char"))
		return ct_basic(CT_UCHAR);
	if (!strcmp(nm, "signed char"))
		return ct_basic(CT_SCHAR);
	if (!strcmp(nm, "unsigned short"))
		return ct_basic(CT_USHORT);
	if (!strcmp(nm, "short"))
		return ct_basic(CT_SHORT);
	if (!strcmp(nm, "int"))
		return ct_basic(CT_INT);
	return ct_basic(CT_LONG);
}

/* the range of field k's values: what was stored, and 0 (statics and
 * calloc start there) */
static int
field_range(const struct slayout *L, int k, int64_t *lo, int64_t *hi)
{
	int sl = L->slot[k];
	uint32_t ft = CT.fty[L->f[k]];

	if (L->fixed[k] || tcls(ft) != TC_INT || CT.kind[ft] == CT_ENUM ||
	    sl < 0 || OB.fnonint[sl])
		return 0;
	*lo = OB.fset[sl] ? (OB.fmin[sl] < 0 ? OB.fmin[sl] : 0) : 0;
	*hi = OB.fset[sl] ? (OB.fmax[sl] > 0 ? OB.fmax[sl] : 0) : 0;
	return 1;
}

static int
bits_needed(int64_t lo, int64_t hi, int *sgn)
{
	int w;

	*sgn = lo < 0;
	for (w = 1; w < 32; w++)
		if (*sgn ? (lo >= -(1LL << (w - 1)) && hi < (1LL << (w - 1))) :
		    (uint64_t)hi < (1ULL << w))
			return w;
	return 32;
}

/*
 * One layout: types[k] for field k (0: as it is), bits[k] (0: no
 * bit-field), the order ord; the struct's body rewritten and, when the
 * order changes, every positional initializer of it.
 */
static char *
slayout_apply(const char *src, const struct slayout *L, const uint32_t *types,
    const int *bits, const int *ord)
{
	struct arch_edit ed[260];
	int ne = 0, k, z, moved = 0;
	uint32_t from, to, dummy;
	struct sbuf b = {0};
	char *res;

	if (!tok_span(L->lb, &from, &dummy) || !tok_span(L->rb, &dummy, &to))
		return NULL;
	sb_puts(&b, "{\n");
	for (k = 0; k < L->nf; k++) {
		int o = ord[k];
		uint32_t f = L->f[o], ty = types[o] ? types[o] : CT.fty[f];
		int w = bits[o] ? bits[o] : CT.fbits[f];
		moved |= o != k;
		sb_puts(&b, "\t");
		if (bits[o]) {
			/* the unit: unsigned or int, as wide as the field was */
			ty = ct_basic(ct_is_signed(ty) ? CT_INT : CT_UINT);
		}
		ct_str(&b, ty, sym_str(CT.fname[f]));
		if (w)
			sb_printf(&b, " : %d", w);
		sb_puts(&b, ";\n");
	}
	sb_puts(&b, "}");
	ed[ne].from = from;
	ed[ne].to = to;
	ed[ne++].with = b.p;
	if (moved && !reorder_inits(L, ord, ed, &ne, 260)) {
		for (z = 0; z < ne; z++)
			free(ed[z].with);
		return NULL;
	}
	res = splice_n(src, ed, ne);
	for (z = 0; z < ne; z++)
		free(ed[z].with);
	return res;
}

static const char *
struct_name(uint32_t st)
{
	static char b[80];

	snprintf(b, sizeof b, "struct %s", CT.tag[st] ? sym_str(CT.tag[st]) :
	    "(typedef)");
	return b;
}

/*
 * The heap form: every object of the struct came from malloc or calloc
 * at sites whose objects held only it (none resized); each such call
 * becomes ucas_split_alloc_TAG, which allocates the hot block (its size
 * as the program computes it, with the smaller struct) and a parallel
 * cold block and links them; the frees of those objects become
 * ucas_split_free_TAG.
 */
static int
prop_split_heap(const char *src, uint32_t st, const struct slayout *L,
    const long *acc, long top, uint64_t sites, struct arch_cand *cd, int div)
{
	uint32_t n, from, to, dummy, kw, j, lb0;
	int k, cold[SL_MAXF], ncold = 0, nhot = 0, ne = 0, z, q;
	unsigned csize = 0;
	struct arch_edit ed[512];
	struct sbuf cb = {0}, b = {0};
	const char *tag = sym_str(CT.tag[st]);

	for (k = 0; k < L->nf; k++) {
		cold[k] = acc[k] * div < top;
		if (cold[k])
			ncold++, csize += CT.size[CT.fty[L->f[k]]];
		else
			nhot++;
	}
	if (!ncold || !nhot || csize < 16)
		return 0;
	for (n = 1; n < AM.n; n++) {
		if ((AM.kind[n] == CA_ASSIGN || AM.kind[n] == CA_COMPOUND) &&
		    ct_unqual(AM.ty[n]) == st)
			return 0;
		if (AM.kind[n] == CA_DECL && ct_unqual(SM.ty[AM.iv[n]]) == st)
			return 0;
	}
	/* the sites: malloc or calloc, never resized, their objects freed
	 * only by frees that free nothing else */
	for (q = 0; q < (int)OB.nsite; q++) {
		uint32_t cs;
		const char *cn;
		if (!(sites >> q & 1))
			continue;
		if (OB.resized[q])
			return 0;
		cs = callee_sym(OB.site[q]);
		cn = cs != NOTOK ? sym_str(SM.name[cs]) : "";
		if (strcmp(cn, "malloc") && strcmp(cn, "calloc"))
			return 0;
	}
	for (j = 0; j < OB.nfree; j++) {
		uint32_t fs = OB.freesite[j];
		if (!fs || !(sites >> (fs - 1) & 1))
			continue;
		if (OB.freebad[j])
			return 0;
	}
	/* the struct's statement, as for the array form */
	kw = L->lb;
	while (kw > 0) {
		size_t l;
		const char *x = cf_tok_text(M.u, kw - 1, &l);
		if (M.u->tk.kind[kw - 1] == CK_ID && ((l == 6 && (!memcmp(x,
		    "struct", 6) || !memcmp(x, "static", 6))) || (l == 7 &&
		    !memcmp(x, "typedef", 7)) || M.u->tk.sym[kw - 1] == CT.tag[st]))
			kw--;
		else
			break;
	}
	if (!tok_span(kw, &from, &dummy) || !tok_span(L->lb, &lb0, &dummy) ||
	    !tok_span(L->rb, &dummy, &to))
		return 0;
	sb_printf(&cb, "struct ucas_cold_%s {\n", tag);
	for (k = 0; k < L->nf; k++)
		if (cold[k]) {
			sb_puts(&cb, "\t");
			ct_str(&cb, CT.fty[L->f[k]], sym_str(CT.fname[L->f[k]]));
			sb_puts(&cb, ";\n");
		}
	/* a pool's link and mark: the cold parts of single objects come
	 * from chunks, away from the hot ones, and go back to a free list */
	sb_printf(&cb, "\tstruct ucas_cold_%s *ucas_next;\n\tunsigned char "
	    "ucas_pool;\n};\n", tag);
	ed[ne].from = from;
	ed[ne].to = from;
	ed[ne++].with = cb.p;
	sb_puts(&b, "{\n");
	for (k = 0; k < L->nf; k++)
		if (!cold[k]) {
			sb_puts(&b, "\t");
			ct_str(&b, CT.fty[L->f[k]], sym_str(CT.fname[L->f[k]]));
			sb_puts(&b, ";\n");
		}
	sb_printf(&b, "\tstruct ucas_cold_%s *ucas_cold;\n};\n", tag);
	sb_printf(&b, "static struct ucas_cold_%s *ucas_pool_%s, *ucas_freel_%s, "
	    "ucas_zero_%s;\nstatic unsigned long ucas_left_%s;\n", tag, tag, tag,
	    tag, tag);
	sb_printf(&b, "static void *ucas_split_alloc_%s(unsigned long n, int zero)"
	    "\n{\n\tunsigned long k = n / sizeof(struct %s), i;\n"
	    "\tstruct %s *h = zero ? calloc(k ? k : 1, sizeof(struct %s)) : "
	    "malloc(n);\n\tstruct ucas_cold_%s *c;\n", tag, tag, tag, tag, tag);
	sb_printf(&b, "\tif (k == 1) {\n\t\tif (ucas_freel_%s) {\n"
	    "\t\t\tc = ucas_freel_%s;\n\t\t\tucas_freel_%s = c->ucas_next;\n"
	    "\t\t} else {\n\t\t\tif (!ucas_left_%s) {\n"
	    "\t\t\t\tucas_pool_%s = malloc(256 * sizeof *c);\n"
	    "\t\t\t\tucas_left_%s = 256;\n\t\t\t}\n"
	    "\t\t\tc = ucas_pool_%s++;\n\t\t\tucas_left_%s--;\n\t\t}\n"
	    "\t\tif (zero)\n\t\t\t*c = ucas_zero_%s;\n\t\tc->ucas_pool = 1;\n"
	    "\t} else {\n\t\tc = zero ? calloc(k ? k : 1, sizeof *c) : "
	    "malloc((k ? k : 1) * sizeof *c);\n\t\tfor (i = 0; i < k; i++)\n"
	    "\t\t\tc[i].ucas_pool = 0;\n\t}\n"
	    "\tfor (i = 0; i < k; i++)\n\t\th[i].ucas_cold = &c[i];\n"
	    "\treturn h;\n}\n", tag, tag, tag, tag, tag, tag, tag, tag, tag);
	sb_printf(&b, "static void ucas_split_free_%s(void *p)\n{\n"
	    "\tif (p) {\n\t\tstruct ucas_cold_%s *c = ((struct %s *)p)->"
	    "ucas_cold;\n\t\tif (c->ucas_pool) {\n\t\t\tc->ucas_next = "
	    "ucas_freel_%s;\n\t\t\tucas_freel_%s = c;\n\t\t} else\n"
	    "\t\t\tfree(c);\n\t\tfree(p);\n\t}\n}", tag, tag, tag, tag,
	    tag);
	ed[ne].from = lb0;
	ed[ne].to = to + 1;	/* the ';' after the body goes with it */
	{
		/* the body's ';' is the next token */
		size_t l;
		const char *x = cf_tok_text(M.u, L->rb + 1, &l);
		if (l != 1 || x[0] != ';') {
			free(b.p);
			goto no;
		}
		(void)tok_span(L->rb + 1, &dummy, &ed[ne].to);
	}
	ed[ne++].with = b.p;
	/* the allocations */
	for (q = 0; q < (int)OB.nsite; q++) {
		uint32_t cn = OB.site[q], c0, c1, a0, a1, b0, b1;
		uint32_t cs = callee_sym(cn);
		struct sbuf w = {0};
		if (!(sites >> q & 1))
			continue;
		if (!cf_span(M.u, cn, &c0, &c1) || AM.c[cn] < 1 ||
		    !cf_span(M.u, AM.lst[AM.b[cn]], &a0, &a1))
			goto no;
		if (!strcmp(sym_str(SM.name[cs]), "calloc")) {
			if (AM.c[cn] < 2 || !cf_span(M.u, AM.lst[AM.b[cn] + 1], &b0, &b1))
				goto no;
			sb_printf(&w, "ucas_split_alloc_%s((unsigned long)(%.*s) * "
			    "(unsigned long)(%.*s), 1)", tag, (int)(a1 - a0), src + a0,
			    (int)(b1 - b0), src + b0);
		} else
			sb_printf(&w, "ucas_split_alloc_%s((unsigned long)(%.*s), 0)",
			    tag, (int)(a1 - a0), src + a0);
		ed[ne].from = c0;
		ed[ne].to = c1;
		ed[ne++].with = w.p;
	}
	/* the frees of their objects */
	for (j = 0; j < OB.nfree && ne < 500; j++) {
		uint32_t fs = OB.freesite[j], f0, f1, a0, a1, fn = OB.freen[j];
		struct sbuf w = {0};
		if (!fs || !(sites >> (fs - 1) & 1))
			continue;
		if (!cf_span(M.u, fn, &f0, &f1) || AM.c[fn] < 1 ||
		    !cf_span(M.u, AM.lst[AM.b[fn]], &a0, &a1))
			goto no;
		sb_printf(&w, "ucas_split_free_%s(%.*s)", tag, (int)(a1 - a0),
		    src + a0);
		ed[ne].from = f0;
		ed[ne].to = f1;
		ed[ne++].with = w.p;
	}
	for (n = 1; n < AM.n && ne < 510; n++) {
		uint32_t fx;
		if (AM.kind[n] != CA_MEMBER && AM.kind[n] != CA_ARROW)
			continue;
		for (k = 0; k < L->nf && L->f[k] != (uint32_t)AM.iv[n]; k++)
			;
		if (k == L->nf || !cold[k])
			continue;
		if (!tok_span(AM.t1[n], &fx, &dummy))
			goto no;
		ed[ne].from = fx;
		ed[ne].to = fx;
		ed[ne++].with = strdup("ucas_cold->");
	}
	if (ne >= 510)
		goto no;
	cd->src = splice_n(src, ed, ne);
	for (z = 0; z < ne; z++)
		free(ed[z].with);
	if (!cd->src)
		return 0;
	cd->kind = 14;
	cd->narr = ncold;
	snprintf(cd->what, sizeof cd->what, "split %s: %d cold field%s (%u bytes, "
	    "accessed under 1/%d as often as the hottest) behind a pointer, "
	    "allocated with each malloc of it", struct_name(st), ncold,
	    ncold == 1 ? "" : "s", csize, div);
	return 1;
no:
	for (z = 0; z < ne; z++)
		free(ed[z].with);
	return 0;
}

/*
 * Hot/cold splitting (structure splitting: Chilimbi, Davidson, Larus,
 * PLDI 1999; Hundt et al., CGO 2006): the fields accessed less than a
 * tenth as often as the hottest go to a struct of their own behind a
 * pointer, so the hot ones share fewer lines.  Only when every object
 * of the struct is an element of one global array (as the runs saw):
 * the cold parts are then a parallel array, the pointers set at the
 * start of main.
 */
static int
prop_split(const char *src, uint32_t st, struct arch_cand *cd, int div)
{
	struct slayout L;
	uint32_t arr = 0, n, d, f0, f1, dummy, from, to, t, kw, mfn, mb0, mb1;
	long acc[SL_MAXF], top = 0;
	int k, cold[SL_MAXF], ncold = 0, nhot = 0;
	unsigned csize = 0;
	struct arch_edit ed[512];
	int ne = 0, z;
	struct sbuf b = {0}, cb = {0};
	const char *tag, *an;
	int64_t cnt;

	uint64_t sites = 0;

	if (!slayout_get(st, &L) || !CT.tag[st])
		return 0;
	tag = sym_str(CT.tag[st]);
	for (k = 0; k < L.nf; k++) {
		int sl = L.slot[k];
		acc[k] = sl >= 0 ? OB.facc[sl] : 0;
		top = acc[k] > top ? acc[k] : top;
		if (sl >= 0) {
			if (OB.fmixed[sl] || (arr && OB.fobj[sl] && OB.fobj[sl] != arr))
				return 0;
			if (OB.fobj[sl])
				arr = OB.fobj[sl];
			sites |= OB.fsites[sl];
		}
		if (CT.fbits[L.f[k]])
			return 0;
	}
	if (top == 0 || (arr && sites) || (!arr && !sites))
		return 0;
	if (sites)
		return prop_split_heap(src, st, &L, acc, top, sites, cd, div);
	if (!D.ismain)
		return 0;
	arr--;
	if (CT.kind[SM.ty[arr]] != CT_ARRAY || ct_unqual(CT.base[SM.ty[arr]]) !=
	    st || (cnt = CT.count[SM.ty[arr]]) < 2)
		return 0;
	for (k = 0; k < L.nf; k++) {
		cold[k] = acc[k] * div < top;
		if (cold[k]) {
			ncold++;
			csize += CT.size[CT.fty[L.f[k]]];
		} else
			nhot++;
	}
	if (!ncold || !nhot || csize < 16)
		return 0;
	/* no copies of the struct, no struct values passed */
	for (n = 1; n < AM.n; n++) {
		if ((AM.kind[n] == CA_ASSIGN || AM.kind[n] == CA_COMPOUND) &&
		    ct_unqual(AM.ty[n]) == st)
			return 0;
		if (AM.kind[n] == CA_DECL && ct_unqual(SM.ty[AM.iv[n]]) == st)
			return 0;
	}
	d = SM.decl[arr];
	if (!d || AM.kind[d] != CA_DECL || AM.a[d] || !cf_span(M.u, d, &f0, &f1))
		return 0;
	/* the struct's statement: where the cold struct goes before it */
	kw = L.lb;
	while (kw > 0) {
		size_t l;
		const char *x = cf_tok_text(M.u, kw - 1, &l);
		if (M.u->tk.kind[kw - 1] == CK_ID && ((l == 6 && (!memcmp(x,
		    "struct", 6) || !memcmp(x, "static", 6))) || (l == 7 &&
		    !memcmp(x, "typedef", 7)) || M.u->tk.sym[kw - 1] == CT.tag[st]))
			kw--;
		else
			break;
	}
	if (!tok_span(kw, &from, &dummy) || !tok_span(L.lb, &dummy, &dummy) ||
	    !tok_span(L.rb, &dummy, &to))
		return 0;
	/* main's body: where the pointers are set */
	{
		uint32_t ms = func_named("main");
		if (ms == NOTOK || !(mfn = SM.decl[ms]) ||
		    !cf_tspan(M.u, AM.t0[AM.a[mfn]], AM.t0[AM.a[mfn]], &mb0, &mb1))
			return 0;
	}
	an = sym_str(SM.name[arr]);
	sb_printf(&cb, "struct ucas_cold_%s {\n", tag);
	for (k = 0; k < L.nf; k++)
		if (cold[k]) {
			sb_puts(&cb, "\t");
			ct_str(&cb, CT.fty[L.f[k]], sym_str(CT.fname[L.f[k]]));
			sb_puts(&cb, ";\n");
		}
	sb_puts(&cb, "};\n");
	ed[ne].from = from;
	ed[ne].to = from;
	ed[ne++].with = cb.p;
	{
		uint32_t lb0;
		(void)tok_span(L.lb, &lb0, &dummy);
		sb_puts(&b, "{\n");
		for (k = 0; k < L.nf; k++)
			if (!cold[k]) {
				sb_puts(&b, "\t");
				ct_str(&b, CT.fty[L.f[k]], sym_str(CT.fname[L.f[k]]));
				sb_puts(&b, ";\n");
			}
		sb_printf(&b, "\tstruct ucas_cold_%s *ucas_cold;\n}", tag);
		ed[ne].from = lb0;
		ed[ne].to = to;
		ed[ne++].with = b.p;
	}
	{
		struct sbuf a2 = {0};
		sb_printf(&a2, "\nstatic struct ucas_cold_%s ucas_cold_%s[%lld];", tag,
		    an, (long long)cnt);
		ed[ne].from = f1;
		ed[ne].to = f1;
		ed[ne++].with = a2.p;
	}
	{
		struct sbuf a3 = {0};
		sb_printf(&a3, "\n\t{\n\t\tlong ucas_k;\n\t\tfor (ucas_k = 0; "
		    "ucas_k < %lld; ucas_k++)\n\t\t\t%s[ucas_k].ucas_cold = "
		    "&ucas_cold_%s[ucas_k];\n\t}", (long long)cnt, an, an);
		ed[ne].from = mb1;
		ed[ne].to = mb1;
		ed[ne++].with = a3.p;
	}
	/* every access to a cold field goes through the pointer */
	for (n = 1; n < AM.n && ne < 510; n++) {
		uint32_t fx;
		if (AM.kind[n] != CA_MEMBER && AM.kind[n] != CA_ARROW)
			continue;
		for (k = 0; k < L.nf && L.f[k] != (uint32_t)AM.iv[n]; k++)
			;
		if (k == L.nf || !cold[k])
			continue;
		t = AM.t1[n];
		if (!tok_span(t, &fx, &dummy))
			goto no;
		ed[ne].from = fx;
		ed[ne].to = fx;
		ed[ne++].with = strdup("ucas_cold->");
	}
	if (ne >= 510)
		goto no;
	cd->src = splice_n(src, ed, ne);
	for (z = 0; z < ne; z++)
		free(ed[z].with);
	if (!cd->src)
		return 0;
	cd->kind = 14;
	snprintf(cd->what, sizeof cd->what, "split %s: %d cold field%s (%u bytes, "
	    "accessed under 1/%d as often as the hottest) behind a pointer, "
	    "their storage a parallel array of %s", struct_name(st), ncold,
	    ncold == 1 ? "" : "s", csize, div, an);
	cd->narr = ncold;
	return 1;
no:
	for (z = 0; z < ne; z++)
		free(ed[z].with);
	return 0;
}

/* the candidates for struct st: up to 5 */
static int
prop_struct(const char *src, uint32_t st, struct arch_cand *cd, int max)
{
	struct slayout L;
	uint32_t types[SL_MAXF];
	int bits[SL_MAXF], ord[SL_MAXF], k, j, n = 0, any;
	long acc[SL_MAXF];

	if (!slayout_get(st, &L))
		return 0;
	for (k = 0, any = 0; k < L.nf; k++) {
		acc[k] = L.slot[k] >= 0 ? OB.facc[L.slot[k]] : 0;
		any |= acc[k] > 0;
	}
	if (!any)
		return 0;
	for (k = 0; k < L.nf; k++)
		ord[k] = k;
	/* narrow: each integer field to the bytes its values need */
	memset(types, 0, sizeof types);
	memset(bits, 0, sizeof bits);
	{
		struct sbuf w = {0};
		for (k = 0, any = 0; k < L.nf; k++) {
			int64_t lo, hi;
			const char *nt;
			uint32_t ft = CT.fty[L.f[k]];
			if (CT.fbits[L.f[k]] || !field_range(&L, k, &lo, &hi))
				continue;
			nt = int_ctype(lo, hi);
			if (CT.size[basic_of(nt)] >= CT.size[ft])
				continue;
			types[k] = basic_of(nt);
			sb_printf(&w, "%s%s %s in [%lld, %lld]", any ? ", " : "", nt,
			    sym_str(CT.fname[L.f[k]]), (long long)lo, (long long)hi);
			any = 1;
		}
		if (any && n < max && (cd[n].src = slayout_apply(src, &L, types, bits,
		    ord)) != NULL) {
			cd[n].kind = 8;
			snprintf(cd[n].what, sizeof cd[n].what, "narrow the fields of %s: "
			    "%s", struct_name(st), w.p);
			n++;
		}
		free(w.p);
	}
	/* bit-fields: the fields of small ranges, by the bits they need,
	 * next to one another (after the others, hottest first) */
	memset(types, 0, sizeof types);
	{
		struct sbuf w = {0};
		int nb = 0, o = 0;
		for (k = 0; k < L.nf; k++) {
			int64_t lo, hi;
			int sg, b;
			uint32_t ft = CT.fty[L.f[k]];
			if (CT.fbits[L.f[k]] || !field_range(&L, k, &lo, &hi))
				continue;
			b = bits_needed(lo, hi, &sg);
			if (b > 16 || b >= 8 * (int)CT.size[ft] || (b % 8 == 0 &&
			    b < 8 * (int)CT.size[ft] && 0))
				continue;
			bits[k] = b;
			types[k] = sg ? ct_basic(CT_INT) : ct_basic(CT_UINT);
			sb_printf(&w, "%s%s:%d", nb ? ", " : "",
			    sym_str(CT.fname[L.f[k]]), b);
			nb++;
		}
		if (nb >= 2) {
			for (k = 0; k < L.nf; k++)
				if (!bits[k])
					ord[o++] = k;
			for (k = 0; k < L.nf; k++)
				if (bits[k])
					ord[o++] = k;
			if (n < max && (cd[n].src = slayout_apply(src, &L, types, bits,
			    ord)) != NULL) {
				cd[n].kind = 9;
				snprintf(cd[n].what, sizeof cd[n].what, "bit-fields in %s: "
				    "%s (their ranges as seen)", struct_name(st), w.p);
				n++;
			}
		}
		free(w.p);
		memset(bits, 0, sizeof bits);
		memset(types, 0, sizeof types);
	}
	/* pack: by alignment, when it makes the struct smaller */
	{
		uint32_t sz = 0, al = 1, a2;
		int c;
		for (k = 0; k < L.nf; k++)
			ord[k] = k;
		for (k = 1; k < L.nf; k++)	/* a stable sort, largest first */
			for (j = k; j > 0 && CT.align[CT.fty[L.f[ord[j - 1]]]] <
			    CT.align[CT.fty[L.f[ord[j]]]]; j--)
				c = ord[j], ord[j] = ord[j - 1], ord[j - 1] = c;
		for (k = 0; k < L.nf; k++) {
			uint32_t ft = CT.fty[L.f[ord[k]]];
			a2 = CT.align[ft] ? CT.align[ft] : 1;
			sz = (sz + a2 - 1) / a2 * a2 + CT.size[ft];
			al = a2 > al ? a2 : al;
		}
		sz = (sz + al - 1) / al * al;
		for (k = 0; k < L.nf && !CT.fbits[L.f[k]]; k++)
			;
		if (k == L.nf && sz < CT.size[st] && n < max &&
		    (cd[n].src = slayout_apply(src, &L, types, bits, ord)) != NULL) {
			cd[n].kind = 10;
			snprintf(cd[n].what, sizeof cd[n].what, "pack %s: its fields by "
			    "alignment, %u bytes instead of %u", struct_name(st), sz,
			    CT.size[st]);
			n++;
		}
	}
	/* hot first: by accesses */
	{
		int c, same = 1;
		for (k = 0; k < L.nf; k++)
			ord[k] = k;
		for (k = 1; k < L.nf; k++)
			for (j = k; j > 0 && acc[ord[j - 1]] < acc[ord[j]]; j--)
				c = ord[j], ord[j] = ord[j - 1], ord[j - 1] = c;
		for (k = 0; k < L.nf; k++)
			same &= ord[k] == k;
		if (!same && n < max &&
		    (cd[n].src = slayout_apply(src, &L, types, bits, ord)) != NULL) {
			cd[n].kind = 11;
			snprintf(cd[n].what, sizeof cd[n].what, "order %s hottest first: "
			    "%s (%ld accesses) leads", struct_name(st),
			    sym_str(CT.fname[L.f[ord[0]]]), acc[ord[0]]);
			n++;
		}
	}
	/* affinity: the hottest field, then the one most often accessed
	 * with those placed, and so on */
	{
		uint8_t used[SL_MAXF];
		int same = 1, best = 0, c;
		memset(used, 0, sizeof used);
		for (k = 1; k < L.nf; k++)
			if (acc[k] > acc[best])
				best = k;
		ord[0] = best;
		used[best] = 1;
		for (c = 1; c < L.nf; c++) {
			long bw = -1;
			int bi = -1;
			for (k = 0; k < L.nf; k++) {
				long wsum = 0;
				int q;
				if (used[k])
					continue;
				for (q = 0; q < c; q++)
					if (L.slot[k] >= 0 && L.slot[ord[q]] >= 0)
						wsum += OB.aff[L.slot[k]][L.slot[ord[q]]];
				if (wsum > bw || (wsum == bw && acc[k] > acc[bi]))
					bw = wsum, bi = k;
			}
			ord[c] = bi;
			used[bi] = 1;
		}
		for (k = 0; k < L.nf; k++)
			same &= ord[k] == k;
		if (!same && n < max &&
		    (cd[n].src = slayout_apply(src, &L, types, bits, ord)) != NULL) {
			cd[n].kind = 12;
			snprintf(cd[n].what, sizeof cd[n].what, "order %s by affinity: %s "
			    "with %s (accessed together %u times)", struct_name(st),
			    sym_str(CT.fname[L.f[ord[0]]]), sym_str(CT.fname[
			    L.f[ord[1]]]), L.slot[ord[0]] >= 0 && L.slot[ord[1]] >= 0 ?
			    OB.aff[L.slot[ord[0]]][L.slot[ord[1]]] : 0);
			n++;
		}
	}
	return n;
}

/* ---- the search ---- */

/* c optimize on src, without the macro pass: its output */
static char *
optimize_text(const char *src, const char *path, const struct cf_opts *o,
    const char *tail)
{
	struct cf_unit u;
	struct cf_result r;
	struct cf_opts oo = *o;
	char *out;

	oo.macro = 0;
	oo.nomacro = 1;
	oo.check = oo.bench = oo.trace = 0;
	memset(&u, 0, sizeof u);
	cf_pp_tail = tail;
	cf_pp_incdir = o->incdir;
	if (!cf_preprocess(&u, path, src, o->t) || !cf_parse(&u)) {
		cf_pp_tail = NULL;
		cf_pp_incdir = NULL;
		cf_unit_free(&u);
		return NULL;
	}
	cf_pp_tail = NULL;
	cf_pp_incdir = NULL;
	cf_optimize(&u, &oo, &r);
	out = r.out.p ? strdup(r.out.p) : NULL;
	cf_result_free(&r);
	cf_unit_free(&u);
	return out;
}

static void
arch_entry(const char *src, const char *path, const struct cf_opts *o,
    const struct mc_contract *c, const char *ename, struct cf_arch *r)
{
	char *cur = strdup(src), why[400];
	double cost, best;
	int round;
	struct sbuf steps = {0};

	memset(r, 0, sizeof *r);
	snprintf(r->entry, sizeof r->entry, "%s", ename);
	M.t = o->t;
	M.wrapv = o->wrapv;
	sb_puts(&steps, "");
	cost = arch_runall(cur, path, o, c, ename, 1, 1, NULL, why, sizeof why);
	if (cost < 0) {
		snprintf(r->why, sizeof r->why, "%s", why);
		free(cur);
		return;
	}
	r->points = P.nok;
	r->sampled = D.sampled;
	r->domain = D.real_total;
	r->cost0 = cost;
	best = cost;
	for (round = 0; round < 6; round++) {
		struct arch_cand cd[OB_FNS + OB_SITES + 64];
		int nc = 0, k, bi = -1;
		double bc = best;
		struct cf_unit u;
		struct arch_enum en[8];
		int nen, disp[16], ndisp = 0;
		char w2[300];
		/* observe the current program */
		if (arch_runall(cur, path, o, c, ename, 0, 1, &u, why,
		    sizeof why) < 0)
			break;
		for (k = 0; k < OB.nfn && nc < OB_FNS; k++) {
			uint32_t s = OB.fsym[k];
			if (OB.impure[k] || OB.nonint[k] || !OB.calls[k] ||
			    !strcmp(sym_str(SM.name[s]), ename) ||
			    !strncmp(sym_str(SM.name[s]), "ucas_", 5) ||
			    func_named(sbuf_tmp("ucas_orig_%s", sym_str(SM.name[s]))) !=
			    NOTOK)
				continue;
			memset(&cd[nc], 0, sizeof cd[nc]);
			if (prop_tabulate(cur, k, OB.lo[k], OB.hi[k], &cd[nc]))
				nc++;
			else if (nc < OB_FNS && prop_memo(cur, k, OB.lo[k], OB.hi[k],
			    &cd[nc]))
				nc++;
		}
		for (k = 0; k < (int)OB.nsite; k++) {
			memset(&cd[nc], 0, sizeof cd[nc]);
			if (prop_stack(cur, k, &cd[nc]))
				nc++;
		}
		for (k = 0; k < (int)OB.ncs && nc < OB_FNS + OB_SITES; k++) {
			memset(&cd[nc], 0, sizeof cd[nc]);
			if (prop_hoist(cur, k, &cd[nc]))
				nc++;
		}
		{
			/* the dispatchers need the unit for a while: keep the
			 * proposals' text apart from the observation's unit */
			int f;
			for (f = 0; f < OB.nfn && nc < OB_FNS + OB_SITES + 4; f++) {
				if (OB.sfn[f] != 1 || OB.impure[f] ||
				    !strncmp(sym_str(SM.name[OB.fsym[f]]), "ucas_", 5) ||
				    !strcmp(sym_str(SM.name[OB.fsym[f]]), ename))
					continue;
				if (ndisp < 16)
					disp[ndisp++] = f;
			}
		}
		for (k = 0; k < (int)OB.nar && nc < OB_FNS + OB_SITES + 8; k++) {
			memset(&cd[nc], 0, sizeof cd[nc]);
			if (prop_narrow(cur, k, &cd[nc]))
				nc++;
			memset(&cd[nc], 0, sizeof cd[nc]);
			if (nc < OB_FNS + OB_SITES + 8 && prop_bits(cur, k, &cd[nc]))
				nc++;
		}
		{
			uint32_t g, sts[16];
			int nst = 0, z;
			for (g = 0; g < SM.n && nc < OB_FNS + OB_SITES + 16; g++) {
				if (SM.kind[g] != CS_GLOBAL && SM.kind[g] != CS_LOCAL)
					continue;
				memset(&cd[nc], 0, sizeof cd[nc]);
				if (prop_soa(cur, g, &cd[nc]))
					nc++;
			}
			/* the structs of the file (their tags and typedef names) */
			for (g = 0; g < SM.n && nst < 16; g++) {
				uint32_t st;
				if (SM.kind[g] != CS_TYPEDEF ||
				    CT.kind[SM.ty[g]] != CT_STRUCT)
					continue;
				st = ct_unqual(SM.ty[g]);
				for (z = 0; z < nst && sts[z] != st; z++)
					;
				if (z == nst)
					sts[nst++] = st;
			}
			for (z = 0; z < nst && nc < OB_FNS + OB_SITES + 34; z++) {
				int q, got;
				for (q = 0; q < 5; q++)
					memset(&cd[nc + q], 0, sizeof cd[0]);
				got = prop_struct(cur, sts[z], &cd[nc], 5);
				nc += got;
				{
					/* thresholds 1/2, 1/4, 1/8 of the hottest: each
					 * different cold set a candidate */
					int dv, lastcold = -1;
					for (dv = 2; dv <= 8; dv *= 2) {
						memset(&cd[nc], 0, sizeof cd[0]);
						if (prop_split(cur, sts[z], &cd[nc], dv)) {
							if (cd[nc].narr == lastcold) {
								free(cd[nc].src);
								cd[nc].src = NULL;
								continue;
							}
							lastcold = cd[nc].narr;
							nc++;
						}
					}
				}
			}
		}
		/* the functions to rebuild over their whole parameter types */
		{
			int nrs = 0, f;
			struct {
				char name[64], pn[3][64];
				int np, reenc;
				int64_t lo[3], hi[3];
			} rs[16];
			nen = find_enums(en, 8);
			for (k = 0; k < nen; k++)
				for (f = 0; f < OB.nfn; f++) {
					uint32_t s = OB.fsym[f], fn = SM.decl[s];
					int64_t blo[3], bhi[3];
					char bpn[3][64];
					if (OB.impure[f] || OB.nonint[f] || AM.d[fn] != 1 ||
					    !returns_enum(fn, &en[k]))
						continue;
					memset(&cd[nc], 0, sizeof cd[nc]);
					if (prop_reencode(cur, &en[k], s, OB.lo[f][0],
					    OB.hi[f][0], 1, &cd[nc], w2, sizeof w2)) {
						/* the classifier, rebuilt for its new codes */
						if (nrs < 16 && fn_box(fn, bpn, blo, bhi) == 1) {
							snprintf(rs[nrs].name, 64, "%s",
							    sym_str(SM.name[s]));
							memcpy(rs[nrs].pn, bpn, sizeof bpn);
							rs[nrs].lo[0] = blo[0];
							rs[nrs].hi[0] = bhi[0];
							rs[nrs].np = 1;
							rs[nrs].reenc = nc;
							nrs++;
						}
						nc++;
						break;
					}
				}
			for (f = 0; f < OB.nfn && nrs < 16; f++) {
				uint32_t s = OB.fsym[f], fn = SM.decl[s];
				int np;
				if (OB.impure[f] || OB.nonint[f] ||
				    !strcmp(sym_str(SM.name[s]), ename) ||
				    !strncmp(sym_str(SM.name[s]), "ucas_", 5))
					continue;
				np = fn_box(fn, rs[nrs].pn, rs[nrs].lo, rs[nrs].hi);
				if (!np)
					continue;
				snprintf(rs[nrs].name, 64, "%s", sym_str(SM.name[s]));
				rs[nrs].np = np;
				rs[nrs].reenc = -1;
				nrs++;
			}
			/* the dispatchers: each from the observed unit */
			for (f = 0; f < ndisp && nc < OB_FNS + OB_SITES + 40; f++) {
				char wq[300];
				if (!prepare(&u, c, wq, sizeof wq))
					break;
				memset(&cd[nc], 0, sizeof cd[nc]);
				if (prop_dispatch(cur, path, o, c, disp[f], &cd[nc]))
					nc++;
			}
			cf_unit_free(&u);
			for (f = 0; f < nrs; f++) {
				double cst;
				const char *base = rs[f].reenc >= 0 ? cd[rs[f].reenc].src :
				    cur;
				char *ns = resynth(base, path, o, c, rs[f].name, rs[f].np,
				    rs[f].pn, rs[f].lo, rs[f].hi, &cst);
				if (!ns)
					continue;
				if (rs[f].reenc >= 0) {
					size_t l;
					free(cd[rs[f].reenc].src);
					cd[rs[f].reenc].src = ns;
					cd[rs[f].reenc].kind = 3;
					l = strlen(cd[rs[f].reenc].what);
					snprintf(cd[rs[f].reenc].what + l,
					    sizeof cd[0].what - l, ", and %s rebuilt for the "
					    "new codes", rs[f].name);
				} else {
					memset(&cd[nc], 0, sizeof cd[nc]);
					cd[nc].src = ns;
					cd[nc].kind = 3;
					cd[nc].proved_all = 1;
					snprintf(cd[nc].what, sizeof cd[nc].what, "rebuild %s "
					    "from its values over its parameters' whole types",
					    rs[f].name);
					nc++;
				}
			}
		}
		/* validate and price each; a re-encoding pays only after c
		 * optimize has simplified the code it touched, so it is priced
		 * on c optimize's output of both */
		for (k = 0; k < nc; k++) {
			double ck;
			if (getenv("UCAS_ARCH_DUMP")) {
				char fnm[300];
				FILE *fp;
				snprintf(fnm, sizeof fnm, "%s.%d.%d.c",
				    getenv("UCAS_ARCH_DUMP"), round, k);
				if ((fp = fopen(fnm, "w")) != NULL) {
					fputs(cd[k].src, fp);
					fclose(fp);
				}
			}
			if (cd[k].kind == 1) {
				char *o1 = optimize_text(cur, path, o, c->tail.p),
				    *o2 = optimize_text(cd[k].src, path, o, c->tail.p);
				double c1 = -1, c2 = -1;
				if (o1 && o2) {
					c1 = arch_runall(o1, path, o, c, ename, 0, 0, NULL, w2,
					    sizeof w2);
					c2 = arch_runall(o2, path, o, c, ename, 0, 0, NULL, w2,
					    sizeof w2);
				}
				free(o1);
				free(o2);
				if (c1 < 0 || c2 < 0 || arch_runall(cd[k].src, path, o, c,
				    ename, 0, 0, NULL, w2, sizeof w2) < 0) {
					if (o->trace)
						printf("trace: architecture: %s: %s\n", cd[k].what,
						    c1 < 0 || c2 < 0 ? "c optimize's output cannot "
						    "be run" : w2);
					continue;
				}
				ck = best - (c1 - c2);
			} else {
				ck = arch_runall(cd[k].src, path, o, c, ename, 0, 0, NULL,
				    w2, sizeof w2);
				if (ck < 0) {
					if (o->trace)
						printf("trace: architecture: %s: %s\n", cd[k].what,
						    w2);
					continue;
				}
			}
			if (o->trace)
				printf("trace: architecture: %s: %.1f -> %.1f cycles per "
				    "run\n", cd[k].what, best, ck);
			if (ck < bc - 0.5) {
				bc = ck;
				bi = k;
			}
		}
		if (bi >= 0) {
			free(cur);
			cur = cd[bi].src;
			cd[bi].src = NULL;
			best = bc;
			sb_printf(&steps, "%s%s (%s)", steps.n > 0 ? "; " : "",
			    cd[bi].what, cd[bi].proved_all ? "exact for every input" :
			    r->sampled ? "tested on the sample" :
			    "validated over the contract");
			r->nsteps++;
		}
		for (k = 0; k < nc; k++)
			free(cd[k].src);
		if (bi < 0)
			break;
	}
	if (r->nsteps == 0) {
		snprintf(r->why, sizeof r->why, "no architecture rewrite pays");
		free(cur);
		free(steps.p);
		return;
	}
	/* the result as c optimize finishes it */
	{
		char *out = optimize_text(cur, path, o, c->tail.p);
		double cf = out ? arch_runall(out, path, o, c, ename, 0, 0, NULL, why,
		    sizeof why) : -1;
		if (cf >= 0 && cf <= best) {
			r->out = out;
			r->cost1 = cf;
		} else {
			free(out);
			r->out = strdup(cur);
			r->cost1 = best;
		}
	}
	r->costn = r->cost0;
	if (cf_macro_baseline && cf_macro_baseline[0]) {
		double cb = arch_runall(cf_macro_baseline, path, o, c, ename, 0, 0,
		    NULL, why, sizeof why);
		if (cb >= 0)
			r->costn = cb;
	}
	r->text = cur;
	r->steps = steps.p;
	r->ok = 1;
	if (getenv("UCAS_ARCH_FINAL")) {
		FILE *fp = fopen(getenv("UCAS_ARCH_FINAL"), "w");
		if (fp) {
			fputs(r->out, fp);
			fclose(fp);
		}
	}
}

/*
 * Library-mode proved-for-every-input rewrites:
 *   1. pure 1-integer-param loop prefix tabulation (x in [0, 255], exact
 *      computed values with the original function as fallback outside [0, 255])
 *   2. file-local non-escaping struct alignment packing (strictly shrinks sizeof)
 */
static int
fn_has_loop(uint32_t fn)
{
	uint32_t t0 = AM.t0[fn], t1 = AM.t1[fn], n;

	for (n = 1; n < AM.n; n++)
		if (AM.t0[n] >= t0 && AM.t1[n] <= t1 &&
		    (AM.kind[n] == CA_FOR || AM.kind[n] == CA_WHILE ||
		    AM.kind[n] == CA_DO))
			return 1;
	return 0;
}

static char *
lib_prefix_tab(const char *src, uint32_t s, const struct mc_contract *c,
    double *cost0_out, double *cost1_out, char *what, size_t wn)
{
	uint32_t fn = SM.decl[s], from, to, bf, bt, nt, i, rt, ps, pt;
	const char *name = sym_str(SM.name[s]), *pn;
	int64_t tab[256], vlo = INT64_MAX, vhi = INT64_MIN;
	double sumc = 0;
	int x, all_same = 1;
	struct sbuf out = {0}, rts = {0};

	if (M.u->tk.file[AM.t0[fn]] != 0 || AM.d[fn] != 1 || SM.addr_taken[s] ||
	    !strcmp(name, "main") || !strncmp(name, "ucas_", 5) ||
	    func_named(sbuf_tmp("ucas_orig_%s", name)) != NOTOK ||
	    !fn_has_loop(fn))
		return NULL;
	rt = CT.base[SM.ty[s]];
	ps = AM.lst[AM.c[fn]];
	pt = SM.ty[ps];
	if (tcls(rt) != TC_INT || tcls(pt) != TC_INT || CT.size[ct_unqual(pt)] < 4)
		return NULL;
	if (!cf_span(M.u, fn, &from, &to) ||
	    !cf_tspan(M.u, AM.t0[AM.a[fn]], AM.t0[AM.a[fn]], &bf, &bt))
		return NULL;
	pn = sym_str(SM.name[ps]);
	M.maxsteps = 8000;
	for (x = 0; x < 256; x++) {
		int64_t arg = x, v = 0;
		double cst = 0;
		int st;
		OB.nfn = 0;
		M.c = c;
		st = call_direct(s, &arg, 1, &v, &cst);
		if (st != RUN_OK)
			return NULL;
		tab[x] = (int64_t)norm((uint64_t)v, rt);
		if (tab[x] < vlo)
			vlo = tab[x];
		if (tab[x] > vhi)
			vhi = tab[x];
		if (x && tab[x] != tab[0])
			all_same = 0;
		sumc += cst;
	}
	if (all_same || sumc / 256.0 < 20.0)
		return NULL;
	for (nt = AM.t0[fn]; nt < AM.t0[AM.a[fn]]; nt++)
		if (M.u->tk.kind[nt] == CK_ID && M.u->tk.sym[nt] == SM.name[s])
			break;
	if (nt == AM.t0[AM.a[fn]] || !tok_span(nt, &bt, &i))
		return NULL;
	ct_str(&rts, ct_unqual(rt), "");
	sb_puts(&out, "");
	{
		char h[512];
		snprintf(h, sizeof h, "%.*s", (int)(bf - from), M.u->ftext[0] + from);
		if (!strstr(h, "static"))
			sb_puts(&out, "static ");
	}
	sb_printf(&out, "%.*sucas_orig_%s%.*s", (int)(bt - from),
	    M.u->ftext[0] + from, name, (int)(to - i), M.u->ftext[0] + i);
	sb_printf(&out, "\n/* ucas: prefix table of %s for [0, 255] "
	    "(every entry computed, original outside) */\n", name);
	sb_printf(&out, "static const %s ucas_ptab_%s[256] = {",
	    int_ctype(vlo, vhi), name);
	for (x = 0; x < 256; x++) {
		sb_puts(&out, x % 12 ? ", " : x ? ",\n\t" : "\n\t");
		c_value_lit(&out, tab[x]);
	}
	sb_puts(&out, "\n};\n");
	sb_printf(&out, "%.*s{\n\tif (%s >= 0 && (unsigned long)%s < 256UL)\n"
	    "\t\treturn (%s)ucas_ptab_%s[(unsigned)%s];\n"
	    "\treturn ucas_orig_%s(%s);\n}", (int)(bf - from),
	    M.u->ftext[0] + from, pn, pn, rts.p, name, pn, name, pn);
	*cost0_out = sumc / 256.0;
	*cost1_out = M.t->c_load + 2.0;
	snprintf(what, wn, "prefix-tabulate %s over [0, 255] (exact for every "
	    "input: computed values, original outside)", name);
	free(rts.p);
	{
		char *res = splice(src, from, to, out.p);
		free(out.p);
		return res;
	}
}

/* does type ty mention struct st (directly or via pointer/array/func)? */
static int
ty_mentions(uint32_t ty, uint32_t st, int depth)
{
	uint32_t k;

	if (depth > 8 || ty == NOTOK)
		return 0;
	ty = ct_unqual(ty);
	if (ty == st)
		return 1;
	if (CT.kind[ty] == CT_PTR || CT.kind[ty] == CT_ARRAY)
		return ty_mentions(CT.base[ty], st, depth + 1);
	if (CT.kind[ty] == CT_FUNC) {
		if (ty_mentions(CT.base[ty], st, depth + 1))
			return 1;
		for (k = 0; k < CT.nf[ty]; k++)
			if (ty_mentions(CT.fty[CT.fst[ty] + k], st, depth + 1))
				return 1;
	}
	return 0;
}

static int
struct_is_local_safe(uint32_t st)
{
	uint32_t s, n;

	/* never in an external function's signature or non-static global */
	for (s = 0; s < SM.n; s++) {
		if (SM.kind[s] == CS_FUNC && SM.stclass[s] != 's' &&
		    ty_mentions(SM.ty[s], st, 0))
			return 0;
		if (SM.kind[s] == CS_GLOBAL && SM.stclass[s] != 's' &&
		    ty_mentions(SM.ty[s], st, 0))
			return 0;
	}
	/* no cast of st* to/from byte/void pointers or external call taking st*
	 * (except malloc/calloc/realloc/free/memset/memcpy), no offsetof */
	for (n = 1; n < AM.n; n++) {
		int k = AM.kind[n];
		if (k == CA_CAST) {
			uint32_t from_t = ct_unqual(AM.ty[AM.a[n]]),
			    to_t = ct_unqual(AM.ty[n]);
			if (AM.iv[n] == 0 && (ty_mentions(from_t, st, 0) !=
			    ty_mentions(to_t, st, 0))) {
				/* allow void* <-> st* from malloc/calloc/realloc */
				uint32_t a = strip_icast(AM.a[n]);
				if (!(CT.kind[from_t] == CT_PTR &&
				    CT.kind[ct_unqual(CT.base[from_t])] == CT_VOID &&
				    AM.kind[a] == CA_CALL))
					return 0;
			}
		}
		if (k == CA_CALL) {
			uint32_t cal = strip_icast(AM.a[n]), q;
			int is_ext = 1;
			const char *cn = NULL;
			if (AM.kind[cal] == CA_ID) {
				uint32_t cs = (uint32_t)AM.iv[cal];
				cn = sym_str(SM.name[cs]);
				if (SM.kind[cs] == CS_FUNC && SM.decl[cs] &&
				    AM.kind[SM.decl[cs]] == CA_FUNC)
					is_ext = 0;
			}
			if (is_ext) {
				int allow = cn && (!strcmp(cn, "free") ||
				    !strcmp(cn, "memset") || !strcmp(cn, "memcpy") ||
				    !strcmp(cn, "memmove") || !strcmp(cn, "realloc") ||
				    !strcmp(cn, "xrealloc"));
				for (q = 0; q < AM.c[n]; q++) {
					uint32_t at = AM.ty[AM.lst[AM.b[n] + q]];
					if (ty_mentions(at, st, 0) && !allow)
						return 0;
				}
			}
		}
		if (k == CA_ARROW) {
			/* offsetof(struct S, f) lowers as &((struct S *)0)->f */
			uint32_t a = strip_icast(AM.a[n]);
			if (AM.kind[a] == CA_CAST && AM.kind[AM.a[a]] == CA_NUM &&
			    AM.iv[AM.a[a]] == 0 && ty_mentions(AM.ty[a], st, 0))
				return 0;
		}
	}
	return 1;
}

static char *
lib_pack_struct(const char *src, uint32_t st, uint32_t *old_sz,
    uint32_t *new_sz, char *what, size_t wn)
{
	struct slayout L;
	int ord[SL_MAXF], bits[SL_MAXF], k, j;
	uint32_t types[SL_MAXF], off = 0, maxa = 1, sz;

	if (!slayout_get(st, &L) || L.nf < 3 || !struct_is_local_safe(st))
		return NULL;
	for (k = 0; k < L.nf; k++) {
		uint32_t ft = ct_unqual(CT.fty[L.f[k]]);
		if (CT.fbits[L.f[k]])
			return NULL;
		/* avoid rewriting fields whose pointed-to type is an anonymous
		 * struct/union/enum that ct_str prints as "<anonymous>" */
		if (CT.kind[ft] == CT_PTR || CT.kind[ft] == CT_ARRAY) {
			uint32_t bt = ct_unqual(CT.base[ft]);
			if ((CT.kind[bt] == CT_STRUCT || CT.kind[bt] == CT_UNION ||
			    CT.kind[bt] == CT_ENUM) && !CT.tag[bt])
				return NULL;
		}
		if (CT.kind[ft] == CT_ENUM && !CT.tag[ft])
			return NULL;
		if (CT.kind[ft] == CT_FUNC || (CT.kind[ft] == CT_PTR &&
		    CT.kind[ct_unqual(CT.base[ft])] == CT_FUNC))
			return NULL;
		ord[k] = k;
		bits[k] = 0;
		types[k] = 0;
	}
	/* if any field is aggregate (struct/array), require no positional
	 * initializers of st (zero-init {0} is handled by not touching it,
	 * and non-scalar positional init needs braces per sub-object) */
	for (k = 0; k < L.nf; k++)
		if (!ct_is_scalar(ct_unqual(CT.fty[L.f[k]]))) {
			uint32_t n;
			for (n = 1; n < AM.n; n++)
				if (AM.kind[n] == CA_INIT &&
				    (ct_unqual(AM.ty[n]) == st ||
				    (CT.kind[ct_unqual(AM.ty[n])] == CT_ARRAY &&
				    ct_unqual(CT.base[ct_unqual(AM.ty[n])]) == st)))
					return NULL;
			break;
		}
	/* stable sort by descending alignment */
	for (k = 1; k < L.nf; k++) {
		int key = ord[k];
		uint32_t ka = CT.align[CT.fty[L.f[key]]];
		j = k - 1;
		while (j >= 0 && CT.align[CT.fty[L.f[ord[j]]]] < ka) {
			ord[j + 1] = ord[j];
			j--;
		}
		ord[j + 1] = key;
	}
	for (k = 0; k < L.nf; k++) {
		uint32_t ft = CT.fty[L.f[ord[k]]];
		uint32_t al = CT.align[ft] ? CT.align[ft] : 1;
		uint32_t fs = CT.size[ft];
		if (!fs)
			return NULL;
		if (al > maxa)
			maxa = al;
		off = (off + al - 1) & ~(al - 1);
		off += fs;
	}
	sz = (off + maxa - 1) & ~(maxa - 1);
	if (sz >= CT.size[st])
		return NULL;
	*old_sz = CT.size[st];
	*new_sz = sz;
	snprintf(what, wn, "pack %s by alignment (%u -> %u bytes; file-local, "
	    "proved for every input)", struct_name(st), CT.size[st], sz);
	return slayout_apply(src, &L, types, bits, ord);
}

/*
 * A file with no main (a library): only what is proved for every input.
 * An enum whose uses are all nominal is re-encoded for each classifier
 * of it (one small-typed parameter, every return one of its constants),
 * the classifier rebuilt for the new codes over its whole parameter
 * type; priced over that type, against the classifier rebuilt with the
 * old codes (the macro rewrite's own hint) and c optimize's.
 * Under macro, file-local struct alignment packing and pure-loop prefix
 * tabulation also run (all proved for every input).
 */
static int
arch_library(const char *src, const char *path, const struct cf_opts *o,
    const struct mc_contract *c, struct cf_arch *r, int max)
{
	struct cf_unit u;
	struct arch_enum en[8];
	int nen, k, n = 0;
	char why[300];
	struct {
		uint32_t s;
		int e;
		char name[64], pn[1][64];
		int64_t lo, hi;
	} cl[16];
	int ncl = 0, q;

	if (!load_unit(&u, src, path, o, c->tail.p, why, sizeof why))
		return 0;
	entry_is_main = 0;
	if (!prepare(&u, c, why, sizeof why)) {
		cf_unit_free(&u);
		return 0;
	}
	memset(&D, 0, sizeof D);
	static_region();
	M.t = o->t;
	M.wrapv = o->wrapv;
	nen = find_enums(en, 8);
	for (k = 0; k < nen; k++) {
		int f;
		char w2[300];
		if (!nominal_uses(&en[k], w2, sizeof w2)) {
			if (o->trace)
				printf("trace: architecture: the enum of %s is not re-encoded: "
				    "%s\n", sym_str(SM.name[en[k].sym[0]]), w2);
			continue;
		}
		for (f = 0; f < u.nfn && ncl < 16; f++) {
			uint32_t fn = u.fns[f], s = (uint32_t)u.A.iv[fn];
			int64_t lo[3], hi[3];
			char pn[3][64];
			if (u.tk.file[u.A.t0[fn]] != 0 || !returns_enum(fn, &en[k]) ||
			    fn_box(fn, pn, lo, hi) != 1)
				continue;
			cl[ncl].s = s;
			cl[ncl].e = k;
			snprintf(cl[ncl].name, 64, "%s", sym_str(SM.name[s]));
			snprintf(cl[ncl].pn[0], 64, "%s", pn[0]);
			cl[ncl].lo = lo[0];
			cl[ncl].hi = hi[0];
			ncl++;
		}
	}
	for (q = 0; q < ncl && n < max; q++) {
		struct arch_cand cd;
		char w2[300], *ns;
		double c0 = -1, cn = -1, c1 = -1, cold = -1;
		char *plain;
		memset(&cd, 0, sizeof cd);
		/* the unit is the original's: re-prepared after each search */
		if (!prepare(&u, c, why, sizeof why))
			break;
		memset(&D, 0, sizeof D);
		static_region();
		if (!prop_reencode(src, &en[cl[q].e], cl[q].s, cl[q].lo, cl[q].hi, 0,
		    &cd, w2, sizeof w2)) {
			if (o->trace)
				printf("trace: architecture: no re-encoding for %s\n",
				    cl[q].name);
			continue;
		}
		plain = resynth2(src, path, o, c, cl[q].name, 1, cl[q].pn, &cl[q].lo,
		    &cl[q].hi, &cold, &c0, &cn, cf_macro_baseline);
		free(plain);
		ns = resynth(cd.src, path, o, c, cl[q].name, 1, cl[q].pn, &cl[q].lo,
		    &cl[q].hi, &c1);
		if (!ns || c0 < 0) {
			if (o->trace)
				printf("trace: architecture: %s: the rebuild failed\n",
				    cd.what);
			free(ns);
			free(cd.src);
			continue;
		}
		memset(&r[n], 0, sizeof r[n]);
		snprintf(r[n].entry, sizeof r[n].entry, "%s", cl[q].name);
		{
			struct sbuf st = {0};
			sb_printf(&st, "%s, and %s rebuilt for the new codes (proved for "
			    "every input: every use of the enum's values is nominal)",
			    cd.what, cl[q].name);
			if (cold >= 0)
				sb_printf(&st, "; rebuilt with the old codes it costs %.1f",
				    cold);
			r[n].steps = st.p;
		}
		r[n].nsteps = 1;
		r[n].text = ns;
		if (getenv("UCAS_ARCH_DUMP")) {
			FILE *fp = fopen(getenv("UCAS_ARCH_DUMP"), "w");
			if (fp) {
				fputs(ns, fp);
				fclose(fp);
			}
		}
		r[n].out = strdup(ns);
		r[n].cost0 = c0;
		r[n].costn = cn >= 0 ? cn : c0;
		r[n].cost1 = c1;
		/* it must beat the rebuild with the old codes too */
		if (cold >= 0 && cold < r[n].costn)
			r[n].costn = cold;
		r[n].points = (long)(cl[q].hi - cl[q].lo + 1);
		r[n].ok = 1;
		r[n].library = 1;
		n++;
		free(cd.src);
	}
	cf_unit_free(&u);
	/* Proved library-mode structural rewrites (only under macro, applied
	 * cumulatively on top of cf_optimize's output so both compose). */
	if (o->macro && n == 0 && max >= 1) {
		char *cur = strdup(cf_macro_baseline && cf_macro_baseline[0] ?
		    cf_macro_baseline : src);
		struct sbuf steps = {0};
		int nsteps = 0, round;
		double c0sum = 0, c1sum = 0;
		long pts = 0;

		for (round = 0; round < 16; round++) {
			struct cf_unit ul;
			int changed = 0, f;
			uint32_t g, sts[32];
			int nst = 0, z;
			if (!load_unit(&ul, cur, path, o, c->tail.p, why, sizeof why))
				break;
			entry_is_main = 0;
			if (!prepare(&ul, c, why, sizeof why)) {
				cf_unit_free(&ul);
				break;
			}
			memset(&D, 0, sizeof D);
			uarch_reset();
			static_region();
			M.t = o->t;
			M.wrapv = o->wrapv;
			/* 1. file-local struct alignment packing */
			for (g = 0; g < CT.n && nst < 32; g++) {
				if (CT.kind[g] != CT_STRUCT || CT.qual[g] != 0 ||
				    !CT.complete[g])
					continue;
				for (z = 0; z < nst && sts[z] != g; z++)
					;
				if (z == nst)
					sts[nst++] = g;
			}
			for (z = 0; z < nst && !changed; z++) {
				uint32_t osz = 0, nsz = 0;
				char w2[300], *ns;
				ns = lib_pack_struct(cur, sts[z], &osz, &nsz, w2, sizeof w2);
				if (ns) {
					struct cf_unit chk;
					if (load_unit(&chk, ns, path, o, c->tail.p, why,
					    sizeof why)) {
						cf_unit_free(&chk);
						free(cur);
						cur = ns;
						sb_printf(&steps, "%s%s", nsteps ? "; " : "", w2);
						c0sum += (double)osz;
						c1sum += (double)nsz;
						nsteps++;
						changed = 1;
					} else
						free(ns);
				}
			}
			/* 2. pure-loop prefix tabulation */
			for (f = 0; f < ul.nfn && !changed; f++) {
				uint32_t fn = ul.fns[f], s = (uint32_t)ul.A.iv[fn];
				double pc0 = 0, pc1 = 0;
				char w2[300], *ns;
				ns = lib_prefix_tab(cur, s, c, &pc0, &pc1, w2, sizeof w2);
				if (ns) {
					struct cf_unit chk;
					if (load_unit(&chk, ns, path, o, c->tail.p, why,
					    sizeof why)) {
						cf_unit_free(&chk);
						free(cur);
						cur = ns;
						sb_printf(&steps, "%s%s", nsteps ? "; " : "", w2);
						c0sum += pc0;
						c1sum += pc1;
						pts += 256;
						nsteps++;
						changed = 1;
					} else
						free(ns);
				}
			}
			cf_unit_free(&ul);
			if (!changed)
				break;
		}
		if (nsteps > 0) {
			memset(&r[0], 0, sizeof r[0]);
			snprintf(r[0].entry, sizeof r[0].entry, "%s", "library");
			r[0].steps = steps.p;
			r[0].nsteps = nsteps;
			r[0].text = cur;
			r[0].out = strdup(cur);
			r[0].cost0 = c0sum > 0 ? c0sum : 1.0;
			r[0].costn = r[0].cost0;
			r[0].cost1 = c1sum >= 0 && c1sum < r[0].cost0 ? c1sum : 0.0;
			r[0].points = pts;
			r[0].ok = 1;
			r[0].library = 1;
			n = 1;
		} else {
			free(cur);
			free(steps.p);
		}
	}
	return n;
}

/*
 * The architecture rewrites of the entries cf_macro would take (the
 * contract's, else main): up to max results.
 */
int
cf_arch(const char *src, const char *path, const struct cf_opts *o,
    struct cf_arch *r, int max)
{
	struct mc_contract c;
	struct cf_unit u;
	char why[300], ename[64] = "";
	int k;

	if (!contract_parse(&c, o->contract ? o->contract : "")) {
		sb_clear(&c.tail);
		return 0;
	}
	if (o->mpoints > 0)
		c.points = o->mpoints;
	for (k = 0; k < o->nassume && c.nin < MC_MAXIN; k++) {
		memset(&c.in[c.nin], 0, sizeof c.in[0]);
		snprintf(c.in[c.nin].name, sizeof c.in[0].name, "%s",
		    o->assume[k].name);
		c.in[c.nin].kind = MI_INT;
		c.in[c.nin].lo = o->assume[k].lo;
		c.in[c.nin].hi = o->assume[k].hi;
		c.in[c.nin].argv = -1;
		c.nin++;
	}
	if (c.nent)
		snprintf(ename, sizeof ename, "%s", c.ent[0]);
	else {
		if (!load_unit(&u, src, path, o, c.tail.p, why, sizeof why)) {
			sb_clear(&c.tail);
			return 0;
		}
		if (entry_sym(&u, "main") != NOTOK)
			snprintf(ename, sizeof ename, "main");
		cf_unit_free(&u);
	}
	if (!ename[0] && max >= 1) {
		int n = arch_library(src, path, o, &c, r, max);
		reset_tables();
		sb_clear(&c.tail);
		return n;
	}
	if (!ename[0] || max < 1) {
		sb_clear(&c.tail);
		return 0;
	}
	arch_entry(src, path, o, &c, ename, &r[0]);
	reset_tables();
	sb_clear(&c.tail);
	return 1;
}

void
cf_arch_free(struct cf_arch *r, int n)
{
	int k;

	for (k = 0; k < n; k++) {
		free(r[k].text);
		free(r[k].out);
		free(r[k].steps);
	}
}
