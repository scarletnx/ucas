/* SPDX-License-Identifier: GPL-3.0-or-later */
/*
 * cfront: the commands.
 *
 *   c optimize [FILE] [target T] [budget S] [assume NAME LO HI]
 *              [wrapv] [check] [bench] [nofile]
 *   c lower [FILE] [wrapv]      each function as one ucas value, or why not
 *   c targets                   the x86-64 targets and their features
 *
 * FILE, or a ```c block after the statement.  English ("optimize this C
 * for zen4") reaches here through nlp.c's code-block hook.
 */
#include <ctype.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "cfront.h"

/* C undefinedness / unspecified order that cf_lower.c could not express as
 * a domain condition: disclosed here so that neither c lower nor c optimize
 * silently picks one evaluation order. */
extern char cf_requires[32][200];
extern int cf_nrequires;

static void
print_requires(void)
{
	int k;

	for (k = 0; k < cf_nrequires; k++)
		printf("  requires: %s\n", cf_requires[k]);
}

static void
report_requires(void)
{
	int k;

	if (!cf_nrequires)
		return;
	rep_list("requires");
	for (k = 0; k < cf_nrequires; k++)
		rep_str(NULL, cf_requires[k]);
	rep_end();
}

int cf_check_all(struct cf_unit *u, const char *orig, const char *opt,
    const struct cf_opts *o, struct sbuf *rep, int bench,
    struct cf_result *r);

static char *
slurp(const char *path)
{
	FILE *fp = fopen(path, "rb");
	struct sbuf b = {0};
	char buf[4096];
	size_t n;

	if (fp == NULL)
		return NULL;
	while ((n = fread(buf, 1, sizeof buf, fp)) > 0)
		sb_printf(&b, "%.*s", (int)n, buf);
	fclose(fp);
	sb_puts(&b, "");
	return b.p;
}

/* the contract's models, preprocessed after the main file */
static struct sbuf ctail;

static const char *cincdir;

static int
load(struct cf_unit *u, const char *src, const char *path,
    const struct cf_target *t)
{
	int ok;

	memset(u, 0, sizeof *u);
	cf_pp_tail = ctail.p;
	cf_pp_incdir = cincdir;
	ok = cf_preprocess(u, path, src, t) && cf_parse(u);
	cf_pp_tail = NULL;
	cf_pp_incdir = NULL;
	if (!ok) {
		printf("error: %s\n", u->err.p ? u->err.p : "?");
		rep_error("c_syntax", u->err.p ? u->err.p : "?");
		return 0;
	}
	return 1;
}

static void
print_lines(const char *pfx, const char *s, int max)
{
	int n = 0;

	while (*s && n < max) {
		const char *e = strchr(s, '\n');
		if (e == NULL)
			e = s + strlen(s);
		printf("%s%.*s\n", pfx, (int)(e - s), s);
		n++;
		s = *e ? e + 1 : e;
	}
	if (*s)
		printf("%s...\n", pfx);
}

/* each for loop's IR for the vectoriser, or why it has none */
static void
print_loops(struct cf_unit *u, uint32_t fn, uint32_t n)
{
	uint32_t k;

	if (n == 0 || n >= u->A.n)
		return;
	switch (u->A.kind[n]) {
	case CA_FOR: {
		struct cf_loop l;
		struct cf_iter it;
		const char *why;
		struct sbuf b = {0};
		rep_obj(NULL);
		rep_int("line", (int)u->tk.line[u->A.t0[n]]);
		if (cf_extract_loop(u, fn, n, &l, &it, &why)) {
			cf_loop_print(&l, &b);
			printf("    loop (line %u): %.*s\n", u->tk.line[u->A.t0[n]],
			    (int)(strchr(b.p, '\n') - b.p), b.p);
			print_lines("    ", strchr(b.p, '\n') + 1, 40);
			rep_str("ir", b.p);
		} else {
			printf("    loop (line %u): no IR: %s\n",
			    u->tk.line[u->A.t0[n]], why ? why : "?");
			rep_str("no_ir", why ? why : "?");
		}
		rep_end();
		free(b.p);
		free((char *)l.lo_text);
		free((char *)l.hi_text);
		free((char *)l.init_text);
		print_loops(u, fn, u->A.d[n]);
		return;
	}
	case CA_BLOCK:
		for (k = 0; k < u->A.b[n]; k++)
			print_loops(u, fn, u->A.lst[u->A.a[n] + k]);
		return;
	case CA_IF:
		print_loops(u, fn, u->A.b[n]);
		print_loops(u, fn, u->A.c[n]);
		return;
	case CA_WHILE:
	case CA_SWITCH:
		print_loops(u, fn, u->A.b[n]);
		return;
	case CA_DO:
	case CA_CASE:
	case CA_DEFAULT:
	case CA_LABEL:
		print_loops(u, fn, u->A.a[n]);
		return;
	}
}

static void
cmd_lower(const char *src, const char *path, const struct cf_opts *o)
{
	struct cf_unit u;
	int k;

	cf_nrequires = 0;
	if (!load(&u, src, path, o->t))
		return;
	rep_begin("c_lower");
	/* c lower produces the generic closed form; only c optimize uses the
	 * assumed range to specialise.  Say so instead of silently ignoring it. */
	if (o->nassume)
		printf("  note: c lower ignores assume; use c optimize to "
		    "specialise to the assumed range\n");
	rep_list("functions");
	for (k = 0; k < u.nfn; k++) {
		uint32_t fn = u.fns[k];
		const char *nm = sym_str(u.S.name[u.A.iv[fn]]);
		struct cf_value v;
		if (u.tk.file[u.A.t0[fn]] != 0)
			continue;
		rep_obj(NULL);
		rep_str("function", nm);
		if (cf_lower_func(&u, fn, &v, !o->wrapv)) {
			int j;
			printf("  %s(", nm);
			for (j = 0; j < v.nleaf; j++)
				printf("%s%s: %s", j ? ", " : "", v.leaf[j].text,
				    ty_str(ct_to_ucas(v.leaf[j].cty)));
			printf(") = %s\n", shared_str(v.e, 1500));
			rep_expr("value", v.e);
			/* A constant-false condition means the function is UB on
			 * its whole domain (e.g. (int)1e30 or x/0).  It used to be
			 * hidden by !is_const(), so report it explicitly - both in
			 * the text and in the structured "where" field. */
			if (v.where) {
				printf("    defined where (no C UB): %s\n",
				    shared_str(v.where, 600));
				rep_expr("where", v.where);
			}
		} else {
			printf("  %s: not lowered: %s\n", nm, v.why);
			rep_str("not_lowered", v.why);
			free((char *)v.why);
			rep_list("loops");
			print_loops(&u, fn, u.A.a[fn]);
			rep_end();
		}
		rep_end();
	}
	rep_end();
	print_requires();
	report_requires();
	cf_unit_free(&u);
}

/* a domain's size, as text */
static const char *
sizestr(double d)
{
	static char b[64];

	if (isinf(d))
		snprintf(b, sizeof b, "infinitely many inputs (floats)");
	else if (d < 1e15)
		snprintf(b, sizeof b, "%.0f inputs", d);
	else
		snprintf(b, sizeof b, "%.3g inputs", d);
	return b;
}

/* the lines of b that a does not have, in order (a crude diff) */
static void
print_new_lines(const char *a, const char *b, int max)
{
	const char *p = b;
	int n = 0;

	while (*p && n < max) {
		const char *e = strchr(p, '\n'), *q;
		size_t l = e ? (size_t)(e - p) : strlen(p);
		int found = 0;
		for (q = a; *q && !found; ) {
			const char *e2 = strchr(q, '\n');
			size_t l2 = e2 ? (size_t)(e2 - q) : strlen(q);
			found = l2 == l && !memcmp(p, q, l);
			q = e2 ? e2 + 1 : q + l2;
		}
		if (!found && l) {
			printf("      %.*s\n", (int)l, p);
			n++;
		}
		p = e ? e + 1 : p + l;
	}
}

static void
arch_report(const char *src, const struct cf_arch *a, int apply,
    const struct cf_opts *o)
{
	printf("  %s: architecture rewrite%s: %s\n", a->entry, apply ? "" :
	    o->macro && a->sampled && !o->approx ? " (not applied: tested, not "
	    "proved; approx applies it)" : o->macro ? " (not applied: the macro "
	    "rewrite is cheaper)" : " (a hint: not applied, the option macro "
	    "applies it)", a->steps);
	if (a->library && a->points == 0)
		printf("    proof: as stated (structural, proved for every input)");
	else if (a->library)
		printf("    proof: as stated; priced over all %ld values of its "
		    "parameter; cost %.1f -> %.1f cycles per call", a->points,
		    a->cost0, a->cost1);
	else if (a->sampled)
		printf("    proof: each rewrite as stated, the whole program tested on "
		    "%ld inputs sampled from the contract's %s (not exhaustive: "
		    "approx applies it); cost %.1f -> %.1f cycles per run", a->points,
		    sizestr(a->domain), a->cost0, a->cost1);
	else
		printf("    proof: each rewrite as stated, the whole program validated "
		    "on all %ld inputs of the contract; cost %.1f -> %.1f cycles per "
		    "run", a->points, a->cost0, a->cost1);
	if (a->costn != a->cost0)
		printf(" (c optimize alone: %.1f)", a->costn);
	printf("\n");
	rep_obj("architecture");
	rep_str("entry", a->entry);
	rep_bool("applied", apply);
	rep_str("what", a->steps);
	rep_num("cost_before", a->cost0);
	rep_num("cost_after", a->cost1);
	rep_num("cost_optimize", a->costn);
	rep_str("code", a->text);
	rep_end();
	if (!apply) {
		printf("    changed lines (not applied):\n");
		print_new_lines(src, a->text, 40);
	}
}

/*
 * The macro rewrite (cf_macro.c): off by default.  Without the option
 * macro it runs anyway and is shown as a hint, with its code, when the
 * cost model says it beats what c optimize did without it; with macro
 * it is applied where it is cheaper than the original.  Its failures
 * are reported only when it was asked for (macro, or a contract).
 */
static void
macro_section(const char *src, const char *path, const struct cf_opts *o,
    struct cf_result *r)
{
	struct cf_macro m[32];
	struct cf_arch ars[16], ar;
	int n, k, asked = o->macro || o->contract, na, arch_apply = 0, ka;

	if (o->nomacro)
		return;
	cf_macro_baseline = r->out.p;
	n = cf_macro(src, path, o, m, 32);
	na = cf_arch(src, path, o, ars, 16);
	cf_macro_baseline = NULL;
	memset(&ar, 0, sizeof ar);
	for (ka = 0; ka < na; ka++) {
		struct cf_arch *a = &ars[ka];
		if (a->ok && (o->macro ? a->cost1 < a->cost0 :
		    a->cost1 < 0.95 * (a->costn < a->cost0 ? a->costn : a->cost0))) {
			int ap = o->macro && !arch_apply && (!a->sampled || o->approx);
			for (k = 0; k < n; k++)
				if (m[k].ok && !strcmp(m[k].entry, a->entry) &&
				    m[k].cost1 < a->cost1)
					ap = 0;
			arch_report(src, a, ap, o);
			if (ap) {
				arch_apply = 1;
				ar = *a;
				sb_clear(&r->out);
				sb_puts(&r->out, a->out);
			}
		} else if (!a->ok && asked && o->trace)
			printf("trace: architecture rewrites of %s: %s\n", a->entry,
			    a->why);
		else if (a->ok && o->trace)
			printf("trace: architecture rewrites of %s: %.1f -> %.1f cycles "
			    "per run, c optimize alone %.1f: not shown\n", a->entry,
			    a->cost0, a->cost1, a->costn);
	}
	for (k = 0; k < n; k++) {
		struct cf_macro *x = &m[k];
		/* the hint must beat the better of the original and what c
		 * optimize made of it */
		double ref = x->costn < x->cost0 ? x->costn : x->cost0;
		int gain = x->ok && x->cost1 < x->cost0,
		    beats = x->ok && x->cost1 < 0.95 * ref, apply;
		if (!x->ok) {
			if (!asked)
				continue;
			printf("  macro rewrite%s%s: not done: %s\n", x->entry[0] ?
			    " of " : "", x->entry, x->why);
			rep_obj("macro");
			rep_str("entry", x->entry);
			rep_bool("applied", 0);
			rep_str("why", x->why);
			rep_end();
			continue;
		}
		if (!o->macro && !beats) {
			if (o->trace)
				printf("trace: macro rewrite of %s: %.1f -> %.1f cycles per "
				    "run, c optimize alone %.1f: not shown\n", x->entry,
				    x->cost0, x->cost1, x->costn);
			continue;
		}
		apply = o->macro && gain && (!x->sampled || o->approx) &&
		    !(arch_apply && !strcmp(ar.entry, x->entry));
		printf("  %s (line %d): macro rewrite%s: %s\n", x->entry, x->line,
		    apply ? "" : o->macro && x->sampled && !o->approx && gain ?
		    " (not applied: tested, not proved; approx applies it)" :
		    o->macro ? " (not applied: not cheaper)" :
		    " (a hint: not applied, the option macro applies it)",
		    x->summary);
		if (x->sampled)
			printf("    proof: none, tested: %ld inputs sampled from the "
			    "contract's %s (its corners among them; fitted on half, "
			    "all checked); cost %.1f -> %.1f cycles per run", x->points,
			    sizestr(x->domain), x->cost0, x->cost1);
		else
			printf("    proof: exhaustive over the contract (all %ld inputs "
			    "run through both programs: translation validation); cost "
			    "%.1f -> %.1f cycles per run", x->points, x->cost0, x->cost1);
		if (x->baseline && x->costn != x->cost0)
			printf(" (c optimize alone: %.1f)", x->costn);
		printf("\n");
		if (x->nub)
			printf("    outside the domain: %ld input%s with undefined "
			    "behaviour (any output allowed), e.g. %s\n", x->nub,
			    x->nub == 1 ? "" : "s", x->ub_example);
		if (x->nnoerr)
			printf("    outside the domain: %ld input%s where an error the "
			    "program does not check for would happen, e.g. %s\n",
			    x->nnoerr, x->nnoerr == 1 ? "" : "s", x->noerr_example);
		if (x->example)
			printf("    e.g. %s\n", x->example);
		rep_obj("macro");
		rep_str("entry", x->entry);
		rep_int("line", x->line);
		rep_bool("applied", apply);
		rep_str("what", x->summary);
		rep_str("proof", x->sampled ? "tested" : "exhaustive");
		rep_int("inputs", x->points);
		rep_int("undefined", x->nub);
		rep_int("unchecked_errors", x->nnoerr);
		rep_num("cost_before", x->cost0);
		rep_num("cost_after", x->cost1);
		rep_num("cost_optimize", x->costn);
		rep_str("code", x->func);
		rep_end();
		if (!apply) {
			printf("    code (not applied):\n");
			print_lines("      ", x->func, 60);
			continue;
		}
		{
			/* into c optimize's output: the entry's span there */
			struct cf_unit u2;
			uint32_t from, to;
			int j, done = 0;
			if (load(&u2, r->out.p, path, o->t)) {
				for (j = 0; j < u2.nfn && !done; j++) {
					uint32_t fn = u2.fns[j], s = (uint32_t)u2.A.iv[fn];
					if (u2.tk.file[u2.A.t0[fn]] == 0 &&
					    !strcmp(sym_str(u2.S.name[s]), x->entry) &&
					    cf_span(&u2, fn, &from, &to)) {
						struct sbuf nb = {0};
						sb_printf(&nb, "%.*s", (int)from, r->out.p);
						sb_puts(&nb, x->func);
						sb_puts(&nb, r->out.p + to);
						free(r->out.p);
						r->out = nb;
						done = 1;
					}
				}
				cf_unit_free(&u2);
			}
			if (!done) {
				sb_clear(&r->out);
				sb_puts(&r->out, x->text);
			}
		}
	}
	cf_macro_free(m, n);
	if (na)
		cf_arch_free(ars, na);
}

void
cfront_run(const char *src, const char *path, const struct cf_opts *o)
{
	struct cf_unit u;
	struct cf_result r;
	struct sbuf rep = {0};
	int k, napplied = 0, nex = 0, nsat = 0, ntriv = 0, nkind[CF_PROOF_TESTED + 1];
	int checked = 0;

	struct cf_opts oo = *o;

	memset(nkind, 0, sizeof nkind);
	cf_nrequires = 0;
	cincdir = o->incdir;

	if (o->bench && !o->vectorize && !o->vecstub) {
		/*
		 * bench decides the vectorised loops and the loop-body
		 * rewrites that block vectorisation: each kind applied in a
		 * build of its own, timed against the original as clang
		 * compiles it (3 runs); a function keeps one only if it was
		 * faster by more than 5% in every run, the faster one if both
		 */
		struct cf_opts o1 = *o, o2 = *o;
		struct cf_result r1, r2;
		struct sbuf rep1 = {0};
		int any1 = 0, any2 = 0, q;
		struct {
			char fn[64];
			int has, win;
			double c0, c1;
		} vt[16], bt[16];
		int nvt = 0, nbt = 0, ne, wins, runs, i;
		double c0, c1;

		o1.vectorize = 1;
		if (!load(&u, src, path, o->t))
			return;
		cf_optimize(&u, &o1, &r1);
		for (k = 0; k < r1.nrw; k++)
			any1 |= r1.rw[k].applied && r1.rw[k].proof == CF_PROOF_LANES;
		if (any1)
			cf_check_all(&u, src, r1.out.p, &o1, &rep1, 1, &r1);
		for (k = 0; k < r1.nrw && nvt < 16; k++) {
			if (!r1.rw[k].applied || r1.rw[k].proof != CF_PROOF_LANES)
				continue;
			for (i = 0; i < nvt && strcmp(vt[i].fn, r1.rw[k].func); i++)
				;
			if (i < nvt)
				continue;
			snprintf(vt[nvt].fn, sizeof vt[0].fn, "%s", r1.rw[k].func);
			ne = cf_bench_get(r1.rw[k].func, &c0, &c1, &wins, &runs);
			vt[nvt].has = ne > 0;
			vt[nvt].win = ne && runs && wins == runs;
			vt[nvt].c0 = ne ? c0 / ne : -1;
			vt[nvt].c1 = ne ? c1 / ne : -1;
			nvt++;
		}
		cf_result_free(&r1);
		cf_unit_free(&u);
		sb_clear(&rep1);
		/* the loop-body rewrites, with the vectoriser out */
		o2.novec = 1;
		o2.bodyall = 1;
		if (!load(&u, src, path, o->t))
			return;
		cf_optimize(&u, &o2, &r2);
		for (k = 0; k < r2.nrw; k++)
			any2 |= r2.rw[k].applied && !strcmp(r2.rw[k].kind, "loop body");
		if (any2)
			cf_check_all(&u, src, r2.out.p, &o2, &rep1, 1, &r2);
		for (k = 0; k < r2.nrw && nbt < 16; k++) {
			if (!r2.rw[k].applied || strcmp(r2.rw[k].kind, "loop body"))
				continue;
			for (i = 0; i < nbt && strcmp(bt[i].fn, r2.rw[k].func); i++)
				;
			if (i < nbt)
				continue;
			snprintf(bt[nbt].fn, sizeof bt[0].fn, "%s", r2.rw[k].func);
			ne = cf_bench_get(r2.rw[k].func, &c0, &c1, &wins, &runs);
			bt[nbt].has = ne > 0;
			bt[nbt].win = ne && runs && wins == runs;
			bt[nbt].c0 = ne ? c0 / ne : -1;
			bt[nbt].c1 = ne ? c1 / ne : -1;
			nbt++;
		}
		free(rep1.p);
		cf_result_free(&r2);
		cf_unit_free(&u);
		oo.vectorize = 1;
		oo.bjudged = 1;
		for (i = 0; i < nbt; i++) {
			int vwin = 0;
			for (q = 0; q < nvt; q++)
				if (!strcmp(vt[q].fn, bt[i].fn) && vt[q].win)
					vwin = vt[q].c1 <= bt[i].c1 ? 2 : 1;
			if (bt[i].win && vwin != 2 && oo.nbapply < 16)
				snprintf(oo.bapply[oo.nbapply++], sizeof oo.bapply[0], "%s",
				    bt[i].fn);
			else if (oo.nbveto < 16) {
				snprintf(oo.bveto[oo.nbveto], sizeof oo.bveto[0], "%s",
				    bt[i].fn);
				oo.bveto_c[oo.nbveto][0] = bt[i].c0;
				oo.bveto_c[oo.nbveto][1] = bt[i].c1;
				oo.nbveto++;
			}
		}
		for (q = 0; q < nvt && oo.nvveto < 16; q++) {
			int bwin = 0;
			for (i = 0; i < oo.nbapply; i++)
				bwin |= !strcmp(oo.bapply[i], vt[q].fn);
			if (vt[q].win && !bwin)
				continue;
			snprintf(oo.vveto[oo.nvveto], sizeof oo.vveto[0], "%s", vt[q].fn);
			oo.vveto_c[oo.nvveto][0] = vt[q].c0;
			oo.vveto_c[oo.nvveto][1] = vt[q].c1;
			oo.nvveto++;
		}
		o = &oo;
	}
	if (!load(&u, src, path, o->t))
		return;
	cf_optimize(&u, o, &r);
	print_requires();
	if (o->check || o->bench)
		checked = cf_check_all(&u, src, r.out.p, o, &rep, o->bench, &r);
	for (k = 0; k < r.nrw; k++)
		if (r.rw[k].applied) {
			napplied++;
			nex += r.rw[k].proof == CF_PROOF_EXHAUSTIVE;
			nsat += r.rw[k].proof == CF_PROOF_SAT;
			if (r.rw[k].proof >= 0 && r.rw[k].proof <= CF_PROOF_TESTED)
				nkind[r.rw[k].proof]++;
			ntriv += r.rw[k].trivial;
		}
	rep_begin("c_optimize");
	rep_str("target", o->t->name);
	printf("c optimize: %d function%s, %d rewrite%s proved (%d exhaustive, "
	    "%d by SAT", u.nfn, u.nfn == 1 ? "" : "s",
	    napplied, napplied == 1 ? "" : "s", nex, nsat);
	if (nkind[CF_PROOF_ALGEBRA])
		printf(", %d by algebra", nkind[CF_PROOF_ALGEBRA]);
	if (nkind[CF_PROOF_INDUCTION])
		printf(", %d by induction", nkind[CF_PROOF_INDUCTION]);
	if (nkind[CF_PROOF_STRUCT])
		printf(", %d structural", nkind[CF_PROOF_STRUCT]);
	if (nkind[CF_PROOF_LANES])
		printf(", %d by lanes", nkind[CF_PROOF_LANES]);
	printf(") for %s", o->t->name);
	if (o->timed)
		printf(" in %.1f s", r.seconds);
	printf("\n");
	if (r.cost_before > 0)
		printf("  estimated cost of the rewritten values on %s: %.1f -> "
		    "%.1f cycles%s\n", o->t->name, r.cost_before, r.cost_after,
		    nkind[CF_PROOF_INDUCTION] ? " (loops in closed form not "
		    "counted)" : "");
	if (ntriv)
		printf("  of these, %d give the same machine code as clang -O2 "
		    "makes of the original (listed apart)\n", ntriv);
	{
		/* what ucas's engines contributed (the bridge, cf_bridge.c) */
		int e, na[CF_ENG_N], np[CF_ENG_N], any = 0;
		memset(na, 0, sizeof na);
		memset(np, 0, sizeof np);
		for (k = 0; k < r.nrw; k++)
			for (e = 0; e < CF_ENG_N; e++) {
				const char *q = strstr(r.rw[k].engine, cf_engine_name(e));
				size_t l = strlen(cf_engine_name(e));
				if (!q || (q[l] && q[l] != '+'))
					continue;
				if (r.rw[k].applied)
					na[e]++;
				else if (r.rw[k].info)
					np[e]++;
				any = 1;
			}
		if (any) {
			printf("  engines:");
			rep_obj("engines");
			for (e = 0; e < CF_ENG_N; e++) {
				if (!na[e] && !np[e])
					continue;
				printf(" %s %d", cf_engine_name(e), na[e]);
				if (np[e])
					printf(" (+%d proposed)", np[e]);
				rep_obj(cf_engine_name(e));
				rep_int("applied", na[e]);
				rep_int("proposed", np[e]);
				rep_end();
			}
			rep_end();
			printf("\n");
		}
	}
	report_requires();
	rep_int("rewrites", napplied);
	rep_int("exhaustive", nex);
	rep_int("sat", nsat);
	rep_int("algebra", nkind[CF_PROOF_ALGEBRA]);
	rep_int("induction", nkind[CF_PROOF_INDUCTION]);
	rep_int("structural", nkind[CF_PROOF_STRUCT]);
	rep_int("same_as_clang", ntriv);
	rep_num("cost_before", r.cost_before);
	rep_num("cost_after", r.cost_after);
	rep_list("rewrites");
	{
		int pass;
		for (pass = 0; pass < 3; pass++)
			for (k = 0; k < r.nrw; k++) {
				struct cf_rewrite *w = &r.rw[k];
				int cls = w->info ? 2 : w->trivial ? 1 : 0;
				if (cls != pass)
					continue;
				if (pass == 1 && k == 0)
					;
				rep_obj(NULL);
				rep_str("function", w->func);
				rep_int("line", w->line);
				if (w->info) {
					printf("  %s (line %d): %s: %s\n", w->func, w->line,
					    w->kind, w->proof_text);
					rep_str("status", w->kind);
					rep_str("why", w->proof_text);
					if (w->engine[0]) {
						printf("    engine: %s%s%s\n", w->engine, w->cert ?
						    "; " : "", w->cert ? w->cert : "");
						rep_str("engine", w->engine);
						if (w->cert_kind[0])
							rep_str("certificate_kind", w->cert_kind);
						if (w->cert)
							rep_str("certificate", w->cert);
					}
					if (w->code) {
						printf("    code (not applied):\n");
						print_lines("      ", w->code, 400);
						rep_str("code", w->code);
					}
					rep_end();
					continue;
				}
				printf("  %s (line %d)%s: %s\n", w->func, w->line,
				    w->trivial ? " [same code as clang -O2]" : "",
				    w->steps ? w->steps : w->kind);
				if (w->cost_note && w->cost_after == 0)
					printf("    proof: %s (%s); cost: %s\n",
					    cf_proof_name(w->proof), w->proof_text,
					    w->cost_note);
				else
					printf("    proof: %s (%s); cost %.1f -> %.1f%s%s\n",
					    cf_proof_name(w->proof), w->proof_text,
					    w->cost_before, w->cost_after, w->cost_note ?
					    " " : "", w->cost_note ? w->cost_note : "");
				if (w->engine[0]) {
					printf("    engine: %s%s%s\n", w->engine, w->cert ?
					    "; " : "", w->cert ? w->cert : "");
					rep_str("engine", w->engine);
					if (w->cert_kind[0])
						rep_str("certificate_kind", w->cert_kind);
					if (w->cert)
						rep_str("certificate", w->cert);
				}
				if (w->domain) {
					printf("    over: %s\n", w->domain);
					rep_str("domain", w->domain);
				}
				if (strchr(w->before, '\n') == NULL &&
				    strlen(w->before) < 200) {
					printf("    before: %s\n", w->before);
				}
				if (strchr(w->after, '\n') == NULL)
					printf("    after:  %s\n", w->after);
				rep_str("what", w->steps ? w->steps : w->kind);
				rep_str("proof", cf_proof_name(w->proof));
				rep_str("proof_text", w->proof_text);
				if (w->cost_note)
					rep_str("cost_note", w->cost_note);
				rep_num("cost_before", w->cost_before);
				rep_num("cost_after", w->cost_after);
				rep_str("before", w->before);
				rep_str("after", w->after);
				rep_bool("same_as_clang", w->trivial);
				rep_end();
			}
	}
	rep_end();
	macro_section(src, path, o, &r);
	if (rep.n)
		fputs(rep.p, stdout);
	if (o->check || o->bench)
		rep_bool("check_passed", checked > 0);
	if (nlp_defer && !rep_on && !o->nofile && path &&
	    !strcmp(path, "<block>")) {
		/* the bot: a preview, and the whole as simplified.c */
		printf("optimised C:\n");
		print_lines("  ", r.out.p, 30);
		deliver_file("simplified.c", "text/x-c", r.out.p, r.out.n, 0);
	} else if (o->nofile || !path || !strcmp(path, "<block>")) {
		printf("optimised C:\n");
		print_lines("  ", r.out.p, 400);
		rep_str("code", r.out.p);
	} else {
		char outp[1024];
		const char *dot = strrchr(path, '.');
		FILE *fp;
		snprintf(outp, sizeof outp, "%.*s.opt.c", dot ? (int)(dot - path) :
		    (int)strlen(path), path);
		if (rep_on) {
			rep_file(strrchr(outp, '/') ? strrchr(outp, '/') + 1 : outp,
			    "text/x-c", r.out.p, r.out.n);
			rep_str("code", r.out.p);
		} else if ((fp = fopen(outp, "w")) != NULL) {
			fputs(r.out.p, fp);
			fclose(fp);
			printf("wrote %s\n", outp);
		} else
			printf("error: cannot write %s\n", outp);
	}
	free(rep.p);
	cf_result_free(&r);
	cf_unit_free(&u);
}

static void
cmd_targets(void)
{
	int k, f;
	const struct cf_target *t;

	rep_begin("c_targets");
	rep_list("targets");
	for (k = 0; (t = cf_target_nth(k)) != NULL; k++) {
		printf("  %-15s -march=%-15s %s:", t->name, t->march, t->desc);
		rep_obj(NULL);
		rep_str("name", t->name);
		rep_str("march", t->march);
		for (f = 0; f < CF_NFEAT; f++)
			if (t->feat & CF_F(f))
				printf(" %s", cf_feat_name(f));
		printf("\n");
		rep_end();
	}
	rep_end();
}

/* options from the rest of the line; 0 on a bad option */
static int
parse_opts(char *s, struct cf_opts *o, char *file, size_t fn, int *lower)
{
	char *w, *save = NULL;

	file[0] = 0;
	cf_sched_cost = 0;	/* per command: the option mca */
	for (w = strtok_r(s, " \t", &save); w; w = strtok_r(NULL, " \t", &save)) {
		if (!strcmp(w, "target") || !strcmp(w, "for") || !strcmp(w, "on")) {
			const struct cf_target *t;
			w = strtok_r(NULL, " \t", &save);
			if (w == NULL || (t = cf_target_find(w)) == NULL) {
				char m[160];
				snprintf(m, sizeof m, "c: unknown target %s (c targets "
				    "lists them)", w ? w : "");
				printf("error: %s\n", m);
				rep_error("c_target", m);
				return 0;
			}
			o->t = t;
		} else if (!strcmp(w, "budget")) {
			w = strtok_r(NULL, " \t", &save);
			o->budget = w ? atof(w) : 10;
			if (o->budget < 0.5)
				o->budget = 0.5;
			if (o->budget > 120)
				o->budget = 120;
		} else if (!strcmp(w, "assume")) {
			char *nm = strtok_r(NULL, " \t", &save), *a, *b;
			a = strtok_r(NULL, " \t", &save);
			if (a && !strcmp(a, "in"))
				a = strtok_r(NULL, " \t", &save);
			b = a && strstr(a, "..") ? strstr(a, "..") + 2 :
			    strtok_r(NULL, " \t", &save);
			if (!nm || !a || !b || o->nassume == 16) {
				printf("error: c: assume NAME LO HI\n");
				rep_error("c_option", "c: assume NAME LO HI");
				return 0;
			}
			snprintf(o->assume[o->nassume].name,
			    sizeof o->assume[o->nassume].name, "%s", nm);
			o->assume[o->nassume].lo = strtoll(a, NULL, 0);
			o->assume[o->nassume].hi = strtoll(b, NULL, 0);
			o->nassume++;
		} else if (!strcmp(w, "contract")) {
			static char *ctext;
			w = strtok_r(NULL, " \t", &save);
			free(ctext);
			ctext = w ? slurp(w) : NULL;
			if (ctext == NULL) {
				char m[160];
				snprintf(m, sizeof m, "c: contract FILE (cannot read "
				    "%.100s)", w ? w : "");
				printf("error: %s\n", m);
				rep_error("c_option", m);
				return 0;
			}
			o->contract = ctext;
		} else if (!strcmp(w, "mpoints")) {
			w = strtok_r(NULL, " \t", &save);
			o->mpoints = w ? atol(w) : 0;
			if (o->mpoints < 1 || o->mpoints > (1L << 24)) {
				printf("error: c: mpoints N (1 .. 16777216)\n");
				rep_error("c_option", "c: mpoints N (1 .. 16777216)");
				return 0;
			}
		} else if (!strcmp(w, "incdir")) {
			static char incbuf[512];
			w = strtok_r(NULL, " \t", &save);
			if (!w) {
				printf("error: c: incdir DIR\n");
				rep_error("c_option", "c: incdir DIR");
				return 0;
			}
			snprintf(incbuf, sizeof incbuf, "%s", w);
			o->incdir = incbuf;
		} else if (!strcmp(w, "macro"))
			o->macro = 1;
		else if (!strcmp(w, "nomacro"))
			o->nomacro = 1;
		else if (!strcmp(w, "wrapv"))
			o->wrapv = 1;
		else if (!strcmp(w, "check"))
			o->check = 1;
		else if (!strcmp(w, "bench"))
			o->bench = 1;
		else if (!strcmp(w, "nofile"))
			o->nofile = 1;
		else if (!strcmp(w, "trace"))
			o->trace = 1;
		else if (!strcmp(w, "keep"))
			o->keep = 1;
		else if (!strcmp(w, "timed"))
			o->timed = 1;
		else if (!strcmp(w, "vecstub"))
			o->vecstub = 1;
		else if (!strcmp(w, "vectorize") || !strcmp(w, "vectorise"))
			o->vectorize = 1;
		else if (!strcmp(w, "reassoc"))
			o->reassoc = 1;
		else if (!strcmp(w, "mca"))
			cf_sched_cost = 1;
		else if (!strcmp(w, "approx"))
			o->approx = 1;
		else if (!strcmp(w, "error")) {
			w = strtok_r(NULL, " \t", &save);
			o->error = w ? atof(w) : 0;
			o->approx = 1;
			if (!w || !(o->error > 0)) {
				printf("error: c: error E (a positive bound)\n");
				rep_error("c_option", "c: error E (a positive bound)");
				return 0;
			}
		} else if (!strcmp(w, "steps")) {
			w = strtok_r(NULL, " \t", &save);
			o->synth_steps = w ? atol(w) : 0;
		} else if (!strcmp(w, "ebudget")) {
			w = strtok_r(NULL, " \t", &save);
			o->ebudget = w ? atof(w) : 0;
			if (o->ebudget < 0)
				o->ebudget = 0;
			if (o->ebudget > 600)
				o->ebudget = 600;
		} else if (!strcmp(w, "engines") || !strcmp(w, "engine")) {
			char *list = strtok_r(NULL, " \t", &save), *e, *s2 = NULL;
			o->engines_set = 1;
			o->engines = 0;
			if (list && !strcmp(list, "none"))
				o->engines = 1u << CF_ENG_N;	/* none of them */
			else if (list && strcmp(list, "all"))
				for (e = strtok_r(list, ",", &s2); e;
				    e = strtok_r(NULL, ",", &s2)) {
					int k = cf_engine_find(e);
					if (k < 0) {
						char m[200];
						snprintf(m, sizeof m, "c: unknown engine '%.40s' "
						    "(all, none, or a list of find gates alg ring dio "
						    "gf2 loops bound synth)", e);
						printf("error: %s\n", m);
						rep_error("c_option", m);
						return 0;
					}
					o->engines |= 1u << k;
				}
			else if (!list) {
				printf("error: c: engines all|none|find,gates,...\n");
				rep_error("c_option", "c: engines all|none|find,gates,...");
				return 0;
			}
		}
		else if (!strcmp(w, "lower"))
			*lower = 1;
		else if (!strcmp(w, "this") || !strcmp(w, "code") ||
		    !strcmp(w, "C") || !strcmp(w, "c"))
			;
		else if (file[0] == 0 && (strchr(w, '.') || strchr(w, '/')))
			snprintf(file, fn, "%s", w);
		else {
			char m[160];
			snprintf(m, sizeof m, "c: unknown option '%.100s'", w);
			printf("error: %s\n", m);
			rep_error("c_option", m);
			return 0;
		}
	}
	return 1;
}

int
cfront_line(const char *line)
{
	char rest[2048], file[1024];
	struct cf_opts o;
	int lower = 0;
	char *src, *w;

	ucas_prelude();
	memset(&o, 0, sizeof o);
	o.t = cf_target_default();
	o.budget = 10;
	snprintf(rest, sizeof rest, "%s", line);
	w = rest;
	while (*w == ' ')
		w++;
	if (!strncmp(w, "targets", 7)) {
		cmd_targets();
		return 1;
	}
	if (!strncmp(w, "lower", 5)) {
		lower = 1;
		w += 5;
	} else if (!strncmp(w, "optimize", 8) || !strncmp(w, "optimise", 8))
		w += 8;
	else
		fail("c: optimize, lower or targets");
	if (!parse_opts(w, &o, file, sizeof file, &lower))
		return 1;
	sb_clear(&ctail);
	if (o.contract) {
		char err[300];
		if (!cf_contract_tail(o.contract, &ctail, err, sizeof err)) {
			printf("error: c: %s\n", err);
			rep_error("c_contract", err);
			return 1;
		}
	}
	if (file[0]) {
		src = slurp(file);
		if (src == NULL)
			fail("c: cannot read %s", file);
	} else if (code_block) {
		src = strdup(code_block);
		code_block_used = 1;
		snprintf(file, sizeof file, "<block>");
	} else
		fail("c: a FILE or a ```c block");
	if (lower)
		cmd_lower(src, file, &o);
	else
		cfront_run(src, file, &o);
	free(src);
	return 1;
}

/*
 * nlp.c: a ```c block whose statement is a C command or reads as one
 * ("optimize this C", "c optimize for zen4"): it stays C, not GLSL.
 */
/* the statement a code block belongs to: the last line with text before
 * it (earlier lines are other statements) */
static const char *
last_line(const char *s)
{
	const char *p = s + strlen(s), *e;

	while (p > s && isspace((unsigned char)p[-1]))
		p--;
	e = p;
	while (p > s && p[-1] != '\n')
		p--;
	(void)e;
	return p;
}

int
cfront_claims(const char *stmt, const char *lang)
{
	const char *s = stmt;

	if (s == NULL)
		return 0;
	s = last_line(s);
	while (*s && isspace((unsigned char)*s))
		s++;
	if ((s[0] == 'c' || s[0] == 'C') && isspace((unsigned char)s[1]))
		return 1;
	if (lang && (!strcmp(lang, "c") || !strcmp(lang, "h")) &&
	    (strstr(s, "optimi") || strstr(s, "lower")) &&
	    !strstr(s, "glsl") && !strstr(s, "GLSL") && !strstr(s, "shader"))
		return 1;
	return 0;
}

/* English: "optimize this C [for zen4] [with check]" -> "c optimize ..." */
int cfront_english(const char *stmt, struct sbuf *out);

int
cfront_english(const char *stmt, struct sbuf *out)
{
	const char *const words[] = {"check", "bench", "nofile", "wrapv", NULL};
	int k;
	const struct cf_target *t;

	const char *full = stmt, *end;

	if (!cfront_claims(stmt, "c"))
		return 0;
	stmt = last_line(stmt);
	while (*stmt && isspace((unsigned char)*stmt))
		stmt++;
	if ((stmt[0] == 'c' || stmt[0] == 'C') && isspace((unsigned char)stmt[1]))
		return 0;	/* already a command */
	/* the earlier lines stay as they are; the line becomes the command,
	 * and the newlines after it are kept (line numbers) */
	sb_printf(out, "%.*s", (int)(stmt - full), full);
	for (end = stmt; *end && *end != '\n'; end++)
		;
	sb_puts(out, strstr(stmt, "lower") ? "c lower" : "c optimize");
	for (k = 0; (t = cf_target_nth(k)) != NULL; k++) {
		const char *q = strstr(stmt, t->name);
		if (q && (q == stmt || !isalnum((unsigned char)q[-1])) &&
		    !isalnum((unsigned char)q[strlen(t->name)]) &&
		    q[strlen(t->name)] != '-') {
			sb_printf(out, " target %s", t->name);
			break;
		}
	}
	for (k = 0; words[k]; k++)
		if (strstr(stmt, words[k]))
			sb_printf(out, " %s", words[k]);
	if (strstr(stmt, "test") && !strstr(out->p + (stmt - full), "check"))
		sb_puts(out, " check");
	sb_puts(out, end);
	return 1;
}
