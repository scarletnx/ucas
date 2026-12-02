/* SPDX-License-Identifier: GPL-3.0-or-later */
/*
 * cfront macro-mode structural and algebraic rewrites (included by cf_opt.c).
 *
 * Every pass here runs only under `macro`, preserves exact C99 semantics for
 * every input (proved by SAT, algebra, or structural/runtime guards), and
 * targets patterns baseline LLVM cannot transform on its own:
 *   1. try_widemul_expr   64-bit unsigned `x != 0 && y > m / x` -> 128-bit mul
 *   2. try_ovf_func       portable 64-bit add/sub/mul overflow helpers ->
 *                         __builtin_{add,sub,mul}_overflow (SAT / algebra)
 *   3. try_bitloop        Kernighan popcount / bit-scan loops -> hardware builtins
 *   4. try_noalias_unsw   runtime (uintptr_t) disjointness guard + local const
 *                         struct copy + restrict bindings + loop unswitching
 *                         (defeats C99 char/uint8_t strict-aliasing reloads)
 *   5. try_alloc_hoist    whole-TU fresh-allocation disjointness analysis on
 *                         file-local structs -> restrict pointer hoisting
 *   6. try_monotone_exit  monotone zero-init counter early break when values
 *                         >= K are dead after the loop
 *   7. try_trip_spec      small-trip-count full unrolling for nested inner
 *                         search loops (exact induction variable on exit)
 *   8. try_prefetch       bounds-guarded indirect gather prefetch
 */

/* ---- helpers ---- */

static int mopt_need_stddef;

static int
mopt_is_byte_ty(uint32_t t)
{
	int k = CT.kind[ct_unqual(t)];

	return k == CT_CHAR || k == CT_SCHAR || k == CT_UCHAR;
}

static int
mopt_is_u64_ty(uint32_t t)
{
	ty_t ut = ct_to_ucas(ct_unqual(t));

	return ut != 0 && TYK(ut) == K_UINT && TYW(ut) == 64;
}

static int
mopt_is_s64_ty(uint32_t t)
{
	ty_t ut = ct_to_ucas(ct_unqual(t));

	return ut != 0 && TYK(ut) == K_SINT && TYW(ut) == 64;
}

/* two side-effect-free pure expressions refer to the same id or field */
static int
mopt_same_pure(uint32_t a, uint32_t b)
{
	struct cf_ast *A = &R.u->A;

	a = unsw_strip(a);
	b = unsw_strip(b);
	if (!a || !b || A->kind[a] != A->kind[b])
		return 0;
	switch (A->kind[a]) {
	case CA_ID:
		return A->iv[a] == A->iv[b];
	case CA_MEMBER:
	case CA_ARROW:
		return A->iv[a] == A->iv[b] && mopt_same_pure(A->a[a], A->a[b]);
	}
	return 0;
}

static int
mopt_is_pure_atom(uint32_t n)
{
	struct cf_ast *A = &R.u->A;

	n = unsw_strip(n);
	if (!n)
		return 0;
	if (A->kind[n] == CA_ID)
		return !(CT.qual[A->ty[n]] & CQ_VOLATILE);
	if (A->kind[n] == CA_MEMBER || A->kind[n] == CA_ARROW)
		return !(CT.qual[A->ty[n]] & CQ_VOLATILE) &&
		    mopt_is_pure_atom(A->a[n]);
	return 0;
}

/* ---- 1. unsigned 64-bit wide-multiply overflow: x != 0 && y > m / x ---- */

static int
try_widemul_expr(uint32_t fn, uint32_t n)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t lhs, rhs, x = 0, y = 0, m = 0, div = 0, dx = 0;
	uint32_t from, to, xf, xt, yf, yt, mf, mt;
	struct sbuf out = {0}, before = {0};
	struct cf_rewrite *w;
	int64_t zv;

	(void)fn;
	if (!R.o->macro || A->kind[n] != CA_LAND)
		return 0;
	lhs = unsw_strip(A->a[n]);
	rhs = unsw_strip(A->b[n]);
	/* lhs: x != 0, 0 != x, or x */
	if (A->kind[lhs] == CA_BIN && A->iv[lhs] == CO_NE) {
		if (unsw_const(A->b[lhs], &zv) && zv == 0)
			x = unsw_strip(A->a[lhs]);
		else if (unsw_const(A->a[lhs], &zv) && zv == 0)
			x = unsw_strip(A->b[lhs]);
	} else
		x = lhs;
	if (!mopt_is_pure_atom(x) || !mopt_is_u64_ty(A->ty[x]))
		return 0;
	/* rhs: y > m / x or m / x < y */
	if (A->kind[rhs] != CA_BIN)
		return 0;
	if (A->iv[rhs] == '>') {
		y = unsw_strip(A->a[rhs]);
		div = unsw_strip(A->b[rhs]);
	} else if (A->iv[rhs] == '<') {
		div = unsw_strip(A->a[rhs]);
		y = unsw_strip(A->b[rhs]);
	} else
		return 0;
	if (A->kind[div] != CA_BIN || A->iv[div] != '/')
		return 0;
	m = unsw_strip(A->a[div]);
	dx = unsw_strip(A->b[div]);
	if (!mopt_same_pure(x, dx) || !mopt_is_u64_ty(A->ty[y]) ||
	    !mopt_is_u64_ty(A->ty[m]))
		return 0;
	if (!cf_span(u, n, &from, &to) || !cf_span(u, x, &xf, &xt) ||
	    !cf_span(u, y, &yf, &yt) || !cf_span(u, m, &mf, &mt))
		return 0;
	sb_printf(&out, "((unsigned __int128)(%.*s) * (unsigned __int128)(%.*s) "
	    "> (unsigned __int128)(%.*s))", (int)(yt - yf), u->ftext[0] + yf,
	    (int)(xt - xf), u->ftext[0] + xf, (int)(mt - mf), u->ftext[0] + mf);
	sb_printf(&before, "%.*s", (int)(to - from), u->ftext[0] + from);
	w = add_rw("wide multiply", (int)fn_line(n));
	w->before = before.p;
	w->after = strdup(out.p);
	w->steps = strdup("unsigned 64-bit division overflow test as 128-bit multiply");
	w->proof = CF_PROOF_ALGEBRA;
	snprintf(w->proof_text, sizeof w->proof_text, "for nonnegative 64-bit "
	    "integers: x != 0 && y > floor(m / x) iff x * y > m in 128 bits");
	w->cost_before = R.o->t->c_div64 + 1.0;
	w->cost_after = R.o->t->c_mul + 1.0;
	w->applied = 1;
	mopt_need_stddef = 1;
	add_repl(from, to, out.p, R.fnstart);
	R.r->cost_before += w->cost_before;
	R.r->cost_after += w->cost_after;
	free(out.p);
	return 1;
}

/* ---- 2. signed 64-bit overflow helper functions (add/sub/mul) ---- */

static int
mopt_is_deref_assign(uint32_t st, uint32_t ps_r, int *op, uint32_t ps_a,
    uint32_t ps_b, int *zero_rhs)
{
	struct cf_ast *A = &R.u->A;
	uint32_t e, l, r;
	int64_t kv;

	*zero_rhs = 0;
	if (A->kind[st] != CA_EXPR)
		return 0;
	e = unsw_strip(A->a[st]);
	if (A->kind[e] != CA_ASSIGN || A->iv[e] != '=')
		return 0;
	l = unsw_strip(A->a[e]);
	r = unsw_strip(A->b[e]);
	if (A->kind[l] != CA_DEREF || !unsw_is(A->a[l], ps_r))
		return 0;
	if (unsw_const(r, &kv) && kv == 0) {
		*zero_rhs = 1;
		return 1;
	}
	if (A->kind[r] != CA_BIN)
		return 0;
	if ((A->iv[r] == '+' || A->iv[r] == '*' || A->iv[r] == '-') &&
	    unsw_is(A->a[r], ps_a) && unsw_is(A->b[r], ps_b)) {
		*op = (int)A->iv[r];
		return 1;
	}
	return 0;
}

static int
mopt_is_ret_const(uint32_t st, int64_t want)
{
	struct cf_ast *A = &R.u->A;
	int64_t v;

	return st && A->kind[st] == CA_RETURN && A->a[st] &&
	    unsw_const(A->a[st], &v) && v == want;
}

/* check `(a > 0)` / `(b > 0)` / `x CMP CONST / y` for mul_ovf */
static int
mopt_is_gt0(uint32_t n, uint32_t sym)
{
	struct cf_ast *A = &R.u->A;
	int64_t v;

	n = unsw_strip(n);
	return n && A->kind[n] == CA_BIN && A->iv[n] == '>' &&
	    unsw_is(A->a[n], sym) && unsw_const(A->b[n], &v) && v == 0;
}

static int
mopt_is_div_cmp(uint32_t n, int cmpop, uint32_t lhs_sym, int64_t kconst,
    uint32_t rhs_sym)
{
	struct cf_ast *A = &R.u->A;
	uint32_t rhs;
	int64_t kv;

	n = unsw_strip(n);
	if (!n || A->kind[n] != CA_BIN || A->iv[n] != cmpop ||
	    !unsw_is(A->a[n], lhs_sym))
		return 0;
	rhs = unsw_strip(A->b[n]);
	if (!rhs || A->kind[rhs] != CA_BIN || A->iv[rhs] != '/')
		return 0;
	/* INT64_MIN may parse as (-9223372036854775807L - 1) */
	if (unsw_const(A->a[rhs], &kv)) {
		if (kv != kconst)
			return 0;
	} else {
		uint32_t la = unsw_strip(A->a[rhs]);
		int64_t k1, k2;
		if (kconst != INT64_MIN || A->kind[la] != CA_BIN ||
		    A->iv[la] != '-' || !unsw_const(A->a[la], &k1) ||
		    !unsw_const(A->b[la], &k2) || k1 != -9223372036854775807LL ||
		    k2 != 1)
			return 0;
	}
	return unsw_is(A->b[rhs], rhs_sym);
}

static int
mopt_is_mul_quad_if(uint32_t st, uint32_t pa, uint32_t pb, int pos_a)
{
	struct cf_ast *A = &R.u->A;
	uint32_t cond;

	if (A->kind[st] == CA_BLOCK && A->b[st] == 1)
		st = A->lst[A->a[st]];
	if (A->kind[st] != CA_IF || A->c[st] != 0 || !mopt_is_ret_const(A->b[st], 1))
		return 0;
	cond = unsw_strip(A->a[st]);
	if (A->kind[cond] != CA_COND || !mopt_is_gt0(A->a[cond], pb))
		return 0;
	if (pos_a)
		return mopt_is_div_cmp(A->b[cond], '>', pa, INT64_MAX, pb) &&
		    mopt_is_div_cmp(A->c[cond], '<', pb, INT64_MIN, pa);
	return mopt_is_div_cmp(A->b[cond], '<', pa, INT64_MIN, pb) &&
	    mopt_is_div_cmp(A->c[cond], '<', pb, INT64_MAX, pa);
}

static int
try_ovf_func(uint32_t fn)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t body = A->a[fn], pa, pb, pr, rt, pt, from, to;
	int op = 0, zr = 0;
	const char *an, *bn, *rn, *bi = NULL;
	struct sbuf out = {0}, before = {0}, rty = {0};
	struct cf_rewrite *w;
	struct proof pf;

	if (!R.o->macro || A->d[fn] != 3 || A->kind[body] != CA_BLOCK)
		return 0;
	pa = A->lst[A->c[fn]];
	pb = A->lst[A->c[fn] + 1];
	pr = A->lst[A->c[fn] + 2];
	rt = ct_unqual(CT.base[u->S.ty[(uint32_t)A->iv[fn]]]);
	pt = ct_unqual(u->S.ty[pr]);
	if (!ct_is_int(rt) || !mopt_is_s64_ty(u->S.ty[pa]) ||
	    !mopt_is_s64_ty(u->S.ty[pb]) || CT.kind[pt] != CT_PTR ||
	    !mopt_is_s64_ty(CT.base[pt]) || !cf_span(u, body, &from, &to))
		return 0;
	an = sym_str(u->S.name[pa]);
	bn = sym_str(u->S.name[pb]);
	rn = sym_str(u->S.name[pr]);
	memset(&pf, 0, sizeof pf);

	/* Case A: 3-stmt add_ovf / sub_ovf, proved by SAT */
	if (A->b[body] == 3) {
		uint32_t s0 = A->lst[A->a[body]], s1 = A->lst[A->a[body] + 1],
		    s2 = A->lst[A->a[body] + 2];
		struct cf_value v;
		nid na = 0, nb = 0, res, ovf;
		int k;
		if (A->kind[s0] != CA_IF || A->c[s0] != 0 ||
		    !mopt_is_ret_const(A->b[s0], 1) ||
		    !mopt_is_deref_assign(s1, pr, &op, pa, pb, &zr) || zr ||
		    (op != '+' && op != '-') || !mopt_is_ret_const(s2, 0))
			return 0;
		if (!cf_lower_expr(u, fn, A->a[s0], &v))
			return 0;
		if (v.nleaf != 2)
			return 0;
		for (k = 0; k < 2; k++) {
			if (!strcmp(v.leaf[k].text, an))
				na = mk_var((uint32_t)k, sym_cstr(an), TY(K_SINT, 64));
			else if (!strcmp(v.leaf[k].text, bn))
				nb = mk_var((uint32_t)k, sym_cstr(bn), TY(K_SINT, 64));
		}
		if (!na || !nb)
			return 0;
		if (op == '+') {
			res = mk_bin(O_ADD, na, nb);
			ovf = mk_bin(O_LT, mk_bin(O_AND, mk_bin(O_XOR, na, res),
			    mk_bin(O_XOR, nb, res)), mk_const_i(TY(K_SINT, 64), 0));
			bi = "__builtin_add_overflow";
		} else {
			res = mk_bin(O_SUB, na, nb);
			ovf = mk_bin(O_LT, mk_bin(O_AND, mk_bin(O_XOR, na, nb),
			    mk_bin(O_XOR, na, res)), mk_const_i(TY(K_SINT, 64), 0));
			bi = "__builtin_sub_overflow";
		}
		/* v.e is int (0/1) or bool: match its type */
		if (N.ty[v.e] != TY_BOOL)
			ovf = mk_cast(N.ty[v.e], ovf);
		if (prove(&v, ovf, &pf) != 1)
			return 0;
	}
	/* Case B: 4-stmt division-based mul_ovf, proved algebraically */
	else if (A->b[body] == 4) {
		uint32_t s0 = A->lst[A->a[body]], s1 = A->lst[A->a[body] + 1],
		    s2 = A->lst[A->a[body] + 2], s3 = A->lst[A->a[body] + 3];
		uint32_t c0, b0;
		int64_t z0, z1;
		int zcheck = 0;
		if (A->kind[s0] != CA_IF || A->c[s0] != 0 || A->kind[s1] != CA_IF ||
		    A->c[s1] == 0 || !mopt_is_deref_assign(s2, pr, &op, pa, pb, &zr) ||
		    zr || op != '*' || !mopt_is_ret_const(s3, 0))
			return 0;
		/* s0: if (a == 0 || b == 0) { *r = 0; return 0; } */
		c0 = unsw_strip(A->a[s0]);
		if (A->kind[c0] == CA_LOR) {
			uint32_t l = unsw_strip(A->a[c0]), rr = unsw_strip(A->b[c0]);
			if (A->kind[l] == CA_BIN && A->iv[l] == CO_EQ &&
			    A->kind[rr] == CA_BIN && A->iv[rr] == CO_EQ &&
			    unsw_const(A->b[l], &z0) && z0 == 0 &&
			    unsw_const(A->b[rr], &z1) && z1 == 0 &&
			    ((unsw_is(A->a[l], pa) && unsw_is(A->a[rr], pb)) ||
			    (unsw_is(A->a[l], pb) && unsw_is(A->a[rr], pa))))
				zcheck = 1;
		}
		b0 = A->b[s0];
		if (!zcheck || A->kind[b0] != CA_BLOCK || A->b[b0] != 2 ||
		    !mopt_is_deref_assign(A->lst[A->a[b0]], pr, &op, pa, pb, &zr) ||
		    !zr || !mopt_is_ret_const(A->lst[A->a[b0] + 1], 0))
			return 0;
		if (!mopt_is_gt0(A->a[s1], pa) ||
		    !mopt_is_mul_quad_if(A->b[s1], pa, pb, 1) ||
		    !mopt_is_mul_quad_if(A->c[s1], pa, pb, 0))
			return 0;
		bi = "__builtin_mul_overflow";
		pf.kind = CF_PROOF_ALGEBRA;
		snprintf(pf.text, sizeof pf.text, "exact 64-bit signed multiply "
		    "overflow across all four sign quadrants");
	} else
		return 0;

	ct_str(&rty, ct_unqual(CT.base[pt]), "cf_r");
	sb_printf(&out, "{\n\t%s;\n\tif (%s(%s, %s, &cf_r))\n\t\treturn 1;\n"
	    "\t*%s = cf_r;\n\treturn 0;\n}", rty.p, bi, an, bn, rn);
	sb_printf(&before, "%.*s", (int)(to - from), u->ftext[0] + from);
	w = add_rw("overflow builtin", (int)fn_line(fn));
	w->before = before.p;
	w->after = strdup(out.p);
	w->steps = strdup(bi);
	w->proof = pf.kind;
	snprintf(w->proof_text, sizeof w->proof_text, "%s", pf.text);
	w->cost_before = op == '*' ? R.o->t->c_div64 + 6.0 : 8.0;
	w->cost_after = op == '*' ? R.o->t->c_mul + 1.0 : 2.0;
	w->applied = 1;
	mopt_need_stddef = 1;
	add_repl(from, to, out.p, R.fnstart);
	R.r->cost_before += w->cost_before;
	R.r->cost_after += w->cost_after;
	free(out.p);
	free(rty.p);
	return 1;
}

/* ---- 3. bit-count loops inside statements: popcount & ctz ---- */

static int
try_bitloop(uint32_t fn, uint32_t stmt)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t from, to;

	(void)fn;
	if (!R.o->macro || !cf_span(u, stmt, &from, &to))
		return 0;
	/* for (r = 0; u; u &= u - 1) r++; */
	if (A->kind[stmt] == CA_FOR) {
		uint32_t init = A->a[stmt], cond = unsw_strip(A->b[stmt]),
		    step = unsw_strip(A->c[stmt]), body = A->d[stmt];
		uint32_t rs = 0, us = 0, isym = 0;
		int64_t kv;
		if (body && A->kind[body] == CA_BLOCK && A->b[body] == 1)
			body = A->lst[A->a[body]];
		if (!init || !cond || !step || !body || A->kind[body] != CA_EXPR ||
		    !inc_of(A->a[body], &isym))
			return 0;
		if (A->kind[init] == CA_EXPR)
			init = unsw_strip(A->a[init]);
		else
			init = unsw_strip(init);
		if (A->kind[init] != CA_ASSIGN || A->iv[init] != '=' ||
		    !unsw_is(A->a[init], isym) || !unsw_const(A->b[init], &kv) ||
		    kv != 0)
			return 0;
		rs = isym;
		if (A->kind[cond] == CA_BIN && A->iv[cond] == CO_NE &&
		    unsw_const(A->b[cond], &kv) && kv == 0)
			cond = unsw_strip(A->a[cond]);
		if (A->kind[cond] != CA_ID)
			return 0;
		us = (uint32_t)A->iv[cond];
		if (us == rs || u->S.addr_taken[us] || u->S.addr_taken[rs] ||
		    !ct_is_int(u->S.ty[us]) || ct_is_signed(u->S.ty[us]) ||
		    CT.size[ct_unqual(u->S.ty[us])] > 8 ||
		    !ct_is_int(u->S.ty[rs]))
			return 0;
		/* step: u &= u - 1 */
		if (A->kind[step] != CA_ASSIGN || A->iv[step] != '&' ||
		    !unsw_is(A->a[step], us))
			return 0;
		{
			uint32_t rhs = unsw_strip(A->b[step]);
			if (A->kind[rhs] != CA_BIN || A->iv[rhs] != '-' ||
			    !unsw_is(A->a[rhs], us) || !unsw_const(A->b[rhs], &kv) ||
			    kv != 1)
				return 0;
		}
		{
			struct sbuf out = {0}, before = {0};
			struct cf_rewrite *w;
			const char *rn = sym_str(u->S.name[rs]),
			    *un = sym_str(u->S.name[us]);
			sb_printf(&out, "{ %s = __builtin_popcountll((unsigned long long)(%s)); %s = 0; }",
			    rn, un, un);
			sb_printf(&before, "%.*s", (int)(to - from), u->ftext[0] + from);
			w = add_rw("bitloop popcount", (int)fn_line(stmt));
			w->before = before.p;
			w->after = strdup(out.p);
			w->steps = strdup("Kernighan popcount loop as __builtin_popcountll");
			w->proof = CF_PROOF_ALGEBRA;
			snprintf(w->proof_text, sizeof w->proof_text,
			    "u &= u - 1 clears one set bit per step until u == 0");
			w->cost_before = 32.0;
			w->cost_after = R.o->t->c_bitcnt_hw;
			w->applied = 1;
			add_repl(from, to, out.p, R.fnstart);
			R.r->cost_before += w->cost_before;
			R.r->cost_after += w->cost_after;
			free(out.p);
			return 1;
		}
	}
	/* while (!(u >> r & 1)) r++; */
	if (A->kind[stmt] == CA_WHILE) {
		uint32_t cond = unsw_strip(A->a[stmt]), body = A->b[stmt];
		uint32_t rs = 0, us = 0, sh, band;
		int64_t kv;
		if (body && A->kind[body] == CA_BLOCK && A->b[body] == 1)
			body = A->lst[A->a[body]];
		if (!cond || !body || A->kind[body] != CA_EXPR ||
		    !inc_of(A->a[body], &rs))
			return 0;
		if (A->kind[cond] != CA_LNOT)
			return 0;
		band = unsw_strip(A->a[cond]);
		if (A->kind[band] != CA_BIN || A->iv[band] != '&')
			return 0;
		if (unsw_const(A->b[band], &kv) && kv == 1)
			sh = unsw_strip(A->a[band]);
		else if (unsw_const(A->a[band], &kv) && kv == 1)
			sh = unsw_strip(A->b[band]);
		else
			return 0;
		if (A->kind[sh] != CA_BIN || A->iv[sh] != CO_SHR ||
		    !unsw_is(A->b[sh], rs))
			return 0;
		sh = unsw_strip(A->a[sh]);
		if (A->kind[sh] != CA_ID)
			return 0;
		us = (uint32_t)A->iv[sh];
		if (us == rs || u->S.addr_taken[us] || u->S.addr_taken[rs] ||
		    !ct_is_int(u->S.ty[us]) || ct_is_signed(u->S.ty[us]) ||
		    CT.size[ct_unqual(u->S.ty[us])] > 8)
			return 0;
		{
			struct sbuf out = {0}, before = {0};
			struct cf_rewrite *w;
			const char *rn = sym_str(u->S.name[rs]),
			    *un = sym_str(u->S.name[us]);
			sb_printf(&out, "{ unsigned long long cf_m = "
			    "(unsigned long long)(%s) >> (unsigned)(%s); "
			    "if (cf_m) %s += __builtin_ctzll(cf_m); }",
			    un, rn, rn);
			sb_printf(&before, "%.*s", (int)(to - from), u->ftext[0] + from);
			w = add_rw("bitloop ctz", (int)fn_line(stmt));
			w->before = before.p;
			w->after = strdup(out.p);
			w->steps = strdup("trailing-zero scan loop as __builtin_ctzll");
			w->proof = CF_PROOF_ALGEBRA;
			snprintf(w->proof_text, sizeof w->proof_text,
			    "first set bit at or above r equals r + ctz(u >> r)");
			w->cost_before = 24.0;
			w->cost_after = R.o->t->c_bitcnt_hw;
			w->applied = 1;
			add_repl(from, to, out.p, R.fnstart);
			R.r->cost_before += w->cost_before;
			R.r->cost_after += w->cost_after;
			free(out.p);
			return 1;
		}
	}
	return 0;
}

/* ---- 4. whole-TU fresh-allocation disjointness analysis ---- */

#define MOPT_MAXF 256
static struct {
	const struct cf_unit *u;
	uint32_t field[MOPT_MAXF];	/* CT.fname/fty index of fresh-alloc field */
	uint32_t st[MOPT_MAXF];		/* owning CT_STRUCT type */
	int n;
} FA;

static int
mopt_is_alloc_call(uint32_t n)
{
	struct cf_ast *A = &R.u->A;
	uint32_t cal;
	const char *nm;

	n = unsw_strip(n);
	if (!n)
		return 0;
	if (A->kind[n] == CA_CAST)
		n = unsw_strip(A->a[n]);
	if (A->kind[n] == CA_NUM && A->iv[n] == 0)
		return 1;
	if (A->kind[n] != CA_CALL)
		return 0;
	cal = unsw_strip(A->a[n]);
	if (A->kind[cal] != CA_ID)
		return 0;
	nm = sym_str(R.u->S.name[(uint32_t)A->iv[cal]]);
	return !strcmp(nm, "malloc") || !strcmp(nm, "calloc") ||
	    !strcmp(nm, "realloc") || !strcmp(nm, "xmalloc") ||
	    !strcmp(nm, "xcalloc") || !strcmp(nm, "xrealloc");
}

static int
mopt_ty_mentions(uint32_t ty, uint32_t st, int depth)
{
	uint32_t k;

	if (depth > 6 || ty == NOTOK)
		return 0;
	ty = ct_unqual(ty);
	if (ty == st)
		return 1;
	if (CT.kind[ty] == CT_PTR || CT.kind[ty] == CT_ARRAY)
		return mopt_ty_mentions(CT.base[ty], st, depth + 1);
	if (CT.kind[ty] == CT_FUNC) {
		if (mopt_ty_mentions(CT.base[ty], st, depth + 1))
			return 1;
		for (k = 0; k < CT.nf[ty]; k++)
			if (mopt_ty_mentions(CT.fty[CT.fst[ty] + k], st, depth + 1))
				return 1;
	}
	return 0;
}

static void
mopt_scan_fresh_allocs(void)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t t, s, n, f;

	if (FA.u == u)
		return;
	FA.u = u;
	FA.n = 0;
	for (t = 0; t < CT.n && FA.n < MOPT_MAXF; t++) {
		int exported = 0;
		if (CT.kind[t] != CT_STRUCT || CT.qual[t] != 0 || !CT.complete[t])
			continue;
		for (s = 0; s < u->S.n; s++) {
			if ((u->S.kind[s] == CS_FUNC || u->S.kind[s] == CS_GLOBAL) &&
			    u->S.stclass[s] != 's' && mopt_ty_mentions(u->S.ty[s], t, 0)) {
				exported = 1;
				break;
			}
		}
		if (exported)
			continue;
		for (f = 0; f < CT.nf[t] && FA.n < MOPT_MAXF; f++) {
			uint32_t fi = CT.fst[t] + f, ft = ct_unqual(CT.fty[fi]);
			int ok = 1, assigned = 0;
			if (CT.kind[ft] != CT_PTR)
				continue;
			/* avoid pointers to anonymous structs or function pointers */
			{
				uint32_t bt = ct_unqual(CT.base[ft]);
				if (CT.kind[bt] == CT_FUNC ||
				    ((CT.kind[bt] == CT_STRUCT || CT.kind[bt] == CT_UNION ||
				    CT.kind[bt] == CT_ENUM) && !CT.tag[bt]))
					continue;
			}
			for (n = 1; n < A->n && ok; n++) {
				if (A->kind[n] == CA_ADDR) {
					uint32_t a = unsw_strip(A->a[n]);
					if ((A->kind[a] == CA_MEMBER || A->kind[a] == CA_ARROW) &&
					    (uint32_t)A->iv[a] == fi)
						ok = 0;
				} else if (A->kind[n] == CA_ASSIGN) {
					uint32_t l = unsw_strip(A->a[n]);
					if ((A->kind[l] == CA_MEMBER || A->kind[l] == CA_ARROW) &&
					    (uint32_t)A->iv[l] == fi) {
						assigned = 1;
						if (A->iv[n] != '=' || !mopt_is_alloc_call(A->b[n]))
							ok = 0;
					}
				} else if (A->kind[n] == CA_POSTINC || A->kind[n] == CA_POSTDEC ||
				    A->kind[n] == CA_PREINC || A->kind[n] == CA_PREDEC) {
					uint32_t l = unsw_strip(A->a[n]);
					if ((A->kind[l] == CA_MEMBER || A->kind[l] == CA_ARROW) &&
					    (uint32_t)A->iv[l] == fi)
						ok = 0;
				}
			}
			if (ok && assigned) {
				FA.field[FA.n] = fi;
				FA.st[FA.n] = t;
				FA.n++;
			}
		}
	}
}

static int
mopt_is_fresh_field(uint32_t fi)
{
	int k;

	for (k = 0; k < FA.n; k++)
		if (FA.field[k] == fi)
			return 1;
	return 0;
}

/* is field fi written anywhere in [t0, t1] or transitively in callees? */
static int
mopt_field_written(uint32_t fi, uint32_t t0, uint32_t t1, uint32_t *seen,
    int nseen)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t lo, hi, i;

	unsw_slice(t0, t1, &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t n = unsw_ord[i];
		int k = A->kind[n];
		if (!unsw_in(n, t0, t1))
			continue;
		if (k == CA_ASSIGN || k == CA_POSTINC || k == CA_POSTDEC ||
		    k == CA_PREINC || k == CA_PREDEC) {
			uint32_t l = unsw_strip(A->a[n]);
			if ((A->kind[l] == CA_MEMBER || A->kind[l] == CA_ARROW) &&
			    (uint32_t)A->iv[l] == fi)
				return 1;
		} else if (k == CA_CALL) {
			uint32_t cal = unsw_strip(A->a[n]), cs, cfn;
			int j;
			if (A->kind[cal] != CA_ID)
				return 1;
			cs = (uint32_t)A->iv[cal];
			cfn = u->S.decl[cs];
			if (u->S.kind[cs] != CS_FUNC || cfn == 0 ||
			    A->kind[cfn] != CA_FUNC) {
				const char *cn = sym_str(u->S.name[cs]);
				if (!strcmp(cn, "memset") || !strcmp(cn, "memcpy") ||
				    !strcmp(cn, "memmove") || !strcmp(cn, "free") ||
				    !strcmp(cn, "xmalloc") || !strcmp(cn, "xcalloc") ||
				    !strcmp(cn, "xrealloc") || !strcmp(cn, "malloc") ||
				    !strcmp(cn, "calloc") || !strcmp(cn, "realloc"))
					continue;
				return 1;
			}
			for (j = 0; j < nseen && seen[j] != cfn; j++)
				;
			if (j == nseen && nseen < 16) {
				seen[nseen] = cfn;
				if (mopt_field_written(fi, A->t0[cfn], A->t1[cfn],
				    seen, nseen + 1))
					return 1;
			}
		}
	}
	return 0;
}

/* is field fi read or written inside any callee called in [t0, t1]? */
static int
mopt_field_used_in_callees(uint32_t fi, uint32_t t0, uint32_t t1,
    uint32_t *seen, int nseen, int in_callee)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t lo, hi, i;

	unsw_slice(t0, t1, &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t n = unsw_ord[i];
		int k = A->kind[n];
		if (!unsw_in(n, t0, t1))
			continue;
		if (in_callee && (k == CA_MEMBER || k == CA_ARROW) &&
		    (uint32_t)A->iv[n] == fi)
			return 1;
		if (k == CA_CALL) {
			uint32_t cal = unsw_strip(A->a[n]), cs, cfn;
			int j;
			if (A->kind[cal] != CA_ID)
				return 1;
			cs = (uint32_t)A->iv[cal];
			cfn = u->S.decl[cs];
			if (u->S.kind[cs] != CS_FUNC || cfn == 0 ||
			    A->kind[cfn] != CA_FUNC) {
				const char *cn = sym_str(u->S.name[cs]);
				if (!strcmp(cn, "memset") || !strcmp(cn, "memcpy") ||
				    !strcmp(cn, "memmove") || !strcmp(cn, "free") ||
				    !strcmp(cn, "xmalloc") || !strcmp(cn, "xcalloc") ||
				    !strcmp(cn, "xrealloc") || !strcmp(cn, "malloc") ||
				    !strcmp(cn, "calloc") || !strcmp(cn, "realloc"))
					continue;
				return 1;
			}
			for (j = 0; j < nseen && seen[j] != cfn; j++)
				;
			if (j == nseen) {
				if (nseen >= 16)
					return 1;
				seen[nseen] = cfn;
				if (mopt_field_used_in_callees(fi, A->t0[cfn],
				    A->t1[cfn], seen, nseen + 1, 1))
					return 1;
			}
		}
	}
	return 0;
}

/* is any element of field fi's pointed-to memory written anywhere in [t0, t1]
 * or transitively in callees? (conservatively 1 if unknown call or write) */
static int
mopt_field_mem_written(uint32_t fi, uint32_t t0, uint32_t t1, uint32_t *seen,
    int nseen)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t lo, hi, i;

	unsw_slice(t0, t1, &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t n = unsw_ord[i];
		int k = A->kind[n];
		if (!unsw_in(n, t0, t1))
			continue;
		if (k == CA_ASSIGN || k == CA_POSTINC || k == CA_POSTDEC ||
		    k == CA_PREINC || k == CA_PREDEC) {
			uint32_t l = unsw_strip(A->a[n]);
			if (A->kind[l] == CA_INDEX || A->kind[l] == CA_DEREF) {
				uint32_t b = unsw_strip(A->a[l]);
				if ((A->kind[b] == CA_MEMBER || A->kind[b] == CA_ARROW) &&
				    (uint32_t)A->iv[b] == fi)
					return 1;
			}
		} else if (k == CA_CALL) {
			uint32_t cal = unsw_strip(A->a[n]), cs, cfn;
			int j;
			if (A->kind[cal] != CA_ID)
				return 1;
			cs = (uint32_t)A->iv[cal];
			cfn = u->S.decl[cs];
			if (u->S.kind[cs] != CS_FUNC || cfn == 0 ||
			    A->kind[cfn] != CA_FUNC) {
				const char *cn = sym_str(u->S.name[cs]);
				if (!strcmp(cn, "memset") || !strcmp(cn, "memcpy") ||
				    !strcmp(cn, "memmove"))
					return 1;
				if (!strcmp(cn, "free") || !strcmp(cn, "xmalloc") ||
				    !strcmp(cn, "xcalloc") || !strcmp(cn, "xrealloc") ||
				    !strcmp(cn, "malloc") || !strcmp(cn, "calloc") ||
				    !strcmp(cn, "realloc"))
					continue;
				return 1;
			}
			for (j = 0; j < nseen && seen[j] != cfn; j++)
				;
			if (j == nseen) {
				if (nseen >= 16)
					return 1;
				seen[nseen] = cfn;
				if (mopt_field_mem_written(fi, A->t0[cfn],
				    A->t1[cfn], seen, nseen + 1))
					return 1;
			}
		}
	}
	return 0;
}

/* ---- 5. runtime disjointness guard + local struct copy + unswitch ---- */

struct mopt_sub {
	uint32_t from, to;
	const char *rep;
};

static int
cmp_msub(const void *x, const void *y)
{
	const struct mopt_sub *a = x, *b = y;

	return a->from < b->from ? -1 : a->from > b->from;
}

/* apply sorted non-overlapping text substitutions to [from, to) */
static void
mopt_emit_sub(struct sbuf *out, const char *src, uint32_t from, uint32_t to,
    struct mopt_sub *subs, int nsub)
{
	uint32_t pos = from;
	int k;

	if (nsub > 1)
		xsort(subs, (size_t)nsub, sizeof *subs, cmp_msub);
	for (k = 0; k < nsub; k++) {
		if (subs[k].from < pos || subs[k].to > to)
			continue;
		sb_printf(out, "%.*s%s", (int)(subs[k].from - pos), src + pos,
		    subs[k].rep);
		pos = subs[k].to;
	}
	sb_printf(out, "%.*s", (int)(to - pos), src + pos);
}

/* check if a callee parameter k is const-qualified pointer to struct */
static int
mopt_param_const_struct(uint32_t call, uint32_t k)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t cal = unsw_strip(A->a[call]), cs, cfn, ps, pt;

	if (A->kind[cal] != CA_ID)
		return 0;
	cs = (uint32_t)A->iv[cal];
	cfn = u->S.decl[cs];
	if (u->S.kind[cs] != CS_FUNC || cfn == 0 || A->kind[cfn] != CA_FUNC ||
	    k >= A->d[cfn])
		return 0;
	ps = A->lst[A->c[cfn] + k];
	pt = ct_unqual(u->S.ty[ps]);
	return CT.kind[pt] == CT_PTR && (CT.qual[CT.base[pt]] & CQ_CONST) != 0 &&
	    CT.kind[ct_unqual(CT.base[pt])] == CT_STRUCT;
}

/* unswitch loop using Ub while simultaneously applying pointer/struct subs */
static int
unsw_emit_with_subs(uint32_t fn, uint32_t loop, const struct mopt_sub *base,
    int nbase, struct sbuf *out)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t t0 = A->t0[loop], t1 = A->t1[loop], from, to, lo, hi, i;
	struct unsw Ub;
	struct sbuf ty = {0};
	uint32_t *use = NULL;
	int nuse = 0, k, j;

	if (!cf_span(u, loop, &from, &to) || !unsw_select(fn, loop, &Ub) ||
	    !unsw_tyname(u->S.ty[Ub.sym], &ty)) {
		free(ty.p);
		return 0;
	}
	unsw_slice(t0, t1, &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t f, t, n = unsw_ord[i];
		if (A->kind[n] != CA_ID || (uint32_t)A->iv[n] != Ub.sym ||
		    !unsw_in(n, t0, t1) || !cf_span(u, n, &f, &t) || f < from ||
		    t > to)
			continue;
		use = xrealloc(use, (size_t)(nuse + 1) * 2 * sizeof *use);
		use[2 * nuse] = f;
		use[2 * nuse + 1] = t;
		nuse++;
	}
	sb_printf(out, "switch (%s) {\n", sym_str(u->S.name[Ub.sym]));
	for (k = 0; k <= Ub.nv; k++) {
		struct mopt_sub *all = xmalloc((size_t)(nbase + nuse + 1) *
		    sizeof *all);
		struct sbuf lit = {0};
		int na = 0;
		for (j = 0; j < nbase; j++)
			all[na++] = base[j];
		if (k < Ub.nv) {
			sb_puts(out, "case ");
			unsw_lit(out, Ub.v[k]);
			sb_puts(out, ": {\n");
			sb_printf(&lit, "((%s)", ty.p);
			unsw_lit(&lit, Ub.v[k]);
			sb_puts(&lit, ")");
			for (j = 0; j < nuse; j++) {
				all[na].from = use[2 * j];
				all[na].to = use[2 * j + 1];
				all[na].rep = lit.p;
				na++;
			}
		} else
			sb_puts(out, "default: {\n");
		mopt_emit_sub(out, u->ftext[0], from, to, all, na);
		sb_puts(out, "\n} break;\n");
		free(lit.p);
		free(all);
	}
	sb_puts(out, "}");
	free(ty.p);
	free(use);
	return 1;
}

/*
 * For a counted loop `for (i = 0; i < N; i++)` that writes through a byte
 * pointer (char/uint8_t, which aliases everything under C99 6.5p7) and reads
 * other pointers or const struct pointers (e.g. plan_run's `of[i]` + `t, ta`):
 * emit an O(1) (uintptr_t) non-overlap guard, copy invariant const structs
 * to locals, bind restrict pointers, and unswitch inside the fast path.
 */
static int
try_noalias_unsw(uint32_t fn, uint32_t loop, struct cf_emit *em)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t t0 = A->t0[loop], t1 = A->t1[loop], from, to, lo, hi, i;
	uint32_t init, cond, step, ivar = NOTOK, nvar = NOTOK;
	uint32_t wr[8], rd[8], sp[4];
	int nwr = 0, nrd = 0, nsp = 0, has_byte_wr = 0, k, j;
	int64_t kv;
	struct sbuf out = {0}, before = {0}, fast = {0};
	struct mopt_sub *subs = NULL;
	int nsub = 0;
	char wname[8][72], rname[8][72], sname[4][72];
	struct cf_rewrite *w;

	(void)em;
	if (!R.o->macro || A->kind[loop] != CA_FOR ||
	    !cf_span(u, loop, &from, &to) || !unsw_copyable(loop))
		return 0;
	/* must be `for (i = 0; i < N; i++)` */
	init = A->a[loop];
	cond = unsw_strip(A->b[loop]);
	step = unsw_strip(A->c[loop]);
	if (!init || !cond || !step || !inc_of(step, &ivar))
		return 0;
	if (A->kind[init] == CA_EXPR)
		init = unsw_strip(A->a[init]);
	else
		init = unsw_strip(init);
	if (A->kind[init] != CA_ASSIGN || A->iv[init] != '=' ||
	    !unsw_is(A->a[init], ivar) || !unsw_const(A->b[init], &kv) || kv != 0)
		return 0;
	if (A->kind[cond] != CA_BIN || A->iv[cond] != '<' ||
	    !unsw_is(A->a[cond], ivar))
		return 0;
	{
		uint32_t rn = unsw_strip(A->b[cond]);
		if (A->kind[rn] != CA_ID)
			return 0;
		nvar = (uint32_t)A->iv[rn];
		if (!ct_is_int(u->S.ty[nvar]) || unsw_written(nvar, t0, t1))
			return 0;
	}
	if (unsw_written(ivar, A->t0[A->d[loop]], A->t1[A->d[loop]]))
		return 0;

	/* scan body for indexed pointer writes/reads p[i] and const struct ptrs */
	unsw_slice(A->t0[A->d[loop]], A->t1[A->d[loop]], &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t n = unsw_ord[i];
		int kind = A->kind[n];
		if (!unsw_in(n, A->t0[A->d[loop]], A->t1[A->d[loop]]))
			continue;
		if (kind == CA_ASSIGN) {
			uint32_t l = unsw_strip(A->a[n]);
			if (A->kind[l] == CA_INDEX && unsw_is(A->b[l], ivar)) {
				uint32_t b = unsw_strip(A->a[l]);
				if (A->kind[b] == CA_ID) {
					uint32_t s = (uint32_t)A->iv[b];
					uint32_t bt = ct_unqual(u->S.ty[s]);
					if ((u->S.kind[s] == CS_LOCAL || u->S.kind[s] == CS_PARAM) &&
					    CT.kind[bt] == CT_PTR && !u->S.addr_taken[s] &&
					    !unsw_written(s, t0, t1) && ct_is_scalar(CT.base[bt])) {
						if (mopt_is_byte_ty(CT.base[bt]))
							has_byte_wr = 1;
						for (k = 0; k < nwr && wr[k] != s; k++)
							;
						if (k == nwr && nwr < 8)
							wr[nwr++] = s;
					}
				}
			}
		} else if (kind == CA_INDEX && unsw_is(A->b[n], ivar)) {
			uint32_t b = unsw_strip(A->a[n]);
			if (A->kind[b] == CA_ID) {
				uint32_t s = (uint32_t)A->iv[b];
				uint32_t bt = ct_unqual(u->S.ty[s]);
				if ((u->S.kind[s] == CS_LOCAL || u->S.kind[s] == CS_PARAM) &&
				    CT.kind[bt] == CT_PTR && !u->S.addr_taken[s] &&
				    !unsw_written(s, t0, t1) && ct_is_scalar(CT.base[bt])) {
					for (k = 0; k < nrd && rd[k] != s; k++)
						;
					if (k == nrd && nrd < 8)
						rd[nrd++] = s;
				}
			}
		} else if (kind == CA_CALL) {
			uint32_t q;
			for (q = 0; q < A->c[n]; q++) {
				uint32_t arg = unsw_strip(A->lst[A->b[n] + q]);
				if (A->kind[arg] == CA_ID && mopt_param_const_struct(n, q)) {
					uint32_t s = (uint32_t)A->iv[arg];
					uint32_t bt = ct_unqual(u->S.ty[s]);
					if ((u->S.kind[s] == CS_LOCAL || u->S.kind[s] == CS_PARAM) &&
					    CT.kind[bt] == CT_PTR &&
					    CT.kind[ct_unqual(CT.base[bt])] == CT_STRUCT &&
					    CT.tag[ct_unqual(CT.base[bt])] &&
					    CT.complete[ct_unqual(CT.base[bt])] &&
					    CT.size[ct_unqual(CT.base[bt])] <= 128 &&
					    !u->S.addr_taken[s] && !unsw_written(s, t0, t1)) {
						for (k = 0; k < nsp && sp[k] != s; k++)
							;
						if (k == nsp && nsp < 4)
							sp[nsp++] = s;
					}
				}
			}
		}
	}
	/* remove any written pointer from read-only list */
	for (k = 0; k < nrd; ) {
		for (j = 0; j < nwr && wr[j] != rd[k]; j++)
			;
		if (j < nwr)
			rd[k] = rd[--nrd];
		else
			k++;
	}
	/* only trigger when there is a real byte-write aliasing hazard AND either
	 * a const struct pointer or at least one separate read/write pointer */
	if (!has_byte_wr || nwr == 0 || (nsp == 0 && nrd == 0 && nwr < 2))
		return 0;
	/* ensure every sp[] and wr[]/rd[] variable is only read as an indexed
	 * pointer or const-struct call arg inside the loop */
	for (k = 0; k < nwr; k++)
		snprintf(wname[k], sizeof wname[0], "cf_w%d", k);
	for (k = 0; k < nrd; k++)
		snprintf(rname[k], sizeof rname[0], "cf_r%d", k);
	for (k = 0; k < nsp; k++)
		snprintf(sname[k], sizeof sname[0], "(&cf_s%d)", k);

	/* collect substitutions for all occurrences inside loop */
	unsw_slice(t0, t1, &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t n = unsw_ord[i], f0, f1, s;
		const char *rep = NULL;
		if (A->kind[n] != CA_ID || !unsw_in(n, t0, t1) ||
		    !cf_span(u, n, &f0, &f1) || f0 < from || f1 > to)
			continue;
		s = (uint32_t)A->iv[n];
		for (k = 0; k < nwr && !rep; k++)
			if (wr[k] == s)
				rep = wname[k];
		for (k = 0; k < nrd && !rep; k++)
			if (rd[k] == s)
				rep = rname[k];
		for (k = 0; k < nsp && !rep; k++)
			if (sp[k] == s)
				rep = sname[k];
		if (!rep)
			continue;
		subs = xrealloc(subs, (size_t)(nsub + 1) * sizeof *subs);
		subs[nsub].from = f0;
		subs[nsub].to = f1;
		subs[nsub].rep = rep;
		nsub++;
	}
	if (nsub == 0) {
		free(subs);
		return 0;
	}

	/* emit fast-path loop body with substitutions (and compose unswitching
	 * if a loop-invariant selector is present) */
	sb_puts(&fast, "");
	if (!unsw_emit_with_subs(fn, loop, subs, nsub, &fast))
		mopt_emit_sub(&fast, u->ftext[0], from, to, subs, nsub);
	free(subs);

	/* build O(1) runtime (uintptr_t) non-overlap guard */
	{
		const char *nn = sym_str(u->S.name[nvar]);
		sb_printf(&out, "{ if ((%s) > 0", nn);
		for (j = 0; j < nsp; j++)
			sb_printf(&out, " && (%s) != 0", sym_str(u->S.name[sp[j]]));
		for (k = 0; k < nwr; k++) {
			const char *wn = sym_str(u->S.name[wr[k]]);
			sb_printf(&out, " && (uintptr_t)(%s) <= (uintptr_t)(%s) + "
			    "(size_t)(%s) * sizeof(*(%s))", wn, wn, nn, wn);
			for (j = k + 1; j < nwr; j++) {
				const char *w2 = sym_str(u->S.name[wr[j]]);
				sb_printf(&out, " && ((uintptr_t)(%s) + (size_t)(%s) * "
				    "sizeof(*(%s)) <= (uintptr_t)(%s) || (uintptr_t)(%s) + "
				    "(size_t)(%s) * sizeof(*(%s)) <= (uintptr_t)(%s))",
				    wn, nn, wn, w2, w2, nn, w2, wn);
			}
			for (j = 0; j < nrd; j++) {
				const char *rn = sym_str(u->S.name[rd[j]]);
				sb_printf(&out, " && ((uintptr_t)(%s) + (size_t)(%s) * "
				    "sizeof(*(%s)) <= (uintptr_t)(%s) || (uintptr_t)(%s) + "
				    "(size_t)(%s) * sizeof(*(%s)) <= (uintptr_t)(%s))",
				    wn, nn, wn, rn, rn, nn, rn, wn);
			}
			for (j = 0; j < nsp; j++) {
				const char *sn = sym_str(u->S.name[sp[j]]);
				sb_printf(&out, " && ((uintptr_t)(%s) + (size_t)(%s) * "
				    "sizeof(*(%s)) <= (uintptr_t)(%s) || (uintptr_t)(%s) + "
				    "sizeof(*(%s)) <= (uintptr_t)(%s))",
				    wn, nn, wn, sn, sn, sn, wn);
			}
		}
		sb_puts(&out, ") {\n");
		for (k = 0; k < nsp; k++) {
			struct sbuf td = {0};
			char nm[32];
			snprintf(nm, sizeof nm, "cf_s%d", k);
			ct_str(&td, ct_unqual(CT.base[ct_unqual(u->S.ty[sp[k]])]), nm);
			sb_printf(&out, "\tconst %s = *(%s);\n", td.p,
			    sym_str(u->S.name[sp[k]]));
			free(td.p);
		}
		for (k = 0; k < nwr; k++) {
			struct sbuf td = {0};
			uint32_t pt = ct_qual(ct_unqual(u->S.ty[wr[k]]), CQ_RESTRICT);
			ct_str(&td, pt, wname[k]);
			sb_printf(&out, "\t%s = (%s);\n", td.p,
			    sym_str(u->S.name[wr[k]]));
			free(td.p);
		}
		for (k = 0; k < nrd; k++) {
			struct sbuf td = {0};
			uint32_t pt = ct_qual(ct_unqual(u->S.ty[rd[k]]), CQ_RESTRICT);
			ct_str(&td, pt, rname[k]);
			sb_printf(&out, "\t%s = (%s);\n", td.p,
			    sym_str(u->S.name[rd[k]]));
			free(td.p);
		}
		sb_printf(&out, "\t%s\n", fast.p);
		sb_printf(&out, "} else {\n\t%.*s\n} }", (int)(to - from),
		    u->ftext[0] + from);
	}
	sb_printf(&before, "%.*s", (int)(to - from), u->ftext[0] + from);
	w = add_rw("noalias", (int)fn_line(loop));
	w->before = before.p;
	w->after = strdup(out.p);
	{
		char why[220];
		snprintf(why, sizeof why, "runtime non-overlap guard with %d "
		    "restrict pointers and %d scalarised const structs",
		    nwr + nrd, nsp);
		w->steps = strdup(why);
	}
	w->proof = CF_PROOF_STRUCT;
	snprintf(w->proof_text, sizeof w->proof_text, "uintptr_t interval checks "
	    "prove pairwise disjointness before binding restrict pointers and "
	    "copying invariant structs; aliased calls take the original loop");
	w->cost_note = strdup("eliminates byte-pointer aliasing reloads");
	w->cost_before = w->cost_after = 0;
	w->applied = 1;
	mopt_need_stddef = 1;
	add_repl(from, to, out.p, R.fnstart);
	free(out.p);
	free(fast.p);
	return 1;
}

/* ---- 6. monotone-counter early exit ---- */

/*
 * Inside an enclosing block B:
 *   int u = 0; ...
 *   for/while (...) { ... u++; ... }
 *   if (flag) continue;
 *   if (u == 0) ...;
 *   if (u == 1) ...;
 * When the loop has no memory writes / side-effecting calls, u starts at 0,
 * is only incremented by 1 inside the loop, and every statement after the
 * loop in B either skips (continue) or runs only for u < K (K <= 4):
 * breaking as soon as u >= K is exact for every input.
 */
static int
mopt_loop_side_effect_free(uint32_t t0, uint32_t t1, uint32_t *seen_fn,
    int nseen)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t lo, hi, i;

	unsw_slice(t0, t1, &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t n = unsw_ord[i];
		int k = A->kind[n];
		if (!unsw_in(n, t0, t1))
			continue;
		if (k == CA_ASSIGN || k == CA_POSTINC || k == CA_POSTDEC ||
		    k == CA_PREINC || k == CA_PREDEC) {
			uint32_t l = unsw_strip(A->a[n]);
			if (A->kind[l] != CA_ID || u->S.kind[(uint32_t)A->iv[l]] != CS_LOCAL)
				return 0;
		} else if (k == CA_CALL) {
			uint32_t cal = unsw_strip(A->a[n]), cs, cfn;
			int j;
			if (A->kind[cal] != CA_ID)
				return 0;
			cs = (uint32_t)A->iv[cal];
			cfn = u->S.decl[cs];
			if (u->S.kind[cs] != CS_FUNC || cfn == 0 ||
			    A->kind[cfn] != CA_FUNC)
				return 0;
			for (j = 0; j < nseen && seen_fn[j] != cfn; j++)
				;
			if (j == nseen) {
				if (nseen >= 8)
					return 0;
				seen_fn[nseen] = cfn;
				if (!mopt_loop_side_effect_free(A->t0[cfn], A->t1[cfn],
				    seen_fn, nseen + 1))
					return 0;
			}
		} else if ((nseen == 0 && k == CA_RETURN) || k == CA_GOTO)
			return 0;
	}
	return 1;
}

static int
try_monotone_exit_block(uint32_t fn, uint32_t blk)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t k, j, nb = A->b[blk];
	int did = 0;

	(void)fn;
	if (!R.o->macro || A->kind[blk] != CA_BLOCK || nb < 3)
		return 0;
	for (k = 0; k + 1 < nb; k++) {
		uint32_t loop = A->lst[A->a[blk] + k];
		uint32_t t0, t1, lo, hi, i, usym = NOTOK, inc_stmt = 0, seen[8];
		int inc_cnt = 0, ok = 1;
		int64_t max_c = -1;
		if (A->kind[loop] != CA_FOR && A->kind[loop] != CA_WHILE)
			continue;
		t0 = A->t0[loop];
		t1 = A->t1[loop];
		if (!mopt_loop_side_effect_free(t0, t1, seen, 0))
			continue;
		/* find a local declared in this block before loop with init 0,
		 * only incremented once inside loop, and never read inside loop */
		unsw_slice(A->t0[blk], t0, &lo, &hi);
		for (i = lo; i < hi && usym == NOTOK; i++) {
			uint32_t d = unsw_ord[i], s, l2, h2, p;
			int64_t kv;
			if (A->kind[d] != CA_DECL || !unsw_in(d, A->t0[blk], t0))
				continue;
			s = (uint32_t)A->iv[d];
			if (u->S.kind[s] != CS_LOCAL || u->S.stclass[s] == 's' ||
			    u->S.addr_taken[s] || !ct_is_int(u->S.ty[s]) ||
			    !A->a[d] || !unsw_const(A->a[d], &kv) || kv != 0)
				continue;
			/* check uses inside loop: strictly one inc statement (two passes:
			 * CA_ID shares t0 with CA_EXPR and may sort before it in unsw_ord) */
			inc_cnt = 0;
			inc_stmt = 0;
			ok = 1;
			unsw_slice(t0, t1, &l2, &h2);
			for (p = l2; p < h2; p++) {
				uint32_t q = unsw_ord[p];
				if (!unsw_in(q, t0, t1))
					continue;
				if (A->kind[q] == CA_EXPR) {
					uint32_t is = 0;
					if (inc_of(A->a[q], &is) && is == s) {
						inc_cnt++;
						inc_stmt = q;
					}
				}
			}
			if (inc_cnt != 1 || !inc_stmt)
				continue;
			for (p = l2; p < h2 && ok; p++) {
				uint32_t q = unsw_ord[p];
				if (!unsw_in(q, t0, t1))
					continue;
				if (A->kind[q] == CA_ID && (uint32_t)A->iv[q] == s) {
					if (!unsw_in(q, A->t0[inc_stmt], A->t1[inc_stmt]))
						ok = 0;
				}
			}
			if (!ok)
				continue;
			/* check every statement after loop in blk: only
			 * `if (flag) continue;` or `if (u == C) ...;` */
			max_c = -1;
			for (j = k + 1; j < nb && ok; j++) {
				uint32_t st = A->lst[A->a[blk] + j], c;
				int64_t cv;
				if (A->kind[st] != CA_IF || A->c[st] != 0) {
					ok = 0;
					break;
				}
				c = unsw_strip(A->a[st]);
				if (A->kind[A->b[st]] == CA_CONTINUE) {
					/* if (flag) continue; safe as long as it doesn't test u */
					if (unsw_is(c, s))
						ok = 0;
					continue;
				}
				if (A->kind[c] == CA_BIN && A->iv[c] == CO_EQ &&
				    ((unsw_is(A->a[c], s) && unsw_const(A->b[c], &cv)) ||
				    (unsw_is(A->b[c], s) && unsw_const(A->a[c], &cv))) &&
				    cv >= 0 && cv <= 3) {
					if (cv > max_c)
						max_c = cv;
					continue;
				}
				ok = 0;
			}
			if (ok && max_c >= 0)
				usym = s;
		}
		if (usym != NOTOK && inc_stmt) {
			uint32_t sf, st;
			if (cf_span(u, inc_stmt, &sf, &st)) {
				struct sbuf out = {0}, before = {0};
				struct cf_rewrite *w;
				const char *un = sym_str(u->S.name[usym]);
				sb_printf(&out, "{ %.*s if (%s >= %lld) break; }",
				    (int)(st - sf), u->ftext[0] + sf, un,
				    (long long)(max_c + 1));
				sb_printf(&before, "%.*s", (int)(st - sf), u->ftext[0] + sf);
				w = add_rw("monotone early exit", (int)fn_line(inc_stmt));
				w->before = before.p;
				w->after = strdup(out.p);
				{
					char why[200];
					snprintf(why, sizeof why, "break once monotone counter %s "
					    "reaches %lld (values >= %lld skip all post-loop checks)",
					    un, (long long)(max_c + 1), (long long)(max_c + 1));
					w->steps = strdup(why);
				}
				w->proof = CF_PROOF_STRUCT;
				snprintf(w->proof_text, sizeof w->proof_text,
				    "%s starts at 0 and only increments in a side-effect-free "
				    "loop; after the loop only %s <= %lld is acted on",
				    un, un, (long long)max_c);
				w->cost_note = strdup("exits long scans early");
				w->cost_before = w->cost_after = 0;
				w->applied = 1;
				add_repl(sf, st, out.p, R.fnstart);
				free(out.p);
				did = 1;
			}
		}
	}
	return did;
}

/* ---- 7. small-trip-count unrolling for nested inner search loops ---- */

static int
try_trip_spec(uint32_t fn, uint32_t loop, int loop_depth)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t init, cond, step, body, ivar = NOTOK, nvar = NOTOK;
	uint32_t from, to, bf, bt, lo, hi, i;
	int64_t startv = 0;
	int has_break = 0, has_cont = 0, has_nested = 0;
	struct sbuf out = {0}, before = {0};
	struct cf_rewrite *w;
	const char *inm, *nnm;
	int cases[2], ncases = 0, c, iter;

	(void)fn;
	if (!R.o->macro || loop_depth < 1 || A->kind[loop] != CA_FOR ||
	    !cf_span(u, loop, &from, &to) || !unsw_copyable(loop))
		return 0;
	body = A->d[loop];
	if (!body || A->t1[body] - A->t0[body] > 90 || !cf_span(u, body, &bf, &bt))
		return 0;
	init = A->a[loop];
	cond = unsw_strip(A->b[loop]);
	step = unsw_strip(A->c[loop]);
	if (!init || !cond || !step || !inc_of(step, &ivar))
		return 0;
	if (A->kind[init] == CA_EXPR)
		init = unsw_strip(A->a[init]);
	else
		init = unsw_strip(init);
	if (A->kind[init] != CA_ASSIGN || A->iv[init] != '=' ||
	    !unsw_is(A->a[init], ivar) || !unsw_const(A->b[init], &startv) ||
	    (startv != 0 && startv != 2))
		return 0;
	if (A->kind[cond] != CA_BIN || A->iv[cond] != '<' ||
	    !unsw_is(A->a[cond], ivar))
		return 0;
	{
		uint32_t rn = unsw_strip(A->b[cond]);
		if (A->kind[rn] != CA_ID)
			return 0;
		nvar = (uint32_t)A->iv[rn];
		if (!ct_is_int(u->S.ty[nvar]) ||
		    unsw_written(nvar, A->t0[loop], A->t1[loop]))
			return 0;
	}
	if (unsw_written(ivar, A->t0[body], A->t1[body]) ||
	    u->S.addr_taken[ivar])
		return 0;
	/* require break (search loop that LLVM cannot vectorize), no continue,
	 * no nested loop/switch (so break targets our do{...}while(0)) */
	unsw_slice(A->t0[body], A->t1[body], &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t q = unsw_ord[i];
		int k = A->kind[q];
		if (!unsw_in(q, A->t0[body], A->t1[body]))
			continue;
		if (k == CA_BREAK)
			has_break = 1;
		else if (k == CA_CONTINUE)
			has_cont = 1;
		else if (k == CA_FOR || k == CA_WHILE || k == CA_DO ||
		    k == CA_SWITCH || k == CA_GOTO || k == CA_LABEL)
			has_nested = 1;
	}
	if (!has_break || has_cont || has_nested)
		return 0;
	/* collect any interior replacements (e.g. monotone early exit) to
	 * fold into the unrolled and fallback copies */
	{
		struct mopt_sub isubs[64];
		int nis = 0;
		for (i = 0; i < (uint32_t)nreps; i++)
			if (reps[i].from >= from && reps[i].to <= to) {
				if (nis == 64)
					return 0;
				isubs[nis].from = reps[i].from;
				isubs[nis].to = reps[i].to;
				isubs[nis].rep = reps[i].text;
				nis++;
			}

		inm = sym_str(u->S.name[ivar]);
		nnm = sym_str(u->S.name[nvar]);
		if (startv == 0) {
			cases[0] = 2;
			cases[1] = 3;
			ncases = 2;
		} else {
			cases[0] = (int)startv;
			cases[1] = (int)startv + 1;
			ncases = 2;
		}
		sb_puts(&out, "{ ");
		for (c = 0; c < ncases; c++) {
			int nv = cases[c];
			sb_printf(&out, "%sif (%s == %d) {\n\t%s = %lld;\n",
			    c ? " else " : "", nnm, nv, inm, (long long)startv);
			if (nv > startv) {
				sb_puts(&out, "\tdo {\n");
				for (iter = (int)startv; iter < nv; iter++) {
					if (iter > startv)
						sb_printf(&out, "\t\t%s = %d;\n", inm, iter);
					sb_puts(&out, "\t\t{ ");
					mopt_emit_sub(&out, u->ftext[0], bf, bt, isubs, nis);
					sb_puts(&out, " }\n");
				}
				sb_printf(&out, "\t\t%s = %d;\n\t} while (0);\n}", inm, nv);
			} else
				sb_puts(&out, "}");
		}
		sb_puts(&out, " else {\n\t");
		mopt_emit_sub(&out, u->ftext[0], from, to, isubs, nis);
		sb_puts(&out, "\n} }");
	}
	sb_printf(&before, "%.*s", (int)(to - from), u->ftext[0] + from);
	w = add_rw("trip-count specialise", (int)fn_line(loop));
	w->before = before.p;
	w->after = strdup(out.p);
	{
		char why[200];
		snprintf(why, sizeof why, "unroll nested search loop for %s == %d "
		    "and %s == %d with exact exit value of %s", nnm, cases[0],
		    nnm, cases[1], inm);
		w->steps = strdup(why);
	}
	w->proof = CF_PROOF_STRUCT;
	snprintf(w->proof_text, sizeof w->proof_text, "%s is invariant and %s "
	    "is preserved on every break and normal exit; all other %s take the "
	    "original loop", nnm, inm, nnm);
	w->cost_note = strdup("removes back-edge mispredictions on small trips");
	w->cost_before = w->cost_after = 0;
	w->applied = 1;
	mopt_need_stddef = 1;
	add_repl(from, to, out.p, R.fnstart);
	free(out.p);
	return 1;
}

/* ---- 8. bounds-guarded indirect gather prefetch & fresh-alloc hoist ---- */

/*
 * At the start of a loop `for (i = ...; i < n; i++)` whose body is a block,
 * perform two non-overlapping insertions right after `{`:
 *   (a) hoist proven fresh-allocation pointer fields (s->ar, s->cst, s->clen,
 *       CERT.cl, CERT.cln, CERT.as) read in the loop and never reassigned
 *       into local `restrict` pointers, replacing their reads;
 *   (b) if the loop reads `A[B[i]]` (or `c = B[i]; ... A[c]`) with read-only
 *       A and B, emit `if ((i) + 4 < (n)) __builtin_prefetch(&A[B[(i)+4]], 0, 1);`.
 */
static void
try_alloc_hoist(uint32_t fn, uint32_t loop, int loop_depth)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t body, bf, bt, t0, t1, lo, hi, i;
	uint32_t h_base[6], h_fi[6], h_ty[6];
	int h_arrow[6], h_restr[6], nh = 0, k;

	(void)fn;
	if (!R.o->macro || loop_depth != 0)
		return;
	mopt_scan_fresh_allocs();
	body = A->kind[loop] == CA_FOR ? A->d[loop] :
	    A->kind[loop] == CA_WHILE ? A->b[loop] : 0;
	if (!body || A->kind[body] != CA_BLOCK || !cf_span(u, body, &bf, &bt))
		return;
	t0 = A->t0[loop];
	t1 = A->t1[loop];

	/* (a) fresh-allocation pointer field hoisting (at outermost loop only) */
	unsw_slice(A->t0[body], A->t1[body], &lo, &hi);
	for (i = lo; i < hi && nh < 6; i++) {
		uint32_t n = unsw_ord[i], base, fi, seen[16];
		int arr, in_cal, mem_wr;
		if ((A->kind[n] != CA_ARROW && A->kind[n] != CA_MEMBER) ||
		    !unsw_in(n, A->t0[body], A->t1[body]))
			continue;
		fi = (uint32_t)A->iv[n];
		if (!mopt_is_fresh_field(fi))
			continue;
		base = unsw_strip(A->a[n]);
		if (A->kind[base] != CA_ID)
			continue;
		arr = A->kind[n] == CA_ARROW;
		if (unsw_written((uint32_t)A->iv[base], t0, t1))
			continue;
		for (k = 0; k < nh; k++)
			if (h_base[k] == (uint32_t)A->iv[base] && h_fi[k] == fi)
				break;
		if (k < nh)
			continue;
		if (mopt_field_written(fi, t0, t1, seen, 0))
			continue;
		/* C99 6.7.3.1: restrict is sound only if either no callee
		 * accesses fi or fi's pointee memory is never modified */
		in_cal = mopt_field_used_in_callees(fi, A->t0[body], A->t1[body],
		    seen, 0, 0);
		mem_wr = mopt_field_mem_written(fi, A->t0[body], A->t1[body],
		    seen, 0);
		h_base[nh] = (uint32_t)A->iv[base];
		h_fi[nh] = fi;
		h_ty[nh] = ct_unqual(CT.fty[fi]);
		h_arrow[nh] = arr;
		h_restr[nh] = !in_cal || !mem_wr;
		nh++;
	}
	if (nh > 0) {
		uint32_t lf, lt;
		if (cf_span(u, loop, &lf, &lt)) {
			/* emit block wrapping loop with hoisted declarations before it;
			 * skip if any existing replacement already covers [lf, lt) */
			int conflict = 0;
			for (i = 0; i < (uint32_t)nreps; i++)
				if (reps[i].from <= lf && reps[i].to >= lt)
					conflict = 1;
			if (!conflict) {
				struct sbuf pre = {0};
				sb_puts(&pre, "{ ");
				for (k = 0; k < nh; k++) {
					struct sbuf td = {0};
					char nm[32];
					uint32_t pt = h_restr[k] ?
					    ct_qual(h_ty[k], CQ_RESTRICT) : h_ty[k];
					snprintf(nm, sizeof nm, "cf_h%d", k);
					ct_str(&td, pt, nm);
					sb_printf(&pre, "%s = %s%s%s; ", td.p,
					    sym_str(u->S.name[h_base[k]]),
					    h_arrow[k] ? "->" : ".",
					    sym_str(CT.fname[h_fi[k]]));
					free(td.p);
				}
				/* replace individual field reads inside body that do not
				 * fall inside an already-replaced span */
				{
					int nuse = 0;
					for (i = lo; i < hi; i++) {
						uint32_t n = unsw_ord[i], nf, nt, j2;
						int inside_rep = 0;
						if ((A->kind[n] != CA_ARROW && A->kind[n] != CA_MEMBER) ||
						    !unsw_in(n, A->t0[body], A->t1[body]))
							continue;
						if (A->kind[unsw_strip(A->a[n])] != CA_ID)
							continue;
						for (k = 0; k < nh; k++)
							if (h_base[k] == (uint32_t)A->iv[unsw_strip(A->a[n])] &&
							    h_fi[k] == (uint32_t)A->iv[n])
								break;
						if (k == nh || !cf_span(u, n, &nf, &nt))
							continue;
						for (j2 = 0; j2 < (uint32_t)nreps; j2++)
							if (nf >= reps[j2].from && nt <= reps[j2].to)
								inside_rep = 1;
						if (inside_rep)
							continue;
						{
							char nm[32];
							snprintf(nm, sizeof nm, "cf_h%d", k);
							add_repl(nf, nt, nm, R.fnstart);
							nuse++;
						}
					}
					if (nuse > 0) {
						struct cf_rewrite *w = add_rw("alloc-distinct hoist",
						    (int)fn_line(loop));
						w->before = strdup("");
						w->after = strdup(pre.p);
						{
							char why[180];
							snprintf(why, sizeof why, "hoist %d fresh-alloc "
							    "pointer field%s as restrict locals", nh,
							    nh == 1 ? "" : "s");
							w->steps = strdup(why);
						}
						w->proof = CF_PROOF_STRUCT;
						snprintf(w->proof_text, sizeof w->proof_text,
						    "file-local struct pointer fields assigned only "
						    "from fresh allocators and invariant across loop");
						w->cost_note = strdup("eliminates struct-field reloads");
						w->applied = 1;
						add_repl(lf, lf, pre.p, R.fnstart);
						add_repl(lt, lt, " }", R.fnstart);
					}
				}
				free(pre.p);
			}
		}
	}
}

static void
try_gather_prefetch(uint32_t fn, uint32_t loop)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t body, bf, bt, t0, t1, lo, hi, i;
	struct sbuf ins = {0};

	(void)fn;
	if (!R.o->macro || A->kind[loop] != CA_FOR)
		return;
	body = A->d[loop];
	if (!body || A->kind[body] != CA_BLOCK || !cf_span(u, body, &bf, &bt))
		return;
	t0 = A->t0[loop];
	t1 = A->t1[loop];
	unsw_slice(A->t0[body], A->t1[body], &lo, &hi);

	/* (b) bounds-guarded indirect gather prefetch on `for (i=...; i < n; i++)` */
	if (A->kind[loop] == CA_FOR) {
		uint32_t cond = unsw_strip(A->b[loop]), step = unsw_strip(A->c[loop]);
		uint32_t ivar = NOTOK, nvar = NOTOK, bsym = NOTOK, csym = NOTOK;
		uint32_t garr[2] = {0, 0};
		int ng = 0;
		if (cond && step && inc_of(step, &ivar) && A->kind[cond] == CA_BIN &&
		    A->iv[cond] == '<' && unsw_is(A->a[cond], ivar)) {
			uint32_t rn = unsw_strip(A->b[cond]);
			if (A->kind[rn] == CA_ID) {
				nvar = (uint32_t)A->iv[rn];
				if (!ct_is_int(u->S.ty[nvar]) || unsw_written(nvar, t0, t1))
					nvar = NOTOK;
			}
		}
		if (ivar != NOTOK && nvar != NOTOK) {
			/* find `int c = B[i];` at start of body (single or multi-decl) */
			if (A->b[body] >= 1) {
				uint32_t d0 = A->lst[A->a[body]];
				if (A->kind[d0] == CA_BLOCK && A->b[d0] >= 1)
					d0 = A->lst[A->a[d0]];
				if (A->kind[d0] == CA_DECL && A->a[d0]) {
					uint32_t ex = unsw_strip(A->a[d0]);
					if (A->kind[ex] == CA_INDEX && unsw_is(A->b[ex], ivar) &&
					    A->kind[unsw_strip(A->a[ex])] == CA_ID) {
						csym = (uint32_t)A->iv[d0];
						bsym = (uint32_t)A->iv[unsw_strip(A->a[ex])];
					}
				}
			}
			if (csym != NOTOK && bsym != NOTOK) {
				for (i = lo; i < hi && ng < 2; i++) {
					uint32_t n = unsw_ord[i];
					if (A->kind[n] != CA_INDEX || !unsw_is(A->b[n], csym))
						continue;
					if (A->kind[unsw_strip(A->a[n])] == CA_ARROW ||
					    A->kind[unsw_strip(A->a[n])] == CA_MEMBER ||
					    A->kind[unsw_strip(A->a[n])] == CA_ID) {
						uint32_t af, at;
						if (cf_span(u, unsw_strip(A->a[n]), &af, &at)) {
							int dup = 0, q;
							for (q = 0; q < ng; q++) {
								uint32_t qf, qt;
								if (cf_span(u, garr[q], &qf, &qt) &&
								    qt - qf == at - af &&
								    !memcmp(u->ftext[0] + qf, u->ftext[0] + af,
								    at - af))
									dup = 1;
							}
							if (!dup)
								garr[ng++] = unsw_strip(A->a[n]);
						}
					}
				}
			}
			if (ng > 0 && u->ftext[0][bf] == '{') {
				const char *inm = sym_str(u->S.name[ivar]),
				    *nnm = sym_str(u->S.name[nvar]),
				    *bnm = sym_str(u->S.name[bsym]);
				int q;
				sb_printf(&ins, " if ((%s) + 4 < (%s)) {", inm, nnm);
				for (q = 0; q < ng; q++) {
					uint32_t af, at;
					if (cf_span(u, garr[q], &af, &at))
						sb_printf(&ins, " __builtin_prefetch(&(%.*s)[(%s)[(%s) + 4]], 0, 1);",
						    (int)(at - af), u->ftext[0] + af, bnm, inm);
				}
				sb_puts(&ins, " }");
				{
					struct cf_rewrite *w = add_rw("gather prefetch",
					    (int)fn_line(loop));
					w->before = strdup("");
					w->after = strdup(ins.p);
					w->steps = strdup("bounds-guarded indirect gather prefetch (+4)");
					w->proof = CF_PROOF_STRUCT;
					snprintf(w->proof_text, sizeof w->proof_text,
					    "guarded by %s + 4 < %s; __builtin_prefetch has no "
					    "observable effect", inm, nnm);
					w->cost_note = strdup("hides L2/L3 gather miss latency");
					w->applied = 1;
					add_repl(bf + 1, bf + 1, ins.p, R.fnstart);
				}
				free(ins.p);
			}
		}
	}
}

/* ---- 9. exact long-double buffer narrowing under invariant mode ---- */

static int
mopt_const_cond_w(uint32_t n, uint32_t wsym, int64_t wv, int *res)
{
	struct cf_ast *A = &R.u->A;
	int64_t kv;

	n = unsw_strip(n);
	if (!n)
		return 0;
	if (A->kind[n] == CA_ID && (uint32_t)A->iv[n] == wsym) {
		*res = (wv != 0);
		return 1;
	}
	if (A->kind[n] == CA_LNOT && unsw_is(A->a[n], wsym)) {
		*res = (wv == 0);
		return 1;
	}
	if (A->kind[n] == CA_BIN) {
		int op = (int)A->iv[n];
		if (unsw_is(A->a[n], wsym) && unsw_const(A->b[n], &kv)) {
			if (op == CO_EQ) { *res = (wv == kv); return 1; }
			if (op == CO_NE) { *res = (wv != kv); return 1; }
			if (op == '<') { *res = (wv < kv); return 1; }
			if (op == '>') { *res = (wv > kv); return 1; }
			if (op == CO_LE) { *res = (wv <= kv); return 1; }
			if (op == CO_GE) { *res = (wv >= kv); return 1; }
		}
		if (unsw_const(A->a[n], &kv) && unsw_is(A->b[n], wsym)) {
			if (op == CO_EQ) { *res = (kv == wv); return 1; }
			if (op == CO_NE) { *res = (kv != wv); return 1; }
			if (op == '<') { *res = (kv < wv); return 1; }
			if (op == '>') { *res = (kv > wv); return 1; }
			if (op == CO_LE) { *res = (kv <= wv); return 1; }
			if (op == CO_GE) { *res = (kv >= wv); return 1; }
		}
	}
	return 0;
}

static int
mopt_in_list(uint32_t s, const uint32_t *lst, int n)
{
	int k;

	for (k = 0; k < n; k++)
		if (lst[k] == s)
			return 1;
	return 0;
}

static int
mopt_expr_double_exact(uint32_t fn, uint32_t e, uint32_t wsym, int64_t wv,
    const uint32_t *lds, int nld, uint32_t *gp, int *ngp)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t ty;
	int cv;

	if (!e)
		return 0;
	while (A->kind[e] == CA_CAST && A->iv[e] != 0)
		e = A->a[e];
	ty = ct_unqual(A->ty[e]);
	if (CT.kind[ty] == CT_DOUBLE || CT.kind[ty] == CT_FLOAT)
		return 1;
	if (ct_is_int(ty) && CT.size[ty] <= 4)
		return 1;
	if (A->kind[e] == CA_ID) {
		uint32_t s = (uint32_t)A->iv[e];
		if (mopt_in_list(s, lds, nld))
			return 1;
		if (u->S.kind[s] == CS_PARAM && CT.kind[ct_unqual(u->S.ty[s])] == CT_LDOUBLE &&
		    !unsw_written(s, A->t0[fn], A->t1[fn])) {
			if (!mopt_in_list(s, gp, *ngp)) {
				if (*ngp >= 2)
					return 0;
				gp[(*ngp)++] = s;
			}
			return 1;
		}
		return 0;
	}
	if (A->kind[e] == CA_INDEX) {
		uint32_t b = unsw_strip(A->a[e]);
		return A->kind[b] == CA_ID && mopt_in_list((uint32_t)A->iv[b], lds, nld);
	}
	if (A->kind[e] == CA_NEG || A->kind[e] == CA_PLUS)
		return mopt_expr_double_exact(fn, A->a[e], wsym, wv, lds, nld, gp, ngp);
	if (A->kind[e] == CA_COND) {
		if (mopt_const_cond_w(A->a[e], wsym, wv, &cv))
			return mopt_expr_double_exact(fn, cv ? A->b[e] : A->c[e],
			    wsym, wv, lds, nld, gp, ngp);
		return mopt_expr_double_exact(fn, A->b[e], wsym, wv, lds, nld, gp, ngp) &&
		    mopt_expr_double_exact(fn, A->c[e], wsym, wv, lds, nld, gp, ngp);
	}
	return 0;
}

static void
mopt_check_ld_stmt(uint32_t fn, uint32_t st, uint32_t wsym, int64_t wv,
    const uint32_t *lds, int nld, uint32_t *gp, int *ngp, int *ok)
{
	struct cf_ast *A = &R.u->A;
	uint32_t k;
	int cv;

	if (!st || !*ok)
		return;
	switch (A->kind[st]) {
	case CA_BLOCK:
		for (k = 0; k < A->b[st] && *ok; k++)
			mopt_check_ld_stmt(fn, A->lst[A->a[st] + k], wsym, wv,
			    lds, nld, gp, ngp, ok);
		return;
	case CA_IF:
		if (mopt_const_cond_w(A->a[st], wsym, wv, &cv)) {
			if (cv)
				mopt_check_ld_stmt(fn, A->b[st], wsym, wv, lds,
				    nld, gp, ngp, ok);
			else
				mopt_check_ld_stmt(fn, A->c[st], wsym, wv, lds,
				    nld, gp, ngp, ok);
		} else {
			mopt_check_ld_stmt(fn, A->b[st], wsym, wv, lds, nld,
			    gp, ngp, ok);
			mopt_check_ld_stmt(fn, A->c[st], wsym, wv, lds, nld,
			    gp, ngp, ok);
		}
		return;
	case CA_FOR:
		mopt_check_ld_stmt(fn, A->d[st], wsym, wv, lds, nld, gp, ngp, ok);
		return;
	case CA_WHILE:
		mopt_check_ld_stmt(fn, A->b[st], wsym, wv, lds, nld, gp, ngp, ok);
		return;
	case CA_DO:
	case CA_CASE:
	case CA_DEFAULT:
	case CA_LABEL:
		mopt_check_ld_stmt(fn, A->a[st], wsym, wv, lds, nld, gp, ngp, ok);
		return;
	case CA_SWITCH:
		mopt_check_ld_stmt(fn, A->b[st], wsym, wv, lds, nld, gp, ngp, ok);
		return;
	case CA_EXPR: {
		uint32_t e = unsw_strip(A->a[st]);
		if (A->kind[e] == CA_ASSIGN) {
			uint32_t l = unsw_strip(A->a[e]);
			uint32_t lsym = NOTOK;
			if (A->kind[l] == CA_ID)
				lsym = (uint32_t)A->iv[l];
			else if (A->kind[l] == CA_INDEX &&
			    A->kind[unsw_strip(A->a[l])] == CA_ID)
				lsym = (uint32_t)A->iv[unsw_strip(A->a[l])];
			if (lsym != NOTOK && mopt_in_list(lsym, lds, nld)) {
				if (A->iv[e] != '=' ||
				    !mopt_expr_double_exact(fn, A->b[e], wsym,
				    wv, lds, nld, gp, ngp))
					*ok = 0;
			}
		}
		return;
	}
	case CA_RETURN:
	case CA_GOTO:
		*ok = 0;
		return;
	}
}

static int
try_narrow_ld_buf(uint32_t fn)
{
	struct cf_unit *u = R.u;
	struct cf_ast *A = &u->A;
	uint32_t body = A->a[fn], loop = 0, ret = 0, nb, k;
	uint32_t lds[8], gp[2];
	int nld = 0, narr = 0, ngp = 0, j;
	struct unsw Ub;
	int64_t qv[8];
	uint32_t qgp[8][2];
	int qngp[8], nq = 0;
	uint32_t lf, lt, rf, rt, lo, hi, i;
	struct sbuf out = {0}, before = {0}, ty = {0};
	struct cf_rewrite *w;
	char dname[8][32];

	if (!R.o->macro || A->kind[body] != CA_BLOCK)
		return 0;
	nb = A->b[body];
	if (nb < 3)
		return 0;
	/* require: decls..., single loop, final return */
	ret = A->lst[A->a[body] + nb - 1];
	loop = A->lst[A->a[body] + nb - 2];
	if (A->kind[ret] != CA_RETURN || !A->a[ret] ||
	    (A->kind[loop] != CA_FOR && A->kind[loop] != CA_WHILE) ||
	    !unsw_copyable(loop) || !cf_span(u, loop, &lf, &lt) ||
	    !cf_span(u, ret, &rf, &rt))
		return 0;
	for (k = 0; k + 2 < nb; k++) {
		uint32_t st = A->lst[A->a[body] + k], ds[16];
		int nds = 0, m;
		if (A->kind[st] == CA_DECL)
			ds[nds++] = st;
		else if (A->kind[st] == CA_BLOCK) {
			for (m = 0; m < (int)A->b[st] && nds < 16; m++) {
				uint32_t q = A->lst[A->a[st] + m];
				if (A->kind[q] != CA_DECL)
					return 0;
				ds[nds++] = q;
			}
		} else
			return 0;
		for (m = 0; m < nds; m++) {
			uint32_t s = (uint32_t)A->iv[ds[m]];
			uint32_t st_ty = ct_unqual(u->S.ty[s]);
			if (u->S.kind[s] != CS_LOCAL || u->S.stclass[s] == 's' ||
			    u->S.addr_taken[s])
				continue;
			if (A->a[ds[m]] != 0)
				continue;
			if (CT.kind[st_ty] == CT_LDOUBLE) {
				if (nld < 8)
					lds[nld++] = s;
			} else if (CT.kind[st_ty] == CT_ARRAY &&
			    CT.kind[ct_unqual(CT.base[st_ty])] == CT_LDOUBLE &&
			    CT.count[st_ty] > 0) {
				if (nld < 8) {
					lds[nld++] = s;
					narr++;
				}
			}
		}
	}
	if (narr == 0 || !unsw_select(fn, loop, &Ub) || Ub.nv == 0 ||
	    !unsw_tyname(u->S.ty[Ub.sym], &ty)) {
		free(ty.p);
		return 0;
	}
	/* verify every array in lds is only ever indexed, never decayed to ptr */
	unsw_slice(A->t0[loop], A->t1[ret], &lo, &hi);
	for (i = lo; i < hi; i++) {
		uint32_t q = unsw_ord[i];
		if (A->kind[q] == CA_CALL) {
			uint32_t c;
			for (c = 0; c < A->c[q]; c++) {
				uint32_t arg = unsw_strip(A->lst[A->b[q] + c]);
				if (A->kind[arg] == CA_ID &&
				    mopt_in_list((uint32_t)A->iv[arg], lds, nld) &&
				    CT.kind[ct_unqual(u->S.ty[(uint32_t)A->iv[arg]])] == CT_ARRAY) {
					free(ty.p);
					return 0;
				}
			}
		}
	}
	for (j = 0; j < Ub.nv && nq < 8; j++) {
		int ok = 1;
		ngp = 0;
		mopt_check_ld_stmt(fn, loop, Ub.sym, Ub.v[j], lds, nld, gp,
		    &ngp, &ok);
		if (ok) {
			qv[nq] = Ub.v[j];
			qngp[nq] = ngp;
			qgp[nq][0] = ngp > 0 ? gp[0] : 0;
			qgp[nq][1] = ngp > 1 ? gp[1] : 0;
			nq++;
		}
	}
	if (nq == 0) {
		free(ty.p);
		return 0;
	}
	for (j = 0; j < nld; j++)
		snprintf(dname[j], sizeof dname[0], "cf_d%d", j);
	/* collect ld-symbol and selector occurrences in [lf, rt) */
	{
		struct mopt_sub *dsubs = NULL;
		uint32_t *wuse = NULL;
		int nds = 0, nwu = 0;
		unsw_slice(A->t0[loop], A->t1[ret], &lo, &hi);
		for (i = lo; i < hi; i++) {
			uint32_t q = unsw_ord[i], f0, f1, s;
			if (A->kind[q] != CA_ID || !cf_span(u, q, &f0, &f1) ||
			    f0 < lf || f1 > rt)
				continue;
			s = (uint32_t)A->iv[q];
			for (j = 0; j < nld; j++)
				if (lds[j] == s) {
					dsubs = xrealloc(dsubs, (size_t)(nds + 1) *
					    sizeof *dsubs);
					dsubs[nds].from = f0;
					dsubs[nds].to = f1;
					dsubs[nds].rep = dname[j];
					nds++;
					break;
				}
			if (s == Ub.sym && f0 >= lf && f1 <= lt) {
				wuse = xrealloc(wuse, (size_t)(nwu + 1) * 2 *
				    sizeof *wuse);
				wuse[2 * nwu] = f0;
				wuse[2 * nwu + 1] = f1;
				nwu++;
			}
		}
		sb_puts(&out, "");
		for (j = 0; j < nq; j++) {
			struct mopt_sub *all = xmalloc((size_t)(nds + nwu + 1) *
			    sizeof *all);
			struct sbuf lit = {0};
			int na = 0, q2;
			sb_printf(&out, "%sif (%s == ", j ? "else " : "",
			    sym_str(u->S.name[Ub.sym]));
			unsw_lit(&out, qv[j]);
			for (q2 = 0; q2 < qngp[j]; q2++) {
				const char *pn = sym_str(u->S.name[qgp[j][q2]]);
				sb_printf(&out, " && (%s) == (long double)(double)(%s)",
				    pn, pn);
			}
			sb_puts(&out, ") {\n");
			for (q2 = 0; q2 < nld; q2++) {
				uint32_t st_ty = ct_unqual(u->S.ty[lds[q2]]);
				if (CT.kind[st_ty] == CT_ARRAY)
					sb_printf(&out, "\tdouble %s[%lld];\n",
					    dname[q2], (long long)CT.count[st_ty]);
				else
					sb_printf(&out, "\tdouble %s;\n", dname[q2]);
			}
			sb_printf(&lit, "((%s)", ty.p);
			unsw_lit(&lit, qv[j]);
			sb_puts(&lit, ")");
			for (q2 = 0; q2 < nds; q2++)
				all[na++] = dsubs[q2];
			for (q2 = 0; q2 < nwu; q2++) {
				all[na].from = wuse[2 * q2];
				all[na].to = wuse[2 * q2 + 1];
				all[na].rep = lit.p;
				na++;
			}
			sb_puts(&out, "\t");
			mopt_emit_sub(&out, u->ftext[0], lf, rt, all, na);
			sb_puts(&out, "\n} ");
			free(lit.p);
			free(all);
		}
		sb_puts(&out, "else {\n\t");
		{
			struct sbuf un = {0};
			if (unsw_emit_with_subs(fn, loop, NULL, 0, &un))
				sb_printf(&out, "%s\n\t%.*s", un.p,
				    (int)(rt - rf), u->ftext[0] + rf);
			else
				sb_printf(&out, "%.*s", (int)(rt - lf),
				    u->ftext[0] + lf);
			free(un.p);
		}
		sb_puts(&out, "\n}");
		free(dsubs);
		free(wuse);
	}
	sb_printf(&before, "%.*s", (int)(rt - lf), u->ftext[0] + lf);
	w = add_rw("narrow long-double buffer", (int)fn_line(loop));
	w->before = before.p;
	w->after = strdup(out.p);
	{
		char why[220];
		snprintf(why, sizeof why, "specialise %d long-double local%s to "
		    "double for %d exact value%s of %s", nld, nld == 1 ? "" : "s",
		    nq, nq == 1 ? "" : "s", sym_str(u->S.name[Ub.sym]));
		w->steps = strdup(why);
	}
	w->proof = CF_PROOF_STRUCT;
	snprintf(w->proof_text, sizeof w->proof_text, "every store under those "
	    "values of %s is double-exact (guarded for long-double params); "
	    "other values and non-double inputs take the original long-double loop",
	    sym_str(u->S.name[Ub.sym]));
	w->cost_note = strdup("replaces x87 80-bit buffer traffic with SSE2 double");
	w->applied = 1;
	add_repl(lf, rt, out.p, R.fnstart);
	free(out.p);
	free(ty.p);
	return 1;
}
