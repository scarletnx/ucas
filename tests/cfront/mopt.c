/* Macro-mode structural and algebraic rewrites (macro.md).
 * tests/cfmopt.ucas optimises this file with and without macro. */
#include <stdint.h>
#include <stdlib.h>

/* 1. unsigned 64-bit division overflow -> 128-bit wide multiply */
int
u64_mul_gt(uint64_t a, uint64_t b, uint64_t mask)
{
	return b != 0 && a > mask / b;
}

/* 2. signed 64-bit overflow helpers -> __builtin_{add,sub,mul}_overflow */
static int
add_ovf(int64_t a, int64_t b, int64_t *r)
{
	if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b))
		return 1;
	*r = a + b;
	return 0;
}

static int
sub_ovf(int64_t a, int64_t b, int64_t *r)
{
	if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b))
		return 1;
	*r = a - b;
	return 0;
}

static int
mul_ovf(int64_t a, int64_t b, int64_t *r)
{
	if (a == 0 || b == 0) {
		*r = 0;
		return 0;
	}
	if (a > 0) {
		if (b > 0 ? a > INT64_MAX / b : b < INT64_MIN / a)
			return 1;
	} else {
		if (b > 0 ? a < INT64_MIN / b : b < INT64_MAX / a)
			return 1;
	}
	*r = a * b;
	return 0;
}

int64_t
use_ovf(int op, int64_t a, int64_t b, int *ov)
{
	int64_t r = 0;

	if (op == 0)
		*ov = add_ovf(a, b, &r);
	else if (op == 1)
		*ov = sub_ovf(a, b, &r);
	else
		*ov = mul_ovf(a, b, &r);
	return r;
}

/* 3. bit-count loops -> __builtin_popcountll / __builtin_ctzll */
int
bit_pop(uint64_t u)
{
	int r;

	for (r = 0; u; u &= u - 1)
		r++;
	return r;
}

int
bit_ctz_from(uint64_t u, int r)
{
	if (u == 0)
		return 64;
	while (!(u >> r & 1))
		r++;
	return r;
}

/* 4. runtime non-overlap guard + const struct scalarisation + unswitching */
struct cfg {
	uint64_t mask;
	int shift;
};

static int64_t
step_op(int op, const struct cfg *c, int64_t a, int64_t b, uint8_t *fl)
{
	switch (op) {
	case 0:
		*fl = 0;
		return (int64_t)(((uint64_t)a + (uint64_t)b) & c->mask);
	case 1:
		*fl = 0;
		return (int64_t)(((uint64_t)a ^ (uint64_t)b) & c->mask);
	default:
		*fl = 1;
		return 0;
	}
}

void
col_eval(int op, const struct cfg *c, const int64_t *av, const int64_t *bv,
    int64_t *ov, uint8_t *of, int n)
{
	int i;

	for (i = 0; i < n; i++) {
		uint8_t f = 0;
		ov[i] = step_op(op, c, av[i], bv[i], &f);
		of[i] = f;
	}
}

/* 5-8. fresh-alloc hoisting + monotone early exit + trip-count spec + prefetch */
struct db {
	int *len;
	int *off;
	int *data;
	signed char *as;
	int n;
};

static struct db DB;

static void
db_init(int n, int m)
{
	DB.len = calloc((size_t)n, sizeof *DB.len);
	DB.off = calloc((size_t)n, sizeof *DB.off);
	DB.data = calloc((size_t)m, sizeof *DB.data);
	DB.as = calloc((size_t)m, 1);
	DB.n = n;
}

static int
db_val(int lit)
{
	int v = DB.as[lit >> 1];

	return v < 0 ? -1 : v ^ (lit & 1);
}

int
db_scan(const int *idx, int cnt)
{
	int i, j, hits = 0;

	if (!DB.len)
		db_init(16, 64);
	for (i = 0; i < cnt; i++) {
		int c = idx[i], n = DB.len[c], base = DB.off[c];
		int uns = 0, last = -1, sat = 0;
		for (j = 0; j < n; j++) {
			int v = db_val(DB.data[base + j]);
			if (v == 1) {
				sat = 1;
				break;
			}
			if (v < 0) {
				uns++;
				last = j;
			}
		}
		if (sat)
			continue;
		if (uns == 0)
			return c;
		if (uns == 1) {
			hits += DB.data[base + last];
		}
	}
	return hits;
}

/* 9. exact long-double buffer narrowing under invariant width */
static double
narrow_rnd(int w, long double v)
{
	if (w == 32)
		return (double)(float)v;
	return (double)v;
}

long double
poly_eval(int w, const double *coef, int n, long double x)
{
	long double v[32], a, b;
	int i;

	for (i = 0; i < n; i++) {
		a = i ? v[i - 1] : x;
		b = coef[i];
		v[i] = w ? narrow_rnd(w, (double)a + (double)b) : a + b;
	}
	return v[n - 1];
}
