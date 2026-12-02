/* Library-mode macro rewrites: prefix tabulation, struct packing, _Complex. */
#include <complex.h>
#include <stdint.h>

typedef struct {
	char tag;
	int64_t a;
	char flag;
	int64_t b;
	short kind;
} local_rec;

static local_rec recs[8];

int64_t
rec_sum(int i)
{
	return recs[i & 7].a + recs[i & 7].b + recs[i & 7].tag +
	    recs[i & 7].flag + recs[i & 7].kind;
}

static int
luby_like(int x)
{
	int size, seq;

	for (size = 1, seq = 0; size < x + 1; seq++, size = 2 * size + 1)
		;
	while (size - 1 != x) {
		size = (size - 1) >> 1;
		seq--;
		x = x % size;
	}
	return 1 << (seq < 20 ? seq : 20);
}

int
use_luby(int n)
{
	return luby_like(n) + luby_like(n + 1);
}

double
cplx_re(double a, double b)
{
	double _Complex z = a;
	(void)b;
	return (double)z;
}
