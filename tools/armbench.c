/* SPDX-License-Identifier: GPL-3.0-or-later */
/*
 * armbench: latency and reciprocal throughput of scalar, NEON, SVE, and SVE2
 * instruction classes on AArch64 hosts, in core cycles.  cntvct_el0 ticks at
 * a fixed architected frequency (cntfrq_el0), so each figure is scaled by a
 * 1-cycle add chain measured the same way.
 *
 *   gcc -O2 -march=native -o armbench tools/armbench.c && ./armbench
 *   clang -O2 -mcpu=native -o armbench tools/armbench.c && ./armbench
 *   cc -O2 -o armbench tools/armbench.c && ./armbench
 *
 * Each line: class latency rthroughput (or '-' when omitted).  SVE and SVE2
 * benchmarks are detected at runtime via getauxval on Linux and skipped when
 * absent; define ARMBENCH_NO_SVE or ARMBENCH_NO_SVE2 for older assemblers.
 *
 * References:
 * - Arm Architecture Reference Manual for A-profile architecture (ARM DDI 0487):
 *   CNTVCT_EL0, CNTFRQ_EL0, ISB serialization, and AArch64/ASIMD/SVE/SVE2 encodings.
 * - Arm Neoverse N1 and Neoverse V2 Core Software Optimization Guides:
 *   12 scalar / 16 vector independent chains saturate wide integer ALUs and
 *   4x128-bit FP/SVE pipelines (e.g. 4-cycle FMLA across 4 pipes); vfmla vs
 *   vfmla_acc separates full multiply-accumulate latency from accumulator
 *   forwarding latency.
 * - Linux AArch64 ELF HWCAP ABI (Documentation/arch/arm64/elf_hwcaps.rst):
 *   HWCAP_SVE (1 << 22) and HWCAP2_SVE2 (1 << 1).
 */
#if !defined(__aarch64__)
#error "armbench.c requires an AArch64 (aarch64) target"
#endif

#include <stdint.h>
#include <stdio.h>
#ifdef __linux__
#include <sys/auxv.h>
#ifndef HWCAP_SVE
#define HWCAP_SVE (1UL << 22)
#endif
#ifndef HWCAP2_SVE2
#define HWCAP2_SVE2 (1UL << 1)
#endif
#endif

#define N 65536
#define TRIALS 20

#define R4(x) x x x x
#define R16(x) R4(R4(x))

static double best(double a, double b) { return a < b ? a : b; }

static inline uint64_t
rdcnt(void)
{
	uint64_t v;

	__asm__ volatile("isb\n\tmrs %0, cntvct_el0\n\tisb" : "=r"(v));
	return v;
}

static inline uint64_t
cntfrq(void)
{
	uint64_t v;

	__asm__ volatile("mrs %0, cntfrq_el0" : "=r"(v));
	return v;
}

/*
 * Unrolled 16x inner countdown loop inside asm so the compiler never inserts
 * register moves or stack spills inside the timed region.
 *
 * Scalar uses 12 independent chains (x0..x11, constant x12).
 * NEON/SVE/SVE2 use 16 independent chains (0..7, 16..23, constants 24..25),
 * keeping all registers in AAPCS64 caller-saved banks.
 */
#define SCALAR_CLOB \
	"x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", \
	"x8", "x9", "x10", "x11", "x12", "cc"

#define NEON_CLOB \
	"v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", \
	"v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23", \
	"v24", "v25", "x12", "cc"

#define SVE_CLOB \
	"z0", "z1", "z2", "z3", "z4", "z5", "z6", "z7", \
	"z16", "z17", "z18", "z19", "z20", "z21", "z22", "z23", \
	"z24", "z25", "p0", "x12", "cc"

#define LOOP_ASM(init, body, ncnt, ...) \
	do { \
		int n_ = (ncnt); \
		__asm__ volatile( \
			init \
			"1:\n\t" \
			R16(body) \
			"subs %w[n], %w[n], #1\n\t" \
			"b.ne 1b\n\t" \
			: [n] "+r"(n_) \
			: \
			: __VA_ARGS__); \
	} while (0)

#define BENCH_FN(attrs, fname, init, body, denom, ...) \
attrs static double \
fname(void) \
{ \
	double m = 1e30; \
	int k; \
	for (k = 0; k < TRIALS; k++) { \
		uint64_t t0 = rdcnt(); \
		LOOP_ASM(init, body, N, __VA_ARGS__); \
		m = best(m, (double)(rdcnt() - t0) / (denom)); \
	} \
	return m; \
}

#define S12_OP(op, fmt) \
	op " " fmt "0, " fmt "0\n\t"   op " " fmt "1, " fmt "1\n\t" \
	op " " fmt "2, " fmt "2\n\t"   op " " fmt "3, " fmt "3\n\t" \
	op " " fmt "4, " fmt "4\n\t"   op " " fmt "5, " fmt "5\n\t" \
	op " " fmt "6, " fmt "6\n\t"   op " " fmt "7, " fmt "7\n\t" \
	op " " fmt "8, " fmt "8\n\t"   op " " fmt "9, " fmt "9\n\t" \
	op " " fmt "10, " fmt "10\n\t" op " " fmt "11, " fmt "11\n\t"

#define S12_OP2(op) \
	op " x0, x0, x0\n\t"   op " x1, x1, x1\n\t" \
	op " x2, x2, x2\n\t"   op " x3, x3, x3\n\t" \
	op " x4, x4, x4\n\t"   op " x5, x5, x5\n\t" \
	op " x6, x6, x6\n\t"   op " x7, x7, x7\n\t" \
	op " x8, x8, x8\n\t"   op " x9, x9, x9\n\t" \
	op " x10, x10, x10\n\t" op " x11, x11, x11\n\t"

#define S12_OP3(op) \
	op " x0, x0, x0, x0\n\t"   op " x1, x1, x1, x1\n\t" \
	op " x2, x2, x2, x2\n\t"   op " x3, x3, x3, x3\n\t" \
	op " x4, x4, x4, x4\n\t"   op " x5, x5, x5, x5\n\t" \
	op " x6, x6, x6, x6\n\t"   op " x7, x7, x7, x7\n\t" \
	op " x8, x8, x8, x8\n\t"   op " x9, x9, x9, x9\n\t" \
	op " x10, x10, x10, x10\n\t" op " x11, x11, x11, x11\n\t"

#define V16_UNARY(op, suf) \
	op " v0."  suf ", v0."  suf "\n\t" op " v1."  suf ", v1."  suf "\n\t" \
	op " v2."  suf ", v2."  suf "\n\t" op " v3."  suf ", v3."  suf "\n\t" \
	op " v4."  suf ", v4."  suf "\n\t" op " v5."  suf ", v5."  suf "\n\t" \
	op " v6."  suf ", v6."  suf "\n\t" op " v7."  suf ", v7."  suf "\n\t" \
	op " v16." suf ", v16." suf "\n\t" op " v17." suf ", v17." suf "\n\t" \
	op " v18." suf ", v18." suf "\n\t" op " v19." suf ", v19." suf "\n\t" \
	op " v20." suf ", v20." suf "\n\t" op " v21." suf ", v21." suf "\n\t" \
	op " v22." suf ", v22." suf "\n\t" op " v23." suf ", v23." suf "\n\t"

#define V16_BIN(op, suf) \
	op " v0."  suf ", v0."  suf ", v0."  suf "\n\t" \
	op " v1."  suf ", v1."  suf ", v1."  suf "\n\t" \
	op " v2."  suf ", v2."  suf ", v2."  suf "\n\t" \
	op " v3."  suf ", v3."  suf ", v3."  suf "\n\t" \
	op " v4."  suf ", v4."  suf ", v4."  suf "\n\t" \
	op " v5."  suf ", v5."  suf ", v5."  suf "\n\t" \
	op " v6."  suf ", v6."  suf ", v6."  suf "\n\t" \
	op " v7."  suf ", v7."  suf ", v7."  suf "\n\t" \
	op " v16." suf ", v16." suf ", v16." suf "\n\t" \
	op " v17." suf ", v17." suf ", v17." suf "\n\t" \
	op " v18." suf ", v18." suf ", v18." suf "\n\t" \
	op " v19." suf ", v19." suf ", v19." suf "\n\t" \
	op " v20." suf ", v20." suf ", v20." suf "\n\t" \
	op " v21." suf ", v21." suf ", v21." suf "\n\t" \
	op " v22." suf ", v22." suf ", v22." suf "\n\t" \
	op " v23." suf ", v23." suf ", v23." suf "\n\t"

#define V16_BIN_C(op, suf, c) \
	op " v0."  suf ", v0."  suf ", " c "." suf "\n\t" \
	op " v1."  suf ", v1."  suf ", " c "." suf "\n\t" \
	op " v2."  suf ", v2."  suf ", " c "." suf "\n\t" \
	op " v3."  suf ", v3."  suf ", " c "." suf "\n\t" \
	op " v4."  suf ", v4."  suf ", " c "." suf "\n\t" \
	op " v5."  suf ", v5."  suf ", " c "." suf "\n\t" \
	op " v6."  suf ", v6."  suf ", " c "." suf "\n\t" \
	op " v7."  suf ", v7."  suf ", " c "." suf "\n\t" \
	op " v16." suf ", v16." suf ", " c "." suf "\n\t" \
	op " v17." suf ", v17." suf ", " c "." suf "\n\t" \
	op " v18." suf ", v18." suf ", " c "." suf "\n\t" \
	op " v19." suf ", v19." suf ", " c "." suf "\n\t" \
	op " v20." suf ", v20." suf ", " c "." suf "\n\t" \
	op " v21." suf ", v21." suf ", " c "." suf "\n\t" \
	op " v22." suf ", v22." suf ", " c "." suf "\n\t" \
	op " v23." suf ", v23." suf ", " c "." suf "\n\t"

#define V16_BIN_LC(op, suf, c) \
	op " v0."  suf ", " c "." suf ", v0."  suf "\n\t" \
	op " v1."  suf ", " c "." suf ", v1."  suf "\n\t" \
	op " v2."  suf ", " c "." suf ", v2."  suf "\n\t" \
	op " v3."  suf ", " c "." suf ", v3."  suf "\n\t" \
	op " v4."  suf ", " c "." suf ", v4."  suf "\n\t" \
	op " v5."  suf ", " c "." suf ", v5."  suf "\n\t" \
	op " v6."  suf ", " c "." suf ", v6."  suf "\n\t" \
	op " v7."  suf ", " c "." suf ", v7."  suf "\n\t" \
	op " v16." suf ", " c "." suf ", v16." suf "\n\t" \
	op " v17." suf ", " c "." suf ", v17." suf "\n\t" \
	op " v18." suf ", " c "." suf ", v18." suf "\n\t" \
	op " v19." suf ", " c "." suf ", v19." suf "\n\t" \
	op " v20." suf ", " c "." suf ", v20." suf "\n\t" \
	op " v21." suf ", " c "." suf ", v21." suf "\n\t" \
	op " v22." suf ", " c "." suf ", v22." suf "\n\t" \
	op " v23." suf ", " c "." suf ", v23." suf "\n\t"

#define V16_FMLA(suf, c1, c2) \
	"fmla v0."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla v1."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla v2."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla v3."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla v4."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla v5."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla v6."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla v7."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla v16." suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla v17." suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla v18." suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla v19." suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla v20." suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla v21." suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla v22." suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla v23." suf ", " c1 "." suf ", " c2 "." suf "\n\t"

#define V16_FMLA_SELF(suf, c) \
	"fmla v0."  suf ", v0."  suf ", " c "." suf "\n\t" \
	"fmla v1."  suf ", v1."  suf ", " c "." suf "\n\t" \
	"fmla v2."  suf ", v2."  suf ", " c "." suf "\n\t" \
	"fmla v3."  suf ", v3."  suf ", " c "." suf "\n\t" \
	"fmla v4."  suf ", v4."  suf ", " c "." suf "\n\t" \
	"fmla v5."  suf ", v5."  suf ", " c "." suf "\n\t" \
	"fmla v6."  suf ", v6."  suf ", " c "." suf "\n\t" \
	"fmla v7."  suf ", v7."  suf ", " c "." suf "\n\t" \
	"fmla v16." suf ", v16." suf ", " c "." suf "\n\t" \
	"fmla v17." suf ", v17." suf ", " c "." suf "\n\t" \
	"fmla v18." suf ", v18." suf ", " c "." suf "\n\t" \
	"fmla v19." suf ", v19." suf ", " c "." suf "\n\t" \
	"fmla v20." suf ", v20." suf ", " c "." suf "\n\t" \
	"fmla v21." suf ", v21." suf ", " c "." suf "\n\t" \
	"fmla v22." suf ", v22." suf ", " c "." suf "\n\t" \
	"fmla v23." suf ", v23." suf ", " c "." suf "\n\t"

#define V16_TBL \
	"tbl v0.16b,  {v24.16b}, v0.16b\n\t" \
	"tbl v1.16b,  {v24.16b}, v1.16b\n\t" \
	"tbl v2.16b,  {v24.16b}, v2.16b\n\t" \
	"tbl v3.16b,  {v24.16b}, v3.16b\n\t" \
	"tbl v4.16b,  {v24.16b}, v4.16b\n\t" \
	"tbl v5.16b,  {v24.16b}, v5.16b\n\t" \
	"tbl v6.16b,  {v24.16b}, v6.16b\n\t" \
	"tbl v7.16b,  {v24.16b}, v7.16b\n\t" \
	"tbl v16.16b, {v24.16b}, v16.16b\n\t" \
	"tbl v17.16b, {v24.16b}, v17.16b\n\t" \
	"tbl v18.16b, {v24.16b}, v18.16b\n\t" \
	"tbl v19.16b, {v24.16b}, v19.16b\n\t" \
	"tbl v20.16b, {v24.16b}, v20.16b\n\t" \
	"tbl v21.16b, {v24.16b}, v21.16b\n\t" \
	"tbl v22.16b, {v24.16b}, v22.16b\n\t" \
	"tbl v23.16b, {v24.16b}, v23.16b\n\t"

/* Register initializers */
#define S_INIT1 "mov x0, #1\n\t"
#define S_INIT12 \
	"mov x0, #1\n\tmov x1, #2\n\tmov x2, #3\n\tmov x3, #4\n\t" \
	"mov x4, #5\n\tmov x5, #6\n\tmov x6, #7\n\tmov x7, #8\n\t" \
	"mov x8, #9\n\tmov x9, #10\n\tmov x10, #11\n\tmov x11, #12\n\t"

#define V_DUP32(reg, val) \
	"mov w12, #" val "\n\tdup " reg ".4s, w12\n\t"

#define V_DUP64(reg, top16) \
	"mov x12, #" top16 "\n\tdup " reg ".2d, x12\n\t"

#define V_INIT_I1 \
	"movi v0.4s, #1\n\t" \
	"movi v1.4s, #1\n\tmovi v2.4s, #1\n\tmovi v3.4s, #1\n\t" \
	"movi v4.4s, #1\n\tmovi v5.4s, #1\n\tmovi v6.4s, #1\n\t" \
	"movi v7.4s, #1\n\tmovi v16.4s, #1\n\tmovi v17.4s, #1\n\t" \
	"movi v18.4s, #1\n\tmovi v19.4s, #1\n\tmovi v20.4s, #1\n\t" \
	"movi v21.4s, #1\n\tmovi v22.4s, #1\n\tmovi v23.4s, #1\n\t" \
	"movi v24.16b, #1\n\t"

#define V_INIT_F32_ALL(val) \
	"mov w12, #" val "\n\t" \
	"dup v0.4s, w12\n\tdup v1.4s, w12\n\tdup v2.4s, w12\n\tdup v3.4s, w12\n\t" \
	"dup v4.4s, w12\n\tdup v5.4s, w12\n\tdup v6.4s, w12\n\tdup v7.4s, w12\n\t" \
	"dup v16.4s, w12\n\tdup v17.4s, w12\n\tdup v18.4s, w12\n\tdup v19.4s, w12\n\t" \
	"dup v20.4s, w12\n\tdup v21.4s, w12\n\tdup v22.4s, w12\n\tdup v23.4s, w12\n\t"

#define V_INIT_F64_ALL(top16) \
	"mov x12, #" top16 "\n\t" \
	"dup v0.2d, x12\n\tdup v1.2d, x12\n\tdup v2.2d, x12\n\tdup v3.2d, x12\n\t" \
	"dup v4.2d, x12\n\tdup v5.2d, x12\n\tdup v6.2d, x12\n\tdup v7.2d, x12\n\t" \
	"dup v16.2d, x12\n\tdup v17.2d, x12\n\tdup v18.2d, x12\n\tdup v19.2d, x12\n\t" \
	"dup v20.2d, x12\n\tdup v21.2d, x12\n\tdup v22.2d, x12\n\tdup v23.2d, x12\n\t"

/* Scalar benchmarks (12 chains) */
#define SCALAR_BENCH(name, body_lat, body_tp) \
	BENCH_FN(, lat_##name, S_INIT1, body_lat, N * 16.0, SCALAR_CLOB) \
	BENCH_FN(, tp_##name, S_INIT12, body_tp, N * 16.0 * 12, SCALAR_CLOB)

SCALAR_BENCH(add, "add x0, x0, x0\n\t", S12_OP2("add"))
SCALAR_BENCH(mul, "mul x0, x0, x0\n\t", S12_OP2("mul"))
SCALAR_BENCH(madd, "madd x0, x0, x0, x0\n\t", S12_OP3("madd"))
SCALAR_BENCH(clz, "clz x0, x0\n\t", S12_OP("clz", "x"))
SCALAR_BENCH(rbit, "rbit x0, x0\n\t", S12_OP("rbit", "x"))

static double
lat_udiv64(void)
{
	double m = 1e30;
	int k;

	for (k = 0; k < TRIALS; k++) {
		uint64_t a = 0x123456789abcdef1ULL;
		uint64_t dividend = 0xfedcba9876543210ULL;
		uint64_t t0 = rdcnt();
		int i;

		for (i = 0; i < N; i++)
			__asm__ volatile(
				"and %0, %0, #0xff\n\t"
				"orr %0, %0, #0x100\n\t"
				"udiv %0, %1, %0\n\t"
				: "+r"(a)
				: "r"(dividend));
		m = best(m, (double)(rdcnt() - t0) / N);
	}
	return m;
}

/* NEON benchmarks (16 chains) */
#define NEON_BENCH(name, init_lat, body_lat, init_tp, body_tp) \
	BENCH_FN(, lat_##name, init_lat, body_lat, N * 16.0, NEON_CLOB) \
	BENCH_FN(, tp_##name, init_tp, body_tp, N * 16.0 * 16, NEON_CLOB)

NEON_BENCH(vadd_4s, "movi v0.4s, #1\n\t", "add v0.4s, v0.4s, v0.4s\n\t",
	V_INIT_I1, V16_BIN("add", "4s"))
NEON_BENCH(vtbl_16b, "movi v0.16b, #1\n\tmovi v24.16b, #1\n\t",
	"tbl v0.16b, {v24.16b}, v0.16b\n\t", V_INIT_I1, V16_TBL)
NEON_BENCH(vmul_4s, "movi v0.4s, #1\n\t", "mul v0.4s, v0.4s, v0.4s\n\t",
	V_INIT_I1, V16_BIN("mul", "4s"))
NEON_BENCH(vcnt_16b, "movi v0.16b, #1\n\t", "cnt v0.16b, v0.16b\n\t",
	V_INIT_I1, V16_UNARY("cnt", "16b"))

/* f32 add: d = 1.0 (0x3f800000), c = 2^-20 (0x35800000) -> 1.0..2.0 */
NEON_BENCH(vfadd_4s,
	V_DUP32("v0", "0x3f800000") V_DUP32("v24", "0x35800000"),
	"fadd v0.4s, v0.4s, v24.4s\n\t",
	V_INIT_F32_ALL("0x3f800000") V_DUP32("v24", "0x35800000"),
	V16_BIN_C("fadd", "4s", "v24"))

/* f32 fmla full latency: d += d * (-2.0) -> -d, oscillates +/-1.0 */
NEON_BENCH(vfmla_4s,
	V_DUP32("v0", "0x3f800000") V_DUP32("v24", "0xc0000000"),
	"fmla v0.4s, v0.4s, v24.4s\n\t",
	V_INIT_F32_ALL("0x3f800000") V_DUP32("v24", "0xc0000000"),
	V16_FMLA_SELF("4s", "v24"))

/* f32 fmla accumulator forwarding: d += 1.0 * 2^-20 -> 1.0..2.0 */
NEON_BENCH(vfmla_acc_4s,
	V_DUP32("v0", "0x3f800000") V_DUP32("v24", "0x3f800000")
	V_DUP32("v25", "0x35800000"),
	"fmla v0.4s, v24.4s, v25.4s\n\t",
	V_INIT_F32_ALL("0x3f800000") V_DUP32("v24", "0x3f800000")
	V_DUP32("v25", "0x35800000"),
	V16_FMLA("4s", "v24", "v25"))

/* f64 add: d = 1.0 (0x3ff0...), c = 2^-20 (0x3eb0...) -> 1.0..2.0 */
NEON_BENCH(vfadd_2d,
	V_DUP64("v0", "0x3ff0000000000000") V_DUP64("v24", "0x3eb0000000000000"),
	"fadd v0.2d, v0.2d, v24.2d\n\t",
	V_INIT_F64_ALL("0x3ff0000000000000")
	V_DUP64("v24", "0x3eb0000000000000"),
	V16_BIN_C("fadd", "2d", "v24"))

/* f64 fmla full latency: d += d * (-2.0) -> -d */
NEON_BENCH(vfmla_2d,
	V_DUP64("v0", "0x3ff0000000000000") V_DUP64("v24", "0xc000000000000000"),
	"fmla v0.2d, v0.2d, v24.2d\n\t",
	V_INIT_F64_ALL("0x3ff0000000000000")
	V_DUP64("v24", "0xc000000000000000"),
	V16_FMLA_SELF("2d", "v24"))

/* f32 fdiv: d = 1.5 / d, starts 1.25 (0x3fa00000), oscillates 1.25 <-> 1.2 */
NEON_BENCH(vfdiv_4s,
	V_DUP32("v0", "0x3fa00000") V_DUP32("v24", "0x3fc00000"),
	"fdiv v0.4s, v24.4s, v0.4s\n\t",
	V_INIT_F32_ALL("0x3fa00000") V_DUP32("v24", "0x3fc00000"),
	V16_BIN_LC("fdiv", "4s", "v24"))

#ifndef ARMBENCH_NO_SVE

static int
has_sve(void)
{
#ifdef __linux__
	return (getauxval(AT_HWCAP) & HWCAP_SVE) != 0;
#elif defined(__ARM_FEATURE_SVE)
	return 1;
#else
	return 0;
#endif
}

#ifdef __clang__
#define SVE_ATTR __attribute__((noinline, target("sve")))
#define SVE2_ATTR __attribute__((noinline, target("sve2")))
#else
#define SVE_ATTR __attribute__((noinline, target("+sve")))
#define SVE2_ATTR __attribute__((noinline, target("+sve2")))
#endif

SVE_ATTR
static unsigned long
sve_vl_bits(void)
{
	unsigned long bytes;

	__asm__ volatile("rdvl %0, #1" : "=r"(bytes));
	return bytes * 8;
}

#define Z_DUP32(reg, val) \
	"mov w12, #" val "\n\tdup " reg ".s, w12\n\t"

#define Z_DUP64(reg, top16) \
	"mov x12, #" top16 "\n\tdup " reg ".d, x12\n\t"

#define Z_INIT_I1(suf) \
	"dup z0."  suf ", #1\n\tdup z1."  suf ", #1\n\t" \
	"dup z2."  suf ", #1\n\tdup z3."  suf ", #1\n\t" \
	"dup z4."  suf ", #1\n\tdup z5."  suf ", #1\n\t" \
	"dup z6."  suf ", #1\n\tdup z7."  suf ", #1\n\t" \
	"dup z16." suf ", #1\n\tdup z17." suf ", #1\n\t" \
	"dup z18." suf ", #1\n\tdup z19." suf ", #1\n\t" \
	"dup z20." suf ", #1\n\tdup z21." suf ", #1\n\t" \
	"dup z22." suf ", #1\n\tdup z23." suf ", #1\n\t" \
	"dup z24." suf ", #1\n\tdup z25." suf ", #1\n\t"

#define Z_INIT_F32_ALL(val) \
	"mov w12, #" val "\n\t" \
	"dup z0.s, w12\n\tdup z1.s, w12\n\tdup z2.s, w12\n\tdup z3.s, w12\n\t" \
	"dup z4.s, w12\n\tdup z5.s, w12\n\tdup z6.s, w12\n\tdup z7.s, w12\n\t" \
	"dup z16.s, w12\n\tdup z17.s, w12\n\tdup z18.s, w12\n\tdup z19.s, w12\n\t" \
	"dup z20.s, w12\n\tdup z21.s, w12\n\tdup z22.s, w12\n\tdup z23.s, w12\n\t"

#define Z_INIT_F64_ALL(top16) \
	"mov x12, #" top16 "\n\t" \
	"dup z0.d, x12\n\tdup z1.d, x12\n\tdup z2.d, x12\n\tdup z3.d, x12\n\t" \
	"dup z4.d, x12\n\tdup z5.d, x12\n\tdup z6.d, x12\n\tdup z7.d, x12\n\t" \
	"dup z16.d, x12\n\tdup z17.d, x12\n\tdup z18.d, x12\n\tdup z19.d, x12\n\t" \
	"dup z20.d, x12\n\tdup z21.d, x12\n\tdup z22.d, x12\n\tdup z23.d, x12\n\t"

#define Z16_UNPR_BIN(op, suf) \
	op " z0."  suf ", z0."  suf ", z0."  suf "\n\t" \
	op " z1."  suf ", z1."  suf ", z1."  suf "\n\t" \
	op " z2."  suf ", z2."  suf ", z2."  suf "\n\t" \
	op " z3."  suf ", z3."  suf ", z3."  suf "\n\t" \
	op " z4."  suf ", z4."  suf ", z4."  suf "\n\t" \
	op " z5."  suf ", z5."  suf ", z5."  suf "\n\t" \
	op " z6."  suf ", z6."  suf ", z6."  suf "\n\t" \
	op " z7."  suf ", z7."  suf ", z7."  suf "\n\t" \
	op " z16." suf ", z16." suf ", z16." suf "\n\t" \
	op " z17." suf ", z17." suf ", z17." suf "\n\t" \
	op " z18." suf ", z18." suf ", z18." suf "\n\t" \
	op " z19." suf ", z19." suf ", z19." suf "\n\t" \
	op " z20." suf ", z20." suf ", z20." suf "\n\t" \
	op " z21." suf ", z21." suf ", z21." suf "\n\t" \
	op " z22." suf ", z22." suf ", z22." suf "\n\t" \
	op " z23." suf ", z23." suf ", z23." suf "\n\t"

#define Z16_PRED_UN(op, suf) \
	op " z0."  suf ", p0/m, z0."  suf "\n\t" \
	op " z1."  suf ", p0/m, z1."  suf "\n\t" \
	op " z2."  suf ", p0/m, z2."  suf "\n\t" \
	op " z3."  suf ", p0/m, z3."  suf "\n\t" \
	op " z4."  suf ", p0/m, z4."  suf "\n\t" \
	op " z5."  suf ", p0/m, z5."  suf "\n\t" \
	op " z6."  suf ", p0/m, z6."  suf "\n\t" \
	op " z7."  suf ", p0/m, z7."  suf "\n\t" \
	op " z16." suf ", p0/m, z16." suf "\n\t" \
	op " z17." suf ", p0/m, z17." suf "\n\t" \
	op " z18." suf ", p0/m, z18." suf "\n\t" \
	op " z19." suf ", p0/m, z19." suf "\n\t" \
	op " z20." suf ", p0/m, z20." suf "\n\t" \
	op " z21." suf ", p0/m, z21." suf "\n\t" \
	op " z22." suf ", p0/m, z22." suf "\n\t" \
	op " z23." suf ", p0/m, z23." suf "\n\t"

#define Z16_PRED_BIN(op, suf) \
	op " z0."  suf ", p0/m, z0."  suf ", z0."  suf "\n\t" \
	op " z1."  suf ", p0/m, z1."  suf ", z1."  suf "\n\t" \
	op " z2."  suf ", p0/m, z2."  suf ", z2."  suf "\n\t" \
	op " z3."  suf ", p0/m, z3."  suf ", z3."  suf "\n\t" \
	op " z4."  suf ", p0/m, z4."  suf ", z4."  suf "\n\t" \
	op " z5."  suf ", p0/m, z5."  suf ", z5."  suf "\n\t" \
	op " z6."  suf ", p0/m, z6."  suf ", z6."  suf "\n\t" \
	op " z7."  suf ", p0/m, z7."  suf ", z7."  suf "\n\t" \
	op " z16." suf ", p0/m, z16." suf ", z16." suf "\n\t" \
	op " z17." suf ", p0/m, z17." suf ", z17." suf "\n\t" \
	op " z18." suf ", p0/m, z18." suf ", z18." suf "\n\t" \
	op " z19." suf ", p0/m, z19." suf ", z19." suf "\n\t" \
	op " z20." suf ", p0/m, z20." suf ", z20." suf "\n\t" \
	op " z21." suf ", p0/m, z21." suf ", z21." suf "\n\t" \
	op " z22." suf ", p0/m, z22." suf ", z22." suf "\n\t" \
	op " z23." suf ", p0/m, z23." suf ", z23." suf "\n\t"

#define Z16_PRED_BIN_C(op, suf, c) \
	op " z0."  suf ", p0/m, z0."  suf ", " c "." suf "\n\t" \
	op " z1."  suf ", p0/m, z1."  suf ", " c "." suf "\n\t" \
	op " z2."  suf ", p0/m, z2."  suf ", " c "." suf "\n\t" \
	op " z3."  suf ", p0/m, z3."  suf ", " c "." suf "\n\t" \
	op " z4."  suf ", p0/m, z4."  suf ", " c "." suf "\n\t" \
	op " z5."  suf ", p0/m, z5."  suf ", " c "." suf "\n\t" \
	op " z6."  suf ", p0/m, z6."  suf ", " c "." suf "\n\t" \
	op " z7."  suf ", p0/m, z7."  suf ", " c "." suf "\n\t" \
	op " z16." suf ", p0/m, z16." suf ", " c "." suf "\n\t" \
	op " z17." suf ", p0/m, z17." suf ", " c "." suf "\n\t" \
	op " z18." suf ", p0/m, z18." suf ", " c "." suf "\n\t" \
	op " z19." suf ", p0/m, z19." suf ", " c "." suf "\n\t" \
	op " z20." suf ", p0/m, z20." suf ", " c "." suf "\n\t" \
	op " z21." suf ", p0/m, z21." suf ", " c "." suf "\n\t" \
	op " z22." suf ", p0/m, z22." suf ", " c "." suf "\n\t" \
	op " z23." suf ", p0/m, z23." suf ", " c "." suf "\n\t"

#define Z16_FMLA(suf, c1, c2) \
	"fmla z0."  suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla z1."  suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla z2."  suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla z3."  suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla z4."  suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla z5."  suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla z6."  suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla z7."  suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla z16." suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla z17." suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla z18." suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla z19." suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla z20." suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla z21." suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla z22." suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t" \
	"fmla z23." suf ", p0/m, " c1 "." suf ", " c2 "." suf "\n\t"

#define Z16_FMLA_SELF(suf, c) \
	"fmla z0."  suf ", p0/m, z0."  suf ", " c "." suf "\n\t" \
	"fmla z1."  suf ", p0/m, z1."  suf ", " c "." suf "\n\t" \
	"fmla z2."  suf ", p0/m, z2."  suf ", " c "." suf "\n\t" \
	"fmla z3."  suf ", p0/m, z3."  suf ", " c "." suf "\n\t" \
	"fmla z4."  suf ", p0/m, z4."  suf ", " c "." suf "\n\t" \
	"fmla z5."  suf ", p0/m, z5."  suf ", " c "." suf "\n\t" \
	"fmla z6."  suf ", p0/m, z6."  suf ", " c "." suf "\n\t" \
	"fmla z7."  suf ", p0/m, z7."  suf ", " c "." suf "\n\t" \
	"fmla z16." suf ", p0/m, z16." suf ", " c "." suf "\n\t" \
	"fmla z17." suf ", p0/m, z17." suf ", " c "." suf "\n\t" \
	"fmla z18." suf ", p0/m, z18." suf ", " c "." suf "\n\t" \
	"fmla z19." suf ", p0/m, z19." suf ", " c "." suf "\n\t" \
	"fmla z20." suf ", p0/m, z20." suf ", " c "." suf "\n\t" \
	"fmla z21." suf ", p0/m, z21." suf ", " c "." suf "\n\t" \
	"fmla z22." suf ", p0/m, z22." suf ", " c "." suf "\n\t" \
	"fmla z23." suf ", p0/m, z23." suf ", " c "." suf "\n\t"

#define Z16_TBL \
	"tbl z0.b,  {z24.b}, z0.b\n\t" \
	"tbl z1.b,  {z24.b}, z1.b\n\t" \
	"tbl z2.b,  {z24.b}, z2.b\n\t" \
	"tbl z3.b,  {z24.b}, z3.b\n\t" \
	"tbl z4.b,  {z24.b}, z4.b\n\t" \
	"tbl z5.b,  {z24.b}, z5.b\n\t" \
	"tbl z6.b,  {z24.b}, z6.b\n\t" \
	"tbl z7.b,  {z24.b}, z7.b\n\t" \
	"tbl z16.b, {z24.b}, z16.b\n\t" \
	"tbl z17.b, {z24.b}, z17.b\n\t" \
	"tbl z18.b, {z24.b}, z18.b\n\t" \
	"tbl z19.b, {z24.b}, z19.b\n\t" \
	"tbl z20.b, {z24.b}, z20.b\n\t" \
	"tbl z21.b, {z24.b}, z21.b\n\t" \
	"tbl z22.b, {z24.b}, z22.b\n\t" \
	"tbl z23.b, {z24.b}, z23.b\n\t"

#define SVE_BENCH(name, init_lat, body_lat, init_tp, body_tp) \
	BENCH_FN(SVE_ATTR, lat_##name, init_lat, body_lat, N * 16.0, SVE_CLOB) \
	BENCH_FN(SVE_ATTR, tp_##name, init_tp, body_tp, N * 16.0 * 16, SVE_CLOB)

SVE_BENCH(sve_add_s, "dup z0.s, #1\n\t", "add z0.s, z0.s, z0.s\n\t",
	Z_INIT_I1("s"), Z16_UNPR_BIN("add", "s"))
SVE_BENCH(sve_tbl_b, "dup z0.b, #1\n\tdup z24.b, #1\n\t",
	"tbl z0.b, {z24.b}, z0.b\n\t", Z_INIT_I1("b"), Z16_TBL)
SVE_BENCH(sve_mul_s, "ptrue p0.s\n\tdup z0.s, #1\n\t",
	"mul z0.s, p0/m, z0.s, z0.s\n\t",
	"ptrue p0.s\n\t" Z_INIT_I1("s"), Z16_PRED_BIN("mul", "s"))
SVE_BENCH(sve_cnt_b, "ptrue p0.b\n\tdup z0.b, #1\n\t",
	"cnt z0.b, p0/m, z0.b\n\t",
	"ptrue p0.b\n\t" Z_INIT_I1("b"), Z16_PRED_UN("cnt", "b"))
SVE_BENCH(sve_fadd_s,
	"ptrue p0.s\n\t" Z_DUP32("z0", "0x3f800000") Z_DUP32("z24", "0x35800000"),
	"fadd z0.s, p0/m, z0.s, z24.s\n\t",
	"ptrue p0.s\n\t" Z_INIT_F32_ALL("0x3f800000") Z_DUP32("z24", "0x35800000"),
	Z16_PRED_BIN_C("fadd", "s", "z24"))
SVE_BENCH(sve_fmla_s,
	"ptrue p0.s\n\t" Z_DUP32("z0", "0x3f800000") Z_DUP32("z24", "0xc0000000"),
	"fmla z0.s, p0/m, z0.s, z24.s\n\t",
	"ptrue p0.s\n\t" Z_INIT_F32_ALL("0x3f800000") Z_DUP32("z24", "0xc0000000"),
	Z16_FMLA_SELF("s", "z24"))
SVE_BENCH(sve_fmla_acc_s,
	"ptrue p0.s\n\t" Z_DUP32("z0", "0x3f800000")
	Z_DUP32("z24", "0x3f800000") Z_DUP32("z25", "0x35800000"),
	"fmla z0.s, p0/m, z24.s, z25.s\n\t",
	"ptrue p0.s\n\t" Z_INIT_F32_ALL("0x3f800000")
	Z_DUP32("z24", "0x3f800000") Z_DUP32("z25", "0x35800000"),
	Z16_FMLA("s", "z24", "z25"))
SVE_BENCH(sve_fadd_d,
	"ptrue p0.d\n\t" Z_DUP64("z0", "0x3ff0000000000000")
	Z_DUP64("z24", "0x3eb0000000000000"),
	"fadd z0.d, p0/m, z0.d, z24.d\n\t",
	"ptrue p0.d\n\t" Z_INIT_F64_ALL("0x3ff0000000000000")
	Z_DUP64("z24", "0x3eb0000000000000"),
	Z16_PRED_BIN_C("fadd", "d", "z24"))
SVE_BENCH(sve_fmla_d,
	"ptrue p0.d\n\t" Z_DUP64("z0", "0x3ff0000000000000")
	Z_DUP64("z24", "0xc000000000000000"),
	"fmla z0.d, p0/m, z0.d, z24.d\n\t",
	"ptrue p0.d\n\t" Z_INIT_F64_ALL("0x3ff0000000000000")
	Z_DUP64("z24", "0xc000000000000000"),
	Z16_FMLA_SELF("d", "z24"))

static void
run_sve(double s)
{
	printf("sve_vl %lu\n", sve_vl_bits());
	printf("sve_add.s %.2f %.2f\n",
		lat_sve_add_s() / s, tp_sve_add_s() / s);
	printf("sve_tbl.b %.2f %.2f\n",
		lat_sve_tbl_b() / s, tp_sve_tbl_b() / s);
	printf("sve_mul.s %.2f %.2f\n",
		lat_sve_mul_s() / s, tp_sve_mul_s() / s);
	printf("sve_cnt.b %.2f %.2f\n",
		lat_sve_cnt_b() / s, tp_sve_cnt_b() / s);
	printf("sve_fadd.s %.2f %.2f\n",
		lat_sve_fadd_s() / s, tp_sve_fadd_s() / s);
	printf("sve_fmla.s %.2f %.2f\n",
		lat_sve_fmla_s() / s, tp_sve_fmla_s() / s);
	printf("sve_fmla_acc.s %.2f %.2f\n",
		lat_sve_fmla_acc_s() / s, tp_sve_fmla_acc_s() / s);
	printf("sve_fadd.d %.2f %.2f\n",
		lat_sve_fadd_d() / s, tp_sve_fadd_d() / s);
	printf("sve_fmla.d %.2f %.2f\n",
		lat_sve_fmla_d() / s, tp_sve_fmla_d() / s);
}

#ifndef ARMBENCH_NO_SVE2

static int
has_sve2(void)
{
#ifdef __linux__
	return (getauxval(AT_HWCAP2) & HWCAP2_SVE2) != 0;
#elif defined(__ARM_FEATURE_SVE2)
	return 1;
#else
	return 0;
#endif
}

#define Z16_UNPR_TERN(op, suf, c1, c2) \
	op " z0."  suf ", z0."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	op " z1."  suf ", z1."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	op " z2."  suf ", z2."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	op " z3."  suf ", z3."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	op " z4."  suf ", z4."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	op " z5."  suf ", z5."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	op " z6."  suf ", z6."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	op " z7."  suf ", z7."  suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	op " z16." suf ", z16." suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	op " z17." suf ", z17." suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	op " z18." suf ", z18." suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	op " z19." suf ", z19." suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	op " z20." suf ", z20." suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	op " z21." suf ", z21." suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	op " z22." suf ", z22." suf ", " c1 "." suf ", " c2 "." suf "\n\t" \
	op " z23." suf ", z23." suf ", " c1 "." suf ", " c2 "." suf "\n\t"

#define Z16_XAR \
	"xar z0.d,  z0.d,  z24.d, #7\n\t" \
	"xar z1.d,  z1.d,  z24.d, #7\n\t" \
	"xar z2.d,  z2.d,  z24.d, #7\n\t" \
	"xar z3.d,  z3.d,  z24.d, #7\n\t" \
	"xar z4.d,  z4.d,  z24.d, #7\n\t" \
	"xar z5.d,  z5.d,  z24.d, #7\n\t" \
	"xar z6.d,  z6.d,  z24.d, #7\n\t" \
	"xar z7.d,  z7.d,  z24.d, #7\n\t" \
	"xar z16.d, z16.d, z24.d, #7\n\t" \
	"xar z17.d, z17.d, z24.d, #7\n\t" \
	"xar z18.d, z18.d, z24.d, #7\n\t" \
	"xar z19.d, z19.d, z24.d, #7\n\t" \
	"xar z20.d, z20.d, z24.d, #7\n\t" \
	"xar z21.d, z21.d, z24.d, #7\n\t" \
	"xar z22.d, z22.d, z24.d, #7\n\t" \
	"xar z23.d, z23.d, z24.d, #7\n\t"

#define Z16_TBL2 \
	"tbl z0.b,  {z24.b, z25.b}, z0.b\n\t" \
	"tbl z1.b,  {z24.b, z25.b}, z1.b\n\t" \
	"tbl z2.b,  {z24.b, z25.b}, z2.b\n\t" \
	"tbl z3.b,  {z24.b, z25.b}, z3.b\n\t" \
	"tbl z4.b,  {z24.b, z25.b}, z4.b\n\t" \
	"tbl z5.b,  {z24.b, z25.b}, z5.b\n\t" \
	"tbl z6.b,  {z24.b, z25.b}, z6.b\n\t" \
	"tbl z7.b,  {z24.b, z25.b}, z7.b\n\t" \
	"tbl z16.b, {z24.b, z25.b}, z16.b\n\t" \
	"tbl z17.b, {z24.b, z25.b}, z17.b\n\t" \
	"tbl z18.b, {z24.b, z25.b}, z18.b\n\t" \
	"tbl z19.b, {z24.b, z25.b}, z19.b\n\t" \
	"tbl z20.b, {z24.b, z25.b}, z20.b\n\t" \
	"tbl z21.b, {z24.b, z25.b}, z21.b\n\t" \
	"tbl z22.b, {z24.b, z25.b}, z22.b\n\t" \
	"tbl z23.b, {z24.b, z25.b}, z23.b\n\t"

#define SVE2_BENCH(name, init_lat, body_lat, init_tp, body_tp) \
	BENCH_FN(SVE2_ATTR, lat_##name, init_lat, body_lat, N * 16.0, SVE_CLOB) \
	BENCH_FN(SVE2_ATTR, tp_##name, init_tp, body_tp, N * 16.0 * 16, SVE_CLOB)

SVE2_BENCH(sve2_eor3_d,
	"dup z0.d, #1\n\tdup z24.d, #2\n\tdup z25.d, #3\n\t",
	"eor3 z0.d, z0.d, z24.d, z25.d\n\t",
	Z_INIT_I1("d"), Z16_UNPR_TERN("eor3", "d", "z24", "z25"))
SVE2_BENCH(sve2_bcax_d,
	"dup z0.d, #1\n\tdup z24.d, #2\n\tdup z25.d, #3\n\t",
	"bcax z0.d, z0.d, z24.d, z25.d\n\t",
	Z_INIT_I1("d"), Z16_UNPR_TERN("bcax", "d", "z24", "z25"))
SVE2_BENCH(sve2_pmul_b, "dup z0.b, #1\n\t",
	"pmul z0.b, z0.b, z0.b\n\t", Z_INIT_I1("b"), Z16_UNPR_BIN("pmul", "b"))
SVE2_BENCH(sve2_mul_s, "dup z0.s, #1\n\t",
	"mul z0.s, z0.s, z0.s\n\t", Z_INIT_I1("s"), Z16_UNPR_BIN("mul", "s"))
SVE2_BENCH(sve2_xar_d, "dup z0.d, #1\n\tdup z24.d, #3\n\t",
	"xar z0.d, z0.d, z24.d, #7\n\t", Z_INIT_I1("d"), Z16_XAR)
SVE2_BENCH(sve2_tbl2_b, "dup z0.b, #1\n\tdup z24.b, #1\n\tdup z25.b, #1\n\t",
	"tbl z0.b, {z24.b, z25.b}, z0.b\n\t", Z_INIT_I1("b"), Z16_TBL2)

static void
run_sve2(double s)
{
	printf("sve2_eor3.d %.2f %.2f\n",
		lat_sve2_eor3_d() / s, tp_sve2_eor3_d() / s);
	printf("sve2_bcax.d %.2f %.2f\n",
		lat_sve2_bcax_d() / s, tp_sve2_bcax_d() / s);
	printf("sve2_pmul.b %.2f %.2f\n",
		lat_sve2_pmul_b() / s, tp_sve2_pmul_b() / s);
	printf("sve2_mul.s %.2f %.2f\n",
		lat_sve2_mul_s() / s, tp_sve2_mul_s() / s);
	printf("sve2_xar.d %.2f %.2f\n",
		lat_sve2_xar_d() / s, tp_sve2_xar_d() / s);
	printf("sve2_tbl2.b %.2f %.2f\n",
		lat_sve2_tbl2_b() / s, tp_sve2_tbl2_b() / s);
}

#endif /* !ARMBENCH_NO_SVE2 */
#endif /* !ARMBENCH_NO_SVE */

int
main(void)
{
	double s = lat_add();	/* counter ticks per core cycle */

	printf("cntfrq %llu\n", (unsigned long long)cntfrq());
	printf("scale %.6f\n", s);

	/* Scalar */
	printf("add %.2f %.2f\n", lat_add() / s, tp_add() / s);
	printf("mul %.2f %.2f\n", lat_mul() / s, tp_mul() / s);
	printf("madd %.2f %.2f\n", lat_madd() / s, tp_madd() / s);
	printf("clz %.2f %.2f\n", lat_clz() / s, tp_clz() / s);
	printf("rbit %.2f %.2f\n", lat_rbit() / s, tp_rbit() / s);
	/* udiv chain: and + orr + udiv: subtract the 2 single-cycle ops */
	printf("udiv64 %.2f -\n", lat_udiv64() / s - 2.0);

	/* NEON (128-bit ASIMD) */
	printf("vadd.4s %.2f %.2f\n", lat_vadd_4s() / s, tp_vadd_4s() / s);
	printf("vtbl.16b %.2f %.2f\n", lat_vtbl_16b() / s, tp_vtbl_16b() / s);
	printf("vmul.4s %.2f %.2f\n", lat_vmul_4s() / s, tp_vmul_4s() / s);
	printf("vcnt.16b %.2f %.2f\n", lat_vcnt_16b() / s, tp_vcnt_16b() / s);
	printf("vfadd.4s %.2f %.2f\n", lat_vfadd_4s() / s, tp_vfadd_4s() / s);
	printf("vfmla.4s %.2f %.2f\n", lat_vfmla_4s() / s, tp_vfmla_4s() / s);
	printf("vfmla_acc.4s %.2f %.2f\n",
		lat_vfmla_acc_4s() / s, tp_vfmla_acc_4s() / s);
	printf("vfadd.2d %.2f %.2f\n", lat_vfadd_2d() / s, tp_vfadd_2d() / s);
	printf("vfmla.2d %.2f %.2f\n", lat_vfmla_2d() / s, tp_vfmla_2d() / s);
	printf("vfdiv.4s %.2f %.2f\n", lat_vfdiv_4s() / s, tp_vfdiv_4s() / s);

#ifndef ARMBENCH_NO_SVE
	if (has_sve()) {
		run_sve(s);
#ifndef ARMBENCH_NO_SVE2
		if (has_sve2())
			run_sve2(s);
#endif
	}
#endif
	return 0;
}
