# GT 1030 calibration run
SM clock after the runs: 1530 MHz (nvidia-smi). Costs are throughput ratios to fadd in the same run.
Probe: 2048 warps on SMs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] (gl_SMCountNV 40, gl_WarpsPerSMNV 32, highest warp slot 31).
fadd: 0.000 ns a lane-step, 2.02 warp instructions a clock an SM (sm_61 peak 4).

## Fitted classes

| class | prelude | measured | from test |
|---|---:|---:|---|
| iadd | 1 | 0.51 | iadd |
| logic | 1 | 1.50 | xor_add |
| shift | 2 | 1.01 | shl_var |
| imul | 3 | 0.99 | imul |
| idiv | 28.5 | 24.69 | udiv |
| idivk | 8.75 | 2.53 | udiv_const |
| cmp | 2.375 | 1.17 | cmp_select |
| select | 1.625 | 0.80 | select |
| minmax | 1 | 1.54 | umin_add |
| bitcnt | 3 | 3.51 | bitcount |
| conv | 3 | 2.94 | f2u2f |
| bitcast | 0 | -0.00 | bitcast |
| fadd | 1 | 1.00 | fadd (the reference) |
| fmul | 1 | 1.00 | fmul |
| fdiv | 3 | 3.08 | fdiv |
| fsqrt | 4 | 3.99 | fsqrt |
| ftrans | 4 | 3.96 | exp2 |
| fpow | 8 | 7.87 | pow |
| f64 | 32.375 | 36.72 | dadd |
| load | 6.875 | 7.36 | load_l2 |
| branch | 6.25 | 0.70 | branch_uniform_m32 |
| diverge | 14.375 | 5.82 | branch_divergent_m32 |
| barrier | 9.125 | 5.74 | barrier |
| atomic_shared | 6.625 | 5.90 | atomic_shared |
| atomic_global | 50 | 24.19 | atomic_global |
| store | 15 | 15.26 | store_l2 |
| x_atomic_global_dram | - | 207.01 | atomic_global_dram |
| x_atomic_global_f32 | - | 222.08 | atomic_global_f32 |
| x_atomic_global_same | - | 93.12 | atomic_global_same |
| x_atomic_global_u64 | - | 237.30 | atomic_global_u64 |
| x_atomic_shared_f32 | - | 17.50 | atomic_shared_f32 |
| x_atomic_shared_same | - | 54.69 | atomic_shared_same |
| x_ballot | - | -0.16 | sg_ballot |
| x_barrier1024 | - | 5.96 | barrier_wg1024 |
| x_cas_global | - | 198.75 | atomic_global_cas |
| x_clock | - | 6.36 | clock_read |
| x_deriv | - | 3.07 | frag_dfdx |
| x_dp4a | - | 0.51 | udot4x8 |
| x_f64div | - | 274.73 | ddiv |
| x_f64sqrt | - | 608.87 | dsqrt |
| x_i64add | - | 1.07 | u64_add |
| x_i64mul | - | 4.20 | u64_mul |
| x_image_load | - | 15.46 | image_load |
| x_imulhi | - | 2.02 | umulhi |
| x_load_bcast | - | 3.81 | load_bcast |
| x_load_dram | - | 104.16 | load_dram |
| x_load_shared | - | 3.50 | load_shared |
| x_load_shared_conflict | - | 126.38 | load_shared_conflict |
| x_load_ubo | - | 9.95 | load_ubo |
| x_load_ubo_div | - | 275.41 | load_ubo_divergent |
| x_match | - | 9.21 | sg_partition |
| x_part_reduce | - | 56.12 | sg_partitioned_add |
| x_red_global | - | 205.06 | atomic_global_red |
| x_rtclock | - | 6.33 | clock_realtime_read |
| x_sg_barrier | - | 0.85 | subgroup_barrier |
| x_sg_cluster4 | - | 16.04 | sg_clustered_add4 |
| x_sg_reduce | - | 41.62 | sg_add |
| x_sg_scan | - | 52.59 | sg_inclusive_add |
| x_shfl | - | 3.95 | sg_shuffle |
| x_store_dram | - | 32.07 | store_dram |
| x_store_shared | - | 3.48 | store_shared |
| x_tex_bilinear | - | 14.31 | tex_bilinear |
| x_tex_bilinear_rgba32f | - | 27.40 | tex_bilinear_rgba32f |
| x_tex_compare | - | 12.91 | tex_compare |
| x_tex_fetch | - | 13.65 | tex_fetch |
| x_tex_implicit | - | 28.23 | frag_tex_implicit |
| x_tex_trilinear | - | 31.19 | tex_trilinear |
| x_vote | - | 0.49 | sg_any |

## Every test

measured: cost of one step / fadd. fitted, prelude: the step priced by the fitted costs and by the prelude model. B/step: driver binary bytes a step (sm_61 SASS: ~10.7 B an instruction). lat: SM clocks a step in one warp.

| test | ops | measured | fitted | prelude | B/step | lat | note |
|---|---|---:|---:|---:|---:|---:|---|
| iadd * | iadd | 0.51 ± 0.01 | 0.51 | 1 | 16 | 5.3 |  |
| isub | iadd | 0.51 ± 0.01 | 0.51 | 1 | 16 | - | latency: b - (b - a) folds in a 2-chain ring |
| xor_add * | logic iadd | 2.01 ± 0.20 | 2.01 | 2 | 32 | 8.4 |  |
| and_add | logic iadd | 2.03 ± 0.12 | 2.01 | 2 | 32 | 8.4 |  |
| or_add | logic iadd | 1.99 ± 0.03 | 2.01 | 2 | 32 | 8.3 |  |
| not_add | logic iadd | 1.03 ± 0.08 | 2.01 | 2 | 32 | 4.3 | ~a + b = b - a - 1: the not can become a negated add operand |
| lop3_select | 4×logic iadd | 2.00 ± 0.04 | 6.51 | 5 | 32 | - | a 3-input function: one LOP3 on sm_61 |
| lop3_xor3 | 2×logic iadd | 2.05 ± 0.20 | 3.51 | 3 | 32 | - | one LOP3 |
| shl_var * | shift | 1.01 ± 0.03 | 1.01 | 2 | 16 | 4.3 | counts past 31 are undefined in SPIR-V; the hardware clamps |
| shr_var | shift | 1.00 ± 0.01 | 1.01 | 2 | 16 | 4.3 |  |
| sar_var | shift | 1.01 ± 0.06 | 1.01 | 2 | 16 | 4.3 |  |
| shr_const_add | shift iadd | 1.03 ± 0.10 | 1.52 | 3 | 16 | 4.3 |  |
| shl_const_add | shift iadd | 0.50 ± 0.07 | 1.52 | 3 | 16 | 5.3 | ISCADD: shift and add in one |
| rotl | 2×shift 2×logic | 2.15 ± 0.17 | 5.02 | 6 | 48 | 6.6 | no funnel shift on sm_61: two shifts and a LOP3 |
| imul * | imul | 0.99 ± 0.02 | 0.99 | 3 | 16 | 4.2 | XMAD sequence on sm_61 |
| imad | imul iadd | 1.04 ± 0.15 | 1.50 | 4 | 16 | - | the add folds into the XMAD chain |
| imul_const | imul iadd | 1.00 ± 0.06 | 1.50 | 4 | 16 | 4.3 |  |
| imul_pow2 | shift iadd | 0.51 ± 0.07 | 1.52 | 3 | 16 | 5.3 | ucas prices x*2^n as a shift |
| umulhi * | x_imulhi iadd | 2.54 ± 0.01 | 2.54 | - | 16 | 9.2 |  |
| udiv * | idiv iadd | 25.20 ± 0.29 | 25.20 | 29.5 | 328 | 150.0 | emulated: no divide unit |
| umod | idiv iadd | 25.95 ± 0.39 | 25.20 | 29.5 | 348 | 153.2 |  |
| sdiv | idiv iadd | 28.86 ± 0.45 | 25.20 | 29.5 | 418 | 208.7 |  |
| udiv_const * | idivk iadd | 3.04 ± 0.46 | 3.04 | 9.75 | 64 | 12.8 | multiply-high and shift |
| umod_const | idivk iadd | 4.13 ± 0.25 | 3.04 | 9.75 | 96 | 18.7 |  |
| sdiv_const | idivk iadd | 18.44 ± 0.40 | 3.04 | 9.75 | 296 | 137.3 |  |
| udiv_pow2 | idivk iadd | 1.01 ± 0.11 | 3.04 | 9.75 | 16 | 4.3 | a shift; ucas prices it as idivk |
| cmp_select * | cmp select | 1.98 ± 0.02 | 1.98 | 4 | 32 | - | the values only move between chains, nothing to fold |
| select * | select | 0.80 ± 0.04 | 0.80 | 1.625 | 12 | - | predicates computed before the loop |
| cmp_select_eq | cmp select | 1.98 ± 0.11 | 1.98 | 4 | 32 | - |  |
| umin_add * | minmax iadd | 2.05 ± 0.16 | 2.05 | 2 | 32 | 6.4 |  |
| smax_add | minmax iadd | 1.99 ± 0.04 | 2.05 | 2 | 32 | 6.4 |  |
| uclamp_add | 2×minmax iadd | 2.97 ± 0.09 | 3.59 | 3 | 48 | - | ucas: a clamp is a min and a max |
| bitcount * | bitcnt iadd | 4.02 ± 0.05 | 4.02 | 4 | 32 | 11.3 |  |
| findmsb | bitcnt iadd | 3.99 ± 0.02 | 4.02 | 4 | 32 | 11.3 |  |
| findlsb | bitcnt iadd | 7.96 ± 0.09 | 4.02 | 4 | 48 | 19.4 |  |
| bitreverse | bitcnt iadd | 4.00 ± 0.04 | 4.02 | 4 | 32 | 11.3 |  |
| bfe | shift iadd | 3.39 ± 0.35 | 1.52 | 3 | 70 | 8.0 | ucas prices OpBitField* as a shift |
| bfi | shift | 5.00 ± 0.11 | 1.01 | 2 | 80 | 11.3 |  |
| f2u2f * | 2×conv fmul fadd | 7.87 ± 0.05 | 7.87 | 8 | 64 | 22.4 |  |
| i2f_add | 2×conv fmul fadd | 7.92 ± 0.19 | 7.87 | 8 | 64 | 40.4 |  |
| floor_add | conv fmul fadd | 4.00 ± 0.07 | 4.94 | 5 | 48 | 14.2 | ucas prices floor/ceil/fract/round as conv |
| fract_add | conv fmul fadd | 4.01 ± 0.17 | 4.94 | 5 | 64 | 16.8 |  |
| round_add | conv fmul fadd | 3.98 ± 0.04 | 4.94 | 5 | 48 | 14.2 |  |
| f16_roundtrip | 2×conv fadd | 1.03 ± 0.08 | 6.87 | 7 | 16 | 4.3 | f32->f16->f32: the driver drops the round trip; shaderFloat16 is false, only conversions |
| f16_pack_add | 3×conv iadd | 1.97 ± 0.10 | 9.32 | 10 | 32 | 8.4 | two F2F to f16 and a pack, an integer add on the halves, one F2F back |
| f32_f64_roundtrip | 3×conv f64 | 103.31 ± 4.30 | 45.52 | 41.375 | 64 | 137.0 |  |
| bitcast * | 3×bitcast iadd | 0.50 ± 0.08 | 0.50 | 1 | 16 | 5.3 |  |
| u16_add | iadd | 0.51 ± 0.03 | 0.51 | 1 | 16 | 5.3 | shaderInt16: no 16-bit ALU on sm_61 |
| u8_mul | imul iadd | 1.50 ± 0.05 | 1.50 | 4 | 48 | 10.3 |  |
| fadd * | fadd | 1.00 ± 0.00 | 1.00 | 1 | 16 | 4.3 | the reference: every cost is a ratio to it |
| fmul * | fmul | 1.00 ± 0.01 | 1.00 | 1 | 16 | 4.3 |  |
| ffma | fmul | 1.00 ± 0.02 | 1.00 | 1 | 16 | - | ucas prices Fma as fmul |
| fmad_contract | fmul fadd | 1.00 ± 0.00 | 2.00 | 2 | 16 | - | no NoContraction: the driver may fuse into FFMA |
| fmad_precise | fmul fadd | 1.98 ± 0.01 | 2.00 | 2 | 32 | - | precise: NoContraction, a separate FMUL and FADD |
| fneg_add | 2×fadd | 1.01 ± 0.04 | 2.00 | 2 | 16 | - | a negation is a free source modifier |
| fabs_add | minmax fadd | 0.97 ± 0.04 | 2.54 | 2 | 16 | 4.3 | abs is a free source modifier |
| fmin_add | minmax fadd | 1.02 ± 0.10 | 2.54 | 2 | 32 | 5.4 |  |
| fclamp_add | 2×minmax fadd | 2.01 ± 0.16 | 4.08 | 3 | 48 | - |  |
| fcmp_select | cmp select | 2.00 ± 0.11 | 1.98 | 4 | 32 | - | sm_61 FCMP compares and selects in one |
| fmix | fmul | 2.01 ± 0.03 | 1.00 | 1 | 32 | - | ucas prices FMix as fmul |
| length3 | 3×fmul | 2.00 ± 0.06 | 3.00 | 3 | 32 | 8.4 | ucas prices Length as 3 fmul |
| fdiv * | fdiv fadd | 4.08 ± 0.18 | 4.08 | 4 | 48 | 25.4 |  |
| frcp | fdiv fadd | 4.03 ± 0.05 | 4.08 | 4 | 32 | 21.2 |  |
| fdiv_const | fdiv fadd | 1.28 ± 0.12 | 4.08 | 4 | 22 | 5.8 |  |
| fsqrt * | fsqrt | 3.99 ± 0.07 | 3.99 | 4 | 16 | 15.1 |  |
| frsqrt | ftrans | 4.04 ± 0.07 | 3.96 | 4 | 16 | 15.1 |  |
| exp2 * | ftrans | 3.96 ± 0.03 | 3.96 | 4 | 16 | 15.1 |  |
| log2 | ftrans | 3.96 ± 0.02 | 3.96 | 4 | 16 | 15.1 |  |
| exp | ftrans | 4.03 ± 0.05 | 3.96 | 4 | 32 | 21.2 |  |
| log | ftrans | 3.97 ± 0.02 | 3.96 | 4 | 32 | 21.4 |  |
| sin | ftrans | 4.04 ± 0.03 | 3.96 | 4 | 32 | 21.2 |  |
| cos | ftrans | 4.00 ± 0.02 | 3.96 | 4 | 32 | 21.3 |  |
| tan | 2×ftrans fdiv | 11.88 ± 0.15 | 11.00 | 11 | 80 | 41.5 | ucas: 2 SFU and a divide |
| asin | 4×ftrans fmul | 14.54 ± 0.22 | 16.84 | 17 | 272 | 106.7 | ucas: a library call, 4 ftrans |
| acos | 4×ftrans fmul | 16.57 ± 0.25 | 16.84 | 17 | 272 | 103.0 |  |
| atan | 4×ftrans | 14.99 ± 0.31 | 15.84 | 16 | 272 | 105.2 |  |
| atan2 | 4×ftrans | 37.94 ± 0.93 | 15.84 | 16 | 736 | 483.6 |  |
| sinh | 4×ftrans | 7.96 ± 0.10 | 15.84 | 16 | 96 | 37.9 |  |
| tanh | 4×ftrans | 12.40 ± 0.50 | 15.84 | 16 | 352 | 143.6 |  |
| pow * | fpow | 7.87 ± 0.10 | 7.87 | 8 | 48 | 29.3 |  |
| dadd * | f64 | 36.72 ± 1.79 | 36.72 | 32.375 | 16 | 48.1 | fp64 is 1/32 rate on GP108 |
| dmul | f64 | 37.47 ± 0.40 | 36.72 | 32.375 | 16 | 48.1 |  |
| dfma | f64 | 31.00 ± 0.58 | 36.72 | 32.375 | 16 | - |  |
| ddiv * | x_f64div f64 | 311.44 ± 15.69 | 311.44 | - | 400 | 521.8 |  |
| dsqrt * | x_f64sqrt | 608.87 ± 22.19 | 608.87 | - | 864 | 893.3 |  |
| u64_add * | x_i64add | 1.07 ± 0.03 | 1.07 | - | 32 | 6.4 |  |
| u64_mul * | x_i64mul | 4.20 ± 0.08 | 4.20 | - | 66 | 14.8 |  |
| u64_shl | x_i64shl x_i64and | 2.99 ± 0.02 | - | - | 48 | 8.6 |  |
| udot4x8 * | x_dp4a iadd | 1.02 ± 0.02 | 1.02 | - | 32 | 10.4 |  |
| sdot4x8 | x_dp4a iadd | 1.02 ± 0.14 | 1.02 | - | 32 | 10.3 |  |
| udot4x8sat | x_dp4a | 6.03 ± 0.08 | 0.51 | - | 128 | 33.9 |  |
| udot4x8_emul | 8×shift 4×imul 4×iadd | 4.73 ± 0.08 | 14.09 | 32 | 128 | 29.0 | the same dot product without DP4A, as ucas prices it |
| sg_add * | x_sg_reduce iadd | 42.13 ± 1.41 | 42.13 | - | 736 | 501.5 |  |
| sg_inclusive_add * | x_sg_scan iadd | 53.10 ± 2.98 | 53.10 | - | 544 | 314.6 |  |
| sg_clustered_add4 * | x_sg_cluster4 iadd | 16.55 ± 0.62 | 16.55 | - | 464 | 218.1 |  |
| sg_shuffle * | x_shfl | 3.95 ± 0.02 | 3.95 | - | 16 | 25.0 | index out of range reads an undefined value; timing is the same |
| sg_shuffle_xor | x_shfl iadd | 4.07 ± 0.18 | 4.47 | - | 32 | 15.8 |  |
| sg_broadcast | x_shfl iadd | 3.92 ± 0.43 | 4.47 | - | 32 | 15.7 |  |
| sg_broadcast_first | x_shfl iadd | 3.99 ± 0.09 | 4.47 | - | 32 | 16.7 |  |
| sg_quad_swap | x_shfl iadd | 4.01 ± 0.05 | 4.47 | - | 32 | 15.8 |  |
| sg_ballot * | x_ballot logic cmp iadd | 3.02 ± 0.06 | 3.02 | - | 64 | 13.8 |  |
| sg_any * | x_vote logic cmp select | 3.97 ± 0.04 | 3.97 | - | 64 | - |  |
| sg_rotate | x_shfl iadd | 4.03 ± 0.02 | 4.47 | - | 32 | 16.7 |  |
| sg_partition * | x_match logic iadd | 11.22 ± 0.07 | 11.22 | - | 64 | 31.5 | NV: MATCH.ANY |
| sg_partitioned_add * | x_part_reduce iadd | 56.63 ± 0.99 | 56.63 | - | 592 | 325.8 | NV: a reduction within each partition |
| clock_read * | x_clock iadd | 6.87 ± 0.05 | 6.87 | - | 112 | - |  |
| clock_realtime_read * | x_rtclock iadd | 6.84 ± 0.11 | 6.84 | - | 112 | - |  |
| load_dram * | x_load_dram iadd | 104.68 ± 0.76 | 104.68 | - | -320 | - | coalesced, 16 MiB working set (L2 is 512 KiB): DRAM bound |
| load_l2 * | load iadd | 7.87 ± 0.19 | 7.87 | 7.875 | -224 | - | 256 KiB working set, coalesced: the ucas load (an instruction, not a bandwidth) |
| load_bcast * | x_load_bcast iadd | 4.32 ± 0.16 | 4.32 | - | -208 | - | every lane the same address |
| load_ubo * | x_load_ubo iadd | 10.46 ± 0.16 | 10.46 | - | 32 | - | uniform address: the constant cache |
| load_ubo_divergent * | x_load_ubo_div iadd | 275.92 ± 7.95 | 275.92 | - | 32 | - | a different address in each lane: the constant cache serialises |
| load_shared * | x_load_shared iadd | 4.01 ± 0.18 | 4.01 | - | 192 | - |  |
| load_shared_conflict * | x_load_shared_conflict iadd | 126.89 ± 2.80 | 126.89 | - | 192 | - | 32 lanes on one bank: 32-way conflict |
| store_dram * | x_store_dram iadd | 32.58 ± 0.37 | 32.58 | - | 48 | - | coalesced, 16 MiB: DRAM bound |
| store_l2 * | store iadd | 15.77 ± 0.34 | 15.77 | 16 | 48 | - | coalesced, 256 KiB: the ucas store |
| store_shared * | x_store_shared iadd | 3.99 ± 0.12 | 3.99 | - | 32 | - |  |
| atomic_global_dram * | x_atomic_global_dram iadd | 207.52 ± 6.08 | 207.52 | - | 80 | - | distinct addresses over 16 MiB, value returned |
| atomic_global * | atomic_global iadd | 24.70 ± 2.47 | 24.70 | 51 | 80 | - | distinct addresses over 256 KiB (L2 atomics), value returned: the ucas atomic_global |
| atomic_global_red * | x_red_global iadd | 205.57 ± 5.58 | 205.57 | - | 384 | - | value unused: RED |
| atomic_global_same * | x_atomic_global_same iadd | 93.63 ± 0.48 | 93.63 | - | 48 | - | every lane of every warp on one address per step |
| atomic_global_cas * | x_cas_global iadd | 199.27 ± 1.97 | 199.27 | - | 80 | - |  |
| atomic_global_f32 * | x_atomic_global_f32 fadd | 223.08 ± 2.15 | 223.08 | - | 80 | - |  |
| atomic_global_u64 * | x_atomic_global_u64 x_i64add | 238.37 ± 6.30 | 238.37 | - | 96 | - |  |
| atomic_shared * | atomic_shared iadd | 6.41 ± 0.32 | 6.41 | 7.625 | 32 | - | distinct addresses |
| atomic_shared_same * | x_atomic_shared_same iadd | 55.20 ± 0.73 | 55.20 | - | 352 | - | every lane on one address |
| atomic_shared_f32 * | x_atomic_shared_f32 fadd | 18.50 ± 0.03 | 18.50 | - | 128 | - | no native shared float add on sm_61: a CAS loop |
| barrier * | 2×barrier x_store_shared x_load_shared iadd | 18.98 ± 0.11 | 18.98 | - | 112 | - | a store, a barrier, a load from the neighbour, a barrier (128 invocations) |
| barrier_wg1024 * | 2×x_barrier1024 x_store_shared x_load_shared iadd | 19.42 ± 0.24 | 19.42 | - | 112 | - | the same with 1024 invocations: 32 warps meet |
| subgroup_barrier * | 2×x_sg_barrier x_store_shared x_load_shared iadd | 9.19 ± 0.11 | 9.19 | - | 96 | - | the neighbour is in the same warp |
| tex_fetch * | x_tex_fetch fadd | 14.65 ± 0.63 | 14.65 | - | 48 | - | rgba8 1024x1024, nearest, one texel a lane in a row |
| tex_bilinear * | x_tex_bilinear fadd | 15.31 ± 0.76 | 15.31 | - | 48 | - | rgba8, bilinear, explicit LOD |
| tex_bilinear_rgba32f * | x_tex_bilinear_rgba32f fadd | 28.40 ± 1.76 | 28.40 | - | 48 | - | rgba32f, bilinear: four times the texel bytes |
| tex_trilinear * | x_tex_trilinear fadd | 32.19 ± 0.38 | 32.19 | - | 64 | - | rgba8 3-D (the same 4 MiB as tex_bilinear), trilinear: eight texels, explicit LOD; less tex_bilinear, the ucas class tex_3d |
| tex_compare * | x_tex_compare fadd | 13.91 ± 0.16 | 13.91 | - | 64 | - | d32_sfloat (the same 4 MiB as tex_bilinear), a compare read with the linear filter (LESS_OR_EQUAL), explicit LOD: the ucas class tex_compare |
| image_load * | x_image_load iadd | 15.97 ± 0.09 | 15.97 | - | -400 | - |  |
| branch_uniform_m2 | branch 2×fmul logic cmp | 4.08 ± 0.03 | 5.37 | 11.625 | 64 | - | the warp takes one arm of 2 FFMAs |
| branch_divergent_m2 | branch diverge 4×fmul logic cmp | 4.05 ± 0.10 | 13.18 | 28 | 64 | - | lanes split: the warp runs both arms of 2 FFMAs (keep-up) |
| branch_uniform_m8 | branch 8×fmul logic cmp | 9.33 ± 0.23 | 11.37 | 17.625 | 304 | - | the warp takes one arm of 8 FFMAs |
| branch_divergent_m8 | branch diverge 16×fmul logic cmp | 19.19 ± 0.50 | 25.17 | 40 | 352 | - | lanes split: the warp runs both arms of 8 FFMAs (keep-up) |
| branch_uniform_m32 * | branch 32×fmul logic cmp | 35.34 ± 0.25 | 35.34 | 41.625 | 1072 | - | the warp takes one arm of 32 FFMAs |
| branch_divergent_m32 * | branch diverge 64×fmul logic cmp | 73.13 ± 0.76 | 73.13 | 88 | 1120 | - | lanes split: the warp runs both arms of 32 FFMAs (keep-up) |
| branch_flatten_m2 | select 4×fmul logic cmp | 4.08 ± 0.04 | 7.48 | 9 | 64 | - | the divergent branch flattened: both arms and a select |
| branch_flatten_m8 | select 16×fmul logic cmp | 19.42 ± 0.46 | 19.47 | 21 | 352 | - | the divergent branch flattened: both arms and a select |
| branch_expect_m8 | branch 8×fmul logic cmp | 9.11 ± 0.17 | 11.37 | 17.625 | 304 | - | KHR_shader_expect_assume hint on a uniform branch |
| vert_fadd | fadd | 1.00 ± 0.01 | 1.00 | 1 | 16 | - | the reference: every cost is a ratio to it (this stage) |
| vert_fmul | fmul | 1.00 ± 0.03 | 1.00 | 1 | 16 | - |  |
| vert_ffma | fmul | 1.00 ± 0.04 | 1.00 | 1 | 16 | - | ucas prices Fma as fmul |
| vert_iadd | iadd | 0.51 ± 0.04 | 0.51 | 1 | 16 | - |  |
| vert_xor_add | logic iadd | 2.05 ± 0.13 | 2.01 | 2 | 32 | - |  |
| vert_shl_var | shift | 1.04 ± 0.09 | 1.01 | 2 | 16 | - | counts past 31 are undefined in SPIR-V; the hardware clamps |
| vert_imul | imul | 1.05 ± 0.04 | 0.99 | 3 | 16 | - | XMAD sequence on sm_61 |
| vert_udiv | idiv iadd | 45.18 ± 9.42 | 25.20 | 29.5 | 328 | - | emulated: no divide unit |
| vert_udiv_const | idivk iadd | 3.05 ± 0.42 | 3.04 | 9.75 | 64 | - | multiply-high and shift |
| vert_cmp_select | cmp select | 1.96 ± 0.16 | 1.98 | 4 | 32 | - | the values only move between chains, nothing to fold |
| vert_umin_add | minmax iadd | 2.01 ± 0.12 | 2.05 | 2 | 32 | - |  |
| vert_bitcount | bitcnt iadd | 3.98 ± 0.05 | 4.02 | 4 | 32 | - |  |
| vert_f2u2f | 2×conv fmul fadd | 7.84 ± 0.11 | 7.87 | 8 | 64 | - |  |
| vert_fdiv | fdiv fadd | 3.96 ± 0.45 | 4.08 | 4 | 48 | - |  |
| vert_fsqrt | fsqrt | 3.89 ± 0.11 | 3.99 | 4 | 16 | - |  |
| vert_exp2 | ftrans | 4.00 ± 0.03 | 3.96 | 4 | 16 | - |  |
| vert_sin | ftrans | 4.00 ± 0.05 | 3.96 | 4 | 32 | - |  |
| vert_pow | fpow | 7.82 ± 0.08 | 7.87 | 8 | 48 | - |  |
| vert_dadd | f64 | 68.48 ± 2.98 | 36.72 | 32.375 | 16 | - | fp64 is 1/32 rate on GP108 |
| vert_udot4x8 | x_dp4a iadd | 1.08 ± 0.20 | 1.02 | - | 32 | - |  |
| vert_sg_add | x_sg_reduce iadd | 51.90 ± 3.99 | 42.13 | - | 736 | - |  |
| vert_sg_shuffle | x_shfl | 3.88 ± 0.18 | 3.95 | - | 16 | - | index out of range reads an undefined value; timing is the same |
| geom_fadd | fadd | 1.00 ± 0.02 | 1.00 | 1 | 0 | - | the reference: every cost is a ratio to it (this stage) |
| geom_fmul | fmul | 1.00 ± 0.00 | 1.00 | 1 | 0 | - |  |
| geom_ffma | fmul | 1.02 ± 0.02 | 1.00 | 1 | 0 | - | ucas prices Fma as fmul |
| geom_iadd | iadd | 0.51 ± 0.04 | 0.51 | 1 | 0 | - |  |
| geom_xor_add | logic iadd | 2.03 ± 0.15 | 2.01 | 2 | 0 | - |  |
| geom_shl_var | shift | 0.98 ± 0.03 | 1.01 | 2 | 0 | - | counts past 31 are undefined in SPIR-V; the hardware clamps |
| geom_imul | imul | 0.99 ± 0.03 | 0.99 | 3 | 0 | - | XMAD sequence on sm_61 |
| geom_udiv | idiv iadd | 26.92 ± 0.66 | 25.20 | 29.5 | 0 | - | emulated: no divide unit |
| geom_udiv_const | idivk iadd | 3.21 ± 0.52 | 3.04 | 9.75 | 0 | - | multiply-high and shift |
| geom_cmp_select | cmp select | 2.00 ± 0.17 | 1.98 | 4 | 0 | - | the values only move between chains, nothing to fold |
| geom_umin_add | minmax iadd | 1.99 ± 0.29 | 2.05 | 2 | 0 | - |  |
| geom_bitcount | bitcnt iadd | 3.99 ± 0.09 | 4.02 | 4 | 0 | - |  |
| geom_f2u2f | 2×conv fmul fadd | 8.36 ± 0.11 | 7.87 | 8 | 0 | - |  |
| geom_fdiv | fdiv fadd | 3.88 ± 0.15 | 4.08 | 4 | 0 | - |  |
| geom_fsqrt | fsqrt | 4.14 ± 0.02 | 3.99 | 4 | 0 | - |  |
| geom_exp2 | ftrans | 3.95 ± 0.04 | 3.96 | 4 | 0 | - |  |
| geom_sin | ftrans | 3.98 ± 0.03 | 3.96 | 4 | 0 | - |  |
| geom_pow | fpow | 8.30 ± 0.12 | 7.87 | 8 | 0 | - |  |
| geom_dadd | f64 | 79.14 ± 3.43 | 36.72 | 32.375 | 0 | - | fp64 is 1/32 rate on GP108 |
| geom_udot4x8 | x_dp4a iadd | 0.95 ± 0.16 | 1.02 | - | 0 | - |  |
| geom_sg_add | x_sg_reduce iadd | 52.66 ± 1.17 | 42.13 | - | 0 | - |  |
| geom_sg_shuffle | x_shfl | 4.14 ± 0.54 | 3.95 | - | 0 | - | index out of range reads an undefined value; timing is the same |
| frag_fadd | fadd | 1.00 ± 0.01 | 1.00 | 1 | 0 | - | the reference: every cost is a ratio to it (this stage) |
| frag_fmul | fmul | 1.02 ± 0.06 | 1.00 | 1 | 0 | - |  |
| frag_ffma | fmul | 0.97 ± 0.04 | 1.00 | 1 | 0 | - | ucas prices Fma as fmul |
| frag_iadd | iadd | 0.50 ± 0.06 | 0.51 | 1 | 0 | - |  |
| frag_xor_add | logic iadd | 1.98 ± 0.14 | 2.01 | 2 | 0 | - |  |
| frag_shl_var | shift | 1.01 ± 0.08 | 1.01 | 2 | 0 | - | counts past 31 are undefined in SPIR-V; the hardware clamps |
| frag_imul | imul | 0.99 ± 0.07 | 0.99 | 3 | 0 | - | XMAD sequence on sm_61 |
| frag_udiv | idiv iadd | 24.13 ± 0.69 | 25.20 | 29.5 | 0 | - | emulated: no divide unit |
| frag_udiv_const | idivk iadd | 3.08 ± 0.16 | 3.04 | 9.75 | 0 | - | multiply-high and shift |
| frag_cmp_select | cmp select | 2.00 ± 0.01 | 1.98 | 4 | 0 | - | the values only move between chains, nothing to fold |
| frag_umin_add | minmax iadd | 2.00 ± 0.06 | 2.05 | 2 | 0 | - |  |
| frag_bitcount | bitcnt iadd | 4.07 ± 0.21 | 4.02 | 4 | 0 | - |  |
| frag_f2u2f | 2×conv fmul fadd | 8.01 ± 0.13 | 7.87 | 8 | 0 | - |  |
| frag_fdiv | fdiv fadd | 4.01 ± 0.04 | 4.08 | 4 | 0 | - |  |
| frag_fsqrt | fsqrt | 3.95 ± 0.05 | 3.99 | 4 | 0 | - |  |
| frag_exp2 | ftrans | 3.99 ± 0.02 | 3.96 | 4 | 0 | - |  |
| frag_sin | ftrans | 4.00 ± 0.10 | 3.96 | 4 | 0 | - |  |
| frag_pow | fpow | 7.99 ± 0.05 | 7.87 | 8 | 0 | - |  |
| frag_dadd | f64 | 37.97 ± 0.42 | 36.72 | 32.375 | 0 | - | fp64 is 1/32 rate on GP108 |
| frag_udot4x8 | x_dp4a iadd | 1.06 ± 0.16 | 1.02 | - | 0 | - |  |
| frag_sg_add | x_sg_reduce iadd | 27.26 ± 0.31 | 42.13 | - | 0 | - |  |
| frag_sg_shuffle | x_shfl | 4.01 ± 0.10 | 3.95 | - | 0 | - | index out of range reads an undefined value; timing is the same |
| frag_dfdx * | x_deriv fadd | 4.07 ± 0.22 | 4.07 | - | 0 | - | a quad shuffle and a subtract |
| frag_dfdy_fine | x_deriv fadd | 4.05 ± 0.45 | 4.07 | - | 0 | - |  |
| frag_fwidth | 2×x_deriv 2×minmax 2×fadd | 8.14 ± 0.34 | 11.22 | - | 0 | - |  |
| frag_tex_implicit * | x_tex_implicit fmul 2×fadd | 31.23 ± 0.10 | 31.23 | - | 0 | - | implicit LOD: the derivatives come from the quad |

`*` primary test of a class (used in the fit).

## Stages

The same steps in a compute, vertex, geometry and fragment shader, each a ratio to the fadd of its own stage (the stage's I/O is fixed and cancels).

| test | compute | vertex | geometry | fragment |
|---|---:|---:|---:|---:|
| fadd | 1.00 ± 0.00 | 1.00 ± 0.01 | 1.00 ± 0.02 | 1.00 ± 0.01 |
| fmul | 1.00 ± 0.01 | 1.00 ± 0.03 | 1.00 ± 0.00 | 1.02 ± 0.06 |
| ffma | 1.00 ± 0.02 | 1.00 ± 0.04 | 1.02 ± 0.02 | 0.97 ± 0.04 |
| iadd | 0.51 ± 0.01 | 0.51 ± 0.04 | 0.51 ± 0.04 | 0.50 ± 0.06 |
| xor_add | 2.01 ± 0.20 | 2.05 ± 0.13 | 2.03 ± 0.15 | 1.98 ± 0.14 |
| shl_var | 1.01 ± 0.03 | 1.04 ± 0.09 | 0.98 ± 0.03 | 1.01 ± 0.08 |
| imul | 0.99 ± 0.02 | 1.05 ± 0.04 | 0.99 ± 0.03 | 0.99 ± 0.07 |
| udiv | 25.20 ± 0.29 | 45.18 ± 9.42 | 26.92 ± 0.66 | 24.13 ± 0.69 |
| udiv_const | 3.04 ± 0.46 | 3.05 ± 0.42 | 3.21 ± 0.52 | 3.08 ± 0.16 |
| cmp_select | 1.98 ± 0.02 | 1.96 ± 0.16 | 2.00 ± 0.17 | 2.00 ± 0.01 |
| umin_add | 2.05 ± 0.16 | 2.01 ± 0.12 | 1.99 ± 0.29 | 2.00 ± 0.06 |
| bitcount | 4.02 ± 0.05 | 3.98 ± 0.05 | 3.99 ± 0.09 | 4.07 ± 0.21 |
| f2u2f | 7.87 ± 0.05 | 7.84 ± 0.11 | 8.36 ± 0.11 | 8.01 ± 0.13 |
| fdiv | 4.08 ± 0.18 | 3.96 ± 0.45 | 3.88 ± 0.15 | 4.01 ± 0.04 |
| fsqrt | 3.99 ± 0.07 | 3.89 ± 0.11 | 4.14 ± 0.02 | 3.95 ± 0.05 |
| exp2 | 3.96 ± 0.03 | 4.00 ± 0.03 | 3.95 ± 0.04 | 3.99 ± 0.02 |
| sin | 4.04 ± 0.03 | 4.00 ± 0.05 | 3.98 ± 0.03 | 4.00 ± 0.10 |
| pow | 7.87 ± 0.10 | 7.82 ± 0.08 | 8.30 ± 0.12 | 7.99 ± 0.05 |
| dadd | 36.72 ± 1.79 | 68.48 ± 2.98 | 79.14 ± 3.43 | 37.97 ± 0.42 |
| udot4x8 | 1.02 ± 0.02 | 1.08 ± 0.20 | 0.95 ± 0.16 | 1.06 ± 0.16 |
| sg_add | 42.13 ± 1.41 | 51.90 ± 3.99 | 52.66 ± 1.17 | 27.26 ± 0.31 |
| sg_shuffle | 3.95 ± 0.02 | 3.88 ± 0.18 | 4.14 ± 0.54 | 4.01 ± 0.10 |

## Model

```
# measured on the GT 1030 by tests/gt1030/run.py
model gt1030_measured {
  iadd: 0.51, logic: 1.50, shift: 1.01, imul: 0.99, idiv: 24.69, idivk: 2.53,
  cmp: 1.17, select: 0.80, minmax: 1.54, bitcnt: 3.51, conv: 2.94,
  bitcast: 0.00, fadd: 1.00, fmul: 1.00, fdiv: 3.08, fsqrt: 3.99,
  ftrans: 3.96, fpow: 7.87, f64: 36.72, load: 7.36, branch: 0.70,
  diverge: 5.82, barrier: 5.74, atomic_shared: 5.90, atomic_global: 24.19,
  store: 15.26
}
```
