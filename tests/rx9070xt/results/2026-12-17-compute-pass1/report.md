# AMD Radeon RX 9070 XT (RADV GFX1201, RDNA4/Navi 48) calibration run
SM clock after the runs: None MHz (nvidia-smi). Costs are throughput ratios to fadd in the same run.
Probe: 1024 warps/subgroups, SM count unknown (portable probe), max subgroup slot 1, loop clocks median 76.

## Fitted classes

| class | prelude | measured | from test |
|---|---:|---:|---|
| iadd | 1 | 2.00 | iadd |
| logic | 1 | 0.09 | xor_add |
| shift | 2 | 2.00 | shl_var |
| imul | 3 | 8.15 | imul |
| idiv | 28.5 | 61.08 | udiv |
| idivk | 8.75 | 12.77 | udiv_const |
| cmp | 2.375 | 4.38 | cmp_select |
| select | 1.625 | 0.98 | select |
| minmax | 1 | 2.15 | umin_add |
| bitcnt | 3 | 0.02 | bitcount |
| conv | 3 | 2.58 | f2u2f |
| bitcast | 0 | -0.01 | bitcast |
| fadd | 1 | 1.00 | fadd (the reference) |
| fmul | 1 | 1.00 | fmul |
| fdiv | 3 | 7.17 | fdiv |
| fsqrt | 4 | 7.78 | fsqrt |
| ftrans | 4 | 7.76 | exp2 |
| fpow | 8 | 8.39 | pow |
| f64 | 32.375 | 24.22 | dadd |
| load | 6.875 | 5.53 | load_l2 |
| branch | 6.25 | 5.99 | branch_uniform_m32 |
| diverge | 14.375 | 16.46 | branch_divergent_m32 |
| barrier | 9.125 | 12.69 | barrier |
| atomic_shared | 6.625 | 18.19 | atomic_shared |
| atomic_global | 50 | 35.87 | atomic_global |
| store | 15 | 25.40 | store_l2 |
| x_atomic_global_dram | - | 200.93 | atomic_global_dram |
| x_atomic_global_f32 | - | 3734.96 | atomic_global_f32 |
| x_atomic_global_same | - | 124.96 | atomic_global_same |
| x_atomic_global_u64 | - | 150.92 | atomic_global_u64 |
| x_atomic_shared_f32 | - | 370.25 | atomic_shared_f32 |
| x_atomic_shared_same | - | 75.21 | atomic_shared_same |
| x_ballot | - | -1.23 | sg_ballot |
| x_barrier1024 | - | 7.26 | barrier_wg1024 |
| x_cas_global | - | 174.56 | atomic_global_cas |
| x_clock | - | 4.74 | clock_read |
| x_dp4a | - | -0.97 | udot4x8 |
| x_f64div | - | 108.38 | ddiv |
| x_f64sqrt | - | 626.78 | dsqrt |
| x_i64add | - | 8.42 | u64_add |
| x_i64mul | - | 34.64 | u64_mul |
| x_image_load | - | 15.57 | image_load |
| x_imulhi | - | 8.13 | umulhi |
| x_load_bcast | - | -1.06 | load_bcast |
| x_load_dram | - | 84.08 | load_dram |
| x_load_shared | - | 1.45 | load_shared |
| x_load_shared_conflict | - | 122.74 | load_shared_conflict |
| x_load_ubo | - | 0.15 | load_ubo |
| x_load_ubo_div | - | 14.75 | load_ubo_divergent |
| x_red_global | - | 48.99 | atomic_global_red |
| x_rtclock | - | 502.94 | clock_realtime_read |
| x_sg_barrier | - | 9.45 | subgroup_barrier |
| x_sg_cluster4 | - | 7.91 | sg_clustered_add4 |
| x_sg_reduce | - | 28.37 | sg_add |
| x_sg_scan | - | 31.28 | sg_inclusive_add |
| x_shfl | - | 16.11 | sg_shuffle |
| x_store_dram | - | 53.02 | store_dram |
| x_store_shared | - | -0.92 | store_shared |
| x_tex_bilinear | - | 28.08 | tex_bilinear |
| x_tex_bilinear_rgba32f | - | 61.33 | tex_bilinear_rgba32f |
| x_tex_compare | - | 27.14 | tex_compare |
| x_tex_fetch | - | 16.79 | tex_fetch |
| x_tex_trilinear | - | 89.73 | tex_trilinear |
| x_vote | - | -1.29 | sg_any |

## Every test

measured: cost of one step / fadd. fitted, prelude: the step priced by the fitted costs and by the prelude model. B/step: driver binary bytes a step (GFX1201/RDNA4 ISA (radv, Mesa 26.3.2): see driver Code size/VALU/VMEM stats). lat: SM clocks a step in one warp.

| test | ops | measured | fitted | prelude | B/step | lat | note |
|---|---|---:|---:|---:|---:|---:|---|
| iadd * | iadd | 2.00 ± 0.19 | 2.00 | 1 | - | 3.4 |  |
| isub | iadd | 2.04 ± 0.21 | 2.00 | 1 | - | - | latency: b - (b - a) folds in a 2-chain ring |
| xor_add * | logic iadd | 2.09 ± 0.18 | 2.09 | 2 | - | 5.0 |  |
| and_add | logic iadd | 3.98 ± 0.45 | 2.09 | 2 | - | 10.0 |  |
| or_add | logic iadd | 4.08 ± 0.33 | 2.09 | 2 | - | 10.0 |  |
| not_add | logic iadd | 4.04 ± 0.26 | 2.09 | 2 | - | 6.0 | ~a + b = b - a - 1: the not can become a negated add operand |
| lop3_select | 4×logic iadd | 4.00 ± 0.45 | 2.34 | 5 | - | - | a 3-input function: one LOP3 on sm_61 |
| lop3_xor3 | 2×logic iadd | 4.18 ± 0.08 | 2.17 | 3 | - | - | one LOP3 |
| shl_var * | shift | 2.00 ± 0.03 | 2.00 | 2 | - | 5.0 | counts past 31 are undefined in SPIR-V; the hardware clamps |
| shr_var | shift | 1.99 ± 0.05 | 2.00 | 2 | - | 5.0 |  |
| sar_var | shift | 2.02 ± 0.02 | 2.00 | 2 | - | 5.0 |  |
| shr_const_add | shift iadd | 4.11 ± 0.09 | 4.00 | 3 | - | 6.0 |  |
| shl_const_add | shift iadd | 2.08 ± 0.04 | 4.00 | 3 | - | 5.0 | ISCADD: shift and add in one |
| rotl | 2×shift 2×logic | 6.56 ± 0.12 | 4.17 | 6 | - | 10.5 | no funnel shift on sm_61: two shifts and a LOP3 |
| imul * | imul | 8.15 ± 0.92 | 8.15 | 3 | - | 8.0 | XMAD sequence on sm_61 |
| imad | imul iadd | 10.18 ± 0.28 | 10.15 | 4 | - | - | the add folds into the XMAD chain |
| imul_const | imul iadd | 10.23 ± 0.19 | 10.15 | 4 | - | 9.0 |  |
| imul_pow2 | shift iadd | 2.06 ± 0.04 | 4.00 | 3 | - | 5.0 | ucas prices x*2^n as a shift |
| umulhi * | x_imulhi iadd | 10.13 ± 0.19 | 10.13 | - | - | 13.0 |  |
| udiv * | idiv iadd | 63.08 ± 10.64 | 63.08 | 29.5 | - | 122.1 | emulated: no divide unit |
| umod | idiv iadd | 57.29 ± 7.11 | 63.08 | 29.5 | - | 121.0 |  |
| sdiv | idiv iadd | 74.10 ± 4.70 | 63.08 | 29.5 | - | 152.6 |  |
| udiv_const * | idivk iadd | 14.77 ± 0.81 | 14.77 | 9.75 | - | 19.0 | multiply-high and shift |
| umod_const | idivk iadd | 25.10 ± 0.48 | 14.77 | 9.75 | - | 25.5 |  |
| sdiv_const | idivk iadd | 16.45 ± 0.58 | 14.77 | 9.75 | - | 16.7 |  |
| udiv_pow2 | idivk iadd | 4.13 ± 0.17 | 14.77 | 9.75 | - | 6.0 | a shift; ucas prices it as idivk |
| cmp_select * | cmp select | 5.36 ± 0.10 | 5.36 | 4 | - | - | the values only move between chains, nothing to fold |
| select * | select | 0.98 ± 0.01 | 0.98 | 1.625 | - | - | predicates computed before the loop |
| cmp_select_eq | cmp select | 5.25 ± 0.10 | 5.36 | 4 | - | - |  |
| umin_add * | minmax iadd | 4.15 ± 0.11 | 4.15 | 2 | - | 6.0 |  |
| smax_add | minmax iadd | 4.11 ± 0.08 | 4.15 | 2 | - | 6.0 |  |
| uclamp_add | 2×minmax iadd | 4.12 ± 0.12 | 6.31 | 3 | - | - | ucas: a clamp is a min and a max |
| bitcount * | bitcnt iadd | 2.02 ± 0.05 | 2.02 | 4 | - | 5.0 |  |
| findmsb | bitcnt iadd | 11.87 ± 0.71 | 2.02 | 4 | - | 28.0 |  |
| findlsb | bitcnt iadd | 4.05 ± 0.06 | 2.02 | 4 | - | 6.0 |  |
| bitreverse | bitcnt iadd | 4.16 ± 0.27 | 2.02 | 4 | - | 6.0 |  |
| bfe | shift iadd | 4.17 ± 0.08 | 4.00 | 3 | - | 6.0 | ucas prices OpBitField* as a shift |
| bfi | shift | 4.31 ± 0.07 | 2.00 | 2 | - | 10.0 |  |
| f2u2f * | 2×conv fmul fadd | 7.16 ± 0.91 | 7.16 | 8 | - | 15.0 |  |
| i2f_add | 2×conv fmul fadd | 4.55 ± 0.48 | 7.16 | 8 | - | 15.0 |  |
| floor_add | conv fmul fadd | 4.67 ± 0.09 | 4.58 | 5 | - | 10.0 | ucas prices floor/ceil/fract/round as conv |
| fract_add | conv fmul fadd | 4.56 ± 0.46 | 4.58 | 5 | - | 10.0 |  |
| round_add | conv fmul fadd | 4.73 ± 0.13 | 4.58 | 5 | - | 10.0 |  |
| f16_roundtrip | 2×conv fadd | 3.34 ± 0.32 | 6.16 | 7 | - | 6.0 | f32->f16->f32: the driver drops the round trip; shaderFloat16 is false, only conversions |
| f16_pack_add | 3×conv iadd | 3.08 ± 0.23 | 9.74 | 10 | - | 10.0 | two F2F to f16 and a pack, an integer add on the halves, one F2F back |
| f32_f64_roundtrip | 3×conv f64 | 20.49 ± 3.83 | 31.95 | 41.375 | - | 38.0 |  |
| bitcast * | 3×bitcast iadd | 1.96 ± 0.05 | 1.96 | 1 | - | 3.4 |  |
| u16_add | iadd | 1.01 ± 0.02 | 2.00 | 1 | - | 5.0 | shaderInt16: no 16-bit ALU on sm_61 |
| u8_mul | imul iadd | 1.01 ± 0.02 | 10.15 | 4 | - | 5.0 |  |
| fadd * | fadd | 1.00 ± 0.02 | 1.00 | 1 | - | 5.0 | the reference: every cost is a ratio to it |
| fmul * | fmul | 1.00 ± 0.01 | 1.00 | 1 | - | 5.0 |  |
| ffma | fmul | 1.00 ± 0.01 | 1.00 | 1 | - | - | ucas prices Fma as fmul |
| fmad_contract | fmul fadd | 1.02 ± 0.01 | 2.00 | 2 | - | - | no NoContraction: the driver may fuse into FFMA |
| fmad_precise | fmul fadd | 2.19 ± 0.05 | 2.00 | 2 | - | - | precise: NoContraction, a separate FMUL and FADD |
| fneg_add | 2×fadd | 0.99 ± 0.02 | 2.00 | 2 | - | - | a negation is a free source modifier |
| fabs_add | minmax fadd | 1.00 ± 0.02 | 3.15 | 2 | - | 5.0 | abs is a free source modifier |
| fmin_add | minmax fadd | 2.36 ± 0.07 | 3.15 | 2 | - | 5.0 |  |
| fclamp_add | 2×minmax fadd | 3.34 ± 0.06 | 5.30 | 3 | - | - |  |
| fcmp_select | cmp select | 5.33 ± 0.14 | 5.36 | 4 | - | - | sm_61 FCMP compares and selects in one |
| fmix | fmul | 3.35 ± 0.05 | 1.00 | 1 | - | - | ucas prices FMix as fmul |
| length3 | 3×fmul | 2.38 ± 0.05 | 3.00 | 3 | - | 10.0 | ucas prices Length as 3 fmul |
| fdiv * | fdiv fadd | 8.17 ± 0.82 | 8.17 | 4 | - | 20.0 |  |
| frcp | fdiv fadd | 8.27 ± 0.71 | 8.17 | 4 | - | 15.0 |  |
| fdiv_const | fdiv fadd | 1.04 ± 0.14 | 8.17 | 4 | - | 5.0 |  |
| fsqrt * | fsqrt | 7.78 ± 0.20 | 7.78 | 4 | - | 10.0 |  |
| frsqrt | ftrans | 7.89 ± 0.29 | 7.76 | 4 | - | 10.0 |  |
| exp2 * | ftrans | 7.76 ± 0.18 | 7.76 | 4 | - | 10.0 |  |
| log2 | ftrans | 7.85 ± 0.22 | 7.76 | 4 | - | 10.0 |  |
| exp | ftrans | 7.87 ± 0.09 | 7.76 | 4 | - | 15.0 |  |
| log | ftrans | 7.83 ± 0.19 | 7.76 | 4 | - | 15.0 |  |
| sin | ftrans | 8.03 ± 0.21 | 7.76 | 4 | - | 15.0 |  |
| cos | ftrans | 7.97 ± 0.11 | 7.76 | 4 | - | 15.0 |  |
| tan | 2×ftrans fdiv | 24.77 ± 1.28 | 22.70 | 11 | - | 29.0 | ucas: 2 SFU and a divide |
| asin | 4×ftrans fmul | 21.64 ± 2.54 | 32.06 | 17 | - | 37.8 | ucas: a library call, 4 ftrans |
| acos | 4×ftrans fmul | 14.45 ± 1.73 | 32.06 | 17 | - | 27.4 |  |
| atan | 4×ftrans | 18.40 ± 1.29 | 31.06 | 16 | - | 64.2 |  |
| atan2 | 4×ftrans | 51.16 ± 5.96 | 31.06 | 16 | - | 149.0 |  |
| sinh | 4×ftrans | 15.34 ± 2.00 | 31.06 | 16 | - | 24.0 |  |
| tanh | 4×ftrans | 26.38 ± 2.71 | 31.06 | 16 | - | 46.4 |  |
| pow * | fpow | 8.39 ± 0.13 | 8.39 | 8 | - | 15.0 |  |
| dadd * | f64 | 24.22 ± 3.40 | 24.22 | 32.375 | - | 38.0 | fp64 is 1/32 rate on GP108 |
| dmul | f64 | 31.34 ± 3.12 | 24.22 | 32.375 | - | 38.0 |  |
| dfma | f64 | 31.63 ± 4.40 | 24.22 | 32.375 | - | - |  |
| ddiv * | x_f64div f64 | 132.60 ± 1.14 | 132.60 | - | - | 392.5 |  |
| dsqrt * | x_f64sqrt | 626.78 ± 7.55 | 626.78 | - | - | 414.1 |  |
| u64_add * | x_i64add | 8.42 ± 1.11 | 8.42 | - | - | 17.0 |  |
| u64_mul * | x_i64mul | 34.64 ± 6.63 | 34.64 | - | - | 21.2 |  |
| u64_shl | x_i64shl x_i64and | 4.42 ± 0.56 | - | - | - | 6.0 |  |
| udot4x8 * | x_dp4a iadd | 1.03 ± 0.12 | 1.03 | - | - | 6.0 |  |
| sdot4x8 | x_dp4a iadd | 1.05 ± 0.15 | 1.03 | - | - | 6.0 |  |
| udot4x8sat | x_dp4a | 1.08 ± 0.13 | -0.97 | - | - | 6.0 |  |
| udot4x8_emul | 8×shift 4×imul 4×iadd | 8.36 ± 0.87 | 56.59 | 32 | - | 32.0 | the same dot product without DP4A, as ucas prices it |
| sg_add * | x_sg_reduce iadd | 30.37 ± 3.08 | 30.37 | - | - | 70.0 |  |
| sg_inclusive_add * | x_sg_scan iadd | 33.28 ± 0.67 | 33.28 | - | - | 54.0 |  |
| sg_clustered_add4 * | x_sg_cluster4 iadd | 9.91 ± 0.13 | 9.91 | - | - | 31.2 |  |
| sg_shuffle * | x_shfl | 16.11 ± 0.52 | 16.11 | - | - | 53.0 | index out of range reads an undefined value; timing is the same |
| sg_shuffle_xor | x_shfl iadd | 1.99 ± 0.22 | 18.11 | - | - | 5.0 |  |
| sg_broadcast | x_shfl iadd | 4.11 ± 0.23 | 18.11 | - | - | 15.8 |  |
| sg_broadcast_first | x_shfl iadd | 4.10 ± 0.16 | 18.11 | - | - | 15.8 |  |
| sg_quad_swap | x_shfl iadd | 2.12 ± 0.20 | 18.11 | - | - | 5.0 |  |
| sg_ballot * | x_ballot logic cmp iadd | 5.23 ± 0.96 | 5.23 | - | - | 18.0 |  |
| sg_any * | x_vote logic cmp select | 4.16 ± 0.39 | 4.16 | - | - | - |  |
| sg_rotate | x_shfl iadd | 16.21 ± 0.62 | 18.11 | - | - | 49.0 |  |
| sg_partition | x_match logic iadd | FAILED | | | | | NV: MATCH.ANY |
| sg_partitioned_add | x_part_reduce iadd | FAILED | | | | | NV: a reduction within each partition |
| clock_read * | x_clock iadd | 6.74 ± 0.75 | 6.74 | - | - | - |  |
| clock_realtime_read * | x_rtclock iadd | 504.94 ± 2.12 | 504.94 | - | - | - |  |
| load_dram * | x_load_dram iadd | 86.09 ± 1.54 | 86.09 | - | - | - | coalesced, 16 MiB working set (L2 is 512 KiB): DRAM bound |
| load_l2 * | load iadd | 7.53 ± 0.06 | 7.53 | 7.875 | - | - | 256 KiB working set, coalesced: the ucas load (an instruction, not a bandwidth) |
| load_bcast * | x_load_bcast iadd | 0.94 ± 0.02 | 0.94 | - | - | - | every lane the same address |
| load_ubo * | x_load_ubo iadd | 2.15 ± 0.06 | 2.15 | - | - | - | uniform address: the constant cache |
| load_ubo_divergent * | x_load_ubo_div iadd | 16.75 ± 0.26 | 16.75 | - | - | - | a different address in each lane: the constant cache serialises |
| load_shared * | x_load_shared iadd | 3.45 ± 0.10 | 3.45 | - | - | - |  |
| load_shared_conflict * | x_load_shared_conflict iadd | 124.74 ± 2.00 | 124.74 | - | - | - | 32 lanes on one bank: 32-way conflict |
| store_dram * | x_store_dram iadd | 55.02 ± 2.76 | 55.02 | - | - | - | coalesced, 16 MiB: DRAM bound |
| store_l2 * | store iadd | 27.40 ± 0.58 | 27.40 | 16 | - | - | coalesced, 256 KiB: the ucas store |
| store_shared * | x_store_shared iadd | 1.08 ± 0.03 | 1.08 | - | - | - |  |
| atomic_global_dram * | x_atomic_global_dram iadd | 202.93 ± 4.94 | 202.93 | - | - | - | distinct addresses over 16 MiB, value returned |
| atomic_global * | atomic_global iadd | 37.87 ± 1.69 | 37.87 | 51 | - | - | distinct addresses over 256 KiB (L2 atomics), value returned: the ucas atomic_global |
| atomic_global_red * | x_red_global iadd | 50.99 ± 3.66 | 50.99 | - | - | - | value unused: RED |
| atomic_global_same * | x_atomic_global_same iadd | 126.96 ± 2.38 | 126.96 | - | - | - | every lane of every warp on one address per step |
| atomic_global_cas * | x_cas_global iadd | 176.56 ± 1.48 | 176.56 | - | - | - |  |
| atomic_global_f32 * | x_atomic_global_f32 fadd | 3735.96 ± 122.87 | 3735.96 | - | - | - |  |
| atomic_global_u64 * | x_atomic_global_u64 x_i64add | 159.33 ± 3.27 | 159.33 | - | - | - |  |
| atomic_shared * | atomic_shared iadd | 20.19 ± 0.23 | 20.19 | 7.625 | - | - | distinct addresses |
| atomic_shared_same * | x_atomic_shared_same iadd | 77.21 ± 1.44 | 77.21 | - | - | - | every lane on one address |
| atomic_shared_f32 * | x_atomic_shared_f32 fadd | 371.25 ± 0.92 | 371.25 | - | - | - | no native shared float add on sm_61: a CAS loop |
| barrier * | 2×barrier x_store_shared x_load_shared iadd | 27.90 ± 0.67 | 27.90 | - | - | - | a store, a barrier, a load from the neighbour, a barrier (128 invocations) |
| barrier_wg1024 * | 2×x_barrier1024 x_store_shared x_load_shared iadd | 17.05 ± 0.38 | 17.05 | - | - | - | the same with 1024 invocations: 32 warps meet |
| subgroup_barrier * | 2×x_sg_barrier x_store_shared x_load_shared iadd | 21.43 ± 0.58 | 21.43 | - | - | - | the neighbour is in the same warp |
| tex_fetch * | x_tex_fetch fadd | 17.79 ± 0.92 | 17.79 | - | - | - | rgba8 1024x1024, nearest, one texel a lane in a row |
| tex_bilinear * | x_tex_bilinear fadd | 29.08 ± 2.62 | 29.08 | - | - | - | rgba8, bilinear, explicit LOD |
| tex_bilinear_rgba32f * | x_tex_bilinear_rgba32f fadd | 62.33 ± 8.51 | 62.33 | - | - | - | rgba32f, bilinear: four times the texel bytes |
| tex_trilinear * | x_tex_trilinear fadd | 90.73 ± 2.26 | 90.73 | - | - | - | rgba8 3-D (the same 4 MiB as tex_bilinear), trilinear: eight texels, explicit LOD; less tex_bilinear, the ucas class tex_3d |
| tex_compare * | x_tex_compare fadd | 28.14 ± 0.56 | 28.14 | - | - | - | d32_sfloat (the same 4 MiB as tex_bilinear), a compare read with the linear filter (LESS_OR_EQUAL), explicit LOD: the ucas class tex_compare |
| image_load * | x_image_load iadd | 17.57 ± 0.26 | 17.57 | - | - | - |  |
| branch_uniform_m2 | branch 2×fmul logic cmp | 5.29 ± 0.07 | 12.45 | 11.625 | - | - | the warp takes one arm of 2 FFMAs |
| branch_divergent_m2 | branch diverge 4×fmul logic cmp | 8.51 ± 0.13 | 30.91 | 28 | - | - | lanes split: the warp runs both arms of 2 FFMAs (keep-up) |
| branch_uniform_m8 | branch 8×fmul logic cmp | 11.09 ± 0.14 | 18.46 | 17.625 | - | - | the warp takes one arm of 8 FFMAs |
| branch_divergent_m8 | branch diverge 16×fmul logic cmp | 25.03 ± 0.61 | 42.92 | 40 | - | - | lanes split: the warp runs both arms of 8 FFMAs (keep-up) |
| branch_uniform_m32 * | branch 32×fmul logic cmp | 42.47 ± 0.83 | 42.47 | 41.625 | - | - | the warp takes one arm of 32 FFMAs |
| branch_divergent_m32 * | branch diverge 64×fmul logic cmp | 90.95 ± 0.82 | 90.95 | 88 | - | - | lanes split: the warp runs both arms of 32 FFMAs (keep-up) |
| branch_flatten_m2 | select 4×fmul logic cmp | 8.74 ± 0.10 | 9.45 | 9 | - | - | the divergent branch flattened: both arms and a select |
| branch_flatten_m8 | select 16×fmul logic cmp | 23.58 ± 0.41 | 21.45 | 21 | - | - | the divergent branch flattened: both arms and a select |
| branch_expect_m8 | branch 8×fmul logic cmp | 10.80 ± 0.21 | 18.46 | 17.625 | - | - | KHR_shader_expect_assume hint on a uniform branch |

`*` primary test of a class (used in the fit).

## Model

```
# measured on the AMD Radeon RX 9070 XT (RADV GFX1201, RDNA4/Navi 48) by tests/rx9070xt/run.py
model rx9070xt_measured {
  iadd: 2.00, logic: 0.09, shift: 2.00, imul: 8.15, idiv: 61.08,
  idivk: 12.77, cmp: 4.38, select: 0.98, minmax: 2.15, bitcnt: 0.02,
  conv: 2.58, bitcast: 0.00, fadd: 1.00, fmul: 1.00, fdiv: 7.17, fsqrt: 7.78,
  ftrans: 7.76, fpow: 8.39, f64: 24.22, load: 5.53, branch: 5.99,
  diverge: 16.46, barrier: 12.69, atomic_shared: 18.19, atomic_global: 35.87,
  store: 25.40
}
```
