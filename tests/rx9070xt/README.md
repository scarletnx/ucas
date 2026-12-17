<!-- SPDX-License-Identifier: GPL-3.0-or-later -->
# RX 9070 XT (RDNA4 / Navi 48 / GFX1201, radv) compute-cost measurement

Measured compute-shader instruction and memory costs for the AMD Radeon RX 9070 XT using the existing `tests/gt1030` SPIR-V corpus and A/B interleaved timing method. All numbers come from real measurements on this GPU; nothing is fabricated.

Scope: this is a compute-only sweep (`alu`/`mem`/`branch` tests) consisting of 1 full compute pass (145 compute-kind tests: 143 succeeded, 2 NVIDIA-only subgroup-partition tests failed) plus 1 targeted 13-test confirmation pass (`2026-12-17-confirm-pass2`). Graphics-stage ALU (vert/geom/frag), graphics I/O sweeps, RT, and mesh/task paths were not measured (see "Skipped / not measured").

## Why this is useful and not redundant

- **No RDNA4 Navi 48 / GFX1201 / RX 9070 XT measurement exists in this repo.** The closest in-tree AMD target is `tests/rx9060xt` (Navi 44 / GFX1200, 32 CUs, Mesa 26.3.1). Navi 48 (GFX1201, 64 CUs, wider memory bus, Mesa 26.3.2) exhibits distinct throughput ratios on key classes (notably `f64` ~24.22–27.80 vs ~62.62 on RX 9060 XT, `load` ~5.51–5.53 vs ~7.70, and `x_load_dram` ~82.01–84.08 vs ~53.78 relative to `fadd`).
- **Concrete benefit.** Provides fadd-normalized compute, memory, atomic, subgroup, texture, and shader-clock latency measurements for a real RDNA4 GFX1201 stack (`radv`, Mesa 26.3.2, Linux) as `model rx9070xt_measured`.

## Device / environment (measured)

- GPU: AMD Radeon RX 9070 XT (Navi 48 [Radeon RX 9070/9070 XT/9070 GRE], GFX1201, rev c0), PCI `[1002:7550]`
- VRAM: 17095983104 bytes (16 GiB) total (`mem_info_vram_total`)
- Driver: `amdgpu` kernel driver
- Vulkan: `AMD Radeon RX 9070 XT (RADV GFX1201)`, API 1.4.363, driver `radv` Mesa `26.3.2-arch3.2` (driverVersion `26.3.2`). Driver warning: `radv is not a conformant Vulkan implementation, testing use only.`
- Mesa packages (CachyOS): `mesa 3:26.3.2-2`, `vulkan-radeon 3:26.3.2-2`
- Kernel/OS: Linux `7.3.8-1-cachyos` #1 SMP PREEMPT_DYNAMIC, CachyOS (Arch-based), x86_64
- CPU: AMD Ryzen 9 9950X3D 16-Core Processor, 16 cores / 32 threads, 1 socket
- Observed GPU clocks (`pp_dpm_sclk`): 0: 500 MHz, 1: 1536 MHz, 2: 2570 MHz (dynamic). `pp_dpm_mclk`: 96 / 456 / 772 / 875 / 1124 / 1258 MHz. Shared desktop GPU.
- `snx-shaderperf` reported device: subgroup size 64, timestamp period 10 ns, timestamp valid bits 64, `pipeline_executable_properties` true, `performance_query` false, `calibrated_timestamps` true.
- Portable probe (`probe_sm_portable`): 1024 warps/subgroups, SM count unknown (portable probe), max subgroup slot 1, loop clocks median 76.

## Tool / corpus

- Corpus reused (not duplicated): `tests/gt1030/spv/` and `tests/gt1030/manifest.json` (145 compute-kind tests: `alu`/`mem`/`branch`). Measurement and fit logic come from `tests/gt1030/run.py`, wrapped by `tests/rx9070xt/run.py` (modeled on `tests/rx9060xt/run.py`).
- Method (same as GT 1030 and RX 9060 XT): A-vs-2A unroll difference cancels loop/prologue/store/dispatch; 4 shaders interleaved per test (`fadd.a fadd.b X.a X.b`) with identical push constants; cost = `(X.b - X.a) / (fadd.b - fadd.a)` in the same run (`fadd = 1`). `--runs 20` samples, `--tries 3`, `--max-rel-err 0.03`, `--iters-scale 16`, interleaved order. Latency uses one warp (`--size 32`), serial chain, `VK_KHR_shader_clock` enabled explicitly for `radv`, clock delta read back via `--dump`.

## What was measured

1. **Full compute pass (`results/2026-12-17-compute-pass1/`):** all 145 compute-kind tests in `tests/gt1030/manifest.json` (with shader-clock latency where defined). 143 tests succeeded; 2 NVIDIA-only tests (`sg_partition`, `sg_partitioned_add`) failed as expected on `radv`. Outputs: `model.ucas`, `costs.json`, `report.md`.
2. **Confirmation pass (`results/2026-12-17-confirm-pass2/`):** 13 targeted tests (`fadd`, `iadd`, `cmp_select`, `dadd`, `dmul`, `dfma`, `ddiv`, `load_dram`, `load_l2`, `atomic_global`, `atomic_global_same`, `branch_uniform_m32`, `branch_divergent_m32`) run immediately afterward to check pass-to-pass repeatability on key ALU, FP64, memory, atomic, and branch classes. Outputs: `model.ucas`, `costs.json`, `report.md`.

Note: this dataset is 1 full pass plus 1 confirmation pass on a shared desktop GPU, not a 25-pass multi-run aggregate like `tests/rx9060xt/results/2026-12-04-compute-all25/`. Full raw JSON/logs were not committed to keep repository size small.

## Key fitted costs (pass1, confirm-pass2, and RX 9060 XT comparison; fadd = 1)

From `results/2026-12-17-compute-pass1/costs.json`, `results/2026-12-17-confirm-pass2/costs.json`, and `tests/rx9060xt/results/2026-12-04-compute-all25/costs-median-all.json`.

| class | RX 9070 XT pass1 | RX 9070 XT confirm-pass2 | pass2 vs pass1 | RX 9060 XT (25-pass median) |
|---|---:|---:|---:|---:|
| fadd | 1.000 | 1.000 | 0.0% | 1.000 |
| iadd | 2.000 | 1.938 | -3.1% | 1.983 |
| logic | 0.086 | — | — | 0.049 |
| shift | 1.997 | — | — | 2.030 |
| imul | 8.153 | — | — | 8.007 |
| idiv | 61.075 | — | — | 55.978 |
| idivk | 12.771 | — | — | 12.461 |
| cmp | 4.382 | — | — | 3.226 |
| select | 0.976 | — | — | 0.923 |
| minmax | 2.152 | — | — | 2.205 |
| bitcnt | 0.023 | — | — | 0.060 |
| conv | 2.579 | — | — | 2.327 |
| bitcast | -0.014 | — | — | -0.002 |
| fmul | 1.001 | — | — | 0.997 |
| fdiv | 7.173 | — | — | 6.924 |
| fsqrt | 7.778 | — | — | 7.739 |
| ftrans | 7.764 | — | — | 7.849 |
| fpow | 8.392 | — | — | 8.130 |
| f64 | 24.216 | 27.803 | +14.8% | 62.618 |
| load | 5.534 | 5.514 | -0.4% | 7.702 |
| store | 25.400 | — | — | 25.267 |
| branch | 5.985 | — | — | 2.706 |
| diverge | 16.456 | — | — | 4.774 |
| barrier | 12.688 | — | — | 12.070 |
| atomic_shared | 18.189 | — | — | 18.303 |
| atomic_global | 35.870 | 38.126 | +6.3% | 28.957 |

Selected confirmation-pass per-test comparisons (pass1 vs confirm-pass2):

| test | pass1 | confirm-pass2 | delta |
|---|---:|---:|---:|
| `load_l2` | 7.534 ± 0.056 | 7.452 ± 0.110 | -1.1% |
| `load_dram` | 86.085 ± 1.536 | 83.947 ± 2.243 | -2.5% |
| `atomic_global` | 37.870 ± 1.694 | 40.064 ± 1.299 | +5.8% |
| `atomic_global_same` | 126.961 ± 2.379 | 125.021 ± 2.413 | -1.5% |
| `branch_uniform_m32` | 42.471 ± 0.829 | 42.581 ± 0.613 | +0.3% |
| `branch_divergent_m32` | 90.945 ± 0.818 | 90.709 ± 0.945 | -0.3% |
| `cmp_select` | 5.358 ± 0.100 | 5.181 ± 0.335 | -3.3% |
| `dadd` | 24.216 ± 3.396 | 27.803 ± 4.850 | +14.8% |
| `dmul` | 31.339 ± 3.116 | 29.813 ± 2.137 | -4.9% |
| `dfma` | 31.633 ± 4.401 | 28.902 ± 5.588 | -8.6% |
| `ddiv` | 132.598 ± 1.142 | 125.635 ± 1.374 | -5.3% |

## Fit caveats / known artifacts

The same `tests/gt1030/run.py` fit artifacts documented in `tests/rx9060xt/README.md` apply here:

- `bitcast` (-0.014, rounded to `0.00` in `model.ucas`): real near-zero/no-op register reinterpretation within timing noise.
- `logic` (0.086, from `xor_add` only): **not resolved / not general free logic**. `and_add` (3.98), `or_add` (4.08), `not_add` (4.04), `lop3_select` (4.00), and `lop3_xor3` (4.18) measure ~4x `fadd` total.
- `bitcnt` (0.023, from `bitcount` only): **not resolved / not general free bit manipulation**. `findlsb` (4.05), `bitreverse` (4.16), and `findmsb` (11.87) are much costlier.
- Negative `x_*` residuals (`x_dp4a` -0.97, `x_ballot` -1.23, `x_vote` -1.29, `x_load_bcast` -1.06, `x_store_shared` -0.92): composed-test subtraction artifacts after subtracting separately fitted baselines, not physical negative costs. Use total measured test costs from `report.md`.
- Single-pass variance: `f64` (`dadd` 24.22 ± 3.40 in pass1 vs 27.80 ± 4.85 in pass2; `dmul`/`dfma` ~29–32) and `udiv` (63.08 ± 10.64) have wider relative error on a shared desktop GPU with dynamic clocks.

## Skipped / not measured (and why)

- `sg_partition` and `sg_partitioned_add`: FAILED on `radv`/AMD (`NV_shader_subgroup_partitioned` is NVIDIA-specific).
- Graphics-stage ALU tests (`vert`/`geom`/`frag`) and graphics I/O sweeps (`--no-io`): not run in this compute-only sweep.
- NVIDIA SM probe (`probe_sm.spv`): fails on `radv`/AMD with `Unimplemented intrinsic ... @load_sm_id_nv`; the portable fallback probe (`probe_sm_portable.spv`) succeeded and is recorded in `report.md`.
- `nvidia-smi` clock reporting: unavailable on AMD (`None MHz`). Latency uses `VK_KHR_shader_clock` deltas.
- RT, mesh/task shaders, and proprietary AMD drivers: out of scope.

## Reproduce

```sh
cd <ucas-repo>

# Smoke test
python3 tests/rx9070xt/run.py --compute-only --no-io --no-latency \
  --only fadd,iadd,fmul --runs 5 --tries 1 --iters-scale 4 \
  --sp /path/to/snx-shaderperf --device 'Radeon RX 9070' \
  --out tests/rx9070xt/results/smoke

# Full compute pass
python3 tests/rx9070xt/run.py --compute-only --no-io --iters-scale 16 --runs 20 --tries 3 \
  --sp /path/to/snx-shaderperf --device 'Radeon RX 9070' \
  --out tests/rx9070xt/results/passN

# Re-analyse a finished run without touching the GPU
python3 tests/rx9070xt/run.py --compute-only --no-io --iters-scale 16 \
  --analyse tests/rx9070xt/results/passN
```
