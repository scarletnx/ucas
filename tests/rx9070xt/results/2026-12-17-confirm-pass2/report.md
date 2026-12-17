# AMD Radeon RX 9070 XT (RADV GFX1201, RDNA4/Navi 48) calibration run
SM clock after the runs: None MHz (nvidia-smi). Costs are throughput ratios to fadd in the same run.
Probe: 1024 warps/subgroups, SM count unknown (portable probe), max subgroup slot 1, loop clocks median 76.

## Fitted classes

| class | prelude | measured | from test |
|---|---:|---:|---|
| iadd | 1 | 1.94 | iadd |
| logic | 1 | - |  |
| shift | 2 | - |  |
| imul | 3 | - |  |
| idiv | 28.5 | - |  |
| idivk | 8.75 | - |  |
| cmp | 2.375 | - |  |
| select | 1.625 | - |  |
| minmax | 1 | - |  |
| bitcnt | 3 | - |  |
| conv | 3 | - |  |
| bitcast | 0 | - |  |
| fadd | 1 | 1.00 | fadd (the reference) |
| fmul | 1 | - |  |
| fdiv | 3 | - |  |
| fsqrt | 4 | - |  |
| ftrans | 4 | - |  |
| fpow | 8 | - |  |
| f64 | 32.375 | 27.80 | dadd |
| load | 6.875 | 5.51 | load_l2 |
| branch | 6.25 | - |  |
| diverge | 14.375 | - |  |
| barrier | 9.125 | - |  |
| atomic_shared | 6.625 | - |  |
| atomic_global | 50 | 38.13 | atomic_global |
| store | 15 | - |  |
| x_atomic_global_same | - | 123.08 | atomic_global_same |
| x_f64div | - | 97.83 | ddiv |
| x_load_dram | - | 82.01 | load_dram |

## Every test

measured: cost of one step / fadd. fitted, prelude: the step priced by the fitted costs and by the prelude model. B/step: driver binary bytes a step (GFX1201/RDNA4 ISA (radv, Mesa 26.3.2): see driver Code size/VALU/VMEM stats). lat: SM clocks a step in one warp.

| test | ops | measured | fitted | prelude | B/step | lat | note |
|---|---|---:|---:|---:|---:|---:|---|
| iadd * | iadd | 1.94 ± 0.06 | 1.94 | 1 | - | 3.4 |  |
| cmp_select * | cmp select | 5.18 ± 0.34 | - | 4 | - | - | the values only move between chains, nothing to fold |
| fadd * | fadd | 1.00 ± 0.01 | 1.00 | 1 | - | 5.0 | the reference: every cost is a ratio to it |
| dadd * | f64 | 27.80 ± 4.85 | 27.80 | 32.375 | - | 38.0 | fp64 is 1/32 rate on GP108 |
| dmul | f64 | 29.81 ± 2.14 | 27.80 | 32.375 | - | 38.0 |  |
| dfma | f64 | 28.90 ± 5.59 | 27.80 | 32.375 | - | - |  |
| ddiv * | x_f64div f64 | 125.63 ± 1.37 | 125.63 | - | - | 393.4 |  |
| load_dram * | x_load_dram iadd | 83.95 ± 2.24 | 83.95 | - | - | - | coalesced, 16 MiB working set (L2 is 512 KiB): DRAM bound |
| load_l2 * | load iadd | 7.45 ± 0.11 | 7.45 | 7.875 | - | - | 256 KiB working set, coalesced: the ucas load (an instruction, not a bandwidth) |
| atomic_global * | atomic_global iadd | 40.06 ± 1.30 | 40.06 | 51 | - | - | distinct addresses over 256 KiB (L2 atomics), value returned: the ucas atomic_global |
| atomic_global_same * | x_atomic_global_same iadd | 125.02 ± 2.41 | 125.02 | - | - | - | every lane of every warp on one address per step |
| branch_uniform_m32 * | branch 32×fmul logic cmp | 42.58 ± 0.61 | - | 41.625 | - | - | the warp takes one arm of 32 FFMAs |
| branch_divergent_m32 * | branch diverge 64×fmul logic cmp | 90.71 ± 0.94 | - | 88 | - | - | lanes split: the warp runs both arms of 32 FFMAs (keep-up) |

`*` primary test of a class (used in the fit).

## Model

```
# measured on the AMD Radeon RX 9070 XT (RADV GFX1201, RDNA4/Navi 48) by tests/rx9070xt/run.py
model rx9070xt_measured {
  iadd: 1.94, fadd: 1.00, f64: 27.80, load: 5.51, atomic_global: 38.13
}
```
