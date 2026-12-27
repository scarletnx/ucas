<!-- SPDX-License-Identifier: GPL-3.0-or-later -->
<!-- Copyright 2026 the ScarletNX contributors -->
# The TU104 calibration run

`tu104` is NVIDIA's Turing TU104, here the Tesla T4 (sm_75) of a rented cloud
machine.  The classes were measured by running the GT 1030 corpus through
ScarletNX's `snx-shaderperf`, the way `../gt1030/run.py` does on a GT 1030.
The shaders, their manifest and the generator live in `../gt1030`.

## The runs

```sh
python3 tests/gt1030/run.py \
  --sp /path/to/scarletnx/build/snx-shaderperf --out DIR
```

The whole corpus ran twice in a row, latency builds, graphics stages and I/O
sweeps included.  Nothing else used the GPU.  `results/2026-12-27/2026-12-27.md`
and `2026-12-27-2.md` are the two reports.  Every class of the model is within
3 percent of itself in both, but `branch` (1.03 and 1.20).  The report's
"prelude" column is the GT 1030's price, which the script compares with, not
`sm75`'s.

## What was fitted

The prelude's `model tu104 : sm75` is the mean of the two runs
(`results/2026-12-27/2026-12-27.model.ucas`).  `bitcast` fits at zero and
stays `sm75`'s, as do the fusions.  Where it differs from `sm75`'s estimates:

| class | sm75 | tu104 |
|---|---:|---:|
| iadd | 1 | 0.51 |
| logic, minmax | 1 | 1.49 |
| idivk | 8.75 | 2.62 |
| select | 1.625 | 0.81 |
| branch | 6.25 | 1.11 |
| diverge | 14.375 | 5.63 |
| barrier | 9.125 | 5.61 |
| atomic_global | 50 | 24.51 |
| load_ubo | 4.125 | 11.08 |

The memory kinds, the subgroup operations and the signed division and
remainders come from the report's extra classes, as `ga104` maps its own.
`dot4x8` is the `udot4x8` test less its add; `dot4x8sat` is the whole
`udot4x8sat` test, since the driver emulates it.  The ballot fits below zero
and is priced 0.  The f16 round trip costs nothing beside its add, so the model
folds it as `gt1030` does.
