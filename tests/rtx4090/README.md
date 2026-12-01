<!-- SPDX-License-Identifier: GPL-3.0-or-later -->
<!-- Copyright 2026 the ScarletNX contributors -->
# The RTX 4090 calibration run

`rtx4090` is NVIDIA's Ada Lovelace AD102, the GPU of a GeForce RTX 4090 (sm_89, 128 SMs, warp 32), on
Windows 11 with driver 621.01 (Vulkan 1.4.357). The classes were measured by running the GT 1030 corpus through
ScarletNX's `snx-shaderperf`, the way `../gt1030/run.py` does on a GT 1030 and `../ga104` did on an RTX 3060 Ti.
The shaders, the generator and the manifest live in `../gt1030`: this folder holds only the results.

## The run

From a ScarletNX build tree with `snx-shaderperf` (Windows: `snx-shaderperf.exe`):

```sh
cd tests/gt1030
PYTHONUTF8=1 python3 run.py --sp /path/to/scarletnx/build/snx-shaderperf \
  --iters-scale 32 --name 'RTX 4090' --model rtx4090_measured \
  --peak 'sm_89 peak 4' --isa 'sm_89 SASS: 16 B an instruction' \
  --out ../../work/rtx4090/run-1
```

`PYTHONUTF8=1` is for Windows, where Python otherwise writes the report's `×` and `±` in the ANSI code page.
run.py imports numpy and does not use it: a host without numpy can put an empty `numpy.py` on `PYTHONPATH`.

`--iters-scale 32` multiplies the loop count of each test. gen.py sizes each loop for the GT 1030 (5.8e8
lane-steps at an fadd's cost). The 4090 runs that in about 20 microseconds, and the jitter of a dispatch is then as
large as the A/2A difference: a first run without the scale had fadd's own reference at ±200% and fmul at
1.38 ± 1.41. With the scale, the fadd ring is 3.99 warp instructions a clock an SM (the peak is 4) and fmul is
1.00 ± 0.01. The latency builds keep their counts (one warp, already long).

The GPU also drives the desktop of the machine, and ScarletNX game runs from other work shared it. A game on the
GPU makes the timings bimodal (one shader's samples at 520 and 840 microseconds). So the committed run was made in
batches: 8 tests to a `run.py --no-io --only ...` call and one I/O group to a `run.py --io-only --only ...` call,
each started after 45 s with no game process and run again when a game started during it (5 of 40 batches). The
batches' `results.json` were merged and fitted with `run.py --analyse`. Each test's ratio comes from one
snx-shaderperf invocation, so batching changes none of the ratios.

The SM clock was 2775 MHz (`nvidia-smi` sampled every 2 s: 2580 to 2790). snx-shaderperf's own nvidia-smi line
is empty on Windows, so the report's clock line says None.

The corpus's grid is 65536 invocations, 2048 warps: 16 warps an SM on 128 SMs (the GT 1030 had 683 an SM, the
GA104 54). That is enough for the ALU tests (8 independent chains a warp), but the memory tests run with a third
of the warp slots, so their costs are those of a lightly loaded SM.

## Results

`results/2026-12-01.md` is the report: the findings against the prelude's `sm86` estimates, then every test, the
stages and the I/O groups. `results/2026-12-01.model.ucas` is the fitted block (`model rtx4090_measured`), and
`results/2026-12-01.costs.json` has the fitted costs with the test that each came from. To use the block:
`ucas results/2026-12-01.model.ucas`, then `use rtx4090_measured`.

The block is not yet in the prelude. Like `ga104 : sm86`, it would go in as `ad102 : sm86`, with the classes that
the fit gives (all 26 are positive or zero here), and `make accept` for the goldens that list every model.
