<!-- SPDX-License-Identifier: GPL-3.0-or-later -->
# Cloud GPU Vulkan Measurements (`snx-shaderperf`)

Vulkan SPIR-V cost-model measurements collected with `snx-shaderperf` and `tests/gt1030/run.py --no-io --runs 6` on isolated Google Cloud Spot GPU VMs (Ubuntu 24.04, NVIDIA driver `580.196.07`).

## 1. NVIDIA Tesla T4 (Turing, TU104, `sm_75`, GCP `n1-standard-4` + 1x T4)

- Scope: full `--no-io --runs 6` run across compute (`alu`/`mem`/`branch`), `vert_*`, `geom_*`, and `frag_*` stages, with `KHR_shader_clock` latency (`lat ... clk`).
- Files: [t4/model.ucas](t4/model.ucas), [t4/costs.json](t4/costs.json), [t4/report.md](t4/report.md), [t4/results.json](t4/results.json).

## 2. NVIDIA L4 (Ada Lovelace, AD104, `sm_89`, GCP `g2-standard-4`)

- Scope: all 145 compute-kind tests (`alu`/`mem`/`branch`) with `KHR_shader_clock` latency (`--no-io --runs 6`).
- File: [l4/compute.txt](l4/compute.txt).
