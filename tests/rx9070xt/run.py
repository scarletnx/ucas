#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Time the GT 1030 corpus on an AMD RX 9070 XT (RDNA4/GFX1201/radv) and fit ucas costs.

Reuses tests/gt1030's manifest and SPIR-V corpus; the corpus maths, interleaved
runs and fit are gt1030/run.py's, imported, not copied.  Only device selection
and the shader-clock extension (needed for latency on radv) differ.
"""
import argparse, importlib.util, json, os, struct, sys, time, types

HERE: str = os.path.dirname(os.path.abspath(__file__))
GT: str = os.path.join(HERE, '..', 'gt1030')
SP_DEFAULT: str = 'snx-shaderperf'


def gt_module() -> types.ModuleType:
    path: str = os.path.join(GT, 'run.py')
    spec = importlib.util.spec_from_file_location('gt1030_run', path)
    m: types.ModuleType = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def main() -> None:
    ap: argparse.ArgumentParser = argparse.ArgumentParser()
    ap.add_argument('--sp', default=SP_DEFAULT)
    ap.add_argument('--out', default=None)
    ap.add_argument('--only')
    ap.add_argument('--runs', type=int, default=20)
    ap.add_argument('--no-latency', action='store_true')
    ap.add_argument('--tries', type=int, default=3)
    ap.add_argument('--max-rel-err', type=float, default=0.03)
    ap.add_argument('--analyse')
    ap.add_argument('--iters-scale', type=int, default=16,
                    help='multiply loop count of each test (not latency builds); RX 9070 XT is much faster than GT 1030')
    ap.add_argument('--name', default='AMD Radeon RX 9070 XT (RADV GFX1201, RDNA4/Navi 48)')
    ap.add_argument('--model', default='rx9070xt_measured')
    ap.add_argument('--peak', default='RDNA4 gfx1201, wave64, 64 CUs, fp32 peak 2 VALU/CU/cycle (nominal)')
    ap.add_argument('--isa', default='GFX1201/RDNA4 ISA (radv, Mesa 26.3.2): see driver Code size/VALU/VMEM stats')
    ap.add_argument('--no-io', action='store_true')
    ap.add_argument('--io-only', action='store_true')
    ap.add_argument('--device', default=None, help='snx-shaderperf --device selector (index or name substring)')
    ap.add_argument('--compute-only', action='store_true',
                    help='run only compute-kind tests (alu/mem/branch), skip vert/geom/frag stage tests and graphics I/O groups')
    args: argparse.Namespace = ap.parse_args()

    gt: types.ModuleType = gt_module()
    # patch: add --device to every invocation (sp_cmd builds compute/latency/probe cmds;
    # run_sp wrapper covers IO paths that call run_sp directly)
    orig_sp_cmd = gt.sp_cmd
    def sp_cmd(sp: str, shaders: list, iters: int, extra: list, compute: bool = True) -> list:
        cmd: list = orig_sp_cmd(sp, shaders, iters, extra, compute)
        if args.device is not None and '--device' not in cmd:
            cmd = [cmd[0], '--device', str(args.device)] + cmd[1:]
        return cmd
    gt.sp_cmd = sp_cmd
    orig_run_sp = gt.run_sp
    def run_sp(cmd: list, log: str) -> dict | None:
        if args.device is not None and '--device' not in cmd:
            cmd = [cmd[0], '--device', str(args.device)] + cmd[1:]
        return orig_run_sp(cmd, log)
    gt.run_sp = run_sp

    # latency: copy of gt1030 latency with VK_KHR_shader_clock added for radv.
    def latency(test: dict, out_dir: str, sp: str, extra_log: str) -> dict | None:
        L: dict = test['latency']
        files: list = [test['files']['la'], test['files']['lb']]
        dump: str = os.path.join(out_dir, 'lat', test['name'] + '.bin')
        os.makedirs(os.path.dirname(dump), exist_ok=True)
        cmd: list = gt.sp_cmd(sp, files, L['iters'], ['--size', '32', '--runs', '3', '--warmup', '2', '--warmup-ms', '20',
                                             '--check', '--dump', '0.1=' + dump, '--json', '--quiet', '--no-smi',
                                             '--compile-runs', '1'] + test['args'])
        for v in test['vkext']:
            cmd += ['--ext', v]
        if 'VK_KHR_shader_clock' not in test['vkext']:
            cmd += ['--ext', 'VK_KHR_shader_clock']
        d: dict | None = gt.run_sp(cmd, extra_log)
        if d is None:
            return None
        clk: list = []
        for n in range(2):
            fn: str = dump.replace('.bin', '-%d.bin' % n)
            if not os.path.exists(fn):
                return None
            with open(fn, 'rb') as fh:
                w: tuple = struct.unpack('<2I', fh.read(8))
            os.unlink(fn)   # the clock is in clk/results.json; don't leave a 32MiB dump behind
            clk.append(w[1])
        steps: int = L['iters'] * (L['unroll'][1] - L['unroll'][0]) * L['chains']
        return dict(cycles_per_step=(clk[1] - clk[0]) / steps, clocks=clk)
    gt.latency = latency

    # ARGS must be set for report/model_text
    gt.ARGS = args
    orig_model_text = gt.model_text
    def model_text(costs: dict) -> str:
        text: str = orig_model_text(costs)
        text = text.replace('measured on the %s by tests/gt1030/run.py' % args.name,
                            'measured on the %s by tests/rx9070xt/run.py' % args.name)
        return text
    gt.model_text = model_text

    man: dict = json.load(open(os.path.join(GT, 'manifest.json')))
    if args.compute_only:
        man['tests'] = [t for t in man['tests'] if t['kind'] in ('alu', 'mem', 'branch')]
        man['io'] = []
    for t in man['tests']:
        t['iters'] *= args.iters_scale
    if args.analyse:
        src: str = os.path.abspath(args.analyse)
        args.out = os.path.abspath(args.out) if args.out else src
        os.makedirs(args.out, exist_ok=True)
        res: dict = json.load(open(os.path.join(src, 'results.json')))
    else:
        args.out = os.path.abspath(args.out) if args.out else os.path.join(HERE, 'results', time.strftime('%Y%m%d-%H%M%S'))
        os.makedirs(os.path.join(args.out, 'raw'), exist_ok=True)
        res: dict = gt.run_all(args, man) if not args.io_only else {}
        if not args.no_io:
            gt.run_io(args, man, res)
        with open(os.path.join(args.out, 'results.json'), 'w') as fh:
            json.dump(res, fh, indent=1)
    costs: dict = gt.fit(man, res)
    gt.report(man, res, costs, args.out)
    print('\n' + gt.model_text(costs))
    print('report: %s' % os.path.join(args.out, 'report.md'))
    sys.stdout.flush()


if __name__ == '__main__':
    main()
