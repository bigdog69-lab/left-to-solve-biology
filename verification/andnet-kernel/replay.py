#!/usr/bin/env python3
"""Build a flat Lean proof package from source, in a fresh temporary directory."""
import argparse
import concurrent.futures as futures
import os
import hashlib
import pathlib
import re
import subprocess
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent


def dependencies(targets):
    """Collect the modules selected for this run. Only flat local imports are used."""
    graph = {}
    manifest = {}
    for line in (ROOT / 'SHA256SUMS').read_text('ascii').splitlines():
        digest, filename = line.split()
        if filename in manifest or not re.fullmatch('[a-f0-9]{64}', digest):
            raise ValueError('invalid hash entry for ' + filename)
        manifest[filename] = digest
    pending = targets.copy()
    while pending:
        mod = pending.pop()
        if mod in graph:
            continue
        if not re.fullmatch('[a-zA-Z][a-zA-Z0-9_]*', mod):
            raise ValueError('expected a module name without .lean, got ' + mod)
        path = ROOT / (mod + '.lean')
        deps = set()
        if not path.is_file():
            raise FileNotFoundError(f'{path.name} is missing. Unpack all .tar.xz parts first.')
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() != manifest.get(path.name):
            raise ValueError('source checksum mismatch for ' + path.name)
        for line in data.decode('utf-8').splitlines():
            match = re.fullmatch(r'import\s+([a-zA-Z][a-zA-Z0-9_]*)\s*', line)
            if match:
                deps.add(match[1])
        graph[mod] = deps
        pending += sorted(deps)
    return graph


def replay(targets, workers, out):
    graph = dependencies(targets)
    start = time.monotonic()
    # Never resolve local objects from the current folder or a pre-existing Lean cache.
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS='1')
    lean = os.environ.get('LEAN', 'lean')
    version = subprocess.check_output([lean, '--version'], env=env, text=True).strip()
    print(version, flush=True)
    if 'version 4.33.1,' not in version:
        raise RuntimeError('use the project toolchain, leanprover/lean4:v4.33.1')
    print(f'Rebuilding {len(graph)} modules with {workers} worker(s)', flush=True)

    def compile_module(mod):
        started = time.monotonic()
        cmd = [lean, '-j1', '-o', str(out / (mod + '.olean')), mod + '.lean']
        p = subprocess.run(cmd, text=True, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        if p.stdout:
            print(p.stdout, end='', flush=True)
        p.check_returncode()
        if 'declaration uses ' in p.stdout and 'sorry' in p.stdout:
            raise RuntimeError(f'placeholder in {mod}')
        if mod == 'Exact':
            for name in ['Bio.AndNet.exact_minimum',
                         'Bio.and_net_no_local_negative_cycle_no_fixed_point_min_dimension.proof']:
                expected = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                if expected not in re.sub(r'\n +', ' ', p.stdout).splitlines():
                    raise RuntimeError(f'axiom audit missing or unexpected for {name}')
        return f'{mod}: {time.monotonic() - started:.1f}s'

    done = set()
    running = {}
    with futures.ThreadPoolExecutor(max_workers=workers) as pool:
        while graph or running:
            ready = sorted((m for m, deps in graph.items() if deps <= done),
                           key=lambda m: -(ROOT / (m+'.lean')).stat().st_size)
            for mod in ready[:workers - len(running)]:
                running[pool.submit(compile_module, mod)] = mod
                del graph[mod]
            if not running:
                raise RuntimeError('import cycle in the proof package')
            for f in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
                done.add(running.pop(f))
                print(f'[{len(done)}] {f.result()}', flush=True)
    print(f'PASS {len(done)} Lean modules in {time.monotonic()-start:.1f}s', flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('modules', nargs='*', default=['Exact'], help='top-level module names')
    ap.add_argument('-j', '--jobs', type=int, default=2, help='concurrent Lean processes')
    ap.add_argument('--output', type=pathlib.Path, help='new directory for compiled modules')
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error('need at least one worker')
    if args.output is None:
        with tempfile.TemporaryDirectory(prefix='lean-andnet-') as temp:
            replay(args.modules, args.jobs, pathlib.Path(temp))
    else:
        args.output.mkdir(parents=True, exist_ok=False)
        replay(args.modules, args.jobs, args.output.resolve())


if __name__ == '__main__':
    main()
