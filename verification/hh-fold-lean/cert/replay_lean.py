#!/usr/bin/env python3
"""Fresh Lean source build of the conditional Hodgkin–Huxley fold theorem.

From a built mathlib checkout pinned to the upstream version run
lake env python3 -I /path/to/cert/replay_lean.py /absolute/new/build
Use --jobs 2 if memory permits. Use --core for the shorter conditional proof
which takes the preconditioned matrix bounds as hypotheses.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
from shutil import copyfile
import subprocess
from time import monotonic

root = Path(__file__).resolve().parent
parser = ArgumentParser(description=__doc__)
parser.add_argument("destination", type=Path)
parser.add_argument("--jobs", type=int, default=1, choices=range(1, 9))
parser.add_argument("--core", action="store_true",
                    help="Stop before the 383 row witnesses. Does not verify R × DF or R × F.")
parser.add_argument("--source-list", action="store_true",
                    help="List the sources, without compilation or disk changes.")
opt = parser.parse_args()
out = opt.destination.resolve()
dirs = [root, root.parent / "analytic"]
mods = {}
for folder in dirs:
    for path in folder.glob("HH*.lean"):
        if path.stem in mods:
            raise ValueError(f"Duplicate module name {path.stem}")
        mods[path.stem] = path
imports = re.compile(r"^import\s+([.a-zA-Z0-9_]+)", re.M)
visited = set()
order = []


def visit(mod):
    if mod in visited:
        return
    visited.add(mod)
    for name in imports.findall(mods[mod].read_text(encoding="utf-8")):
        if name.startswith("Mathlib."):
            continue
        visit(name)
    order.append(mod)


entry = "HHFoldArcSmooth" if opt.core else "HHFinal"
visit(entry)
if opt.source_list:
    print("\n".join(str(mods[m]) for m in order))
    raise SystemExit(0)
v = subprocess.check_output(["lean", "--version"], text=True)
if "4.33.1" not in v:
    raise SystemExit("Expected Lean 4.33.1")
print(v.strip(), flush=True)
paths = os.environ.get("LEAN_PATH")
if not paths:
    raise SystemExit("Missing LEAN_PATH. Run through lake env in the pinned mathlib checkout.")
env = dict(os.environ)
env["LEAN_NUM_THREADS"] = "1"
env["LEAN_PATH"] = os.pathsep.join([str(out)] +
                                    [str(Path(p).resolve()) for p in paths.split(os.pathsep) if p])
out.mkdir(parents=True)
for m in order:
    copyfile(mods[m], out / f"{m}.lean")


def compile_module(m):
    started = monotonic()
    proc = subprocess.run(["lean", "-j1", "-s", "16384", "-o", m + ".olean", m + ".lean"],
                          env=env, cwd=out, capture_output=True, text=True)
    data = proc.stdout + proc.stderr
    (out / f"{m}.log").write_text(data, encoding="utf-8")
    if proc.returncode or "sorryAx" in data or "declaration uses 'sorry'" in data:
        raise SystemExit(f"Failure in {m} (exit {proc.returncode})\n{data[-4000:]}")
    print(f"{m} pass in {monotonic()-started:.1f}s", flush=True)
    if m == entry:
        print(data, flush=True)


witnesses = [m for m in order if re.fullmatch(r"HHRaw[0-9]+", m)]
for m in order:
    if m in witnesses:
        continue
    if m == "HHRawCertificates":
        with ThreadPoolExecutor(max_workers=opt.jobs) as pool:
            list(pool.map(compile_module, witnesses))
        print("383 of 383 preconditioner rows verified", flush=True)
    compile_module(m)
print("Kernel source check passed for", entry, flush=True)
print("The remaining flow and interval assumptions are explicit in the theorem.", flush=True)
