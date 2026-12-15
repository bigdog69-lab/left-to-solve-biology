"""Compile a fresh topological build on the project's pinned Lean and Mathlib.

Run from the repository root with lake env python3 -I path/to/replay.py /absolute/new/build.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import os
import re
import shutil
import subprocess
from time import monotonic

root = Path(__file__).resolve().parent
parser = ArgumentParser(description=__doc__)
parser.add_argument("destination", type=Path)
parser.add_argument("--jobs", type=int, default=1, choices=range(1, 9))
parser.add_argument("--entry", nargs="+", default=None)
parser.add_argument("--generated", type=Path, help="Directory from make_proof.py")
parser.add_argument("--source-list", action="store_true")
args = parser.parse_args()
out = args.destination.resolve()
if args.entry is None:
    args.entry = ["HHComplete"] if args.generated else ["HHPrefix", "HHBatchPacked"]
if args.generated and not (args.generated / "HHComplete.lean").is_file():
    raise SystemExit("Expected the output of make_proof.py containing HHComplete.lean")
paths = {}
for folder in [root.parent / "analytic", root.parent / "cert", root] + ([args.generated] if args.generated else []):
    for p in sorted(folder.glob("HH*.lean")):
        if p.stem in paths:
            raise ValueError(f"Duplicate module {p.stem}")
        paths[p.stem] = p
deps = {}


def visit(m):
    if m in deps:
        return
    targets = re.findall(r"^import +(HH\w+)", paths[m].read_text(encoding="utf-8"), re.M)
    deps[m] = set(targets)
    for child in targets:
        visit(child)


for entry in args.entry:
    visit(entry)
if args.source_list:
    print("\n".join(str(paths[m]) for m in sorted(deps)))
    raise SystemExit(0)
version = subprocess.check_output(["lean", "--version"], text=True)
print(version.strip(), flush=True)
if "4.33.1" not in version or not os.environ.get("LEAN_PATH"):
    raise SystemExit("Use lake env with Lean 4.33.1 and the pinned Mathlib cache.")
env = dict(os.environ, LEAN_NUM_THREADS="1", MIMALLOC_PURGE_DELAY="0")
env["LEAN_PATH"] = os.pathsep.join([str(out)] + [
    str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p
])
out.mkdir(parents=True)
for m in deps:
    shutil.copyfile(paths[m], out / paths[m].name)


def compile_one(m):
    start = monotonic()
    cmd = ["lean", "-j1", "-s", "16384", "-o", m + ".olean", m + ".lean"]
    run = subprocess.run(cmd, cwd=out, env=env, capture_output=True, text=True)
    log = run.stdout + run.stderr
    (out / (m + ".log")).write_text(log, encoding="utf-8")
    if m == "HHComplete" and "'HHRun.fold' depends on axioms: [propext, Classical.choice, Quot.sound]" not in log:
        raise RuntimeError(f"{m} did not produce the expected axiom audit. See {out / (m + '.log')}")
    if run.returncode or "sorryAx" in log or "declaration uses" in log and "sorry" in log:
        raise RuntimeError(f"{m} exited {run.returncode}\n{log[-3000:]}")
    print(f"{m} passed in {monotonic() - start:.1f}s", flush=True)
    if m in args.entry:
        print(log, flush=True)


with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    done = set()
    pending = {}
    while len(done) < len(deps):
        ready = [m for m in deps if m not in done and m not in pending.values() and deps[m] <= done]
        for m in ready[:args.jobs - len(pending)]:
            pending[pool.submit(compile_one, m)] = m
        if not pending:
            raise ValueError("Dependency cycle")
        for future in wait(pending, return_when=FIRST_COMPLETED).done:
            future.result()
            done.add(pending.pop(future))
print(f"Verified {len(done)} modules. Inspect the entry statements for hypotheses.", flush=True)
