"""Unpack the pinned source notes in a fresh folder. No network access.
Use --stage-only for source validation. For a full Lean replay, run in the
environment of the pinned Mathlib checkout. See README.md.
"""
from pathlib import Path
from argparse import ArgumentParser
from hashlib import sha256
import os
import subprocess
import sys

p = ArgumentParser(description=__doc__)
p.add_argument("destination", type=Path)
p.add_argument("--stage-only", action="store_true")
p.add_argument("--audit", action="store_true", help="Also repeat the independent arithmetic checks")
args = p.parse_args()
base = Path(__file__).resolve().parent
out = args.destination.resolve()
kit, work = out / "kit", out / "work"

def require(ok, description):
    if not ok:
        raise ValueError(description)

def run(*cmd, **kwargs):
    subprocess.run([sys.executable, "-I", *cmd], check=True, **kwargs)

for row in (base / "SHA256SUMS").read_text().splitlines():
    digest, relative = row.split("  ", 1)
    require(sha256((base / relative).read_bytes()).hexdigest() == digest, relative)
target = "StatementTwelve.lean"
original = (base / "proof" / target).read_bytes()
proposal = (base / "proposed/Statements/hodgkin-huxley-positive-entropy.lean").read_bytes()
require(proposal.startswith(original), "proposal and original statement differ")
if not args.stage_only:
    require("LEAN_PATH" in os.environ, "Run from the pinned Mathlib checkout using lake env")
    version = subprocess.check_output(["lean","--version"], text=True)
    require("4.33.1" in version, version)
    print(version.strip(), flush=True)

out.mkdir()
notes = base / "notes"
run(notes / "extract12.py", *(notes / f"R{i}.md" for i in range(5,13)), kit)
for name in (target, "RoundTwelve.lean"):
    require((base / "proof" / name).read_bytes() == (kit / "round12/formal" / name).read_bytes(), name)
run(kit / "round12/check12.py", kit / "r9", kit / "round10", kit / "round11", work,
    "--stage-only" if args.stage_only else "--all")
if args.audit:
    with (out / "audit.log").open("wb") as log:
        run(kit / "round12/num/audit12.py", kit / "r9", work / "formal", stdout=log)
    require((out / "audit.log").read_bytes() == (base / "logs/audit12.log").read_bytes(), "arithmetic audit log")
    print("PASS arithmetic audit")
print("PASS source reconstruction only" if args.stage_only else "PASS full build and kernel replay")
