"""Reproduce the four Brain Circuits checks on a trusted, fresh checkout."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
REVIEW = ROOT / "hh-entropy-review"
HH = "hodgkin-huxley-positive-entropy"
GROWTH = "ctln-stable-support-growth"
CORE = ("and-net-attractive-cycle-local-negative-cycle",
        "ctln-target-free-clique-smallest-counterexample", GROWTH)
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PY = (sys.executable, "-I")
CHAIN = ("PhysicalResultTwelve", "RateTwelve", "AssemblyTwelve", "RoundTwelve")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def check_hash(path, digest):
    require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Hash mismatch for {path}")


def run(*cmd, cwd=ROOT, **kwargs):
    print("+", *cmd, flush=True)
    return subprocess.run(cmd, cwd=cwd, check=True, text=True, **kwargs)


def guard(path, *, cwd=ROOT, env=None, static=False):
    opts = ["--static-only"] if static else ["--timeout", "1200"]
    # Do not substitute a stored verdict for any part of a live check.
    run(*PY, "tools/guard.py", *opts, path, cwd=cwd, env=env)


def preflight():
    for line in (ROOT / "verification/SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        check_hash(ROOT / name, digest)
    print("PASS pinned inputs", flush=True)
    for name in (HH, GROWTH):
        run(*PY, "tools/biology_check.py", f"problems/{name}.json")
    for name in (*CORE, HH):
        for directory in ("Statements", "proofs"):
            guard(f"{directory}/{name}.lean", static=True)
    print("PASS catalogue and static checks only", flush=True)


def toolchain():
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=ROOT, text=True)
    print(version.strip(), flush=True)
    require("version 4.33.1," in version, "Expected Lean 4.33.1")
    for pkg in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]:
        folder = ROOT / ".lake/packages" / pkg["name"]
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=folder, text=True).strip()
        require(head == pkg["rev"], f"Dependency revision mismatch in {folder}")
    require((ROOT / ".lake/packages/mathlib/.git").exists(), "Mathlib checkout missing")
    require(any(p["name"] == "mathlib" and p["rev"] == MATHLIB for p in
                json.loads((ROOT / "lake-manifest.json").read_text())["packages"]), "Mathlib pin")


def core():
    for name in (*CORE, HH):
        run("lake", "build", f"Statements.«{name}»")
        guard(f"Statements/{name}.lean")
        if name != HH:
            guard(f"proofs/{name}.lean")
    print("PASS four statements and three single-file proofs. Run entropy for the HH proof.")


def integrate(staged, *, sources_only):
    """Check the original source tree, then adapt its four dependent modules."""
    src = staged / "work/formal"
    manifest = staged / "kit/round12/twelve.sha256"
    check_hash(manifest, "4893aa757105995728bbfcf4270b78c3f91e703a024715fd0105cbe062d4f58e")
    inputs = {}
    for row in manifest.read_text().splitlines():
        digest, name = row.split()
        require(re.fullmatch(r"formal/[A-Za-z0-9_]+\.lean", name), name)
        file = src / Path(name).name
        check_hash(file, digest)
        inputs[file.stem] = file
    require(len(inputs) == 1797, "Module count")
    statement = ROOT / f"Statements/{HH}.lean"
    require(statement.read_bytes().startswith(inputs["StatementTwelve"].read_bytes()), "Statement mismatch")
    imports = {m: set(re.findall(r"^import (\w+)", file.read_text(), re.M))
               for m, file in inputs.items()}
    changed = {"StatementTwelve"}
    while more := {m for m, deps in imports.items() if deps & changed} - changed:
        changed.update(more)
    require(changed == set(CHAIN) | {"StatementTwelve"}, "Unexpected dependency graph")

    trial = staged / "integration"
    trial.mkdir()
    for subdir in ("Statements", "problems", "proofs", ".lake", "Biology/HodgkinHuxley", "unchanged"):
        (trial / subdir).mkdir(parents=True)
    for rel in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                f"Statements/{HH}.lean", f"proofs/{HH}.lean", f"problems/{HH}.json"):
        shutil.copyfile(ROOT / rel, trial / rel)
    shutil.copytree(ROOT / "tools", trial / "tools", ignore=shutil.ignore_patterns("__pycache__"))

    # Build against the candidate statement. Omit the old statement and its
    # dependents from the search path. Keep all other theorem bodies intact.
    modules = []
    for module in CHAIN:
        source = inputs[module].read_text()
        if module == "PhysicalResultTwelve":
            require(source.count("import StatementTwelve") == 1, "Statement import")
            source = source.replace("import StatementTwelve", f"import Statements.«{HH}»")
        if module == "RoundTwelve":
            start = source.index("#check HH12.last_ten")
            require(all(t.startswith(("#check HH12.", "#print axioms HH12."))
                        for t in source[start:].splitlines()), "Unexpected trailing commands")
            source = source[:start]
        name = "Biology/HodgkinHuxley/Entropy" if module == "RoundTwelve" else module
        (trial / (name + ".lean")).write_text(source)
        modules.append(name)
    for row in (ROOT / "verification/integration.sha256").read_text().splitlines():
        digest, path = row.split()
        check_hash(trial / path, digest)
    print("PASS 1,797 original sources and the four adapted sources", flush=True)
    if sources_only:
        print("PASS reconstruction and arithmetic only. No Lean compilation.")
        return

    (trial / ".lake/packages").symlink_to(ROOT / ".lake/packages", target_is_directory=True)
    for m in sorted(inputs.keys() - changed):
        obj = src / (m + ".olean")
        require(obj.is_file(), str(obj))
        (trial / "unchanged" / obj.name).symlink_to(obj)
    run(*PY, "tools/biology_check.py", f"problems/{HH}.json", cwd=trial)
    run("lake", "build", f"Statements.«{HH}»", cwd=trial)
    guard(f"Statements/{HH}.lean", cwd=trial)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(trial), str(trial / "unchanged")]),
               LEAN_NUM_THREADS="1")
    for name in modules:
        run("lake", "env", "lean", "-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true",
            "-o", name + ".olean", name + ".lean", cwd=trial, env=env)
    guard(f"proofs/{HH}.lean", cwd=trial, env=env)
    names = [name.replace("/", ".") for name in modules]
    replay = run("lake", "env", "leanchecker", "-v", *names, cwd=trial, env=env,
                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(replay.stdout, flush=True)
    require(sorted(replay.stdout.splitlines()) == sorted("replaying " + m for m in names),
            "Incomplete replay")
    print("PASS HH proof against the proposed statement and four downstream kernel replays")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("static", "core", "sources", "entropy"))
    parser.add_argument("destination", nargs="?", type=Path, help="New directory for sources or entropy")
    args = parser.parse_args()
    large = args.mode in ("sources", "entropy")
    if large != bool(args.destination):
        parser.error("Supply a new directory only for sources or entropy")
    if large and args.destination.exists():
        parser.error("Use a new directory for each run")
    os.environ.pop("LEAN_PATH", None)
    preflight()
    if args.mode in ("core", "entropy"):
        toolchain()
    if args.mode == "core":
        core()
    elif large:
        dest = args.destination.resolve()
        light = args.mode == "sources"
        prefix = [] if light else ["lake", "env"]
        run(*prefix, *PY, REVIEW / "verify.py", dest, "--audit", *(["--stage-only"] if light else []))
        integrate(dest, sources_only=light)


if __name__ == "__main__":
    main()
