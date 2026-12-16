#!/usr/bin/env bash
# Usage: bash check-lean.sh path/to/prepared/biology [path/to/proposed/statement.lean]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${1:?Pass a biology checkout with its pinned Mathlib cache}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
id=hexagonal-grid-firefighter-one-per-turn
st=Statements/$id.lean
mkdir -p "$work/Statements"
if [[ -n "${2:-}" ]]; then
  cp "$2" "$work/$st"
else
  curl -fsSL "https://raw.githubusercontent.com/gabriellignelli/left-to-solve-biology/84b8086a763450e026c39ad3bac1a33f237fd7db/$st" -o "$work/$st"
fi
[[ $(git hash-object "$work/$st") == f7ca943e68f84bf3ae0a121a5c5c05c6683cbd1f ]]
cp "$here/FireGrowth.lean" "$here/OptimalSurvival.lean" "$work/"
cp "$repo/lean-toolchain" "$work/"
cd "$repo"
[[ $(cat lean-toolchain) == leanprover/lean4:v4.33.1 ]]
unset LEAN_PATH
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
lake env bash -euo pipefail -s -- "$work" "$id" <<'BUILD'
export LEAN_PATH="$1:$(python3 -c 'import os; print(os.pathsep.join(map(os.path.abspath,os.environ["LEAN_PATH"].split(os.pathsep))))')"
cd "$1"
lean --version
opts=(-DautoImplicit=false -DrelaxedAutoImplicit=false)
lean "${opts[@]}" -Dwarn.sorry=false -o "Statements/$2.olean" "Statements/$2.lean"
for mod in FireGrowth OptimalSurvival; do
  lean "${opts[@]}" -o "$mod.olean" "$mod.lean" 2>&1 | tee "$mod.log"
  leanchecker -v "$mod"
done
python3 - <<'PY'
from pathlib import Path
import re
expected = {"propext", "Classical.choice", "Quot.sound"}
for name in ["FireGrowth", "OptimalSurvival"]:
    source = Path(name + ".lean").read_text()
    report = Path(name + ".log").read_text()
    requests = re.findall(r"^#print axioms (\S+)$", source, re.M)
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
    if not requests or sorted(requests) != sorted(k for k,_ in rows):
        raise SystemExit(f"Missing or unexpected axiom report in {name}")
    for decl, raw in rows:
        extra = {s.strip() for s in raw.split(",")} - expected
        if extra:
            raise SystemExit(f"Unexpected axioms for {decl}: {extra}")
    print(f"{name} passed {len(rows)} axiom checks")
PY
BUILD
