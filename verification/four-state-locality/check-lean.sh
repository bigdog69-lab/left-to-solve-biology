#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
checkout="${1:-$here/../..}"
cd -- "$checkout"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
cp "$here/FourStatePhylogeny.lean" "$here/GridReplay.lean" "$work/"
opts=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
lake env lean --version
lake env lean -R "$work" "${opts[@]}" -o "$work/FourStatePhylogeny.olean" "$work/FourStatePhylogeny.lean" | tee "$work/proof.log"
if grep -Ei 'sorryAx|native_decide|Lean.ofReduceBool|^error:|^warning:' "$work/proof.log"; then exit 1; fi
grep -q 'four_state_threshold.*depends on axioms' "$work/proof.log"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"' check "$work" -R "$work" "${opts[@]}" "$work/GridReplay.lean" | tee "$work/grid.log"
grep -Fqx '(4, [0, 1, 2, 3])' "$work/grid.log"
grep -Fqx '[true, true, true, true, true]' "$work/grid.log"
