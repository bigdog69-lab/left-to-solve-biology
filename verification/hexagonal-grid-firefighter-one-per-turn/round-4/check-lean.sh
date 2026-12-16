#!/usr/bin/env bash
# Run from a prepared, disposable biology checkout at the revision below.
# The proof and proposed statement are fetched at immutable revisions.
set -euo pipefail
cd "${1:?Pass the path of a prepared biology checkout}"
id=hexagonal-grid-firefighter-one-per-turn
root=https://raw.githubusercontent.com
st=Statements/$id.lean
pf=proofs/$id.lean
if [[ -e "$st" || -e "$pf" ]]; then
  echo 'Use a clean, disposable checkout without these files.' >&2
  exit 1
fi
[[ $(git rev-parse HEAD) == 40df138ebc9826807c54e5fa3d291dab0bddc7f5 ]]
[[ $(git hash-object tools/guard.py) == 1b4d0d3c07ab3836a851906d8d565da7bb18ff60 ]]
mkdir -p Statements proofs
curl -fsSL "$root/gabriellignelli/left-to-solve-biology/84b8086a763450e026c39ad3bac1a33f237fd7db/$st" -o "$st"
curl -fsSL "$root/bigdog69-lab/left-to-solve-biology/54614f976454da9e3fe803d46cd900f2251ccd27/$pf" -o "$pf"
[[ $(git hash-object "$st") == f7ca943e68f84bf3ae0a121a5c5c05c6683cbd1f ]]
[[ $(git hash-object "$pf") == 3c55a868d347e3891ed0034f4303cbe66dd6107f ]]
lake env lean --version
lake build "Statements.«$id»"
python3 -I tools/guard.py --timeout 1200 "$pf"
if [[ ${REPLAY:-0} == 1 ]]; then
  [[ ! -e HoneycombProof.lean && ! -e .lake/build/lib/lean/HoneycombProof.olean ]]
  cp "$pf" HoneycombProof.lean
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/build/lib/lean/HoneycombProof.olean HoneycombProof.lean
  lake env leanchecker -v HoneycombProof
  printf 'import HoneycombProof\n#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.proof\n' | lake env lean --stdin
fi
