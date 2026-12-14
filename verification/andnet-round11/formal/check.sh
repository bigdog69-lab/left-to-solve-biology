#!/bin/bash
# Run in a fresh copy with the exact project checkout as an argument.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base=$(cd "${1:?Pass the root of the pinned upstream checkout}" && pwd)
id=and-net-no-local-negative-cycle-no-fixed-point-min-dimension
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cp -r "$here"/{Statements,proofs,lakefile.toml,lean-toolchain} "$w"
mkdir "$w/problems"
cp "$base/problems/$id.json" "$w/problems/"
cd "$w"
lean --version
python3 -I "$base/tools/guard.py" --root "$w" "Statements/$id.lean"
lake build "Statements.«$id»"
python3 -I "$base/tools/guard.py" --root "$w" "proofs/$id.lean"
# A deliberate wrong type must fail.
cp "proofs/$id.lean" "$w/real"
printf 'import Statements.«%s»\ntheorem Bio.%s.proof : True := by trivial\n' "$id" "${id//-/_}" >"proofs/$id.lean"
if python3 -I "$base/tools/guard.py" --root "$w" "proofs/$id.lean" >negative.log; then
  echo "Wrong type accepted" >&2
  exit 1
fi
grep -q '"verdict": "rejected"' negative.log
echo "Negative control rejected (deliberately wrong theorem type)"
cp "$w/real" "proofs/$id.lean"
cp "$here"/{Deletion,Saturation}.lean .
cat >> Deletion.lean <<'END'
#print axioms RobustConflict.direct_deletion
#print axioms RobustConflict.direct_sole_sink
END
cat >> Saturation.lean <<'END'
#print axioms AndNetSaturation.saturation_for_cycles
#print axioms AndNetSaturation.two_step
#print axioms AndNetSaturation.triangle_filter
#print axioms AndNetSaturation.witness_descendant
END
for file in Deletion.lean Saturation.lean; do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false "$file"
done
cat > More.lean <<END
import proofs.«$id»
#print axioms Retained.indispensable
#print axioms AndNetSinks.primitive
#print axioms AndNetSinks.min_degree_three
#print axioms Ruet.witness
END
mkdir -p .lake/build/lib/lean/proofs
lake env lean -j1 -o ".lake/build/lib/lean/proofs/$id.olean" "proofs/$id.lean"
lake env lean -j1 More.lean
