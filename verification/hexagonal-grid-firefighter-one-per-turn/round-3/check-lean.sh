#!/usr/bin/env bash
# Independent replay in a scratch directory, using a prepared biology checkout.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "${1:?Pass an initialized biology checkout using Lean 4.33.1}" && pwd)"
target=hexagonal-grid-firefighter-one-per-turn
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/Statements"
if [[ -n "${2:-}" ]]; then
  cp "$2" "$tmp/Statements/$target.lean"
else
  curl -fsSL "https://raw.githubusercontent.com/gabriellignelli/left-to-solve-biology/84b8086a763450e026c39ad3bac1a33f237fd7db/Statements/$target.lean" -o "$tmp/Statements/$target.lean"
fi
cp "$here/../Firefighter.lean" "$here/../round-2/Heights.lean" "$here"/*.lean "$tmp/"
echo "bacd9ec8fbd229802c901c600c12a60074f8fdc0b2df3d6e82c878bf03b4762f  $tmp/Statements/$target.lean" | sha256sum -c -
echo "2b59eab4f4220cea58ecd085131e7e2611fdddc9c25ab67c9d4f2d7d5f1b741f  $tmp/Firefighter.lean" | sha256sum -c -
echo "726ba6a59c365fd6b2c9a8b1356130c53afd19f70553ee53059debf47b6bbbd6  $tmp/Heights.lean" | sha256sum -c -
cd "$repo"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env bash -euc '
  set -o pipefail
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  lean --version
  lean -o "Statements/$2.olean" "Statements/$2.lean"
  lean -o Firefighter.olean Firefighter.lean >Firefighter.log
  lean -o Heights.olean Heights.lean >Heights.log
  for name in Return Parity Charge Last Growth Paths LayerCount PathCount; do
    lean -o "$name.olean" "$name.lean" | tee -a round3.log
  done
' bash "$tmp" "$target"
cmp "$tmp/Firefighter.log" "$here/../lean-output.txt"
cmp "$tmp/round3.log" "$here/lean-output.txt"
echo 'Reproduced the round-three implications and axiom reports.'
