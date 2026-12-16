#!/usr/bin/env bash
# First argument is an initialized Left to Solve Biology checkout at 40df138e.
# Optional second argument is a local copy of the pinned PR 81 statement.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "${1:?Pass the initialized upstream checkout as argument one}" && pwd)"
target=hexagonal-grid-firefighter-one-per-turn
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp/Statements"
if [[ -n "${2:-}" ]]; then
  cp "$2" "$tmp/Statements/$target.lean"
else
  curl -fsSL "https://raw.githubusercontent.com/gabriellignelli/left-to-solve-biology/84b8086a763450e026c39ad3bac1a33f237fd7db/Statements/$target.lean" -o "$tmp/Statements/$target.lean"
fi
echo "bacd9ec8fbd229802c901c600c12a60074f8fdc0b2df3d6e82c878bf03b4762f  $tmp/Statements/$target.lean" | sha256sum -c -
cp "$here/Firefighter.lean" "$tmp/"
cd "$repo"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env bash -euc '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  lean --version
  lean -o "Statements/$2.olean" "Statements/$2.lean"
  lean -o Firefighter.olean Firefighter.lean > result.log
  cat result.log
' bash "$tmp" "$target"
cmp "$tmp/result.log" "$here/lean-output.txt"
echo 'Lean compilation and printed axioms match the recorded run.'
