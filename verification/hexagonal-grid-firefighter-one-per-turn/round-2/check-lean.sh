#!/usr/bin/env bash
# Run in the published tree. The parent supplies the previous round's Firefighter.lean.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "${1:?Pass a pinned, initialized biology checkout}" && pwd)"
target=hexagonal-grid-firefighter-one-per-turn
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/Statements"
if [[ -n "${2:-}" ]]; then
  cp "$2" "$tmp/Statements/$target.lean"
else
  curl -fsSL "https://raw.githubusercontent.com/gabriellignelli/left-to-solve-biology/84b8086a763450e026c39ad3bac1a33f237fd7db/Statements/$target.lean" -o "$tmp/Statements/$target.lean"
fi
cp "$here/../Firefighter.lean" "$tmp"
cp "$here"/{Heights,Bridge,Search,Cutoff}.lean "$tmp"
echo "bacd9ec8fbd229802c901c600c12a60074f8fdc0b2df3d6e82c878bf03b4762f  $tmp/Statements/$target.lean" | sha256sum -c -
echo "2b59eab4f4220cea58ecd085131e7e2611fdddc9c25ab67c9d4f2d7d5f1b741f  $tmp/Firefighter.lean" | sha256sum -c -
cd "$repo"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env bash -euc '
  set -o pipefail
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  lean --version
  lean -o "Statements/$2.olean" "Statements/$2.lean"
  lean -o Firefighter.olean Firefighter.lean >round1.log
  for name in Heights Search Bridge Cutoff; do
    lean -o "$name.olean" "$name.lean" | tee -a round2.log
  done
' bash "$tmp" "$target"
cmp "$tmp/round1.log" "$here/../lean-output.txt"
cmp "$tmp/round2.log" "$here/lean-output.txt"
echo 'Both rounds compiled and reproduced the recorded axiom reports.'
