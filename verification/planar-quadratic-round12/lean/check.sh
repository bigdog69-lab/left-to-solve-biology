#!/usr/bin/env bash
# Run from this directory with a clean, prepared clone of Gerko's repository.
set -euo pipefail
base=$(realpath "${1:?Supply path to the prepared Gerko checkout}")
src=$PWD
cd "$base"
test "$(git rev-parse HEAD)" = 01071278ca1967fa0933a0a9ba58d9a193069f71
lake build +Solution
out="$base/.lake/build/lib/lean"
lake env lean "$src/Audit.lean"
for mod in Network Sparse Instances Compact Chart Realize Rationality Persistence Attain Result
do
  lake env lean --root="$src" -o "$out/$mod.olean" "$src/$mod.lean"
done
