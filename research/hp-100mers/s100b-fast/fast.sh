#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
unset PHASE2
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
mkdir tests
SECONDS=0
run() {
    echo "[$SECONDS s] $*"
    "$@" 2>&1
}
compile() {
    run g++ -std=gnu++17 -O3 -march=native -fopenmp "$@"
}
run python3 -I "$here/../verify_splits.py"
compile "$here/../tests/validate_graph.cpp" -o readgraph
compile "$here/join/dag_fast.cpp" -o dag
compile "$here/join/paired.cpp" -o narrow
run ./dag 0 22
(cd tests; run ../readgraph 0 22 10)
run ./narrow
compile "$here/square.cpp" -o square
run ./square
echo "[$SECONDS s] S100b complete. Maximum 50."
