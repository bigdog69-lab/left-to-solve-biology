#!/usr/bin/env bash
set -eu -o pipefail
cd "$(dirname "$0")"/tests
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -I audit.py
for check in audit alter check_filters validate extra_control check_m6; do
    flags=()
    if [[ "$check" == alter ]]; then flags+=(-fsanitize=undefined -fno-sanitize-recover=undefined); fi
    g++ -std=gnu++17 -O3 -march=native -fopenmp "${flags[@]}" "$check.cpp" -o "$out/$check"
    gzip -dc walk.txt.gz >"$out/controls"
    "$out/$check" <"$out/controls"
done
