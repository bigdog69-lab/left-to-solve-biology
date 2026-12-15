#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
cp "$here"/{v2.h,instrument.py,controls.cpp} .
compile() {
    g++ -std=gnu++17 -O3 -march=native "$@"
}
compile controls.cpp -o ctrl
./ctrl
python3 -I instrument.py
compile -DCHECK_DOM -DHEADER='"instrument.h"' controls.cpp -o trace
./trace
compile "$here/join/envelope_controls.cpp" -o enctrl
./enctrl
OPENBLAS_NUM_THREADS=1 python3 -I "$here/numpy/test_rows.py"
compile "$here/square_controls.cpp" -o small
./small
