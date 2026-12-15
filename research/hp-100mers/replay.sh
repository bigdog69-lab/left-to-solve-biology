#!/usr/bin/env bash
# Rebuild every selected graph from the sequences. No downloaded tables.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
mode=${1:-all}
threads=${THREADS:-6}
if [[ ! "$threads" =~ ^[1-9][0-9]*$ ]]; then echo 'THREADS must be positive' >&2; exit 2; fi
case "$mode" in a|b|wide-a|all|quick) ;; *) echo 'Choose a, b, wide-a, quick, or all' >&2; exit 2 ;; esac
unset PHASE2
python3 -I verify_splits.py
if [[ "$mode" == quick ]]; then bash controls.sh; exit; fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
mkdir tests
compile() {
    g++ -std=gnu++17 -O3 -march=native -fopenmp "$@"
}
compile "$here/tests/validate_graph.cpp" -o readgraph
check_graph() {
    (cd tests; ../readgraph "$@")
}
check_scan() {
    local expected=$1
    shift
    "$@" 2>&1 | tee last.log
    python3 -I - "$expected" <<'PY'
import pathlib,sys,re
text=pathlib.Path('last.log').read_text()
last=text.strip().splitlines()[-1]
m=re.fullmatch(r'(\d+) of (\d+) in \S+ paths (\d+) canonical (\d+) filtered (\d+) passed (\d+)',last)
if not m or m[1]!=m[2] or m[3]!=sys.argv[1] or m[6]!='0' or 'SOLUTION' in text:
    raise SystemExit("The search did not reproduce the exclusion. Inspect the output.")
print("Replayed exclusion over",m[3],"row paths.")
PY
}
if [[ "$mode" != wide-a ]]; then
    compile "$here/ref/dag.cpp" -o dag
fi
if [[ "$mode" == b || "$mode" == all ]]; then
    compile "$here/ref/fast.cpp" -o fast
    compile -DWIDTH=11 "$here/ref/wide.cpp" -o wide
    compile -DWIDTH=11 "$here/ref/scanwide.cpp" -o scanwide
    ./dag 0 22
    check_graph 0 22 10
    check_scan 179308362334 ./fast 0 22 "$threads"
    ./wide 0 22
    check_graph 0 22 11
    check_scan 98939939182 ./scanwide 0 22 "$threads"
    echo 'S100b finished. Maximum contacts = 50.'
fi
if [[ "$mode" == a || "$mode" == all ]]; then
    compile -DAFILT "$here/ref/both.cpp" -o both
    ./dag 1 21
    check_graph 1 21 10
    check_scan 11812478024 ./both 1 21 "$threads"
    echo 'S100a upper bound finished. Maximum contacts in [48,49].'
fi
if [[ "$mode" == wide-a || "$mode" == all ]]; then
    compile -DWIDTH=11 "$here/ref/extra/wide2.cpp" -o wide2
    compile -DAFILT -DWIDTH=11 "$here/ref/extra/aw4.cpp" -o aw4
    ./wide2 1 22 1
    check_graph 1 22 11
    check_scan 244707377050 ./aw4 1 22 "$threads"
    ./wide2 1 22 2
    export PHASE2=1
    check_graph 1 22 11
    check_scan 243365158764 ./aw4 1 22 "$threads"
    echo 'S100a supplementary case finished. 11 by 11 excluded at 49.'
fi
if [[ "$mode" == all ]]; then
    THREADS="$threads" bash "$here/round2/replay.sh" scan
    echo 'All six scans finished. Maximum contacts are 48 for S100a and 50 for S100b.'
fi
