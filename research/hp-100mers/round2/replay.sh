#!/usr/bin/env bash
# Additional S100a width-ten case at half-perimeter 22.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
mode=${1:-scan}
case "$mode" in quick|scan|audit|full) ;; *) echo "Choose quick, audit, scan or full" >&2; exit 2 ;; esac
export THREADS=${THREADS:-9}
if [[ ! "$THREADS" =~ ^[1-9][0-9]*$ ]]; then echo "THREADS must be positive" >&2; exit 2; fi
unset PHASE2
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
mkdir tests
compile() {
  g++ -std=gnu++17 -O3 -march=native -fopenmp "$@"
}
if [[ "$mode" == full ]]; then
  bash "$root/replay.sh" a
  bash "$root/replay.sh" wide-a
else
  python3 -I "$root/verify_splits.py"
fi
if [[ "$mode" == quick || "$mode" == full ]]; then
  (cd "$root/round2" && python3 -I check_roles.py)
  compile "$root/round2/controls.cpp" -o controls
  gzip -dc "$root/tests/walk.txt.gz" | ./controls
  cp "$root"/round2/{extend.h,controls.cpp} .
  python3 -I "$root/round2/preserve.py"
  compile -I"$root/round2" trace.cpp -o trace
  gzip -dc "$root/tests/walk.txt.gz" | ./trace
  if [[ "$mode" == quick ]]; then exit 0; fi
fi
compile "$root/followup/narrow.cpp" -o narrow
compile "$root/tests/validate_graph.cpp" -o validate
compile "$root/round2/audit_shards.cpp" -o audit
./narrow 1 22
(cd tests && ../validate 1 22 10)
sha256sum dag1-22-10
if [[ "$mode" == audit ]]; then
  echo 'Checking the recorded intervals against this graph. No chain search in audit mode.'
  ./audit "$root"/round2/logs/fast-*.log
  exit 0
fi
compile -DAFILT "$root/round2/fast.cpp" -o fast
OUT=recheck bash "$root/round2/scan.sh"
./audit recheck/fast-*.log
echo 'No S100a improvement in the remaining width-ten case.'
if [[ "$mode" == full ]]; then echo 'S100a replay complete. Maximum contacts = 48.'; fi
