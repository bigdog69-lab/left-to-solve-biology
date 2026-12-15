#!/usr/bin/env bash
# Run from the hp-100mers directory with the new graph and executable.
set -euo pipefail
: "${THREADS:=9}"
: "${OUT:=recheck}"
mkdir -p "$OUT"
for ((a=0; a<2797363; a+=200000)); do
    b=$((a+200000))
    if ((b>2797363)); then b=2797363; fi
    log="$OUT/fast-$a-$b.log"
    ./fast 1 22 "$THREADS" "$a" "$b" > "$log" 2>&1
    tail -1 "$log"
    if grep -q SOLUTION "$log"; then
        grep SOLUTION "$log"
        exit 1
    fi
done
