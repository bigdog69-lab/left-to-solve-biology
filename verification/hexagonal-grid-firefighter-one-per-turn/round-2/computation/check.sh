#!/usr/bin/env bash
# Compare counts at each level, including the number of visited exact prefixes.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cp "$here"/{slowdown.cpp,partition.cpp,make_replay.py} .
python3 make_replay.py
g++ -O3 -std=c++17 -D_GLIBCXX_ASSERTIONS partition.cpp -o partition
./partition > partition.txt
cmp partition.txt "$here/partition.txt"
for a in 30 42 72 80; do
  g++ -O3 -std=c++17 -D_GLIBCXX_ASSERTIONS -DTARGET="$a" slowdown.cpp -o verifier
  ./verifier > result
  cmp result "$here/surplus-$a.txt"
  tail -1 result
done
for a in 72 80; do
  g++ -O3 -std=c++17 -D_GLIBCXX_ASSERTIONS -DTARGET="$a" replay.cpp -o second
  ./second > replay
  cmp replay "$here/surplus-$a-replay.txt"
  grep -E '^(exact |nodes |verified )' "$here/surplus-$a.txt" > a
  grep -E '^(exact |nodes |verified )' replay > b
  cmp a b
  echo "Exact prefix counts agree at surplus $a."
done
