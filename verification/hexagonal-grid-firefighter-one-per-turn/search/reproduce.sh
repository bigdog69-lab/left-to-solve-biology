#!/usr/bin/env bash
# Run in a fresh scratch directory. Input 1 may be a pinned copy of npnelson's note.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
if [[ -n "${1:-}" ]]; then
  cp "$1" "$scratch/np.md"
else
  curl -fsSL https://raw.githubusercontent.com/npnelson/left-to-solve-biology/d88aced9afdee3e1bcffbb7c9489e31b4876cea6/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-1.md -o "$scratch/np.md"
fi
cd "$scratch"
unset PYTHONOPTIMIZE
python3 "$here/replay.py"
python3 "$here/special.py"
sed 's/if(!fits(f,t,bound,mode))/if(!fitdp(f,t,bound,mode))/' branch.c > uncached.c
sha256sum -c <<'HASHES'
d4bcf81f41eafc88f5aae4f5109cc47a6f2b3721002f52693ba64111ce8bb96d  branch.c
3bfa545fa136fed491b58dbba377cf47ea0d82210fd754656f5319fde014c462  uncached.c
cf70e8cd83ed9a4cbd610e17f73f065ffebc2148e328ef084270152af857a025  both.c
HASHES
gcc -std=c11 -O3 -march=native branch.c -o branch
g++ -x c++ -std=gnu++17 -O3 -march=native uncached.c -o uncached
gcc -std=c11 -O3 -march=native both.c -o both
if [[ "${CHECK_SOURCES_ONLY:-0}" == "1" ]]; then exit 0; fi
mkdir test200 check200 both180
export JOBS=24
seq 0 23 | xargs -n1 -P "${WORKERS:-4}" bash -c 'JOB=$0 ./branch 200 1 0 sym > test200/$0.txt'
python3 "$here/combine.py" 200 24 test200 | cmp - "$here/count200.txt"
cat test200/{0..23}.txt | cmp - "$here/test200.log"
echo 'Cached cap 200 matched all 24 partition logs.'
seq 0 23 | xargs -n1 -P "${WORKERS:-4}" bash -c 'JOB=$0 ./uncached 200 1 0 sym > check200/$0.txt'
python3 "$here/combine.py" 200 24 check200 | cmp - "$here/count200.txt"
cat check200/{0..23}.txt | cmp - "$here/check200.log"
echo 'Uncached cap 200 matched all 24 partition logs.'
export JOBS=12
seq 0 11 | xargs -n1 -P "${WORKERS:-4}" bash -c 'JOB=$0 ./both 180 1 -1 sym > both180/$0.txt'
python3 "$here/combine_extra.py" | cmp - "$here/countEX.txt"
cat both180/{0..11}.txt | cmp - "$here/both180.log"
echo 'Relaxed cap 180 matched all 12 partition logs.'
