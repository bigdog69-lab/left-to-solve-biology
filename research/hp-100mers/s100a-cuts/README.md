# S100a Python search, symmetry and boundary constraints

**December 15, 2026. The [complete program](candidate/run.py) reached the [600-second timeout](validation/runner.txt). The [reduced program](interval/run.py) reproduced the contact interval [48, 49] in [228.360 seconds](validation/bound.txt).** Neither run establishes that 48 is the maximum. The [earlier C++ computation](../round2/README.md) proposes 48 and is awaiting independent review.

The [Left to Solve benchmark](https://lefttosolve.com/biology/p/hp-2d-square-benchmark-100mers) asks for a better walk or a certificate establishing optimality. The walk credited to mrcoven94 scores 48. The remaining question for this sequence is whether a 49-contact walk exists. The reduced program excludes 50 or more. The project runner compared its output with [the claim](interval/claim.json), then returned status 3 for maintainer review. The [preceding local runner test](../s100a-optimized/validation/runner.txt) for the same interval took 517.635 seconds. Elapsed time fell by 55.9% between those two runs. These are separate local measurements with varying load.

## How much of the proof fits

| Scope | Result | Timing |
|---|---|---:|
| [Complete candidate](validation/runner.txt) | No interval returned | 600 s timeout |
| [Reduced calculation](validation/bound.txt) | [48, 49] on the local runner | 228.360 s |
| [Intermediate square replay](validation/first-square/run.txt) | 243,412,780 layouts exhausted | 596.149 s wall |
| [Revised square replay](validation/square.txt) | 209,637,697 layouts exhausted | 539.088 s wall |
| [Additional narrow groups](validation/audit.txt) | 22 groups exhausted in separate jobs | 2996.99 aggregate CPU s |

Each square replay includes the disconnected check and the 48-contact witness. The [earlier square job](../s100a-frontier/square/run.txt) took 1,197.829 CPU seconds. The intermediate program changed the order and cost of the packed walk tests. The final one also compared four boundary masks to select a canonical orientation. That reduced the square output by 33,775,083 layouts, or 13.9%. Of these remaining layouts, 3,323,381 passed the first propagation stage, 1 reached exact placement, and none gave an improvement. The new square replay used 523.532 CPU seconds.

The [saved prefix of the full attempt](validation/runner-progress.txt) includes all complete lines in the last captured output buffer. Its last full line records 207,497,690 square layouts. The runner was unchanged. The buffer can lag the computation. These data give no exact count of work done at the timeout. The separate runs below have no effect on the runner's limit.

## What remains

The [prior audit](../s100a-frontier/README.md) covered widths through seven and every narrow group with at least 40 upper H sites. The [new audit](validation/audit.txt) adds upper populations 38 and 39, or 8,705,501,210 raw pairs. The new jobs assembled 609,052,561 layouts, sent 9,016 to exact placement and found no 49-contact walk. Coverage by group is now **134 of 245 groups**, totaling **15,680,144,108 of 145,036,294,074 raw pairs**. The enumeration for widths through seven overlaps these totals. Raw pairs can represent the same layout more than once, so they do not measure the proportion of distinct walks or runtime.

The remaining Python work lies in connected boxes of width 8, 9 or 10 with upper H population 28 through 37 in the canonical orientation. The entire search needs to run within a single budget to establish the desired Python certificate. One [individual narrow group](validation/job38-39-1.txt) took 728.366 seconds with the intermediate implementation. Offline coverage cannot be credited as free input to a new check.

The [group driver](validation/groups.py) divided the additional groups into six jobs by their raw pair counts. Jobs 1 through 5 used the [intermediate program](validation/partial.py). Job 0 was interrupted. Its whole group (38, 19, 9) was recomputed from scratch with the [current candidate](candidate/run.py). The [recovery driver](validation/quarter.py) used all 193,701 upper halves each time and split the 1,672,366 ordered lower halves into the four residue classes of their zero-based indices modulo four. These are disjoint and complete. The audit checks both versions' hashes, counts, assignments and completion records against the [reference census](../s100a-python/validation/census22.txt). The census is used to schedule and validate work. The programs generate the layouts themselves.

## What the shortcuts save

The [proof notes](candidate/README.md) explain the symmetry test, forced assignments of neighboring H positions, reserved P sites, distinct endpoints of short paths, and two inequalities across the cut. The [reduced program builder](validation/bound.py) changes only the relevant geometric budget, removes the impossible square and reports the weaker interval. Half-perimeter p equals 71 minus the contact count. Thus p ≤ 21 is necessary for a score of at least 50 and is too small for an 11 × 11 connected box. All other walk exclusions carry over to this smaller search.

These comparisons process the same input pairs with each program. Both omit the shared generation of the samples from the timed section. The first takes every 64th half on each side in all 245 groups. The second takes every eighth half on each side in four dense groups. No sample contributes to exhaustive coverage.

| Sample | Raw pairs | Previous layouts assembled | Revised layouts assembled | Previous CPU s | Revised CPU s |
|---|---:|---:|---:|---:|---:|
| [All groups](validation/benchmark.txt) | 35,332,053 | 3,847,515 | 2,365,492 | 43.326 | 43.773 |
| [Four dense groups](validation/dense.txt) | 239,561,311 | 26,738,109 | 16,005,716 | 160.508 | 127.465 |

The all-group sample eliminated 38.5% of assembled layouts but ran 1.0% slower. The extra half-layout checks cost time regardless of how many partners each half has. The denser sample ran 20.6% faster. Both all-group tests reached 25 exact placements. The dense tests reached 239 and 237 respectively. No placement succeeded. Neither timing predicts completion of the full search.

The [integrated checks](validation/controls.txt) retained all 364,620 valid-walk cut tests for each scoring version. [Independent scalar checks](validation/independent.txt) agreed on 256 preliminary decisions and 2,558 pairs of exact signed differences. The [walk-test comparison](validation/compare.txt) used two fixed samples. Direct placement rejected all 3,317 layouts newly excluded by the revised packed sweep and all 650 additional survivors relative to the union of the older general and packed filters. Verification of those differences complements the argument for each necessary test.

## Reproduction

Use a checkout of this research directory with Python 3.12, NumPy 2 and assertions enabled on Linux. Run the commands from `s100a-cuts`. Set `cpu` to an available CPU number. The combined candidate is a single Python file. The surrounding checks also use the earlier validation scripts, census and control walks in this checkout.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cpu=0
python3 -I validation/controls.py
python3 -I validation/endpoints.py candidate/run.py
python3 -I validation/symmetry.py candidate/run.py
python3 -I validation/conflicts.py
python3 -I validation/independent.py candidate/run.py
python3 -I validation/check_cap.py
python3 -I validation/compare.py
python3 -I validation/audit.py
taskset -c "$cpu" python3 -I validation/benchmark.py
taskset -c "$cpu" python3 -I validation/dense.py
```

The comparison script regenerates two fixed samples by default. The recorded run used saved arrays as its two arguments. It independently verifies both SHA-256 hashes against the recorded generation results. The audit script checks the published logs. To repeat the offline searches use a fresh copy and allow substantial time. Execute the commands separately. The intermediate square builder creates a temporary copy of the exact timed source alongside the old record.

```sh
python3 -I validation/first-square/build.py
taskset -c "$cpu" python3 -I validation/first-square/replay.py
taskset -c "$cpu" python3 -I validation/square.py
for j in 1 2 3 4 5
do
    taskset -c "$cpu" python3 -I -u validation/groups.py 38 39 "$j" > "validation/job38-39-$j.txt" || exit 1
done
for j in 0 1 2 3
do
    taskset -c "$cpu" python3 -I -u validation/quarter.py "$j" > "validation/quarter$j.txt" || exit 1
done
python3 -I validation/audit.py
```

The full check used the [project runner](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/tools/biology_run.sh) at the linked commit. Both local runner tests used Python 3.12.16, NumPy 2.3.5, one CPU, a 2 GiB address-space limit and the default 600-second timeout in unshare mode. This is a local environment. The project's Docker image pins NumPy 2.2.6. Several CPU-bound tasks ran on other cores during the measurements, so timings can vary. The interval [48, 48] below is the attempted target. Only a complete successful calculation could justify it.

Set `LTS` to the absolute path of that project checkout. The second command invoking the runner uses a reduced target. The numeric exit status 3 means that the claims agree and the problem requires review. An exit for a timeout certifies nothing.

```sh
d=$PWD
work=$(mktemp -d)
cp candidate/run.py "$work/run.py"
printf '%s\n' '{"interval":["48","48"]}' > "$work/claim.json"
python3 -I validation/bound.py "$work/reduced"
cd "$LTS" || exit 1
problem=problems/hp-2d-square-benchmark-100mers.json
export BIOLOGY_SANDBOX=unshare
unset BIOLOGY_TIMEOUT PHYSICS_TIMEOUT
runner="$d/../s100a-optimized/validation/runner.py"
taskset -c "$cpu" prlimit --as=2147483648 python3 -I "$runner" "$work" "$problem"
taskset -c "$cpu" prlimit --as=2147483648 python3 -I "$runner" "$work/reduced" "$problem"
```
