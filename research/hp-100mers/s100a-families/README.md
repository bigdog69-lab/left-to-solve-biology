# S100a Python search with a test for whole families

**December 15, 2026. The [complete candidate](candidate/run.py) hit the [600-second timeout](validation/runner.txt). The [reduced check](interval/run.py) reproduced [48, 49] in [188.383 seconds](validation/bound.txt).** The Python result rules out 50 contacts or more. It leaves 49 open. The [earlier C++ computation](../round2/README.md) proposes 48 as the optimum and awaits independent review.

The [Left to Solve problem](https://lefttosolve.com/biology/p/hp-2d-square-benchmark-100mers) asks for a better walk or an optimality certificate. The program reproduces the 48-contact walk credited to mrcoven94. The project runner compared the reduced output with the [interval claim](interval/claim.json), then returned status 3 because a maintainer must decide whether the result answers the problem. The [previous equivalent check](../s100a-cuts/validation/bound.txt) took 228.360 seconds. The elapsed time fell by 17.5% between local runs under varying load.

## Which combinations can be skipped

The [mathematical argument](candidate/README.md) describes the family test, improved half constraints and the changed sweep order. A family is one product of compatible upper and lower lists after filtering each side. Before generating member pairs, form a lower bound on the cost of each side using the bits common to every member. When the two bounds together exceed a budget, discard the entire product.

The [diagnostic](validation/rejections.py) repeated the ordinary member comparison on every discarded pair. **None passed.** It also checked the 16 fields independently for every pair remaining after the half tests, including the discarded pairs. This gives the most that could be skipped by rejecting whole families solely on these comparisons. A single passing pair blocks rejection of that family.

| Sample | Families rejected / tested | Pairs skipped / tested | Share skipped | Maximum possible at this stage |
|---|---:|---:|---:|---:|
| All groups | 465,636 / 1,968,717 | 782,970 / 7,122,082 | 10.99% | 991,765 (13.93%) |
| Four dense groups | 240,384 / 1,807,808 | 1,084,906 / 58,187,543 | 1.86% | 1,493,942 (2.57%) |

In the denser sample, at least 97.43% of pair occurrences belong to families with a passing combination. Improving this bound alone has little room left. The ceiling applies only to the current family partition, costs and sample. Changing the constraints or subdividing a family can change it. The [recorded counts](validation/rejections.txt) include each of the four dense groups separately.

## Performance and coverage

The [prior program](../s100a-cuts/candidate/run.py) and revised code ran on the same sampled halves in one process. Each comparison excludes shared generation. The first sample takes every 64th half on each side in all 245 groups. The other takes every eighth half on each side in four dense groups. The samples overlap and do not count toward exhaustive coverage. Raw pairs below precede the half filters. The family counts above apply after those filters. CPU changes include every change to the candidate, including the packed Q19 split after assembly.

| Sample | Raw pairs | Earlier layouts | New layouts | Exact placements tried | Earlier CPU s | New CPU s | CPU saved |
|---|---:|---:|---:|---:|---:|---:|---:|
| [All groups](validation/benchmark.txt) | 35,332,053 | 2,365,492 | 2,171,715 | 25 → 25 | 37.658 | 33.170 | 11.9% |
| [Four dense groups](validation/dense.txt) | 239,561,311 | 16,005,716 | 14,743,931 | 237 → 234 | 131.294 | 82.708 | 37.0% |

No exact placement succeeded. Differences in the number reaching final placement can arise because the revised sweep leaves the longest ordinary P gap to the general refinement and applies different necessary tests for the shorter segments.

The [standalone square replay](validation/square.txt) included the disconnected cases, the witness and all 209,637,697 square layouts. It took **427.539 s wall and 425.461 s CPU**. The earlier [square replay](../s100a-cuts/validation/square.txt) took 539.088 s wall and 523.532 s CPU. The packed stage passed 208,047 layouts to general refinement. Exact placement tried 1. This standalone result covers a subset of the required search. The local runner was unmodified. Its timeout returned no interval. The [saved output](validation/runner-progress.txt) is the last captured buffer. The final line may be incomplete. The buffer can lag the computation, so it gives a lower bound on progress. This log records completion of the square stage within the full attempt.

The [offline audit](validation/audit.txt) verified all 12 groups with 37 H sites in the upper half using the [intermediate version](validation/replay.py). The six jobs together accounted for 6,644,338,971 raw pairs, 351,680,920 assembled layouts and 7,730 attempts at exact placement. None yielded a 49-contact walk. The jobs took 1881.853 aggregate CPU seconds. This work does not carry over as free evidence in the project check.

Together with the [preceding audit](../s100a-cuts/validation/audit.txt), coverage by complete group is **146 of 245**, representing **22,324,483,079 of 145,036,294,074 raw pairs**. These counts include repeated layouts and overlap the earlier checks for widths through seven. They do not measure a fraction of distinct walks or proof time. Connected widths 8–10 at upper H populations 28–36 remain partly unresolved in Python.

## Controls and reproduction

The [control suite](validation/controls.txt) includes 364,620 valid-walk cut checks for each of the two half scorers, positive walk tests in each packed frame and direct comparisons of the perimeter cut. The [family checks](validation/families.txt) cover 679,223 member pairs across 11,033 synthetic nonempty families. The [branch tests](validation/splits.txt) check 48,521 branches for each implementation and exercise the fallback when the split would exceed 65,536 branches. The [coverage argument](candidate/README.md) explains the exclusions. Samples and controls cannot replace a complete run.

The [reduced program](interval/run.py) applies the same tests to the smaller perimeter budget 21. A 50-contact walk would need half-perimeter at most 71 − 50 = 21. For connected marked sites, an 11 × 11 bounding box already costs at least 22, so this program can omit that square.

Use Linux with assertions enabled, Python 3.12 and NumPy 2. Run the checks below from this directory in a checkout of the research branch. Select an available CPU number. The offline jobs are independent. To replace their recorded logs, use a scratch checkout and run the loop below before the final audit. For just the audit of the saved results, omit the loop.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cpu=0
taskset -c "$cpu" python3 -I validation/controls.py
taskset -c "$cpu" python3 -I validation/check_families.py
taskset -c "$cpu" python3 -I validation/check_split.py candidate/run.py
taskset -c "$cpu" python3 -I validation/check_split.py validation/replay.py
taskset -c "$cpu" python3 -I validation/rejections.py
taskset -c "$cpu" python3 -I validation/benchmark.py
taskset -c "$cpu" python3 -I validation/dense.py
taskset -c "$cpu" python3 -I validation/square.py
for j in 0 1 2 3 4 5
do
    taskset -c "$cpu" python3 -I -u validation/upper37.py "$j" > "validation/upper37-$j.txt" || exit 1
done
python3 -I validation/audit.py
```

The full check used the [project runner](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/tools/biology_run.sh) at the linked commit. Both local runner tests used Python 3.12.16, NumPy 2.3.5, one CPU, a 2 GiB address-space limit and the default 600-second timeout in unshare mode. This is a local environment. The project's Docker image pins NumPy 2.2.6. Several other CPU-bound tasks ran concurrently on the same machine, so timings can vary. The interval [48, 48] below is the attempted target. Only a complete successful calculation could justify it.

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
