# S100a with reusable Q19 lookup tables

**December 15, 2026. The exact Python search [timed out](validation/runner.txt) at 600 seconds. The [reduced run](validation/bound.txt) reproduced [48, 49] locally in 180.237 seconds.** Python still leaves the 49-contact case open. The [earlier C++ search](../round2/README.md) reports an optimum of 48 and awaits independent review.

The [project problem](https://lefttosolve.com/biology/p/hp-2d-square-benchmark-100mers) asks for a better walk or an optimality certificate. Both programs check the 48-contact walk credited to mrcoven94. The reduced calculation excludes 50 or more contacts. The runner matched its [claim](interval/claim.json) and returned status 3 because a maintainer must evaluate whether it answers the problem. The [previous reduced run](../s100a-q19/validation/bound.txt) took 196.975 seconds.

## What the program can reuse

Q19 is the P at position 19 between H18 and H20. After dividing a board into two halves, the program can try a branch for each possible local Q19 site and one more for all opposite locations. It does this before generating individual pairs of members of the two halves.

The [reuse census](validation/rates.txt) on four dense samples found 443,252 entries selected by the old rule. Within each group and side, 177,514 physical rows were distinct. Including three boundary masks gave 375,324 distinct keys. Including the allowance class made all 443,252 distinct. Caching the full result by these keys would have provided no hits in that sample.

The [new program](candidate/run.py) builds three kinds of small tables once. Their NumPy arrays contain 18,360 bytes of data in total, excluding array metadata. No saved search results are used. The [mathematical argument](candidate/README.md) explains why the tests preserve every valid walk.

- A distance table for 100 physical sites and two opposite-side cases replaces the first two sweeps out from Q19. It restricts 20 chain positions using reachable grid cells and whether the walk can cross the cut in time.
- Two tables totaling 264 bytes assign labels to endpoints four or six steps apart. The tests now require eleven directional passes in place of sixteen.
- A 16-entry table schedules the expensive check. With every budget tight it starts at 128 potential partners. It doubles that threshold for each of four budgets that has positive slack. The resulting cutoff ranges from 128 to 2,048.

Holding the original half tests fixed, this schedule would select 140,919 entries, a 68.2% reduction. The [integrated counts](validation/branches.txt) include the revised tests. They show 140,919 half entries and 397,989 branches. All options failed for 25,753 entries and 88,099 still allowed either side. A physical half can occur in multiple classes.

## Measurements

The [distance table comparison](validation/table_test.txt) replayed the same scoring batches from group (31, 15, 12) at stride eight. Only the first two Q19 sweeps changed. After warmup, four measurements of each method alternated order. Median CPU time for the entire half scorer on batches with scheduled work was **1.5573 s with the sweeps and 1.4559 s with the table**, 6.5% lower for the table. Neither timing includes pairing or placement. The two relaxations can leave different extra possibilities.

In these batches, the table accepted 55,395 half entries compared with 55,419 under the sweeps. The [difference check](validation/differences.txt) found 30 removals and six additions. Of 84,454,645 raw pairs, 13,167 passed the packed comparison only with sweeps and 2,004 passed only with the table. We bypassed the optional capacity test and used the previous program to assemble and test the differences. We also tried exact placement directly on all 7,236 removed layouts and 1,194 added layouts surviving orientation. No such layout admitted a complete walk. This check covers this sample alone.

### From pairing through exact placement

Each comparison runs the [preceding code](../s100a-q19/candidate/run.py) and the revision on identical input halves in one process. CPU times exclude shared input generation. Both samples start at index zero on each side. The broad sample takes every 64th half from each of 245 groups. The dense sample takes every eighth half in four groups. Samples overlap. Represented pairs are combinations left in surviving families before individual testing. Packed survivors are assembled boards that reach the final general refinement.

| Sample | Version | Raw pairs | Represented pairs | Assembled | Packed survivors | Placements | CPU s |
|---|---|---:|---:|---:|---:|---:|---:|
| [All groups](validation/benchmark.txt) | Previous | 35,332,053 | 6,095,041 | 2,094,775 | 17,932 | 25 | 34.587 |
| [All groups](validation/benchmark.txt) | Revision | 35,332,053 | 6,319,765 | 2,166,790 | 17,944 | 25 | 27.166 |
| [Four dense groups](validation/dense.txt) | Previous | 239,561,311 | 45,916,408 | 12,087,965 | 146,585 | 234 | 90.246 |
| [Four dense groups](validation/dense.txt) | Revision | 239,561,311 | 50,650,051 | 13,249,152 | 147,220 | 234 | 86.882 |

CPU time with the revision was 21.5% lower on the broad sample and 3.7% lower on the dense sample. In a second run on each sample, we [reversed the execution order](validation/reverse.py). All count totals repeated exactly for their respective versions. Mean times below give the two runs equal weight.

| Sample | Reverse run previous CPU s | Reverse run revision CPU s | Mean previous CPU s | Mean revision CPU s | Revision mean CPU |
|---|---:|---:|---:|---:|---:|
| [All groups](validation/benchmark-reverse.txt) | 32.066 | 33.228 | 33.327 | 30.197 | 9.4% lower |
| [Four dense groups](validation/dense-reverse.txt) | 86.22 | 71.434 | 88.233 | 79.158 | 10.3% lower |

The reversal checks for sensitivity to run order. Two runs on a shared host cannot establish a precise speed ratio.

### One complete group

The [complete group test](validation/full_group.txt) uses 193,701 upper entries and 1,672,366 lower entries for group (38, 19, 9), covering 1,763,851,224 raw pairs. Both versions ran through exact placement. The revision ran first here under heavier concurrent load, which may have affected the comparison. Assembly CPU includes the pairing and generation of all boards. It is part of the total.

| Version | Represented pairs | Assembled | Packed survivors | Placements | Assembly CPU s | Total CPU s |
|---|---:|---:|---:|---:|---:|---:|
| Previous | 308,530,679 | 76,480,791 | 932,175 | 2,652 | 68.371 | 352.417 |
| Revision | 319,499,979 | 79,276,891 | 936,208 | 2,652 | 58.389 | 382.845 |

For this group, assembly CPU was 14.6% lower and total CPU was 8.6% higher with the revision. No exact placement produced a 49-contact walk. Both runs tried the same number of final placements. The extra 2,796,100 assembled layouts in the revision increased the work sent to downstream tests. This group was already covered in the earlier audit. Results for a single group cannot be extrapolated directly to all 245 groups. Load varied over the course of these tests.

## Exhaustive coverage

The [standalone square run](validation/square.txt) included the disconnected cases, the witness and all 209,637,697 square layouts. It took **404.956 s wall and 395.364 s CPU**, with 208,042 boards passing the packed screen and 1 reaching placement. The [preceding run](../s100a-q19/validation/square.txt) took 381.947 s wall and 371.088 s CPU. The full timed attempt returned no interval. The [last captured buffer](validation/runner-progress.txt) can lag the computation, and its last line may be incomplete. It records completion of the square stage in the timed attempt.

A [complete cross-check](validation/square-diff.txt) compared the old and revised packed survivor indices on every square layout, with the same batching as the timed program. It found 5 exclusions and 0 additions. The earlier exact placement routine rejected every changed layout directly. The four jobs divide batches by index modulo four. The audit reconciles both totals with the standalone logs.

### What dominates the cost

On group (38, 19, 9), 324.456 of 382.845 CPU seconds (84.7%) were spent after assembly. The isolated square run and this single group together used 778.209 CPU seconds on the test host. They are separate measurements and omit nearly all the narrow search. Even eliminating the entire cost of generating this group would leave 719.820 measured CPU seconds for the square run and this group's later checks alone. These measurements describe the current algorithm on one machine. They do not bound the speed of other algorithms or machines.

### Separate Python group runs

In parallel, six [offline jobs](validation/audit.txt) ran the [preceding program](../s100a-q19/candidate/run.py) on all 12 groups with 35 upper H sites. These accounted for 10,533,518,208 raw pairs, 425,797,967 assembled layouts and 10,615 attempts at exact placement. None yielded 49 contacts. The recorded aggregate CPU time was 2339.024 seconds.

Together with the [previous audit](../s100a-q19/validation/audit.txt), this covers **168 of 245 complete groups**, representing **41,379,723,006 of 145,036,294,074 raw pairs**. Some layouts repeat and there is overlap with the separate width checks. These counts do not measure a share of unique walks or proof time. Connected widths eight through ten at upper H populations 28 through 34 remain partly open in Python. The timed runner receives no credit for offline jobs.

## Validation and reproduction

The [combined tests](validation/controls.txt) cover the witness in all orientations, placement, scoring, packed comparisons, the perimeter cut and the member join. The [scaled-cost tests](validation/anchor.txt) use 364,620 positive cuts. The partner census checks 5,308,416 combinations, plus repeated partners at counts 127, 128 and 129. Additional checks cover both the tables and the operations around them.

- [Direct grid propagation](validation/distance.txt) reproduced 1,938 reachable-site masks and 1,938 opposite-side flags. The [endpoint check](validation/labels.txt) tested all 9,796 relevant ordered pairs on the padded grid and checked counts just below, at and above each of the 16 scheduling cutoffs.
- The [walk check](validation/witness.txt) followed 25,953 actual Q19 branches across 2,439,582 position domains. Sampled walks can repeat. The [boundary test](validation/fringe.txt) matched all decisions and costs on 40,960 entries using explicit extra rows.
- The [role check](validation/lookup.txt) holds the new endpoint and distance tests fixed, then compares the previous way of gathering masks and assigning roles with the optimized version. All 81,920 decisions and cost vectors matched, as did the recorded state of 135,192 branches.
- The [quota check](validation/sat.txt) independently verified all 94 initial masks and decisions on 82,288 layouts. The [fixed samples](validation/compare.txt) gave identical packed survivor indices on 331,122 squares and 450,610 narrow boards. The [split check](validation/split.txt) covered 48,521 branches and the fallback above the branching limit.

Sampling and equivalence tests cannot replace a full replay. The [reduced program](interval/run.py) uses the same tests for half-perimeter at most 21. A walk reaching 50 contacts has half-perimeter at most 71 − 50 = 21. For connected marked sites (H and intervening Q sites), an 11 × 11 H box needs at least 22, so the reduced run can omit this square.

Use Linux with Python 3.12, NumPy 2 and assertions enabled. Run from this directory in a checkout of the research branch. Set the CPU number to one available on your host. The comparison script rebuilds its two regression samples by default. Each loop replaces its job logs. Use a scratch checkout or omit the loops to audit the saved results.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cpu=0
taskset -c "$cpu" python3 -I validation/check_split.py candidate/run.py
for t in controls check_anchor check_distance check_labels check_witness check_fringe check_lookup check_sat compare check_rates branches table_test differences benchmark dense full_group square
do
    taskset -c "$cpu" python3 -I "validation/$t.py" || exit 1
done
taskset -c "$cpu" python3 -I validation/reverse.py dense
taskset -c "$cpu" python3 -I validation/reverse.py benchmark
for j in 0 1 2 3
do
    taskset -c "$cpu" python3 -I -u validation/square_diff.py "$j" > "validation/square-diff-$j.txt" || exit 1
done
taskset -c "$cpu" python3 -I validation/square_diff.py
for j in 0 1 2 3 4 5
do
    taskset -c "$cpu" python3 -I -u validation/upper35.py "$j" > "validation/upper35-$j.txt" || exit 1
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
