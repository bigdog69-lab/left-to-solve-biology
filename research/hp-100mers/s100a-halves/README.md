# S100a with earlier half-board exclusions

**December 15, 2026. The [exact Python run](validation/runner.txt) timed out at 600 seconds. The [reduced run](validation/bound.txt) reproduced [48, 49] in 164.647 seconds.** The 48-contact walk is credited to mrcoven94. The remaining question for the Python program is whether 49 contacts are possible. The [C++ enumeration](../round2/README.md) reports 48 and awaits independent review.

The [project problem](https://lefttosolve.com/biology/p/hp-2d-square-benchmark-100mers) asks for an improvement or an optimality certificate. The local checker verified that the reduced output agreed with its claim and returned status 3 for maintainer review. The [exact program](candidate/run.py) is experimental. The [reduced program](interval/run.py) excludes 50 or more contacts by [lowering the half-perimeter limit](validation/bound.py). Both rebuild the entire search from the word and the geometry.

## Which work disappeared

The [new tests](candidate/README.md) apply to a half-board before pairing it with individual partners. They require distinct H10 and H16 endpoints, tighten the neighboring positions of H17, H89 and H100, and share the unique Q55 position between halves. Within each Q19 choice they reserve forced sites for their owners, assign both H neighbors of a constrained Q to its flanking positions and propagate those restrictions along the word again. The [preceding program](../s100a-classes/candidate/run.py) is unchanged outside its half-board scoring function.

One complete group, (38, 19, 9), started from 193,701 upper halves and 1,672,366 lower halves with 1,763,851,224 raw pairs. Each family represents a product of subsets of those halves. The paired runs eliminated **43,759,965** individual combinations from those products and **12,696,571** assembled boards. Each line is a separate stage, so the savings overlap.

| Stage | Previous | Revised | Reduction |
| --- | ---: | ---: | ---: |
| Nonempty families | 762,949 | 723,597 | 5.16% |
| Pairs in those families | 319,499,979 | 275,740,014 | 13.70% |
| After packed member tests | 207,614,928 | 173,641,890 | 16.36% |
| Assembled boards | 79,276,891 | 66,580,320 | 16.02% |
| Passed the layout screen | 889,870 | 879,444 | 1.17% |
| Exact placement calls | 2,589 | 2,589 | 0.00% |

Both versions sent exactly the [same multiset](validation/recheck.txt) of 2,589 layouts to final placement, including duplicates. None admitted the whole walk. The digest uses the concatenation of sorted 18-row records, each row encoded as a little-endian unsigned 16-bit integer.

## Time for the complete group

These are CPU seconds from the start of pairing through the last placement, excluding shared input generation. The previous run and revised repeat began ten seconds apart on separate CPUs. Other tests shared the machine. The revised repeat used **7.98% less CPU time** than the paired previous run. The first revised run is included to show timing variation.

| Run | Pairing and assembly | Later checks | Total |
| --- | ---: | ---: | ---: |
| [Previous](validation/group-prior.txt) | 63.981 | 240.527 | 304.508 |
| [Revised repeat](validation/group-repeat.txt) | 61.352 | 218.851 | 280.203 |
| [Revised first run](validation/group-revised.txt) | 56.776 | 224.490 | 281.266 |

## Paired sample timings

Each cell gives the previous and revised versions in that order. The broad sample takes every 64th row on each side in all 245 groups. The dense sample takes every eighth row on each side in (28, 14, 13), (31, 15, 12), (35, 17, 10) and (38, 19, 9). Each sample was run in both orders. The times are CPU seconds excluding common half generation.

| Sample | Raw pairs | Assembled | Previous first | Revised first | Means | CPU time |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| All groups | 35,332,053 | 2,166,790 / 1,949,568 | [30.578 / 31.366](validation/benchmark.txt) | [28.377 / 33.391](validation/benchmark-reverse.txt) | 29.4775 / 32.3785 | 9.84% more |
| Four dense groups | 239,561,311 | 13,249,152 / 11,475,916 | [65.11 / 64.82](validation/dense.txt) | [67.804 / 64.023](validation/dense-reverse.txt) | 66.4570 / 64.4215 | 3.06% less |

The dense sample was 3.06% faster on average. The broad sample was 9.84% slower despite 10.03% fewer assembled boards. In a sparse sample, a half has fewer partners over which to spread the cost of its tests. These sample timings give no uniform speedup for the full run.

A separate [timed breakdown](validation/profile-dense.txt) uses the dense sample with timing wrappers. The layout screen includes its own fallbacks. The remaining time includes family generation, pairing and assembly. The instrumented counts agree with the two sample runs.

| Version | Half scoring | Layout screen | General refinement | Placement | Remaining |
| --- | ---: | ---: | ---: | ---: | ---: |
| Previous | 11.031 | 32.310 | 8.173 | 0.973 | 13.894 |
| Revised | 10.694 | 24.726 | 8.073 | 0.707 | 11.663 |

The [branch counts](validation/branches.txt) explain one limitation. Of 132,725 half entries selected for Q19 branching in the dense sample, 31,771 failed all branches. Another 5,661 required Q19 locally and 20,743 required it on the other half. In 74,550 cases both possibilities survived. A physical half can appear in several allowance classes. A possible next experiment is to retain joint restrictions on which side holds multiple Q positions, then test whether entire families disagree before generating pairs. Separate minima for different costs can currently come from incompatible choices.

## Direct checks on changed pairs

In group (31, 15, 12) with stride eight, the [comparison](validation/differences.txt) examined 84,454,645 raw pairs. It matched the physical indices and the allowance classes for both versions. The revised test discarded 35,400 additional half entries and restored none. The packed tests removed 1,642,968 pairs and added 1,201. A small number can return because the odd indicator changed from Q19 to Q55.

The earlier program assembled both sets of differences with the optional capacity test disabled and the original symmetry rules retained. It checked all 1,086,416 removed and 779 added canonical boards through the full prior screening pipeline. We also bypassed all of those screens and called the previous exact placement routine directly on **every one of the 1,087,195 boards** across [twelve partitions](validation/direct.txt). None admitted a walk. This comparison concerns the fixed sample only.

The [walk tests](validation/witness.txt) checked 34,508 halves. They tracked 2,439,582 position domains across 25,953 branches containing the true Q19 choice and checked the odd allowance against the true half containing Q55. The [local tests](validation/local_rules.txt) covered all 2,744 ordered pairs of distinct local endpoints with possible six-step displacement, all 2,450 same-color pairs for the two-neighbor operation and 92,327 omission bounds. The [shared comparisons](validation/anchor.txt) included 364,620 walk checks and explicit counts of 127, 128 and 129 partners in both directions. The [integrated checks](validation/controls.txt) cover placement, the earlier screens, seam generation and pair matching.

## What remains

The [buffered output](validation/runner-progress.txt) of the exact attempt ends mid-line. The square phase completed all 209,637,697 boards in 302.436 CPU seconds. The layout screen passed 185,061 of them, all rejected by refinement. Even the square phase and the first revised full group alone sum to 583.702 CPU seconds across separate measurements. The group accounts for just 1.22% of raw narrow pairs. No full runtime is inferred from these measurements.

Six [offline jobs](validation/audit.txt) with the [previous program](../s100a-classes/candidate/run.py) completed the 12 groups with 33 upper H sites. They covered 14,645,938,166 raw pairs and 659,920,291 assembled boards, with 13,051 calls to exact placement. The [audit](validation/audit.py) verifies source digests, the two complementary partitions of each of the two largest groups, group dimensions, raw totals against the [census](../s100a-python/validation/census22.txt) and disjointness from the [preceding audit](../s100a-classes/validation/audit.txt).

Cumulative offline coverage is **192 of 245 complete groups**, accounting for **68,645,609,398 of 145,036,294,074 raw pairs** (47.33%). The 53 groups with 28 through 32 upper H sites have 76,390,684,676 raw pairs. Raw counts can include repeated layouts. The [width-seven replay](../s100a-frontier/README.md) and the group timings overlap other work and receive no additional credit. This cumulative audit does not establish an exact result for a single Python run.

## Reproduction

Use a disposable working copy on Linux with assertions enabled. The scripts read the reference programs and fixtures in the surrounding repository. The standalone candidate and reduced programs do not require those files. Timings here used Python 3.12.16 and NumPy 2.3.5. Choose a CPU available in your environment.

Run the following from this directory. The commands that redirect output regenerate logs in the working copy. The [summary checker](validation/report.py) checks source hashes, counts, timings and the local runner outcome recorded in the [report](validation/report.txt). The digest of the direct comparison covers 18 little-endian unsigned 16-bit rows per assembled board, in order within each of the two sets.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cpu=0
work=$(mktemp -d)
for test in local_rules check_witness check_anchor controls branches profile_dense
do
    taskset -c "$cpu" python3 -I "validation/$test.py" || exit 1
done
for test in dense benchmark
do
    taskset -c "$cpu" python3 -I "validation/$test.py" || exit 1
    taskset -c "$cpu" python3 -I validation/reverse.py "$test" || exit 1
done
for version in prior revised
do
    taskset -c "$cpu" python3 -I validation/full_group.py "$version" "$work" || exit 1
done
taskset -c "$cpu" python3 -I validation/compare_group.py "$work" || exit 1
taskset -c "$cpu" python3 -I validation/full_group.py revised || exit 1
taskset -c "$cpu" python3 -I validation/differences.py "$work" > validation/differences.txt || exit 1
for j in $(seq 0 11)
do
    taskset -c "$cpu" python3 -I validation/direct.py "$work" "$j" > "validation/direct-$j.txt" || exit 1
done
python3 -I validation/direct.py > validation/direct.txt || exit 1
for j in $(seq 0 5)
do
    taskset -c "$cpu" python3 -I -u validation/upper33.py "$j" > "validation/upper33-$j.txt" || exit 1
done
python3 -I validation/audit.py > validation/audit.txt || exit 1
python3 -I validation/report.py
```

The [project runner](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/tools/biology_run.sh) used the default 600-second limit, one CPU, an address-space limit of 2 GiB and the local unshare sandbox. The project Docker image pins NumPy 2.2.6. These results are local. Set `LTS` to the absolute path of the linked project checkout. The exact claim below is a target for the test. Its timeout does not certify the result. The second test checks the reduced interval.

```sh
d=$PWD
mkdir "$work/exact"
cp candidate/run.py "$work/exact/run.py"
printf '%s\n' '{"interval":["48","48"]}' > "$work/exact/claim.json"
python3 -I validation/bound.py "$work/reduced"
cd "$LTS" || exit 1
problem=problems/hp-2d-square-benchmark-100mers.json
export BIOLOGY_SANDBOX=unshare
unset BIOLOGY_TIMEOUT PHYSICS_TIMEOUT
runner="$d/../s100a-optimized/validation/runner.py"
taskset -c "$cpu" prlimit --as=2147483648 python3 -I "$runner" "$work/exact" "$problem"
taskset -c "$cpu" prlimit --as=2147483648 python3 -I "$runner" "$work/reduced" "$problem"
```
