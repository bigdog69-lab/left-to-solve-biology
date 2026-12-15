# S100a with joint tests on the four odd Q positions

**December 15, 2026. The [exact Python run](validation/runner.txt) timed out at 600 seconds. The [reduced run](validation/bound.txt) reproduced the interval [48, 49] in 161.371 seconds.** The 48-contact walk is credited to mrcoven94. A 49-contact walk is the only possibility still to exclude in the Python calculation. The [previous C++ search](../round2/README.md) reports 48 and awaits independent review.

The [Left to Solve problem](https://lefttosolve.com/biology/p/hp-2d-square-benchmark-100mers) asks for an improved walk or an optimality certificate. The local checker confirmed the reduced output matches its claim, then returned status 3 for maintainer review. The [exact code](candidate/run.py) is experimental. The [reduced code](interval/run.py) excludes 50 or more by [lowering the perimeter limit](validation/bound.py). Each program generates its own inputs.

## Which joint constraints help

The four odd P positions isolated between H positions are Q19, Q25, Q55 and Q87. A valid walk needs four distinct cells for these positions and eight more for their H neighbors. The [new argument](candidate/README.md) counts which vacancies can still be used once the program chooses Q19 on a half-board. The two halves also share a single allowance for Q55. On an assembled board, the code checks that Q19 and Q25 can be connected through the H positions between them. Earlier tests for all four positions then use these smaller candidate sets. The code omits some repeated intersections to offset the cost.

The [stage comparison](validation/stages.txt) counts the boards reaching the first pass along the chain after initial screening. These are fixed input samples from a prior round. The narrow sample has 2,204 additional fallback boards. Final survivors include the fallback. The [comparison by index](validation/compare.txt) found the same survivors in both samples and accepted 20,572 positive controls.

| Fixed sample | Packed inputs | Before | After | Reduction entering first pass | Final survivors before / after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Square | 331,122 | 112,089 | 80,473 | 28.21% | 411 / 411 |
| Narrow | 448,406 | 119,540 | 85,557 | 28.43% | 1,524 / 1,524 |

## Complete group

The [previous](validation/group-prior.txt) and [revised](validation/group-revised.txt) runs processed the entire group (38, 19, 9). It contains 193,701 upper halves, 1,672,366 lower halves and 1,763,851,224 raw pairs. Each family represents a product of subsets of already screened halves. Reductions in successive rows overlap.

| Stage | Previous | Revised | Reduction |
| --- | ---: | ---: | ---: |
| Nonempty families | 723,597 | 715,720 | 1.09% |
| Pairs in those families | 275,740,014 | 273,448,452 | 0.83% |
| After packed member tests | 173,641,890 | 170,590,206 | 1.76% |
| Assembled boards | 66,580,320 | 65,495,492 | 1.63% |
| Passed the layout screen | 879,444 | 878,796 | 0.07% |
| Exact placement calls | 2,589 | 2,589 | 0.00% |

The two runs started eight seconds apart on separate CPUs. A lower-priority diagnostic shared the revised CPU for part of this comparison. Times below are process CPU seconds, excluding common input generation. Other calculations shared the machine. The revised run used 2.63% less CPU time. This comparison covers about 1.22% of all raw narrow pairs.

| Version | Pairing and assembly | Later checks | Total |
| --- | ---: | ---: | ---: |
| Previous | 57.630 | 232.774 | 290.404 |
| Revised | 55.142 | 227.630 | 282.772 |

The [final placement comparison](validation/recheck.txt) found 2,589 common occurrences, 0 removed and 0 added. None succeeded. The digest includes duplicates and concatenates sorted board records of 18 little-endian unsigned 16-bit row masks each.

## Samples and timings

The broad sample takes every 64th row of each half in all 245 groups. The dense sample takes every eighth row of each half in (28, 14, 13), (31, 15, 12), (35, 17, 10) and (38, 19, 9). Each cell gives previous then revised results. Times are CPU seconds excluding shared generation. Runs in both orders check for timing sensitivity. The figures are local measurements and do not establish a full-search speedup.

| Sample | Raw pairs | Assembled | Previous first | Revised first | Means | CPU time |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| All groups | 35,332,053 | 1,949,568 / 1,931,827 | [36.11 / 30.865](validation/benchmark.txt) | [32.103 / 32.797](validation/benchmark-reverse.txt) | 34.1065 / 31.8310 | 6.67% less |
| Four dense groups | 239,561,311 | 11,475,916 / 11,360,867 | [70.144 / 62.217](validation/dense.txt) | [68.638 / 71.011](validation/dense-reverse.txt) | 69.3910 / 66.6140 | 4.00% less |
| All groups repeat | 35,332,053 | 1,949,568 / 1,931,827 | [31.975 / 25.951](validation/repeat-benchmark.txt) | [27.187 / 30.261](validation/repeat-benchmark-reverse.txt) | 29.5810 / 28.1060 | 4.99% less |
| Dense repeat | 239,561,311 | 11,475,916 / 11,360,867 | [61.604 / 54.167](validation/repeat-dense.txt) | [55.082 / 59.375](validation/repeat-dense-reverse.txt) | 58.3430 / 56.7710 | 2.69% less |

With all four runs per version the broad means were 31.84375 / 29.96850 seconds (5.89% less). The dense means were 63.86700 / 61.69250 seconds (3.40% less). A local shell wrapper reported errors after writing the first benchmark logs and one square partition. Those Python jobs had reached their completion markers. Both sample orders and that [square partition](validation/repeat-square-diff-2.txt) were rerun under a fresh wrapper. The [summary checker](validation/report.py) verifies identical stage counts and square difference hashes across repetitions. See its [output](validation/report.txt).

A separate [profile](validation/profile-dense.txt) reproduced the dense counts. It includes fallbacks in the layout screen. The remaining time includes the generation of families, member comparisons, assembly and other overhead.

| Version | Half scoring | Layout screen | General refinement | Placement | Remaining |
| --- | ---: | ---: | ---: | ---: | ---: |
| Previous | 13.708 | 34.101 | 8.008 | 0.960 | 14.982 |
| Revised | 12.592 | 29.730 | 8.223 | 0.937 | 13.274 |

## Explicitly testing all sixteen allocations

The [separate experiment](validation/allocations.py) applies a [diagnostic patch](validation/allocations.patch) to the [previous version](../s100a-halves/candidate/run.py). It keeps a 16-bit set of possibilities for which of the four odd positions lie on a half. Each subset must have enough distinct sites, sufficient flanks and enough positions to account for the mandatory vacancies. Each surviving branch contributes its possibilities. The opposite half reverses the bit order to turn each allocation into its complement. The program compares possible allocations at both family and member level. This extra representation is absent from the chosen standalone program.

The [experiment](validation/allocations.txt) checked all 65,536 reversals and retained the true allocation in 34,508 half-board cases. Group (31, 15, 12) at stride 16 supplied 21,316,564 raw pairs. The tests ran in forward and reverse order on the same inputs. The revised line includes the new board filter as well as the cheaper joint score. The alternative line isolates the 16-way change to the previous program.

| Version | Families | Represented | Packed | Assembled | Passed layout screen | Mean CPU seconds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Previous | 258,635 | 4,051,502 | 2,618,118 | 1,066,865 | 13,608 | 8.3280 |
| Alternative | 254,441 | 4,031,493 | 2,488,922 | 1,044,539 | 13,551 | 8.1335 |
| Revised | 257,239 | 4,028,142 | 2,593,804 | 1,061,831 | 13,534 | 7.0960 |

We also repeated the experiment on [the largest remaining group](validation/largest.txt), (31, 16, 12), at stride eight with 87,394,689 raw pairs.

| Version | Families | Represented | Packed | Assembled | Passed layout screen | Mean CPU seconds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Previous | 445,356 | 16,116,614 | 10,186,553 | 4,103,510 | 56,962 | 24.2110 |
| Alternative | 439,228 | 16,053,401 | 9,646,084 | 3,995,592 | 56,924 | 25.3965 |
| Revised | 443,054 | 16,036,419 | 10,076,966 | 4,062,771 | 56,917 | 21.8375 |

On both samples carrying all sixteen possibilities removed more boards than the cheaper joint check. The additional work did not pay for itself consistently. For the largest group the alternative reduced assembly by 2.63% but averaged 25.3965 CPU seconds against 24.211 for the previous version. The chosen version averaged 21.8375. Those figures exclude generation and describe only the sample.

The [branch census](validation/branches.txt) for the revised dense sample shows a limitation of branching on Q19. Of 131,610 tested half entries, 31,075 failed every choice, 5,651 required a local Q19 and 20,615 required the opposite half. The remaining 74,269 allowed both. Half entries can repeat across allowance classes.

## Direct checks of changed decisions

In group (31, 15, 12) at stride eight the [paired comparison](validation/differences.txt) examined 84,454,645 raw pairs. It matched the physical row indices and their allowance classes. The revised code removed 3,796 half entries and 111,196 packed pairs, adding none. The earlier program applied symmetry rules with the optional capacity filter disabled. That left 65,923 assembled boards. All passed through the previous screening pipeline. The [direct replay](validation/direct.txt) additionally bypassed all screens and called exact placement on every one of these boards, with zero successes.

The [matching test](validation/halltest.txt) extracted the calculation from the candidate and compared both omission bounds with exhaustive assignments on 299,593 triples of domains over up to six sites. The [walk tests](validation/witness.txt) covered 34,508 halves including 25,953 true Q19 branches and 2,439,582 retained position domains. The [geometric checks](validation/local_rules.txt), [shared budgets and partner census](validation/anchor.txt) and [integrated controls](validation/controls.txt) cover the remaining interfaces.

## Full square and offline progress

The exact run's [buffered output](validation/runner-progress.txt) ends mid-line. Its square stage completed all 209,637,697 layouts in 280.285 CPU seconds. The [prior timed run](../s100a-halves/validation/runner-progress.txt) took 302.436 CPU seconds for this phase. Both sent 185,061 boards to general refinement and rejected them all. The [four-way comparison](validation/square-diff.txt) compared every batch by board index. It found 0 removed and 0 added decisions with zero successful placements among differences.

Seven [offline jobs](validation/audit.txt) using the previous version completed the 12 groups with 32 upper H sites. They accounted for 16,509,088,411 raw pairs, 624,980,601 assembled boards and 15,286 direct placement attempts. One earlier job was interrupted under memory pressure. Its incomplete output was discarded. The replacement used classes 1 and 3 modulo 4 of the lower-row indices to complement the previously completed even indices. The [audit](validation/audit.py) checks individual row coverage and disjointness, compares the group totals to the [independent census](../s100a-python/validation/census22.txt) and verifies no overlap with the [preceding audit](../s100a-halves/validation/audit.txt).

The cumulative audit covers **204 of 245 groups** and **85,154,697,809 of 145,036,294,074 raw pairs** (58.71%). The [remaining 41 groups](validation/outstanding.txt), with 28 through 31 upper H sites, contain 59,881,596,265 raw pairs. The eight largest groups account for 67.19% of the remaining pairs and the largest sixteen for 95.77%. Repeated layouts are possible. The [width-seven calculation](../s100a-frontier/README.md) and the timing samples receive no separate credit here. Combining independent logs does not provide the project's single-run certificate.

## Size of the remaining gap

The measured square stage and the separate revised group total 563.057 CPU seconds. These timings exclude most narrow pairs as well as other work and come from separate runs. The improved screen saves work within one pass, but most candidate pairs survive the new half-board exclusions. Testing whole segments on each half before pairing is a possible next direction. Positions 16 through 27 form a contiguous segment containing both Q19 and Q25. A test would have to permit all legal crossings of the cut, including multiple crossings, and retain every true placement in witness and difference tests.

## Reproducing the measurements

Start in this directory in a disposable checkout of the research branch on Linux. Use Python 3.12 with NumPy 2 and assertions enabled. These local results used Python 3.12.16 and NumPy 2.3.5. The optional allocation experiment uses the system `patch` command to build a temporary program from the prior release. Only validation scripts require the adjacent reference programs, fixtures and logs. Both runner programs are standalone.

The commands below use one CPU at a time. Choose an available CPU number. Regenerating all offline audits and benchmarks takes much longer than the project's timeout. The redirects replace the named validation logs in the working copy.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cpu=0
work=$(mktemp -d)
for test in local_rules halltest check_witness check_anchor controls branches stages compare profile_dense allocations
do
    taskset -c "$cpu" python3 -I "validation/$test.py" || exit 1
done
taskset -c "$cpu" python3 -I validation/allocations.py --largest || exit 1
for test in benchmark dense
do
    taskset -c "$cpu" python3 -I "validation/$test.py" || exit 1
    taskset -c "$cpu" python3 -I validation/reverse.py "$test" || exit 1
done
for version in prior revised
do
    taskset -c "$cpu" python3 -I validation/full_group.py "$version" "$work" || exit 1
done
taskset -c "$cpu" python3 -I validation/compare_group.py "$work" || exit 1
taskset -c "$cpu" python3 -I validation/differences.py "$work" > validation/differences.txt || exit 1
for j in $(seq 0 11)
do
    taskset -c "$cpu" python3 -I validation/direct.py "$work" "$j" > "validation/direct-$j.txt" || exit 1
done
python3 -I validation/direct.py > validation/direct.txt || exit 1
for j in $(seq 0 3)
do
    taskset -c "$cpu" python3 -I validation/square_diff.py "$j" > "validation/square-diff-$j.txt" || exit 1
done
python3 -I validation/square_diff.py > validation/square-diff.txt || exit 1
for test in benchmark dense
do
    taskset -c "$cpu" python3 -I "validation/$test.py" > "validation/repeat-$test.txt" || exit 1
    taskset -c "$cpu" python3 -I validation/reverse.py "$test" > "validation/repeat-$test-reverse.txt" || exit 1
done
taskset -c "$cpu" python3 -I validation/square_diff.py 2 > validation/repeat-square-diff-2.txt || exit 1
for j in $(seq 0 5)
do
    taskset -c "$cpu" python3 -I -u validation/upper32.py "$j" > "validation/upper32-$j.txt" || exit 1
done
taskset -c "$cpu" python3 -I -u validation/upper32.py 6 > validation/remainder.txt || exit 1
python3 -I validation/audit.py > validation/audit.txt || exit 1
python3 -I validation/outstanding.py > validation/outstanding.txt || exit 1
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
