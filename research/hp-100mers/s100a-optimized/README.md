# S100a Python search · December 15, 2026

**The 48–49 interval finished within 600 seconds locally. The exact 48-contact result still depends on the [C++ replay](../round2/README.md), pending independent review.** In the [Left to Solve benchmark](https://lefttosolve.com/biology/p/hp-2d-square-benchmark-100mers), the energy is the negative of the contact count. The remaining question for the Python search is whether 49 contacts are possible.

## Completed interval checks

| Program and setting | Wall seconds | Result |
|---|---:|---|
| [Previous direct check](../s100a-python/validation/timing49.txt) | 975.588 | [48, 49] |
| [bound49.py](candidate/bound49.py), [direct](validation/timing49.txt) | 574.297 | [48, 49] |
| Same file as run.py in the [project runner locally](validation/runner.txt) | 517.635 | [48, 49], needs review |
| [combined.py](candidate/combined.py), [direct](validation/timing-combined.txt) | 440.540 | [48, 49] |

Each run used one CPU and a 2 GiB address-space limit. The fastest observed time was about 55% below the previous direct check. Load varied across runs. The direct timing harness records any overrun, while the project runner enforces the default timeout. The project run used its unmodified Linux unshare option with Python 3.12.16 and NumPy 2.3.5. The Docker image pins NumPy 2.2.6. Docker and upstream CI timings remain unmeasured for these files.

The [runner](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/tools/biology_run.sh) reported program exit 0 after 518 seconds. Its comparison matched the [interval claim](validation/claim49.json) and exited 3 because the problem lacks a machine-readable target. This calls for maintainer review. The [format check](validation/format.txt) and [claim comparisons](validation/claims.txt) do not assess the coverage argument or establish project acceptance.

The [walk check](validation/witness.txt) independently recounts the 48-contact walk credited to mrcoven94. Both programs exclude 50 or more contacts. The [coverage argument](candidate/README.md) derives the two search budgets and describes the necessary conditions at each step. The [two logs](validation/compare.txt) match the earlier count of 3,723,144,419 raw pairs across all 206 groups. Counts can include repeated representations.

| Search stage | [bound49.py](validation/bound49.txt) | [combined.py](validation/combined.txt) |
|---|---:|---:|
| Assembled layouts | 387,421,465 | 129,699,734 |
| Passed preliminary tests | 73,664,991 | 73,561,707 |
| Passed three propagation rounds | 11,945 | 11,945 |
| Required exact placement | 11,945 | 7 |
| Improved walks | 0 | 0 |

The changes reuse row computations, group compatible halves by 16 combinations of remaining allowances, and simplify the initial tests. The faster version also checks a relation between counts of even and odd H sites before assembling layouts and fixes four isolated P positions in turn before exact placement. The count test agreed with direct evaluation on [466,788 assembled examples](validation/cap.txt), including 345,624 rejections, and retained all 190,216 positive examples across cuts.

## Work toward excluding 49

The disconnected cases run at the full budget in both completed interval checks. For connected layouts, a [separate exhaustive check](width6/README.md) covered every H box with shorter side at most six. The [six-job audit](width6/audit.txt) covered 159 groups and 908,839,636 raw pairs. Of 129,558,260 assembled layouts, 103 reached exact placement and all failed. This took 1,209.766 aggregate CPU seconds across six workers, outside the one-CPU time limit. **Connected widths 7 through 11 remain unfinished in Python.**

The full [development program](candidate/run.py) requires exhaustion of both streams before reporting an exact interval. Its [systematic sample](validation/sample.txt) used one CPU and a 2 GiB address-space limit.

* The square generator produced 752,646,079 layouts. Every 500th batch went through all filters, covering 1,561,835 layouts. The four-position refinement excluded all 5,353 survivors of the preceding filter.
* The [full narrow count](../s100a-python/validation/census22.txt) is 145,036,294,074 raw pairs in 245 groups. Taking every 64th half on both sides in each group gave 35,326,188 raw pairs. Of 7,752,591 assembled layouts, 55,349 reached the refinement. Only 27 needed exact placement and all failed.

The [optional full-budget variant](validation/with_cap.py) inserts the extra count test from combined.py. On [the same narrow sample](validation/variant.txt) it assembled 5,177,739 layouts, 33% fewer. Of these, 55,336 reached refinement and 27 needed exact placement. All 27 failed.

These are deterministic samples. They cannot establish an upper bound of 48. Reducing the number of half pairs considered before assembly is the main remaining performance problem. The full narrow search starts with about 39 times as many pairs as the reduced check, before accounting for the separate square stream.

## Reproduction

Use Linux, Python 3.12, NumPy 2 and assertions enabled. Start here in a checkout containing the sibling directories. Choose an available CPU number for the timing and sampling commands. The programs themselves use no auxiliary data. Some controls read the earlier test corpus or census. The [integrated controls](validation/controls.txt) and [reduced controls](validation/controls49.txt) test known walks, small exhaustive examples and direct pair comparisons. Both [budget 21](validation/identity21.txt) and [budget 22](validation/identity22.txt) matched the previous cost tables and stored half records byte for byte. The [square generator measurement](validation/generator.txt) used a previously generated reference sample. The script below regenerates that sample before timing the new generator.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cpu=0
python3 -I validation/controls.py
python3 -I validation/check_bound49.py
python3 -I validation/check_cap.py
python3 -I validation/compare.py
python3 -I validation/identity.py ../s100a-python/candidate/bound49.py candidate/bound49.py
python3 -I validation/identity.py ../s100a-python/candidate/run.py candidate/run.py
python3 -I validation/generator.py
taskset -c "$cpu" python3 -I validation/sample.py
python3 -I validation/with_cap.py > /tmp/s100a-variant.py
taskset -c "$cpu" python3 -I validation/sample.py narrow --program /tmp/s100a-variant.py
taskset -c "$cpu" python3 -I validation/measure.py candidate/bound49.py /tmp/bound49.txt
taskset -c "$cpu" python3 -I validation/measure.py candidate/combined.py /tmp/combined.txt
python3 -I width6/replay.py audit
```

To reproduce the local runner check from this directory, set LTS to a fresh upstream checkout at commit `40df138ebc9826807c54e5fa3d291dab0bddc7f5` and use an environment supporting unprivileged network namespaces. The last command should exit 3 after the successful output comparison. The development program and the reduced claim belong to different thresholds. Only the reduced file is copied as run.py here.

```sh
d=$PWD
cd "$LTS" || exit 1
id=hp-2d-square-benchmark-100mers
q=evidence/$id/bigdog69-lab-2
mkdir -p "$q"
cp "$d/candidate/bound49.py" "$q/run.py"
cp "$d/candidate/README.md" "$q/README.md"
cp "$d/validation/claim49.json" "$q/claim.json"
python3 -I "$d/validation/witness.py" "problems/$id.json"
python3 -I tools/biology_evidence_check.py --author bigdog69-lab --problem "$id" "$q/run.py" "$q/claim.json" "$q/README.md"
export BIOLOGY_SANDBOX=unshare
taskset -c "$cpu" prlimit --as=2147483648 python3 -I "$d/validation/runner.py" "$q" "problems/$id.json"
```
