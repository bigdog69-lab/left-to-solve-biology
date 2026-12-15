# S100a Python search and partial replays

**December 15, 2026. The [complete program](candidate/run.py) timed out in the [600-second local project check](validation/runner.txt).** The [previous Python interval](../s100a-optimized/README.md) remains [48, 49]. The [native computation](../round2/README.md) proposes 48 as the maximum, with independent review pending. The [walk check](validation/witness.txt) reproduces 48 contacts, or energy −48, using the walk credited to mrcoven94.

The official [problem](https://lefttosolve.com/biology/p/hp-2d-square-benchmark-100mers) asks for an improvement or a matching optimality certificate. None of the samples or partial runs below supplies the requested certificate alone. No completed Python replay has ruled out every 49-contact walk.

## What was exhausted separately

In this model a 49-contact improvement requires H half-perimeter at most 22. Mark H and each isolated P flanked by H. The [disconnected check](../docs/disconnected.md) covers the case in which the marked set is disconnected. For a connected set, orient the H box so its width is the shorter side. The sum of width and height cannot exceed 22.

* [Widths through six](../s100a-optimized/width6/README.md) were covered in the preceding round.
* [Width seven](width7/README.md) used nine offline jobs. The [audit](width7/audit.txt) matched 195 groups and 9,542,508,073 raw pairs before the final width restriction. Exact placement rejected all 12,588 layouts reaching it. This cost 11,326.607 aggregate CPU seconds. One interrupted job was rerun in full. Only its completed replacement counts.
* [Width eleven](square/proof.md) forces an 11 × 11 square. A [separate single-CPU run](square/run.txt) exhausted 243,412,780 generated layouts. Of these, 157,626,036 passed the preliminary test and 2,323,269 the general late filter. Exact placement rejected all 2 remaining candidates after branching. This took 1,197.829 CPU seconds and 2,346.820 seconds of wall time on a shared core.
* **Connected widths eight through ten remain only partly covered.** In every narrow case, split the row sequence at the perimeter cut and choose a vertical orientation with the larger number A of H sites in the upper half. This gives A ≥ 28. The table reports complete replays of every group with A ≥ 40. The outstanding groups have A from 28 through 39.

| Upper population A | Groups | Raw pairs | Exact placements tried | Wall seconds |
|---|---:|---:|---:|---:|
| [45–54](validation/tail.txt) | 58 | 408,048,987 | 9 | 106.837 |
| [42–44](validation/middle.txt) | 32 | 2,219,029,613 | 986 | 1,233.477 |
| [41](validation/group41.txt) | 12 | 1,754,288,528 | 912 | 581.567 |
| [40](validation/group40.txt) | 10 | 2,593,275,770 | 1,921 | 955.047 |

The [upper-population audit](validation/audit.txt) checks program hashes, every key and per-group count, completion records and disjointness across these four runs. They covered 112 of 245 groups and 6,974,642,898 of 145,036,294,074 raw pair occurrences. These runs include widths through seven. Their totals overlap the width-based calculation. Pair counts include multiple representations of a layout and cannot be treated as a fraction of all walks.

## Optimization results

The [coverage notes](candidate/README.md) describe the new necessary conditions. The algorithm records conflicts between candidate isolated P sites while generating square layouts. This reduces square enumeration from 752,646,079 to 243,412,780. The [transition tests](square/controls.txt) compare the matching calculation against an independent method. The square-only replay retains the general late filter. The combined program adds a faster sweep on eligible rectangles, using one 64-bit word per checkerboard color and a separate state for excursions outside the rectangle.

For narrower boxes the earlier terminal-row test now runs in the generator. The [comparison](validation/compare.txt) checks equality of all 99,574,231 half layouts and their multiplicities after sorting. More restrictive links through ordinary P, two counts across the cut and packed dimensions reduce work when combining halves. The [cut controls](validation/cap.txt) check the two count tests against direct evaluation.

The [previous sample](../s100a-optimized/validation/sample.txt) took every 64th half on each side in all 245 groups. The [intermediate comparison](validation/old_order.txt) uses that same order and general late filter. With 35,326,188 raw pairs in both tests, the assembled count fell from 7,752,591 to 3,849,213. Both had 27 final placement attempts, all unsuccessful. The [final systematic sample](validation/sample.txt) uses the revised generation order, so its particular layouts differ. Only sampled batches went through the full filters.

[Integrated controls](validation/controls.txt) include positive walks, all eight orientations of the witness, packed comparisons and direct reconstruction of small group products. The [late filter check](validation/regression.txt) rebuilt two fixed samples. Direct placement rejected all 419 and 2,998 cases accepted by the general late filter but rejected by the replacement. These controls test implementation details. Coverage depends on the necessity arguments and exhaustive replay.

## Reproduction

Start in this directory on Linux with Python 3.12, NumPy 2 and assertions enabled. Set cpu to an available CPU number. The [standalone calculation](candidate/run.py) needs only its source. The comparison scripts use the preceding research directories in this checkout. The archived counts check the output of the group calculations and never select individual layouts.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cpu=0
python3 -I validation/controls.py
python3 -I validation/check_cap.py
python3 -I validation/regression.py
python3 -I validation/compare.py ../s100a-optimized/candidate/run.py candidate/run.py
python3 -I square/verify.py ../s100a-python/validation/check_square.py
python3 -I width7/replay.py audit
python3 -I validation/audit.py
taskset -c "$cpu" python3 -I validation/sample.py
python3 -I validation/old_order.py > /tmp/s100a-ordered.py
taskset -c "$cpu" python3 -I validation/sample.py narrow --program /tmp/s100a-ordered.py
```

For the exhaustive subcases, see [width-seven instructions](width7/README.md). Run the following separately, allowing substantial time. The full calculation in the last line also includes the groups missing from the partial replays.

```sh
taskset -c "$cpu" python3 -I square/replay.py
taskset -c "$cpu" python3 -I validation/tail.py
taskset -c "$cpu" python3 -I validation/middle.py
taskset -c "$cpu" python3 -I validation/range.py 41 41
taskset -c "$cpu" python3 -I validation/range.py 40 40
taskset -c "$cpu" prlimit --as=2147483648 python3 -I candidate/run.py
```

The local timed test used the unmodified [project runner](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/tools/biology_run.sh) in unshare mode with one CPU, a 2 GiB address-space limit and the default 600-second timeout. The local NumPy version was 2.3.5, whereas the Docker environment pins 2.2.6. No Docker or upstream timing is claimed. To repeat it with a checkout at that commit, set LTS to its absolute path. The interval below is the target under test. The timeout produced no interval.

```sh
d=$PWD
t=$(mktemp -d)
cp candidate/run.py "$t/run.py"
printf '%s\n' '{"interval":["48","48"]}' > "$t/claim.json"
cd "$LTS" || exit 1
problem=problems/hp-2d-square-benchmark-100mers.json
python3 -I "$d/validation/witness.py" "$problem"
export BIOLOGY_SANDBOX=unshare
taskset -c "$cpu" prlimit --as=2147483648 python3 -I "$d/../s100a-optimized/validation/runner.py" "$t" "$problem"
```
