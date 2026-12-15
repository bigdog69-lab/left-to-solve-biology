# S100b performance experiments

The [submitted implementation](../s100b-optimized/README.md) remains the one in [PR #921](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/921). It took 458.595 seconds in its direct local run and [489 seconds](../s100b-optimized/validation/docker.txt) in the fork Docker test. This directory contains a later alternative. It also completed the full search in under ten minutes, but did not improve on that direct local time.

## Results

The [full replay](validation/output.txt) gave **[50, 50]** in **536.459 seconds** on one logical CPU. It used Python 3.12.16 and NumPy 2.3.5 with a 2 GiB address-space limit and peaked at 954,560 KiB resident memory. Other experiments were running on the same machine. These measurements are individual runs under different loads. The test harness allows overruns, and this run finished before the limit. The [claim check](validation/claim.txt) confirmed the interval and requested human review. This alternative has no Docker timing.

The changes affect storage of half-layout costs, packed inequalities, orientation and assembly, the square generator, role checks and placement order. The [coverage argument](candidate/README.md) describes these steps. The [stage comparison](validation/compare.txt) found identical counts across all 116 narrow groups, 29,174,466,991 candidate pairs, 349,256,383 assembled narrow layouts and 108,371 final narrow layouts. Both programs checked another 22 square layouts at final placement. An [independent witness check](validation/witness.txt) verified the 50-contact walk with the problem's sequence.

* The [square comparison](validation/audit-final.txt) hashes the output from both assembled programs in order. Each emits 219,022,527 layouts in 28,710 batches. The [earlier check](validation/audit.txt) used the isolated replacement generator.
* The [cost and record comparison](validation/seams_identity.txt) covered all 77,585,146 stored half-layouts. The [assembly test](validation/centroid.txt) compared 160,000 cases including 5,322 forced ties.
* The [control suite](validation/controls.txt) includes 3,686,400 sampled pairs, checks of packed inequalities, projection tests and placement fixtures. Regression tests check implementation behavior. The mathematical completeness argument is separate.

## Reproduction

Use a fresh checkout of this research branch. Start in this directory with assertions enabled. Keep the adjacent s100b-python and s100b-optimized directories for the controls. The single-file search itself has no such dependencies.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -I validation/controls.py
python3 -I validation/centroid.py ../s100b-optimized/candidate/run.py candidate/run.py
python3 -I validation/seams_identity.py ../s100b-optimized/candidate/run.py candidate/run.py
python3 -I validation/audit.py ../s100b-optimized/candidate/run.py candidate/run.py
python3 -I validation/compare.py
python3 -I validation/witness.py ../../../problems/hp-2d-square-benchmark-100mers.json
python3 -I candidate/run.py
```

For timing, invoke validation/benchmark.py in a fresh output directory with one allowed logical CPU, for example using taskset on Linux. The script writes output.txt in the working directory and prints timing information.
