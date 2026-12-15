# S100a Python development results

**The reduced search completed locally with [48, 49] in 975.588 seconds.** This misses the 600-second limit and does not exclude 49. The proposed exact value of 48 still depends on the earlier [C++ computation](../round2/README.md). Neither Python file in this directory is an upstream submission.

## What was checked

The two programs implement the [same reductions](candidate/README.md). A [separate count](validation/witness.txt) compares both programs to the statement and checks the published 48-contact walk. The bound C ≤ 49 requires excluding C ≥ 50, which means a half-perimeter of at most 21. To prove C ≤ 48, the search must also exclude C = 49 at half-perimeter 22.

| Scope | Narrow groups | Candidate pairs before scoring | Result |
|---|---:|---:|---|
| [Half-perimeter ≤ 21](validation/census21.txt) | 206 | 3,723,144,419 | [Completed](validation/bound49.txt), C ≤ 49 |
| [Half-perimeter ≤ 22](validation/census22.txt) | 245 | 145,036,294,074 | Pair count only, full search unfinished |

The second line includes the first. These are pair occurrences, which can include multiple representations of a single layout. The full count is about 39 times the reduced one. It gives no direct estimate of the final placement time.

The [reduced program](candidate/bound49.py) verified the walk, checked the disconnected cases, and examined 453,195,640 assembled layouts. Of these, 281,719,743 survived the first filter and 11,945 reached exact placement. No better walk with at least 50 contacts was found. [Every group total](validation/compare.txt) agrees with the separate count. The [local harness](validation/timing49.txt) used Linux, Python 3.12.16 and NumPy 2.3.5, one logical CPU and a 2 GiB address-space limit. Other experiments ran concurrently on the machine. The harness recorded when 600 seconds elapsed and continued until completion. Peak resident memory was 427,356 KiB.

For the [full program](candidate/run.py), the separate [square generator test](validation/square.txt) counted 752,646,079 layouts and checked the geometry of sampled batches. The generator alone ran in 83.895 seconds. The full filtering and placement steps on this stream remain unverified. The [integrated controls](validation/controls.txt) checked the eight orientations of the witness, additional placement examples, packed comparisons, small square cases, projections of 22,154 walks and 5,308,416 sampled half pairs. The [reduced-budget checks](validation/controls49.txt) exercised another 5,308,416 pairs. These controls do not substitute for exhaustive placement.

The main opportunity is to reject more partial layouts before combining them or before the expensive second filter. Even on the reduced search, 62 percent of assembled layouts reach that filter. Only about 0.0042 percent of those go on to placement.

## Reproduction

Start in this directory on a checkout containing the adjacent tests directory. Keep assertions enabled. The single-file programs only need Python and NumPy. Their controls use the recorded walk corpus and the upstream problem file.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -I validation/witness.py ../../../problems/hp-2d-square-benchmark-100mers.json
python3 -I validation/controls.py
python3 -I validation/check_bound49.py
python3 -I validation/square.py
python3 -I validation/census.py candidate/run.py
python3 -I validation/census.py candidate/bound49.py
python3 -I validation/compare.py
python3 -I candidate/bound49.py
```

For timed reproduction, run validation/bench49.py in a fresh directory with CPU affinity set to one allowed logical CPU. It writes bound49.txt in the working directory. The separate command `python3 -I candidate/run.py` starts the much larger search. No completed timing or result is claimed for that command.
