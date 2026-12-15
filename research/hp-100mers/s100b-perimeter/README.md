# S100b in Python with a perimeter cut

**The local exhaustive replay gives a maximum of 50 nonbonded H–H contacts, corresponding to energy −50.** The [single-file search](candidate/run.py) reproduced the published 100-site walk and exhausted the cases needed to exclude a 51st contact. The [mathematical argument](candidate/README.md) covers the reductions, the chain constraints and the final exhaustive placement. This result concerns S100b alone in the two-dimensional HP model.

**The complete run took 827.677 seconds on one logical CPU.** It missed the 600-second limit by 227.677 seconds. Holding the machine fixed, the wall time would need to fall by 27.5% to meet the limit. The run continued past the deadline to measure the complete calculation. This fork records a development result awaiting independent verification.

## Coverage

| Case | Layouts evaluated | Passing the preliminary tests | Exact placement calls | Improvements |
|---|---:|---:|---:|---:|
| Disconnected | 288 residual layouts from 54 summaries | 0 | 0 | 0 |
| 11 × 11 | 219,022,527 | 654,722 | 41 | 0 |
| Width at most 10 | 349,256,545 | 104,003,922 | 167,400 | 0 |

The [full output](validation/output.txt) ends with the interval [50,50]. The counters include repeated images where a symmetry comparison ties and layouts that cannot carry a chain. Exact placement tries all the H positions and all the P gaps on each surviving layout. A better walk would abort the exclusion and report the board and walk.

## Changes from the first Python search

The main speedup comes from changing how the search combines two parts of a layout. A cut based on perimeter gives a unique split in the chosen vertical orientation. The program groups half-layouts by the rows at the cut and by the remaining checkerboard quotas. It evaluates necessary conditions on each half, reuses the results over many partners and checks ten combined bounds and an early reflection condition with a single packed comparison. Full-layout tests and exact placement follow the final geometry checks.

| Width at most 10 | Count |
|---|---:|
| Stored half-layouts before restoration | 77,585,146 |
| Pairs represented after perimeter, color and initial orientation tests | 29,174,466,991 |
| Pairs reaching the packed comparison | 5,838,303,125 |
| Pairs passing the packed comparison | 615,691,901 |
| Layouts sent to the full-layout tests | 349,256,545 |

The [earlier 144-part replay](../s100b-python/validation/partitions.csv) sent 11,210,871,858 layouts to the corresponding full-layout tests. The count has fallen by **96.9%**. The earlier narrow search used 9,735.3 aggregate worker CPU seconds excluding graph construction, with nine processes sharing the machine. The new narrow search used 786.554 CPU seconds including construction. The two timings have different execution conditions. The [square branch](../s100b-python/validation/square.txt) kept the same 219,022,527 input layouts, with CPU time falling from 64.550 to 34.683 seconds.

## Reproduction

From this directory, with Python 3.12 and NumPy installed, run

```sh
python3 -I candidate/run.py
python3 -I validation/controls.py
```

Only [run.py](candidate/run.py) executes in the proposed runner. It needs no compiler, downloads, external data, intermediate files or extra processes. Assertions must remain enabled. The complete controls use the neighboring [earlier validation directory](../s100b-python/validation) for the independent walk, placement and square checks.

The [timing record](validation/timing.txt) and [raw stdout](validation/output.txt) come from a Linux host with an AMD EPYC 9V74, Python 3.12.16 and NumPy 2.3.5. The process was pinned to one logical CPU with a 2 GiB virtual address-space limit. It used 820.352 user seconds and 5.044 system seconds, with 1,003,104 KiB maximum resident memory. The project pins NumPy 2.2.6 and uses a Docker memory limit. The local run used a separate process under the host Python. The following command, run from a scratch directory with the path adjusted to this checkout, writes a new output.txt in that directory.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 3 python3 -I -u /path/to/s100b-perimeter/validation/benchmark.py
```

## Checks

The [control log](validation/controls.txt) records the following checks.

- Half-layout scores preserved valid walks in 396,138 split tests, including incomplete information across the cut.
- The packed comparisons matched direct arithmetic on 629,268 pair occurrences both with and without the reflection field. The assembly tests exercised 10,000 synthetic windows.
- The independent pair calculation checked 3,686,400 small pairs. Of those, 196,671 met the cut and edge conditions and 19,293 also passed the checkerboard quotas. With a neutral half score, the full join agreed with the independently assembled multiset of 10,488 layouts, including the symmetry reductions.
- The complete placement code passed 32 positive walk cases, six impossible layouts and input validation checks. The full-layout domain tests checked 6,508 distinct layouts, including 256 with a distant P.

The candidate passed the [file-format check](validation/format.txt). Comparing the completed output to [claim.json](candidate/claim.json) with the upstream checker gave [agreement with the claimed interval and exit code 3](validation/claim.txt). The combined benchmark has no machine-readable target, so the project still requires a maintainer to decide what this interval establishes. The comparison uses the completed log after the extended run. The standard timer would have stopped the calculation before the interval was printed.

The [problem statement](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/problems/hp-2d-square-benchmark-100mers.json) and [runner](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/tools/biology_run.sh) are pinned to the revision checked for this run. No official certification or Lean verification is claimed.
