# S100b in Python and NumPy

**Local exhaustive search · December 15, 2026 · Too slow for the standard runner**

The 100-monomer walk in [run.py](candidate/run.py) attains 50 nonconsecutive H–H contacts. Local checks of the disconnected case and both connected branches found no walk with 51 or more. This gives a maximum of **50 contacts** and a minimum energy of **−50** for S100b in the square-lattice HP model, subject to independent review.

The [three candidate files](candidate) contain a single-process calculation, its interval claim and the [mathematical argument](candidate/README.md). The calculation uses the Python standard library and NumPy. It rebuilds every search table in memory. It needs no compiler, network access, subprocesses or external data.

The single-process [timed trial](validation/timeout.txt) expired at 600 seconds without returning an interval. The completed local validation used a separate parallel replay. This directory is development work on the fork. It has no upstream verification or Lean sign-off.

## What completed

| Case | Coverage | Layouts sent to preliminary tests | After preliminary tests | Exact placement calls | Improvements |
|---|---:|---:|---:|---:|---:|
| Disconnected H plus isolated P | 54 summaries | 288 residual layouts excluded by conflicts | — | — | 0 |
| 11 × 11 box | All three initializations after orientation reductions | 219,022,527 | 4,787,227 | 194 | 0 |
| Width at most 10 | 179,308,362,334 row paths | 11,210,871,858 | 767,649,304 | 351,756 | 0 |

The counters describe different stages. The raw paths include symmetry copies and geometrically impossible cases. They do not count distinct walks. The proof uses necessary conditions until the final placement call, which tries all positions, including the ordinary P gaps. The square search uses tighter reductions than the earlier native version, so intermediate totals can differ.

The [witness and square log](validation/square.txt) covers all eight orientations of the supplied walk, the disconnected branch and the square branch. The [partition ledger](validation/partitions.csv) covers the narrow branch. Its 144 rows have distinct indices from 0 through 143. For each row, the path count was recomputed from the prefix and suffix counts, then checked against the corresponding worker trace. All 2,114,968 cut vertices were covered.

## Why the parts fit together

The development run used nine worker processes on Linux. A Python construction of the graph was saved once and loaded read-only by the workers. A [fresh build](validation/graph.txt) through the first narrow batch with the single-file candidate reproduced the same SHA-256 digest over both count arrays and both sets of labeled arcs, including the endpoint indices. The fresh build produced 2,354,272 graph entries and 52,824,701 arcs. It used 1,412,780 KiB peak resident memory through the first batch under a 2 GiB virtual-address limit. This is a partial-run peak.

```text
5a0adcc94dac9123016bc10b0aefdb1bd7dc3fd2b8dba5a8221a50cbc30b6e78
```

The digest checks reproducibility of this particular array representation. A change in ordering on another NumPy build could change it. No digest serves as a proof or as an input to the search.

Every path has a unique cut vertex, as shown in the [proof](candidate/README.md). For the increasing list J of active cut vertices, partition i handles J[i::144] before sorting. All halves belonging to a given vertex stay together. There is no boundary between partitions over which two partial paths need to be paired. The worker verifies its own sum of prefix counts times suffix counts and exhausts its generator. Finding an improvement raises an exception and prevents the program from reporting the proposed interval.

The [replay driver](validation/verify.py) derives a temporary copy from the candidate. It exposes the freshly built graph to processes, selects the relevant indices and changes the raw total assertion to the partition's own dot product. The driver separately checks the combined total. The original run used the same split with a saved Python-built graph. The [driver repeat](validation/driver.txt) on partition 16 matched all six integer fields. No multiprocessing or file-loading path is present in the candidate.

## Additional checks

* [Controls](validation/controls.txt) compare 4,218 paths in small synthetic graphs with straight enumeration. They check 32 valid placements, six impossible boards, 7,700 valid layouts at 32 cut variants each, 6,508 layouts in the later tests and 349,477 marked sets on a 5 × 5 grid.
* A [second count](validation/count_by_perimeter.py) constructs 136,786,219 stored half-layouts and groups them at a different, uniquely determined perimeter cut. Its [log](validation/independent-count.txt) reproduces all 179,308,362,334 raw paths from 67,514,561 compatible group pairs in 144.83 CPU seconds. It shares the uncolored recurrence and independently checks the partition and counts. It does not test full-chain placement. See the [derivation](validation/perimeter.md).
* [Partition 16 profiling](validation/profile.txt) used process CPU time. Of 68.24 seconds with profiling enabled, about 23.21 seconds went to generation, 14.40 to preliminary tests, 27.05 to later tests and 3.01 to exact placement. The next optimization to investigate is excluding groups of half-layouts before assembling full boards.

## Timing and upstream checks

Local testing used Python 3.12.16 and NumPy 2.3.5 on an AMD EPYC 9V74 host. The project pins NumPy 2.2.6. The local timed test restricted the process to one logical CPU with a 2 GiB virtual-address limit. It ran concurrently with other validation tasks and received 268.29 CPU seconds in 600.09 elapsed seconds. It did not run in the project's Docker image. The version line in the local timing logs also records the system compiler version from the measurement wrapper. The Python calculations use no compiler.

The 144 narrow partitions alone used **9,735.30 CPU seconds** in aggregate. The last partition finished after 1,435.00 seconds of elapsed time with the graph already constructed. These measurements exclude graph construction, the disconnected branch and the square branch. They include contention and different grouping overheads. No full single-process completion time was measured.

The [format check](validation/format.txt) passed on the three files staged under `evidence/hp-2d-square-benchmark-100mers/bigdog69-lab-1/` using the [upstream checker at 40df138](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/tools/biology_evidence_check.py). That check covers structure and claim syntax only. The upstream [problem file](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/problems/hp-2d-square-benchmark-100mers.json) specifies no machine-readable target. Calling the [claim comparator](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/tools/biology_claim.py) on the claim and problem metadata [returned code 3](validation/target.txt), so even after a successful replay a maintainer must judge whether the claim answers the question.

## Reproduce locally

From this directory, the first command attempts the entire candidate with the project's time limit. Expect a timeout on comparable hardware.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
timeout -k 5 600 python3 -I candidate/run.py
```

For development verification on Linux, use the following commands separately. The argument `9` selects the number of worker processes for the same fixed 144 partitions. The graph and profile commands are optional diagnostics.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -I validation/verify.py controls
python3 -I validation/verify.py square
python3 -I validation/verify.py graph
python3 -I validation/verify.py partitions 9
python3 -I validation/verify.py profile
python3 -I validation/count_by_perimeter.py
```

Only the three files under `candidate/` belong to the proposed submission format. The validation scripts and logs accompany the research copy. For attribution of the witness and earlier bounds, see [Problem and credit](candidate/README.md#problem-and-credit).
