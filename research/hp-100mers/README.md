# Square-lattice HP benchmarks S100b and S100a

**Computational results for independent review · December 15, 2026**

| Input | Published walk, C | Previous upper bound | Upper bound from this search | Minimum energy |
|---|---:|---:|---:|---:|
| S100b | 50 | 51 | 50 | −50 |
| S100a | 48 | 50 | 48 | −48 |

These are local exhaustive-search results, pending external verification. They apply to the square-lattice model in the [Left to Solve problem](https://lefttosolve.com/biology/p/hp-2d-square-benchmark-100mers). The repository has a one-core, ten-minute Python runner. The original full replay uses C++17, OpenMP and AVX-512. It has not been accepted by that runner or formalized in Lean.

**[S100b PR #921](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/921) is open for review.** On the fork, the project's [Docker check](s100b-optimized/validation/docker.txt) ran the submitted S100b Python implementation on one CPU in **489 seconds**. It matched the interval [50, 50] and requested maintainer review. This test is separate from the upstream workflow. A [later experimental version](s100b-tuned/README.md) matched the search counts but took 536.459 seconds in a direct local run. The PR retains the Docker-tested implementation.

The [S100a Python search with earlier position checks](s100a-classes/README.md) reproduced **[48, 49]** in 177.431 seconds in the local runner. The **[48, 48]** attempt timed out at 600 seconds. Offline runs now cover disconnected cases, the 11 × 11 square, connected widths through seven and all 180 groups with at least 34 upper H sites. Sixty-five groups still lack complete Python coverage. The proposed exact result still depends on the native computation. See the [new checks](s100a-classes/candidate/README.md), [previous Q19 tables](s100a-lookup/README.md) and [width-seven replay](s100a-frontier/README.md).

The [optimized S100b search](s100b-optimized/README.md) completed in **458.595 seconds** on one CPU with Python and NumPy. A [second replay](s100b-optimized/validation/runner.txt) through the project's local unshare runner completed in **510.750 seconds** with its 600-second timeout in force. Both returned **[50, 50]** in contacts. The project checker confirmed agreement with the claim and requested maintainer review because there is no machine-readable target. These are local timings. The [three-file evidence commit](https://github.com/bigdog69-lab/left-to-solve-biology/commit/78bfd307208e6724fb2fec17ac700a9736ba08ca) is separate from the development and validation files here.

The [previous S100b perimeter search](s100b-perimeter/README.md) reproduced **50 contacts** in one continuous Python and NumPy run on one CPU. It took **827.677 seconds** and peaked at 979.6 MiB resident memory. This exceeds the 600-second budget. The [run log](s100b-perimeter/validation/output.txt) records the search from the witness through the last width-ten group. The [argument](s100b-perimeter/candidate/README.md) explains the reductions, the verification checks and the final placement search.

The [earlier Python and NumPy implementation for S100b](s100b-python/README.md) now covers every branch. The [single-file candidate](s100b-python/candidate/run.py) exceeded 600 seconds locally. A separate [144-part check](s100b-python/validation/partitions.csv) reproduced the narrow search with 9,735.3 aggregate CPU seconds, excluding graph construction. The candidate passed the project's format check and remains development work on this fork.

The [native S100b replay](s100b-fast/README.md) took **461.485 seconds on one logical CPU** with a 2 GiB per-process address-space limit, including compilation. It uses native C++ and AVX-512. This is a local timing result. The standard project runner accepts Python submissions, and independent review remains open. Run `python3 -I s100b-fast/measure.py` from this directory. The [timed logs](s100b-fast/logs/fast.txt) include every stage. The table below preserves the earlier search counts for comparison.

The [S100a replay](round2/README.md) closes the one-contact gap left by the [first package](https://github.com/bigdog69-lab/left-to-solve-biology/tree/6b357c84ab9e6332191e721012f7617523ded9f7/research/hp-100mers). The two older walks attain 48 and 50 contacts. The combined searches exclude any improvement on either. Independent replication and project review are pending. S85 is outside this package.

## Why the searches cover all improvements

One contact is an unordered pair of nonconsecutive H indices at grid distance one. The two supplied walks are checked from scratch for length, unit steps, injectivity and contacts. Neither sequence has been shortened. All original P positions must fit a full walk for the final placement check to succeed.

The H half-perimeter is twice the number of H sites minus the number of adjacent H pairs. Subtracting the 39 bonded H pairs gives the identity p(H) = 73 − C for S100b and p(H) = 71 − C for S100a. Any S100b improvement would have p(H) ≤ 22. Any S100a fold with C ≥ 50 would have p(H) ≤ 21. Exactly 49 contacts require p(H) = 22.

Mark each singleton P between H as Q. The Python reduction proves that H together with Q must be connected for any improvement in either sequence. This set K has 64 sites and half-perimeter no greater than p(H). Its bounding box agrees with the H box. Rotating to put the shorter side first gives width at most 10 at budget 21 and at most 11 at budget 22. The only case requiring width 11 is an 11 by 11 box.

The C++ generators enumerate H masks by rows, preserving the exact H count, parity restrictions, sufficient candidate Q positions and enough H boundary sites. The graph shares identical continuations. Each admissible orientation of a candidate walk has a representative after the stated reductions. The scanners discard layouts only by symmetry or necessary geometric and chain conditions. They search every remaining assignment, including the ordinary P gaps, until a walk is found or the board is exhausted.

## Completed scans

Each row below describes one full scan. Row paths are sequences of masks before the scanner's reductions. They include translated, reflected and infeasible layouts. They are not counts of distinct walks. The column headed “Final calls” counts entries to the last placement routine, which can itself reject immediately.

| Search | Row paths | Paths reaching canonical counter | Final calls | Valid folds |
|---|---:|---:|---:|---:|
| S100b, p ≤ 22, width ≤ 10 | 179,308,362,334 | 18,310,655,164 | 362,847,867 | 0 |
| S100b, p ≤ 22, 11 × 11 | 98,939,939,182 | 387,383,171 | 4,509,218 | 0 |
| S100a, p ≤ 21, width ≤ 10 | 11,812,478,024 | 2,364,951,792 | 3,672,823 | 0 |
| S100a, p ≤ 22, 11 × 11, first phase | 244,707,377,050 | 407,172,200 | 73,513 | 0 |
| S100a, p ≤ 22, 11 × 11, second phase | 243,365,158,764 | 402,977,497 | 74,865 | 0 |
| S100a, p ≤ 22 graph, width ≤ 10, p = 22 tested | 446,006,231,418 | 94,986,668,712 | 9,527,045 | 0 |

An odd square requires both checkerboard phases for S100a. The last scan uses the p ≤ 22 graph. Its row and canonical counters include the p ≤ 21 layer, which is skipped before chain checking because the third scan covers it. There are 434,193,753,394 paths at p = 22 before symmetry. Counts across the table overlap.

## Reproducing the original C++ searches

Use an x86-64 Linux host with AVX-512F, AVX-512BW, AVX-512VPOPCNTDQ, a native C++17 compiler with OpenMP, Python 3.10 or newer, Bash and gzip. The recorded machine used GCC 14.2.0 and Python 3.12.16. Allow a few GiB of free memory and at least 1.5 GiB of temporary space. Keep C++ assertions enabled and leave BF_RECORD undefined. Rebuild and scan on the same host because intermediate graph files use native binary layout. No network or downloaded tables are needed.

Run from the extracted directory.

```bash
sha256sum -c SHA256SUMS
bash replay.sh quick
THREADS=6 bash replay.sh b
THREADS=9 bash round2/replay.sh full
```

The quick mode rechecks the witnesses, disconnected reduction and positive controls. The two threaded commands rebuild the graphs and run the complete S100b and S100a searches respectively. Use `bash replay.sh all` for all six scans or `THREADS=9 bash round2/replay.sh scan` for just the new case. An independent reader checks every graph arc, population, phase, depth and path sum. The final scanner checks per-job and global path accounting. A found walk or mismatching count fails the replay.

For scale, the recorded S100b width-ten scan took 606 seconds with six threads, plus graph construction and a separate width-eleven scan. The S100a budget-21 scanner took 693 seconds on two threads. The runs overlapped on one machine. The new S100a scanner took about 1,970 seconds on nine threads plus graph construction. Times are indicative and vary with hardware. The Python-only command `python3 -I verify_splits.py` checks the scores and disconnected reduction without any C++ build.

## Review map

- [Disconnected sets](docs/disconnected.md) explains the Python reduction at budget 22 for both inputs.
- [Row graph and symmetry](docs/rows.md) covers the two main budgets, including the square case for S100b.
- [S100b filters and chain placement](docs/placement.md) and [role definitions](docs/domains.md) justify the final search.
- [S100a filters](docs/filters.md) covers the budget-21 scan.
- [S100a square geometry](docs/wide.md) and [square filters](docs/wide-filters.md) cover the supplementary search.
- [General S100a width-ten case](round2/README.md) includes the new proof notes, controls, coverage audit and [logs](round2/logs/).
- [Earlier output](logs/) includes the original scanner logs, controls and graph-reader counts. The earlier results are reused in this combined argument.

## Prior work and attribution

The problem, inputs and objective come from the [project statement](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/main/problems/hp-2d-square-benchmark-100mers.json). Credit for the benchmark records goes to prior researchers, including [Lesh, Mitzenmacher and Whitesides (2003)](https://www.cs.mcgill.ca/~sue/papers/hp-model.pdf). The explicit move strings here were taken from mrcoven94's [#472](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/472) and [#564](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/564). The perimeter, marked-core, pending-mask and parity methods build on those contributions. The new work extends the block reduction, compresses row continuations and strengthens the forced-site, role and full placement checks for the next perimeter layers. Neither published witness is claimed as a new discovery.

## Review status

Both claims are proposed computer-assisted proofs. The calculations and internal audits were carried out with AI assistance. [Issue #775](https://github.com/lefttosolve-bio/left-to-solve-biology/issues/775) requests guidance on reviewing a replay outside the repository's Python runner. Independent checks of the geometric filters, phase handling, graph traversal and placement search are welcome.
