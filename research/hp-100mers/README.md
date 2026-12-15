# Square-lattice HP benchmarks S100b and S100a

**Computational results for independent review · December 14, 2026**

| Input | Published walk, C | Previous upper bound | Upper bound from this search | Minimum energy |
|---|---:|---:|---:|---:|
| S100b | 50 | 51 | 50 | −50 |
| S100a | 48 | 50 | 49 | −49 or −48 |

These are local exhaustive-search results, pending external verification. They apply to the square-lattice model in the [Left to Solve problem](https://lefttosolve.com/biology/p/hp-2d-square-benchmark-100mers). The repository has a one-core, ten-minute Python runner. The full replay here uses C++17, OpenMP and AVX-512. It has not been accepted by that runner or formalized in Lean.

The S100b result meets the mathematical target if the enumeration and code are correct. On S100a, finding a 49-contact walk would improve the record. Proving none exists would show that 48 is optimal. That question remains open in this package.

## What closes the S100b gap

One contact is an unordered pair of nonconsecutive H indices at grid distance one. The two supplied walks are checked from scratch for length, unit steps, injectivity and contacts. Neither sequence has been shortened. All original P positions must fit a full walk for the final placement check to succeed.

The H half-perimeter is twice the number of H sites minus the number of adjacent H pairs. Subtracting the 39 bonded H pairs gives the identity p(H) = 73 − C for S100b and p(H) = 71 − C for S100a. Any S100b improvement would have p(H) ≤ 22. Any S100a fold with C ≥ 50 would have p(H) ≤ 21.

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

In an odd square the two checkerboard phases for S100a must be handled separately. The supplementary two scans exclude both at 49 contacts. They are unnecessary for the upper bound of 49. The remaining S100a case has p(H) = 22, connected K and shorter dimension at most ten.

## Reproduction

Use an x86-64 Linux host with AVX-512F, AVX-512BW, AVX-512VPOPCNTDQ, a native C++17 compiler with OpenMP, Python 3.10 or newer, Bash and gzip. The recorded machine used GCC 14.2.0 and Python 3.12.16. Allow a few GiB of free memory and at least 1.5 GiB of temporary space. Keep C++ assertions enabled and leave BF_RECORD undefined. Rebuild and scan on the same host because intermediate graph files use native binary layout. No network or downloaded tables are needed.

Run from the extracted directory.

```bash
sha256sum -c SHA256SUMS
bash replay.sh quick
THREADS=6 bash replay.sh b
THREADS=6 bash replay.sh a
THREADS=6 bash replay.sh wide-a
```

The quick mode rechecks the witnesses, disconnected reduction and positive controls. The next three commands rebuild and check the graphs and perform the named exhaustive scans. The command `bash replay.sh all` runs the three exhaustive parts together. An independent reader checks every graph arc, population, phase, depth and path sum. The final scanner checks per-job and global path accounting. A found walk or mismatching count fails the replay.

For scale, the recorded S100b width-ten scan took 606 seconds with six threads, plus graph construction and a separate width-eleven scan. The S100a budget-21 scanner took 693 seconds on two threads. The runs overlapped on one machine. Times are indicative and vary with hardware. The Python-only command `python3 -I verify_splits.py` checks the scores and disconnected reduction without any C++ build.

## Review map

- [Disconnected sets](docs/disconnected.md) explains the Python reduction at budget 22 for both inputs.
- [Row graph and symmetry](docs/rows.md) covers the two main budgets, including the square case for S100b.
- [S100b filters and chain placement](docs/placement.md) and [role definitions](docs/domains.md) justify the final search.
- [S100a filters](docs/filters.md) covers the budget-21 scan.
- [S100a square geometry](docs/wide.md) and [square filters](docs/wide-filters.md) cover the supplementary search.
- [Recorded output](logs/) includes the original scanner logs, controls and graph-reader counts. The proofs and reviews here were produced during the same research session. An independent implementation or outside review would increase confidence.

## Prior work and attribution

The problem, inputs and objective come from the [project statement](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/main/problems/hp-2d-square-benchmark-100mers.json). Credit for the benchmark records goes to prior researchers, including [Lesh, Mitzenmacher and Whitesides (2003)](https://www.cs.mcgill.ca/~sue/papers/hp-model.pdf). The explicit move strings here were taken from mrcoven94's [#472](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/472) and [#564](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/564). The perimeter, marked-core, pending-mask and parity methods build on those contributions. The new work extends the block reduction, compresses row continuations and strengthens the forced-site, role and full placement checks for the next perimeter layers. Neither published witness is claimed as a new discovery.

## Open work

[Development code for the remaining S100a search](followup/README.md) is separate from the five completed scans. Its two counting implementations agree on the root total. After subtracting the smaller perimeter layer, 434,193,753,394 row paths remain before symmetry and chain checks. Only a small sample has been tested. The development code and the optional local walk experiments play no role in the main upper bounds.

The calculations and internal audits were carried out with AI assistance. External review is welcome, particularly of the necessity of the geometric filters and the coverage of the symmetry reductions.
