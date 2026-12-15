# S100b in under ten minutes with Python and NumPy

**The complete search found that the S100b maximum is 50 nonconsecutive H–H contacts, giving a minimum energy of −50 in the two-dimensional square-lattice HP model.** Two local replays finished under the 600-second limit. The [mathematical argument](candidate/README.md) and [single-file search](candidate/run.py) cover the 50-contact walk and the exclusion of all better walks. This result applies to S100b alone. The [problem](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/problems/hp-2d-square-benchmark-100mers.json) permits a matching optimality result for any one of the listed sequences.

## Timings and review status

| One logical CPU, Linux on AMD EPYC 9V74 | Wall time | Peak resident memory | Time left |
|---|---:|---:|---:|
| [Previous perimeter search](../s100b-perimeter/validation/timing.txt) | 827.677 s | 979.6 MiB | 227.677 s over |
| [Optimized search](validation/timing.txt) | 458.595 s | 975.3 MiB | 141.405 s |
| [Project runner in local unshare mode](validation/runner.txt) | 510.750 s | 976.2 MiB | 89.250 s |

The first optimized run used **44.6% less wall time** than the previous run. The [full output](validation/output.txt) records all 116 narrow search groups and ends with the exact interval [50, 50]. The second replay used the [unaltered project runner](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/tools/biology_run.sh) with its default 600-second timeout. The table includes the runner and claim comparison in that row. Each replay ran the same program from scratch with one logical CPU and a 2 GiB address-space limit. A separate comparison of old and new filters ran on a different CPU during part of the second replay. Neither replay reads the comparison results or any external tables.

The [file check](validation/format.txt) passed. The [claim checker](validation/claim.txt) confirmed exact agreement with [claim.json](candidate/claim.json), measured in contacts. The program exited successfully. The runner returned status 3 because the problem has no machine-readable target. A maintainer must judge whether the evidence establishes optimality. These are local results under Python 3.12.16 and NumPy 2.3.5. The upstream Docker image pins NumPy 2.2.6 and has its own memory limit. A subsequent [GitHub Actions replay on the fork](validation/docker.txt) used the project’s Docker workflow on the exact head and base commits of [upstream PR #921](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/921). It exited 0 after **489 seconds**. The checker confirmed [50, 50] and requested review. The upstream project still has to review the submission.

The [submission commit](https://github.com/bigdog69-lab/left-to-solve-biology/commit/78bfd307208e6724fb2fec17ac700a9736ba08ca) adds only the three required evidence files to the upstream base. The control scripts and timing logs live here on the research branch.

## What changed

A layout is a proposed set of H sites. For S100b, 39 pairs of consecutive H are forced by the input. The walk has 89 adjacent H pairs, so it attains 50 contacts. The [separate count](validation/witness.txt) checks that the program uses the sequence in the upstream statement and that the walk visits 100 distinct sites.

For an improvement, at least 51 contacts would force the H set to have half-perimeter at most 22. The search considers disconnected marked sets, the 11 × 11 square and all narrower cases. On narrow boards it cuts the layout into halves. It rules out a half earlier if there are too few sites available for mandatory roles. It also computes each half's packed score once and uses a lookup table for the dimensions and reflection test. Both versions represent **29,174,466,991** candidate pairs before the additional checks.

The new full-layout test counts obligations from disjoint groups of sites together. When a bound is tight, it restricts where the chain may go. Grouping the layouts by height also reduces the amount of empty space processed. The [argument](candidate/README.md) gives the counting inequalities, the projection for long P stretches and the conditions for keeping or discarding each layout. The final search still has to fit the entire 100-site chain.

| Case | Layout occurrences tested | Passing preliminary checks | Exact placement calls | Improvements |
|---|---:|---:|---:|---:|
| Disconnected | 288 from 54 summaries | 0 | 0 | 0 |
| 11 × 11 | 219,022,527 | 654,722 | 22 | 0 |
| Width at most 10 | 349,256,383 | 51,289,970 | 108,371 | 0 |

Counts include repeated images when a symmetry comparison ties. On narrow boards the preliminary checks now pass 50.7% fewer layouts than the previous 104,003,922. A successful placement would abort the exclusion and report the counterexample.

## Checks on the optimizations

A [direct comparison](validation/compare.txt) used the earlier implementation to reconstruct the effect of the new early rejection tests. Across all 116 groups, both scoring functions evaluated the same 79,786,440 half occurrences. The optimized tests accepted a subset of the previous selection and agreed on all ten charges for every retained occurrence. Using the previous pairing and geometry code, the excluded halves account for 284 fewer passing pairs and 162 fewer assembled narrow layouts. The previous exact placement routine found no valid walk on any of those 162 layouts. This comparison isolates the early tests. Later filters have their own arguments and controls.

The [regression log](validation/controls.txt) records the additional checks.

- The half scores retained valid walks in 396,138 split tests. All 2,420,000 orientation classes agreed with direct dimension and reflection calculations.
- The packed comparisons matched direct arithmetic on 629,268 pair occurrences with and without the extra reflection field. The assembly checks covered 10,000 windows.
- A separate calculation over 3,686,400 small pairs reproduced the 10,488 assembled layouts with multiplicity using neutral scores. This checks how the algorithm combines the halves and handles ties.
- The placement checks covered 32 walks, six impossible boards and input validation. The domain checks used 6,508 different layouts across three projection heights, including cases with P far outside the H box. Both filters retained 3,996 layouts constructed from independent paths through rectangular patches.

## Reproduction

From this directory with Python 3.12, NumPy and assertions enabled, the first command runs the candidate on its own. The two additional checks use the adjacent s100b-python and s100b-perimeter directories in this research tree.

```sh
python3 -I candidate/run.py
python3 -I validation/controls.py
python3 -I validation/compare.py
```

To reproduce the project's local check, start in the root of the [submission checkout](https://github.com/bigdog69-lab/left-to-solve-biology/tree/78bfd307208e6724fb2fec17ac700a9736ba08ca) and set RESEARCH to the absolute path of this s100b-optimized directory in a separate research checkout. Choose one CPU available to the process. The unshare option cuts network access but permits access to local files. Use it only for code you have reviewed.

```sh
problem=hp-2d-square-benchmark-100mers
entry=evidence/$problem/bigdog69-lab-1
python3 -I tools/biology_evidence_check.py --author bigdog69-lab --problem "$problem" "$entry"/*
python3 -I "$RESEARCH/validation/witness.py" "problems/$problem.json"
(
  ulimit -v 2097152
  unset BIOLOGY_TIMEOUT PHYSICS_TIMEOUT
  export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 BIOLOGY_SANDBOX=unshare
  taskset -c 3 python3 -I -u "$RESEARCH/validation/runner.py" "$entry" "problems/$problem.json"
)
```

For the standard Docker check on a Docker host, use `bash tools/biology_run.sh "$entry" "problems/$problem.json"` with the default sandbox. The [benchmark harness](validation/benchmark.py) measures the direct run and writes output.txt in the current directory. Run it in a scratch directory on one logical CPU to keep the archived log intact.

Credit for the walk and earlier bounds goes to the authors and contributors cited in the [candidate notes](candidate/README.md). The optimizations and validation were developed with OpenAI Codex.
