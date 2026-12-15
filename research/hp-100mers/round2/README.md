# S100a at 49 contacts

**Proposed computational proof · December 15, 2026 · external review pending**

The published self-avoiding walk scores 48. The [previous replay](https://github.com/bigdog69-lab/left-to-solve-biology/tree/6b357c84ab9e6332191e721012f7617523ded9f7/research/hp-100mers) excluded 50 or more and part of the 49-contact case. The new enumeration found no valid fold in the last remaining case. Taken together these computations give a maximum of **48 contacts** and minimum energy **−48** for the stated S100a square-lattice problem. The witness and earlier techniques are credited in the [package overview](../README.md).

## Exhaustive case split

1. There are 55 H sites and 39 consecutive HH bonds. The H half-perimeter p equals 110 minus all HH lattice edges, hence p = 71 − C. An improvement over 48 requires p ≤ 22.
2. Mark the nine singleton P residues flanked by H as Q. The [disconnected-case check](../docs/disconnected.md) excludes an improvement with disconnected H ∪ Q. The [earlier width-ten scan](../logs/runA) excludes p ≤ 21. Both arguments are still needed.
3. A connected H ∪ Q has the same bounding box as H. Adding Q cannot increase p, since each has at least two H neighbors. Every row and column of the box contributes at least one run to its half-perimeter. Thus the shorter side w and longer side h satisfy w + h ≤ 22. The case w = 11 forces an 11 × 11 box. The earlier scans cover [one phase](../logs/AW4p) and [the other](../logs/AW4q).
4. What remains is p = 22 with w ≤ 10. The new scanner checks this entire case, including both admissible checkerboard placements through shifts or reflections. At the final stage all 100 indices must fit, including all ordinary P runs.

## Recorded coverage

| Quantity | Result |
|---|---:|
| Graph paths at p ≤ 22 | 446,006,231,418 |
| Previously covered paths at p ≤ 21 | 11,812,478,024 |
| Difference at p = 22 | 434,193,753,394 |
| Initial canonical counter | 94,986,668,712 |
| Calls to the final placement routine | 9,527,045 |
| Successful placements | 0 |
| Completed prefix jobs | 2,797,363 of 2,797,363 |

The graph counts relaxed row sequences, including translated, reflected and infeasible layouts. The canonical counter is taken before the tighter square symmetry and perimeter checks. Neither count measures distinct self-avoiding walks. The 14 [run logs](logs/) use zero-based ranges with the final endpoint excluded. All use the same graph and scanner. The [coverage checker](audit_shards.cpp) reconstructs job sizes and permutation from the graph, checks every completed interval against its expected path sum and requires disjoint contiguous coverage. [Audit output](logs/audit.txt) records the result. The totals include entire subtrees skipped by proven necessary tests. See the proof notes for why those exclusions are valid.

The earlier pilot, the neighborhood search and trial runs of other filters contribute **no** paths to this accounting. The recorded run uses GCC 14.2.0, C++17, OpenMP and nine threads. Scanner elapsed times sum to 1,970.2 seconds (32.8 minutes) plus graph construction, which took about 172 CPU seconds. This exceeds the standard one-CPU, ten-minute Python runner. There is no claim of a Lean check or project acceptance.

## Reproduction

Run these commands from the parent `research/hp-100mers` directory on Linux with the AVX-512 features listed in the [overview](../README.md). Keep assertions enabled. Use Python 3.10 or newer, Bash, gzip and a native GCC toolchain. The programs build the graph themselves in temporary space. No network or precomputed graph download is required.

```bash
sha256sum -c SHA256SUMS
THREADS=9 bash round2/replay.sh full
```

The full command repeats the earlier p ≤ 21 and square cases, rechecks the witness and disconnected cases, runs the controls and then runs the new width-ten case. The following shorter modes isolate different parts.

| Command | Scope |
|---|---|
| `bash round2/replay.sh quick` | Checks scores, disconnected cases and positive controls. |
| `bash round2/replay.sh audit` | Rebuilds and reads the graph and checks the recorded job ranges. It does not run the placement search. |
| `THREADS=9 bash round2/replay.sh scan` | Rebuilds and scans the new width-ten layer and audits the fresh logs. |

For the archived-log audit use the original toolchain and graph layout. The SHA-256 of the recorded graph is `e074fbc433adaf621f0cc2ecff660a70a0a18c0b5bda761d08a8b9a3c9f4c19b`. A different standard library can change tie order in the graph. A fresh exhaustive run checks its own intervals against the graph it generated. The [graph reader](../tests/validate_graph.cpp) checks all arcs, depth, color and population invariants, and path counts with 128-bit sums.

## Source and checks

* [Row graph and general chain checks](narrow.md) covers [narrow.cpp](../followup/narrow.cpp), [exactA.h](../followup/exactA.h) and the final [placement routine](../ref/extra/v6.h).
* [Cached traversal and square symmetry](cache.md) explains the extra reductions in [fast.cpp](fast.cpp). The maximum depth observed by the reader is 17. A nonterminal prefix has at most 16 rows, so copying five cache slots fits the 24-entry row buffer. Only the actual suffix length contributes to the board.
* [Chain filter](sweep.md) covers [extend.h](extend.h) and [basics.h](basics.h). The filter uses both colors to process pairs of indices 47 apart. Layouts taller than 14 rows bypass this filter and still receive the earlier general tests.
* [Role verification](check_roles.py) derives the sequence roles and checks 282 indexed entries in three tables. [Controls](controls.cpp) recomputes walk validity and checks preservation of known placements. [Instrumentation](preserve.py) tests a disposable copy of the filter, first with relaxed domains and then with the actual Q set fixed. It verifies preservation of all projected positions 7 through 100 before propagation and after each of four rounds. This gives 1,472,240 checks over 147,224 active orientations and shifts from 22,788 input walks. These tests complement the necessity arguments. The exclusion rests on the exhaustive search.

This work used OpenAI Codex for implementation and internal review. Independent replication is requested.
