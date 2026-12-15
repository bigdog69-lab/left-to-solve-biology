# S100b optimality replay on one CPU

**Proposed computational proof, December 15, 2026.** The existing 50-contact walk and the exclusion of every improvement give a maximum of 50, or minimum energy −50, for this square-lattice instance. This package accelerates the [previous computation](../README.md). The mathematical claim is unchanged. External replication and project review are pending.

The local one-CPU replay took **461.485 seconds** from source, including compilation, with a 2 GiB per-process address-space limit. This is a native C++17 computation. The [standard project runner](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/main/tools/biology_run.sh) runs an isolated Python file. The native replay has no verdict from that runner. The Python-only diagnostic below reproduces graph counts and cannot establish optimality by itself.

## Reproduce the result

Use Linux on x86-64 with GCC, OpenMP, AVX-512F, BW, VL and VPOPCNTDQ, Python 3.10 or newer and Bash. The reference machine was an AMD EPYC 9V74 with GCC 14.2.0 and Python 3.12.16. Reserve about 400 MiB of temporary disk space. Retain the enclosing hp-100mers directory and run these commands there.

```sh
sha256sum -c SHA256SUMS
python3 -I s100b-fast/measure.py
```

The second command pins the process and all children to one allowed logical CPU and limits each address space to 2 GiB. It runs [fast.sh](fast.sh) in sequence and reports elapsed time, CPU time, maximum child RSS and exit status. It records elapsed time even if it exceeds 600 seconds. This is a measurement harness, with no network dependency or downloaded search tables. The timed run includes witness verification, the disconnected reduction, every compiler invocation, graph generation, graph validation, both searches and temporary directory cleanup. The integrity check and optional diagnostics are separate.

A successful replay ends with `S100b complete. Maximum 50.` and exit code zero. A valid improvement prints a walk and fails the replay. In case of any build failure, assertion or nonzero exit, inspect the log before drawing a conclusion. Hardware, compiler flags, contention and CPU frequency affect runtime. The two paired traversals were timed on different logical CPUs of the same host with overlapping execution. Each rebuilt everything in its own fresh directory. They share code and are not independent replications.

| Full replay | Wall seconds | Peak child RSS, MiB | Narrow placement calls | Square placement calls |
|---|---:|---:|---:|---:|
| [One CPU with cached graph transitions](logs/fast.txt) | 461.485 | 1,453 | 5,888,607 | 12,970 |
| [One CPU with original graph builder](logs/single.txt) | 520.297 | 758 | 5,888,607 | 12,970 |
| [Separate nine-thread traversal](logs/replay.txt) | 342.168 | 947 | 7,057,630 | 12,970 |

For the second and third variants, run `taskset -c 0 bash s100b-fast/single.sh` with an allowed logical CPU or `THREADS=9 bash s100b-fast/replay.sh`. Only the first timing harness enforces the address-space cap. The nine-thread variant uses a different narrow traversal, retaining all 18,310,655,164 canonical layouts before testing the chain. The original six-thread narrow search alone used 606 seconds and made 362,847,867 placement calls. Counts are entries to the exact placement routine, not distinct chain assignments.

## Coverage and proof map

1. [Witness and disconnected sets](../docs/disconnected.md). The Python check rescored the published walk and ruled out improvements with disconnected H plus singleton P sites. An improvement requires at least 51 contacts, so the H half-perimeter is at most 22. The shorter side of a connected box is at most 10, except for an 11 × 11 square.
2. [Row graph](../docs/rows.md) and [cached transitions](join/dag_fast.md). The width-ten graph contains 179,308,362,334 row paths. A separate reader checks the graph structure, parity counts and all multiplicities. The new builder produces the same graph bytes as the earlier builder on the reference host.
3. [Two-list traversal](join/bridge.md). Every path splits at exactly one vertex. The 2,003,441 joins contain a total of 328,912,512 prefixes and 319,673,186 suffixes. The products of their list sizes sum to the original path count. The program filters the two lists before forming individual pairs.
4. [Half-board tests](join/envelope.md). Grouping by boundary rows and exact counts bounds which cells are possible and which are mandatory across all partners. A rejection rules out that entire group. The three stages leave 74,555,363,680 pairs after removing individual halves without potential symmetry partners, 17,476,068,739 after the suffix tests and 4,092,129,310 after the prefix tests. Among those pairs, 992,064,898 pass the original narrow symmetry tests. That last count comes after new pruning. It is not expected to equal the earlier full canonical count.
5. [Square case](square.md). Equality of the two perimeter bounds forces consecutive intervals and restricts the exceptional sites to three cases. The separate one-thread program reaches 306,842,784 leaves and 219,022,527 layouts after its symmetry tests. The latter count includes ties. This search replaces the earlier relaxed width-eleven graph.
6. [Full-board tests](v2.md) and [chain placement](../docs/placement.md). Every surviving candidate still needs an injective realization of all 100 positions. Both cases use the original final placement code. No improving fold was found.

The [threaded reference](traversal.md) uses cached continuations and subtree bounds instead of the two-list strategy. Its agreement is useful for checking the new organization of the search. It shares the disconnected proof, the full-board filter, the square case and final placement with the single-CPU run.

## Additional checks

```sh
bash s100b-fast/controls.sh
```

This command also needs NumPy. The [positive controls](logs/controls.txt) check 413,016 orientations and shifts of self-avoiding walks, including an instrumented pass following the real chain positions, and 2,478,096 versions of the half-board constraints. The small-grid test covers 349,477 marked sets. These are regression tests. The linked arguments explain why the reductions preserve a possible improving walk.

To reproduce the [orientation audit](logs/orientation.txt), independently of any sequence filter, run the following from the hp-100mers directory. The 16,673,793,564 strict comparisons and 1,636,861,600 surviving ties reproduce the full canonical count of 18,310,655,164. This separates symmetry accounting from the later group exclusions.

```sh
here="$PWD/s100b-fast/join"
work=$(mktemp -d)
(
    set -e
    cd "$work"
    g++ -std=gnu++17 -O3 -march=native "$here/dag_fast.cpp" -o dag
    g++ -std=gnu++17 -O3 -march=native "$here/audit.cpp" -o audit
    ./dag 0 22
    ./audit
)
```

The [NumPy reconstruction](numpy/NOTES.md) uses no C++ or saved graphs. It reproduces the original relaxed [width-ten](logs/numpy10.txt) and [width-eleven](logs/numpy11.txt) totals. These are counts before geometry, symmetry and placement. The faster square proof does not require the second graph. The diagnostic was tested with NumPy 2.3.5, while the project currently pins 2.2.6.

See the [attribution and original submission links](../README.md#prior-work-and-attribution). All new code and internal checks were developed with OpenAI Codex. This round concerns S100b only.
