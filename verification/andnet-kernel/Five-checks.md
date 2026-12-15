# Every Boolean network on at most five coordinates

The Lean theorem `Five.small5 : Retained.SmallCases` settles the five-coordinate premise used in the reduction of AND-net counterexamples. It covers arbitrary Boolean update functions, including constant functions and functions depending on their own coordinate. It does not require an asynchronous trajectory or an externally supplied theorem.

## Rebuilding

Use Lean 4.33.1 and Python 3 for orchestration. The only Lean dependency outside this source package is the Lean distribution. The checked-in proof terms already contain the finite certificates. No SAT solver, network access, prior build cache or generated theorem source is needed for replay.

```
python3 -I replay.py -j 2 Small
```

This builds all the imported modules from source in a fresh directory. To keep the objects, specify a new directory with `--output`. Only add workers if memory permits. In the large branches, each process can use about 1.7 GB. The same script accepts other top-level module names from this package.

## Why the representation works

Take the coordinates of a putative counterexample and inject them into five positions. Pad unused positions with zeros. A state is addressed by a natural number x whose low five bits represent the changes from a chosen initial state. The table entry t(x,i) records whether coordinate i disagrees with its update. There are only 160 relevant binary choices.

For every state at least one entry must be active. If coordinate i is active then it must be inactive after flipping i, since a negative self-loop is forbidden. For distinct i and j, a change in t(x,j) when i flips gives a local arc i to j. On sheets oriented by the bits of x, the destination changes sheet exactly when j is active. This last sign conversion is proved in `Five.arc` and lifted to a walk in `Five.chainWalk`. A closed chain containing an odd number of active destinations contradicts the hypothesis.

There are two cases.

1. If any state has exactly one active coordinate, centre the address at that state and rename the active coordinate 0. At the neighbouring state with address 1, coordinate 0 must be stable, and some other coordinate must be active. Rename one such coordinate 1. The theorem `Five.finish` proves this normalization using two transpositions and a change of origin.
2. If every state has at least two active coordinates, then for every choice of a coordinate to omit there is a different active one.

These cases cover all maps lacking a fixed point. The cycle rule uses only necessary conditions. A full characterization of realizable tables is unnecessary.

## What the kernel checks

A clause is a natural number. Its bit at position 2(5x+i)+b represents the literal t(x,i)=b. `Five.Yes` means that one of these literals is satisfied. `Five.seedOK` proves validity of all permitted initial constraints, including signed-cycle clauses encoded by paths. A malformed cycle encoding falls back to an always valid moving-state clause. `Five.res` proves a sound binary resolution rule, and `Five.close` proves that the empty mask is impossible.

Every derived mask is checked against its resolution history in `Kernel.lean`. The interpreter permits references only to earlier rows. An out-of-range reference redirects to the proved initial row. `Five.checkpoint` proves that each successful comparison extends the valid prefix. The proofs are combined by `Five.fuse`. The last checked mask is zero. These facts prove a contradiction in each branch. No correctness of the search program is assumed.

| Branch | Seed instructions | Binary resolutions | Proof modules |
|---|---:|---:|---:|
| A uniquely active coordinate exists | 6,443 | 1,336,237 | 59 |
| Every state has multiple active coordinates | 941 | 46,384 | 3 |

The dense numeric data in `Dsym`, `Dmin2`, `Tsym*` and `Tmin2*` encode clause masks and the particular resolution steps. Lean checks the computations using `decide +kernel`. The two contradictions are in `Csym` and `Cmin2`. The conclusion is in `Small`.

The same method is generalized in `Resolution.lean` for finite graph constraints. Its abstract theorem assumes that an assignment satisfies every seed. The separate graph lemmas are needed to connect those seeds to a supposed graph. A resolution certificate alone makes no claim about which graphs arise from AND-nets.

## Provenance

The statement `Retained.SmallCases` comes from the prior retained-coordinate proof in `Reduction.lean`. The small-dimensional result is attributed there to Tonello, Farcot and Chaouiya (2018). This formalization gives a fresh finite proof. CaDiCaL 2.1.2 supplied untrusted search traces which were reduced to the binary resolutions in this package. The Lean kernel validates the resulting terms without calling CaDiCaL.
