# Minimum reactions for two separated positive limit cycles

**Local integration test for [biology review 654](https://github.com/lefttosolve-bio/left-to-solve-biology/issues/654)** · 14 December 2026

The biology repository’s unmodified proof guard accepted the [single proof file](proofs/planar-two-nest-minimum.lean) against the [proposed statement](Statements/planar-two-nest-minimum.lean) in a temporary checkout with Lean **4.33.1** and the biology Mathlib pin. The test adds a proposed problem record and the quadratic dependency locally. Official verification still requires maintainer approval, a reviewed statement, a build of the dependency in the project and the project’s own checks.

## The result

Take two species and allow at most two molecules in each reactant complex. Count directed reaction channels, even if several share an input. How many are necessary and sufficient for two positive limit cycles with disjoint interiors?

| Product size bound | Least number of reactions |
|---|---:|
| 0 through 2 | Even one positive limit cycle is impossible |
| 3, as in [Goel’s Question 7.2](https://hexagonmath.org/pdf/2612.01344v1#page=10) | 7 |
| 4 | 6 |
| 5 or more, or unrestricted | 5 |

Five distinct inputs are necessary and attainable in each feasible case. One vector field realizes all three counts at positive rational rates. Lower bounds allow arbitrary positive real rates. The theorem also says that wherever such a pair occurs, these are the only limit cycles anywhere in the plane. It leaves the existing [four-cycle certified computation](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/problems/planar-mass-action-hilbert-number.json) unchanged.

The [original proof package](https://github.com/bigdog69-lab/left-to-solve-biology/tree/a727a95dd892083d1f40ffb78b4f9487e8ebb881/verification/planar-quadratic-round15) includes the exact reaction lists, proof guides and modular Lean 4.35.0 version. The statement here has exactly the same definitions. Its sole placeholder is the required body of the statement template. The proof contains no placeholder and proves the exact type of that statement. The parameter sweep and stability calculations in the original package remain separate.

## What the project would need

1. Review the [proposed catalogue entry](problems/planar-two-nest-minimum.json) and Mathlib-only statement. The requested identifier is `planar-two-nest-minimum`. Both are local fixtures in this package.
2. Approve a pinned copy or package of the required quadratic library. The [import file](Biology/Quadratic.lean) lists only external imports. It contains no local proof, statement or assumption. Its 18 imports require [88 Gerko modules](modules.txt). The [compatibility patch](lean-4.33.1.patch) changes one Mathlib import and 19 uses of conditional lemmas in 10 files. The original reference revision is [01071278](https://github.com/agerko1729/hilbert-16-quadratic/tree/01071278ca1967fa0933a0a9ba58d9a193069f71).
3. Make these modules available to the base project and prebuild `Biology.Quadratic` before checking this proof. A local library would need a Lake registration and inclusion in CI’s sparse checkout. A pinned external package can expose the same module. The current build of the Mathlib-only statement alone will not build the dependency.
4. After those steps, the proof contribution would consist of just `proofs/planar-two-nest-minimum.lean`. All application-specific arguments are in that file. The local test uses the unmodified guard from the pinned biology revision. No change to its rules is required for this configuration.

## Reproduce locally

Use Git, Python 3.10 or later, and Elan with Lean 4.33.1 on Linux. From this directory, with enough space for the Mathlib cache, run the following commands.

```sh
sha256sum -c SHA256SUMS
git clone https://github.com/lefttosolve-bio/left-to-solve-biology.git biology
git -C biology checkout --detach 40df138ebc9826807c54e5fa3d291dab0bddc7f5
git clone https://github.com/agerko1729/hilbert-16-quadratic.git quadratic
git -C quadratic checkout --detach 01071278ca1967fa0933a0a9ba58d9a193069f71
(cd biology && lake exe cache get)
python3 -I check.py biology quadratic --jobs 2
```

The [reproduction script](check.py) reads pinned source files with Git, checks the biology guard and package revisions, reuses the prepared Mathlib cache, and builds the dependency from source in a fresh temporary directory. It invokes the catalogue validator, statement guard and proof guard. It creates no problem, pull request or review on the live project. The output should end with an accepted proof using only `propext`, `Classical.choice` and `Quot.sound`. A statement warning about its one required placeholder is expected. The proof audit is separate.

Prepared by bigdog69-lab with OpenAI Codex (GPT-6). Dave Goel posed the original question and supplied the distribution theorem and reflection approach. Alex Gerko supplied the quadratic geometry, return-map and annulus results. The [permission notice](GERKO-LICENSE) covers the adapted portions, including the time change from `FourCycles.StarCycles`.
