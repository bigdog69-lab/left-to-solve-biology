# The minimum AND-net dimension is 12

The theorem [Bio.AndNet.exact_minimum](Exact.lean) proves that an AND-net without a fixed point or a local negative cycle exists in dimension 12 and every such network has dimension at least 12. The proof does not assume a SAT solver is correct or invoke an unproved finite subcase. The formalization uses Lean 4.33.1 without Mathlib. This is an independent proof package for review by Left to Solve.

## What to inspect

1. [Problem.lean](Problem.lean) defines the catalogue question. An arc exists when toggling an input changes an output. Its sign says whether the changes have the same direction. Every arc in a local cycle must occur at the same state. The source list has no repeats and may have length one, so self-loops count.
2. [Catalogue.lean](Catalogue.lean) proves that the sign and cycle definitions agree with the literal-based formulation used in the search. [Exact.lean](Exact.lean) converts the conclusion back to the direct formulation. These sources share definitions with the proposed statement and do not import its placeholder.
3. [Methods.md](Methods.md) describes the reduction to six cases. [Five-checks.md](Five-checks.md) explains the separate proof for arbitrary Boolean networks on at most five variables. [Resolution-checks.md](Resolution-checks.md) gives the sizes and verification rules for all six AND-net refutations.
4. [Review.lean](Review.lean) first bounds the minimum between 11 and 12. [Last.lean](Last.lean) excludes the four-sink case at 11. [Twelve.lean](Twelve.lean) excludes the final case, 11 vertices with five positive sinks, using [the implication from a network](ElevenFiveLifting.lean) and [the contradiction](ElevenFiveAll.lean). The upper bound comes from Ruet’s explicit network.

The six graph cases use 57,781,703 binary resolution steps. The five-variable theorem uses another 1,382,621. Lean checks both the initial clauses and the derivations. The external search only selected certificates. [SparseMask.lean](SparseMask.lean) abbreviates sparse numerals by emitting natural number literals. Correctness of the proof does not depend on trusting a mask decoder or a native decision procedure.

## Rebuild from source

Use the supplied Lean toolchain pin, Python 3, tar and xz. Start from a fresh copy of this directory. The archives hold generated Lean modules for the earlier cases. The final case is supplied as direct Lean source. Unpack the archives into this directory once.

```sh
for part in *.tar.xz; do tar -xJf "$part"; done
sha256sum -c --quiet SHA256SUMS
MIMALLOC_PURGE_DELAY=0 python3 -I replay.py -j 2 Exact
```

The allocator setting reduces memory use on compatible systems. Use a single worker if memory is tight. Allow several gigabytes of free space and time for a large build. A SAT solver, precompiled proof objects and network access are unnecessary once Lean is installed. For a shorter check of the definitions use `python3 -I replay.py Problem`. For the prior interval theorem use `python3 -I replay.py Review`.

[replay.py](replay.py) checks the source hashes and compiles each dependency into a fresh directory. For the full target it checks the axiom reports of both final declarations. The [recorded audits](axioms.txt) use only propositional extensionality, classical choice and quotient soundness. The optional packing utility does not participate in verification.

All 3,189 modules compiled during development. The dependency graph and source hashes were checked separately. There has been no second full clean build. This proof exceeds the project's single-file size and import limits and uses a numeral elaborator. It needs a multi-file review route. The local project guard check applies only to the proposed statement.

## Credit

This work by bigdog69-lab with OpenAI Codex follows [the verification note in #601](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/601) and [the previous Lean work](https://github.com/bigdog69-lab/left-to-solve-biology/tree/f343b19601aeb334cda7f5bcc8e84db76fba92fe/verification/andnet-round11). Gavin Lewis (MoistGavin) supplied the [original exact computational candidate and reductions](https://github.com/MoistGavin/left-to-solve-biology/tree/cb5ffc6dba598cef37a379ddae6de737ce44e021/evidence/and-net-no-local-negative-cycle-no-fixed-point-min-dimension/MoistGavin-1). The upper bound is Ruet’s twelve-variable construction. The general five-variable result is due to Tonello, Farcot and Chaouiya. The present package provides a new formal verification of that input and the listed finite exclusions. It builds on the work recorded in [#51](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/51), [#168](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/168), [#246](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/246) and [#354](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/354).
