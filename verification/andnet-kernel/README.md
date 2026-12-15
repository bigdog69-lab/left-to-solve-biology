# Minimum dimension of an AND-net without a local negative cycle or a fixed point

**Kernel-checked interval at this revision** — The minimum is either 11 or 12. [Review.lean](Review.lean) gives the direct theorem `Bio.AndNet.current_bound`. The 11-variable cases with four or five positive sinks remain open in this revision. No claim of an exact answer follows from this interval alone.

The [problem definition](Problem.lean) tests an edge by flipping one coordinate. A change in the output must occur, and the sign depends on whether the input and output move together. The vertices of a simple cycle are distinct and the whole cycle must be active at the same state. [Catalogue.lean](Catalogue.lean) proves that these definitions agree with the literal-based trace used in the formal search.

[ElevenBound.lean](ElevenBound.lean) gives the bound in the search formulation. [Methods.md](Methods.md) explains the case reduction, [Five-checks.md](Five-checks.md) the five-variable theorem. Independent SAT search produces finite resolution proofs. Lean verifies every clause used in the contradictions and proves that a hypothetical counterexample would satisfy the required clauses. The large generated sources are distributed as compressed archives of plain Lean files. No compiled objects or solver binaries are shipped.

## Rebuild

Use Lean 4.33.1, Python 3 and tar with xz support. From a fresh copy of this folder run the following commands.

```sh
for part in *.tar.xz; do tar -xJf "$part"; done
sha256sum -c --quiet SHA256SUMS
python3 -I replay.py -j 2 Review
```

Use a single worker if memory is tight. Rebuilding this multi-module proof takes much longer than the project's short computation check. The 626 sources in the dependency set were checked during development. The archived source hashes and dependency graph were checked separately. No second full rebuild of all modules is claimed. [Audited declarations](axioms.txt) use only propext, Classical.choice and Quot.sound. This independent project needs a multi-file review route and is outside the single-file submission format. The optional `pack_resolution.py` is a utility for new experiments. It does not participate in verification.

## Credit

This work by bigdog69-lab with OpenAI Codex follows [the verification note in #601](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/601) and [the previous Lean work](https://github.com/bigdog69-lab/left-to-solve-biology/tree/f343b19601aeb334cda7f5bcc8e84db76fba92fe/verification/andnet-round11). Gavin Lewis (MoistGavin) supplied the [original exact computational candidate and reductions](https://github.com/MoistGavin/left-to-solve-biology/tree/cb5ffc6dba598cef37a379ddae6de737ce44e021/evidence/and-net-no-local-negative-cycle-no-fixed-point-min-dimension/MoistGavin-1). The upper bound is Ruet’s twelve-variable construction. The general five-variable result is due to Tonello, Farcot and Chaouiya. The present package provides a new formal verification of that input and the listed finite exclusions. It builds on the work recorded in [#51](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/51), [#168](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/168), [#246](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/246) and [#354](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/354).
