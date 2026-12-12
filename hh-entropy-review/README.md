# Positive entropy in the Hodgkin–Huxley equations

**Request for statement review and independent verification** · [Biology PR #304](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/304) · [Current problem](https://lefttosolve.com/biology/p/hodgkin-huxley-fold-of-cycles)

The Round 12 result addresses the chaos stretch goal. Could the maintainers register this as a separate Lean problem, review the proposed statement, and advise how an independent verifier can check the multi-file proof? The existing certified-computation contract concerns the fold of cycles near 6.26. We make no claim on that fold.

At constant current density 7.8575827403 µA/cm², and throughout some neighborhood of that current, the 1952 equations have a compact invariant set on which every positive-time map has positive topological entropy. The lower bound for a sampling step of τ milliseconds is (τ/16) ln(1.097561494232327) nats. The current radius is existential and does not cover exactly 7.86. No attraction or typicality claim is made.

## Where to start

1. [Proposed statement](proposed/Statements/hodgkin-huxley-positive-entropy.lean) spells out the equations, quantifiers and entropy convention. The proposed ID is provisional. Its one `sorry` belongs to the statement template required by the project. The definitions are byte-identical to the [actual statement file](proof/StatementTwelve.lean), which has only Mathlib imports.
2. [Proof entry point](proof/RoundTwelve.lean) proves `HH12.positive_entropy : HH12.RobustPositiveEntropy` without hypotheses. The proof uses the actual statement file and never imports the template. The last ten crossings complete a 27-edge graph. See [the mathematical argument](Proof.md) for the physical-time comparison, finite rate, and return-map shift factor.
3. [Compiler and axiom reports](logs/build.log) and [Round 12 kernel replay](logs/kernel.log) record local checks. We checked 950 inherited modules in preceding rounds and compiled and replayed 847 additions in Round 12. The final theorem reports only `propext`, `Classical.choice` and `Quot.sound`. These author-side records await independent review.

## Rebuild from source

The [eight pinned source notes](notes) hold the input data, Lean sources and generators. A single checkout suffices. No precompiled project modules or external downloads of the notes are needed. Inspect the sources and use an isolated environment. The script checks hashes, unpacks the inputs and compares the displayed Lean files with the exact ones used in the proof. Use a new output directory for each command.

In this directory, using Python 3.12, the following checks reconstruction and the arithmetic audit without invoking Lean.

```sh
python3 -I verify.py /absolute/new/source-check --stage-only --audit
```

For a full check, use Lean 4.33.1 and a **built** Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474`. The imports include `Mathlib.Dynamics.TopologicalEntropy.Semiconj`. From that Mathlib checkout, with REVIEW set to the absolute path of this directory, run

```sh
lake env python3 -I "$REVIEW/verify.py" /absolute/new/full-check --audit > replay.log 2>&1
```

This requests compilation of all 1,797 regenerated modules with warnings as errors and `leanchecker -v` replay of every module, including earlier rounds. Successful output ends with `PASS full build and kernel replay`. Check the exit code, search the log for `HH12.positive_entropy` and inspect its type and axiom list. The arithmetic check must reproduce [this log](logs/audit12.log). Allow roughly 10 GB just for generated Lean objects, in addition to Lean and Mathlib. This is a substantial computation. Compilation defaults to two workers via `JOBS`.

## Questions for reviewers

* Does the proposed statement faithfully capture the chaos stretch goal for the specified 1952 equations, including the voltage convention, removable singularities, current, and time units?
* Can a verifier who did not author the proof reproduce the result from source and report the commit, toolchain, verdict and axiom list on [PR #304](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/304)?
* Would the maintainers support a dedicated audited dependency build for this result, or prefer another route? The normal single-file guard does not load these dependencies. Any approved integration should import the reviewed statement exactly once, check the proof against its exact type, and retain the full axiom audit.

The review branch is a source distribution. It makes no change to the upstream checker or problem catalogue. The chart inputs include work by Chase Hendrick. See [NOTICE](NOTICE.txt).
