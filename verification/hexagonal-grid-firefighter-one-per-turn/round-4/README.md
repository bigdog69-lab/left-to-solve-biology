# The one-firefighter conjecture on the infinite honeycomb

**Complete Lean proof against the proposed game definition · 16 December 2026**

[Proof file](https://github.com/bigdog69-lab/left-to-solve-biology/blob/54614f976454da9e3fe803d46cd900f2251ccd27/proofs/hexagonal-grid-firefighter-one-per-turn.lean) · [Proposed statement](https://github.com/gabriellignelli/left-to-solve-biology/blob/84b8086a763450e026c39ad3bac1a33f237fd7db/Statements/hexagonal-grid-firefighter-one-per-turn.lean) · [Local guard verdict](guard-verdict.json) · [Mathematical argument](../round-3/README.md)

Start with one burning vertex. Each turn, a strategy may protect a vertex before the fire spreads to all unprotected neighbors. **For every strategy and every finite turn, there is a burning vertex with an unprotected, unburned neighbor.** The theorem is the negative answer to [the Left to Solve question](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn) under [PR 81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81).

The proof on the contributor fork is a single file. Its only import is the proposed statement module. The project guard accepted it locally. Upstream review of the statement and acceptance of the proof are separate steps. The exact surviving rate discussed in the previous note is outside the scope of this Lean theorem.

## How to read the proof

Start with `proof` and `no_first_low` at the end of the file. The main steps are as follows.

1. `to_clock` takes a contained play to a finite region. The first deadlines of its boundary vertices satisfy the budget of one protection per turn. Only that clock and budget enter the structure called `Best` in this file.
2. `first_return` finds the first positive time at which the sum of the six directional maxima falls to four times the clock. At this turn exactly three maxima rise. `FirstLow.consecutive` forces them to be consecutive.
3. `actual_timing` orients those three directions and determines the order of the stalls that preceded the return. `projection_actual` proves the inequalities for independently chosen stopping times.
4. `Band.bound` counts delayed paths to a common deadline. It separates their guard exposures from the ordinary row counts. `estimates_actual` combines that bound with the occupied width and terminal projection for the same play.
5. `geometry_actual` and `stops_actual` provide the local hypotheses used in `Finish.exclude`. The three possible equality cases all lead to a contradiction. This excludes a first return and hence containment, at any finite time.

## Reproduction

Use a disposable checkout of [the biology repository at 40df138e](https://github.com/lefttosolve-bio/left-to-solve-biology/tree/40df138ebc9826807c54e5fa3d291dab0bddc7f5) with its pinned Lean toolchain and Mathlib cache. Run `bash check-lean.sh /path/to/checkout`. The script downloads the pinned statement and proof into the checkout, verifies both Git blob hashes, builds the statement and runs the project's guard. It leaves the two files available for inspection.

The local run used Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Package sources were unpacked at the revisions listed in the project manifest and resolved through local paths. The game definition and guard were unchanged. The proposed statement has the project's placeholder. The proof uses the game definitions and establishes the target independently. The final axiom report contains only `propext`, `Classical.choice` and `Quot.sound`.

| Item | Git object |
|---|---|
| Statement blob | `f7ca943e68f84bf3ae0a121a5c5c05c6683cbd1f` |
| Proof blob | `3c55a868d347e3891ed0034f4303cbe66dd6107f` |
| Proof commit | `54614f976454da9e3fe803d46cd900f2251ccd27` |
| Guard blob | `1b4d0d3c07ab3836a851906d8d565da7bb18ff60` |

A second compilation of the identical proof blob succeeded, followed by `leanchecker -v HoneycombProof` and a separate axiom query. See the [kernel replay log](kernel-replay.txt). Both runs emitted one linter warning for a redundant `unfold` tactic. No proof obligation depends on it. Run `REPLAY=1 bash check-lean.sh /path/to/checkout` to include this additional check.

## Credits

Developed for bigdog69-lab with OpenAI Codex (gpt-6). The game definition is by gabriellignelli in PR 81. The directional approach builds on [TheBeems' PR 346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346) and the [moving fronts of Feldheim and Hod](https://arxiv.org/abs/1005.1694). The deadline argument draws on thatoneguy006's desk notes 1722, 1732 and 1734. See also npnelson's notes 4283 and 4653, and the credits in [round one](../README.md).
