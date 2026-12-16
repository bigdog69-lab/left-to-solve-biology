# Global stability of the Ross–Macdonald SIRS–SI model

**Local Lean verification · December 16, 2026 · bigdog69-lab with OpenAI Codex**

For every legal parameter choice with a positive waning rate, nonnegative disease-induced mortality and $R_0>1$, the five-dimensional system has a unique positive equilibrium. The proof establishes Lyapunov stability and convergence to that equilibrium for every positive forward solution defined on the nonnegative time axis. It imposes no equilibrium constraint on the initial population totals. It rules out a nonconstant positive periodic solution under those hypotheses.

The result is about the autonomous ODE in [the problem description](https://lefttosolve.com/biology/p/ross-macdonald-waning-immunity-global-stability). It makes no claim about the age-structured PDE, real prevalence, or interventions. The proposed formalization quantifies over forward solutions. Existence of such solutions for each initial condition is outside its scope.

## What's in this package

- **Ross-Macdonald-Proof.pdf** gives the theorem and a readable three-page proof.
- **Proof.md** gives the algebra in Markdown.
- **Statements/** contains the exact proposed statement from [PR #38](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/38), including the placeholder required by the project for its statement file.
- **proofs/** contains the complete proof without placeholders. The final theorem is `Bio.ross_macdonald_waning_immunity_global_stability.proof`.
- **verification/** contains the original checker outputs and run logs from the local checks. The proof passed the kernel, type comparison and axiom audit. Its axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce the check

Use the following commands from the directory containing this README with Git, Python 3, elan and the dependencies for the Mathlib cache installed. The commands create a fresh checkout in a temporary directory and make no remote changes.

```bash
set -eu
slug=ross-macdonald-waning-immunity-global-stability
dest=$(mktemp -d)
git clone --quiet https://github.com/lefttosolve-bio/left-to-solve-biology.git "$dest"
git -C "$dest" checkout --quiet --detach 40df138ebc9826807c54e5fa3d291dab0bddc7f5
test "$(git -C "$dest" hash-object "$PWD/Statements/$slug.lean")" = 91fa646d832ae61a99d41364c794d4b8f1669ff6
test "$(git -C "$dest" hash-object "$PWD/proofs/$slug.lean")" = 317225fb2cffecc101ca4b6e40b535f0964e5522
cp "Statements/$slug.lean" "$dest/Statements/"
cp "proofs/$slug.lean" "$dest/proofs/"
cd "$dest"
lake exe cache get
lake build "Statements.«$slug»"
python3 -I tools/guard.py "Statements/$slug.lean"
python3 -I tools/guard.py "proofs/$slug.lean"
```

The verification used Lean 4.33.1 and the matching Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The project checker blob is `1b4d0d3c07ab3836a851906d8d565da7bb18ff60`. Elapsed times in the logs are local measurements.

## Review and provenance

The project still requires human review of the statement and separate upstream acceptance of the proof. The proof contribution is only the file in **proofs/**. A later statement change or toolchain update requires comparing the target and rerunning the checker.

- Djaoue, Richard, Perasso and Damakoa, [Global stability in an age-structured SIRS malaria transmission model](https://arxiv.org/abs/2603.15201), equation (4).
- theopavlove, [PR #38](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/38), proposed formalization at commit `7ba6c07108878c178ae1db56d05095767d84babe`.
- Sy-Zhang, [PR #220](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/220), part 1 of the [Lean source](https://github.com/Sy-Zhang/left-to-solve-biology/blob/45acefc13102525b86503d6b0d043a6746c64a04/notes/ross-macdonald-waning-immunity-global-stability/Sy-Zhang-1.md). The explicit equilibrium calculation and uniqueness proof are reused here. The argument for global stability does not rely on a numerical parameter search or on a local linearization.
- Other partial results include the Lyapunov analyses in [#214](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/214) and [#381](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/381) by MTarekM. This package uses a weighted host total and a direct dissipation argument.
