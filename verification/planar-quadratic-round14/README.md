# Goel’s Question 7.2 requires exactly seven reactions

**Seven is the minimum** for two positive limit cycles with disjoint interiors in a two-species mass-action system with at most two molecules per reactant complex and three per product complex. The lower bound allows arbitrary positive real rates. A seven-reaction system with positive rational rates attains the bound and has exactly two limit cycles in the whole plane.

[Dave Goel, Open Question 7.2, p. 10](https://hexagonmath.org/pdf/2612.01344v1#page=10) gave the range five to eight. The number of reactions counts directed channels, including distinct reactions with the same input. In particular the seven-reaction example has **six distinct input complexes**. The order bound is on the input of each individual reaction.

## Formal statements and proofs

| Purpose | Lean entry point |
|---|---|
| All definitions and proposed conclusions in one file, Mathlib only | [Target.lean](review/Target.lean) |
| Goel’s original question | [PlanarOrderTwo.goel72_solved](lean/Goel72.lean) |
| Combined statement with the additional bounds below | [PlanarOrderTwo.reactionMinima_solved](lean/Round14.lean) |
| Least-element formulation and the two lower-bound derivations | [Chemical.Nests.minimum_seven](lean/SevenLower.lean) |
| Exactly two cycles in the whole plane, one around each equilibrium | [Chemical.Nests.Apart.pair](lean/ExactApart.lean) |
| Proposed project interface, tested locally | [Interface.lean](review/Interface.lean) |
| Machine-readable results and proof names | [results.json](results.json) |

The project can take the single goal `PlanarOrderTwo.goel72` or the more informative `PlanarOrderTwo.reactionMinima`. The latter includes every row below. The input limit stays at two. Each row concerns the **minimum number of reactions** for the same pair of separated limit cycles.

| Maximum molecules per product | Minimum reactions | Attainment with rational rates |
|---|---:|---|
| 3, as in Question 7.2 | **7** | [SevenNests](lean/SevenNests.lean) |
| 4 | 6 or 7 | The seven-reaction example remains admissible |
| 5 or 6 | 5 or 6 | [SixNests](lean/SixNests.lean) uses six reactions |
| Any fixed bound at least 7 | **5** | [TinyFive](lean/TinyFive.lean) |
| No bound | **5** | [TinyFive](lean/TinyFive.lean) or the [simple rates](lean/FiveNests.lean) |

The ranges indicate unresolved minima in this work. For products of size four, [FourCap](lean/FourCap.lean) rules out five reactions. Its diagonal argument uses the integer product counts to compare the rotations at the two enclosed equilibria. For arbitrary products [Unbounded14](lean/Unbounded14.lean) proves that at least five channels are necessary just to support the required source types.

## What makes seven necessary

A limit cycle is the image of a nonconstant periodic solution isolated from other periodic images. The full image must lie in the open positive quadrant. Its interior is the set of points in bounded connected components of its complement. The [target](review/Target.lean) requires distinct images, disjoint curves and disjoint interiors. The lower bound in [SevenLower](lean/SevenLower.lean) even works with the disjoint-interiors condition alone. No genericity, rationality or hyperbolicity assumption enters that bound.

1. In a quadratic system a limit cycle encloses an equilibrium with nonreal eigenvalues. Disjoint interiors force two distinct such equilibria. The inward conditions and the opposite rotations order them after exchanging the axes if necessary. The sign conditions force particular reaction sources. A single reaction from $2X$ cannot have both increments positive under the product cap of three.
2. Six channels can actually furnish two positive equilibria with nonreal eigenvalues. [SharpSix](lean/SharpSix.lean) verifies this obstruction to a counting argument based only on equilibria. To rule out six, one must exclude a **cycle** from one of the two nests.
3. The [coefficient reduction and strip argument](review/Lower.md) do so when the first component has no pure $y^2$ term. Otherwise we have two independent endings after the common reduction. The [polynomial identity](review/Affine.md) uses strict angular motion to force a polynomial to decrease around a periodic orbit. The [vertical-slice proof](review/Lower.md) uses the upper root of a quadratic and a monotone function obtained by integration. Both yield contradictions. See [Affine14](lean/Affine14.lean) and [RootExclusion](lean/RootExclusion.lean).
4. For sufficiency the [seven-channel construction](review/Upper.md) isolates two cycles in boxes with disjoint horizontal projections. Its rate parameter is $5/42+10^{-42}$, so double-precision rounding can erase the perturbation. The formal certificates check exact inequalities in rational charts. The [six-channel](review/Six.md) and [five-channel](review/Five.md) examples use the same trapping method with different fields.

## How to verify

Each Lean proof under [lean](lean) is complete. The proof uses Alex Gerko’s [registered quadratic formalization](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000041&version=1), including its geometry, return maps and polynomial annulus machinery. Use Lean 4.35.0 with the dependency at the pinned source revision. With Git, Python 3.10 or later, and Elan installed, run the following from this directory.

```sh
git clone https://github.com/agerko1729/hilbert-16-quadratic.git quadratic
git -C quadratic checkout --detach 01071278ca1967fa0933a0a9ba58d9a193069f71
(cd quadratic && lake exe cache get)
python3 -I check.py quadratic --jobs 2 --replay
python3 -I check.py quadratic --jobs 2 --built --interface
```

The [checker](check.py) verifies SHA-256 hashes, checks the dependency revision and compiles the local modules in a new temporary directory. The first command using it builds the dependency and runs Lean’s kernel replay on every local module. Add `--fresh` for the longer replay of Goel72 including the full imported graph. The final axiom reports should contain only `propext`, `Classical.choice` and `Quot.sound`. Python computations are never taken as proof inputs on trust.

The separate `--interface` test puts the Mathlib-only definitions in the proposed statement module and rebuilds the proof using those definitions. It checks the exact `type_of%` of the statement and audits the resulting proof for axioms. The temporary **statement** has the one placeholder required by the biology format. That placeholder must be absent from the axiom report on the **proof**. No project checkout is modified by this test.

The exact reaction lists, equilibria, traces, chart signs and numerical margins can also be audited separately. The generators recreate the four witness files byte for byte.

```sh
python3 -I audit.py
python3 -I make.py --check lean/SevenNests.lean
python3 -I make-six.py --check lean/SixNests.lean
python3 -I make-tiny-five.py --check lean/TinyFive.lean
python3 -I make-five.py --check lean/FiveNests.lean
```

## Request for a reviewed Lean target

The [existing biology problem](https://lefttosolve.com/biology/p/planar-mass-action-hilbert-number) requests a certified computation exhibiting at least four cycles. This result minimizes reactions for two cycles with disjoint interiors. The existing contract has no field for that quantity. The related [review of the separate order-two upper bound](https://github.com/lefttosolve-bio/left-to-solve-biology/issues/629) concerns Goel’s Question 7.1.

The proposed identifier is `planar-two-nest-minimum`. To reproduce the statement test in the [biology environment](https://github.com/lefttosolve-bio/left-to-solve-biology/tree/40df138ebc9826807c54e5fa3d291dab0bddc7f5), use its pinned Lean 4.33.1 and Mathlib. With a prepared biology checkout at `biology` run `python3 -I check-statement.py biology biology`. This invokes the unmodified biology guard on a temporary proposed problem and the combined statement. A maintainer must still approve a catalogue entry and review the translation. The full proof imports Gerko’s library on Lean 4.35.0. Running it through the official proof checker would require an approved dependency and toolchain arrangement. The local verification and interface tests do not confer project approval.

## Scope and credits

Prepared by bigdog69-lab with OpenAI Codex (GPT-6), 14 December 2026. Goel posed the question and developed the reflection construction in §5 and earlier bounds in §7. The seven-channel example adapts that approach. The lower bound here uses the dynamics directly in place of a computational classification of reaction networks. Gerko supplied the underlying quadratic theory and the formal tools used to certify the examples. Some modules adapt his arguments under the [original permission notice](GERKO-LICENSE). Local results from the [preceding work](../planar-quadratic-round13), including the proof of Goel’s distribution theorem, are included as needed. These are mathematical statements about mass-action differential equations.
