# Minimum reactions for two separated positive limit cycles

**Seven, six, then five.** For two species, keep every reactant complex at size at most two. Require two isolated periodic orbits whose entire images are strictly positive and whose interiors are disjoint. The exact minimum number of directed reactions depends on the maximum number of molecules in each product.

| Maximum product size | Minimum reactions | Minimum distinct inputs | Proof of attainment or impossibility |
|---|---:|---:|---|
| 0, 1 or 2 | Impossible | — | [No positive limit cycles](lean/NoCycleTwo.lean) |
| 3, as in [Dave Goel’s Question 7.2, p. 10](https://hexagonmath.org/pdf/2612.01344v1#page=10) | **7** | 5 | [Two splits](lean/LowerSplit.lean) |
| 4 | **6** | 5 | [One split](lean/LowerSplit.lean) |
| Any fixed integer at least 5 | **5** | 5 | [Five reactions](lean/BarrierFive.lean) |
| Unrestricted | **5** | 5 | [The same five reactions](lean/BarrierFive.lean) |

One differential equation attains **all** finite minima with positive rational rates. The lower bounds allow arbitrary positive real rates. Moreover, in **every** system meeting the two-cycle condition, these two cycles exhaust all limit cycles in the whole plane. This also applies to systems with more than the minimum number of reactions.

[Formal target](review/Target.lean) · [Proof](lean/Round15.lean) · [Machine-readable results and reaction lists](results.json) · [Official target request](https://github.com/lefttosolve-bio/left-to-solve-biology/issues/654)

## What changed

The [previous bounds](../planar-quadratic-round14) left product limits 4, 5 and 6 unresolved. A new five-reaction construction closes all three cases. The original seven-reaction witness used six distinct inputs. The new one uses only five, which is optimal. The obstruction at product size two is a formalization of the known bimolecular result cited in the [project statement](https://lefttosolve.com/biology/p/planar-mass-action-hilbert-number).

Each channel from $iX+jY$ contributes its net change multiplied by $k x^i y^j$. A pair of directed channels with the same input counts twice. The empty complex counts as one input when used. The exact equations for the new witness are

$$
P=(x/2-y)^2-w^2y^2,\qquad
\dot x=P,\qquad \dot y=P+h(y-1)(y-v),
$$

where $w=10^{-45}$, $h=1-w^2$ and $v=1+w(1+10^{-42})$. The [five reactions and trapping proof](CapFive.md) give two isolated cycles in separate boxes. Near-coincident lines in the original coordinates separate in the coordinates $((x/2-y)/w,(y-1)/w)$. Both equilibria approach points with zero trace and positive determinant in the rescaled system. Exact polynomial inequalities certify the two cycles at finite rational parameters.

To go from five reactions to six, replace the channel from $2Y$ with two channels carrying the same combined increment per unit time. For seven, also split the channel from $2X$. The [splits](Splits.md) preserve the field at every point. The set of all solutions, including the periodic orbits, stays fixed. The numbers above are exact fractions. Double precision rounds both $h$ and $v$ to one in this Lean witness.

## How to read the proof

The proposed goal is `PlanarOrderTwo.completeClassification`. The [model](review/Target.lean) uses Mathlib and raw lists of count pairs. The [main theorem](lean/Round15.lean) proves the classification and derives the previous target `reactionMinima` by implication. A cycle is a nonconstant periodic image with an open neighborhood meeting no other periodic image. Its interior consists of points in bounded components of its complement.

| Claim | Lean entry point or reading guide |
|---|---|
| Common field, sharp lower bounds, rational witnesses | [Sharp15.lean](lean/Sharp15.lean) |
| Five distinct reactant complexes are necessary | [FiveInputs.lean](lean/FiveInputs.lean) |
| Two disjoint positive nests leave no other cycles anywhere | [Universal15.lean](lean/Universal15.lean) and [ExactApart.lean](lean/ExactApart.lean) |
| Product limit two excludes even one positive limit cycle | [CapTwo.md](CapTwo.md) and [WedgeFlux.lean](lean/WedgeFlux.lean) |
| Product limit three requires at least seven channels | [SevenLower.lean](lean/SevenLower.lean), [strip and vertical slice arguments](../planar-quadratic-round14/review/Lower.md), [polynomial argument](../planar-quadratic-round14/review/Affine.md) |
| Product limit four excludes five channels by comparing rotations | [FourCap.lean](lean/FourCap.lean) |
| All four equilibria of the common example are positive, with two foci and two saddles | [Equilibria15.lean](lean/Equilibria15.lean) |
| Additional lemma on the trace and rotation at an area centroid | [Moments15.lean](lean/Moments15.lean) and [Centroid15.lean](lean/Centroid15.lean) |

For the source count, ordering the two enclosed equilibria after a possible exchange of species forces the inputs $2X$, $X+Y$ and the empty complex. If $2Y$ occurs, a linear input must occur too. Otherwise both linear inputs are required. Counting distinct pairs protects the lower bound even if repeated or inert channels are allowed.

## A second example with less extreme rates

The [interval argument](sym/FiveWide.md) gives a family for every $0<\mu\le 2^{-10}$ with $w=\mu/8$ and $v=1+w(1+\mu)$. It proves one attracting and one repelling hyperbolic cycle using polynomial estimates and the integral of divergence. At the upper endpoint, every input rate is an exact binary64 number. Floating-point evaluation of the field can still lose precision. A [shorter argument](sym/Five.md) covers $w=\mu/1000$ for $0<\mu\le10^{-10}$ and includes the Lean example.

These parameter intervals and stability claims are **supplementary mathematical proofs with exact rational arithmetic**. The Lean theorem above uses a fixed witness and makes no stability claim. To explore the second example download [TwoCycles.html](TwoCycles.html) and open it locally. It draws numerical first returns in local coordinates for the dyadic endpoint. Its calculations are illustrative.

## Reproduce the checks

The proofs use Lean 4.35.0 and Alex Gerko’s [registered quadratic formalization](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000041&version=1). With Git, Python 3.10 or later, and Elan installed, run these commands from this directory.

```sh
git clone https://github.com/agerko1729/hilbert-16-quadratic.git quadratic
git -C quadratic checkout --detach 01071278ca1967fa0933a0a9ba58d9a193069f71
(cd quadratic && lake exe cache get)
python3 -I check.py quadratic --jobs 2 --replay
python3 -I check.py quadratic --jobs 2 --built --interface
```

[check.py](check.py) checks hashes and the dependency revision, builds the dependency unless `--built` is set, and compiles the local modules in a new directory. The first run above replays each local module in Lean’s kernel. Add `--fresh` for a longer replay of Round15 and its imported dependency graph. The separate [interface test](review/Interface.lean) relocates the Mathlib-only definitions into the statement file and rebuilds the proof against the exact type of the proposed statement. The temporary statement template has the single placeholder required by the project. The proof must depend only on `propext`, `Classical.choice` and `Quot.sound`.

The independent arithmetic checks use the Python standard library. The last, optional numerical check requires SciPy.

```sh
python3 -I make-cap-five.py --check lean/BarrierFive.lean
python3 -I check-splits.py
python3 -I sym/five.py
python3 -I sym/wide.py
python3 -I sym/cycle_numerics.py
```

## Official review and credits

The present [biology contract](https://lefttosolve.com/biology/p/planar-mass-action-hilbert-number) asks for a certified computation with at least four positive limit cycles. It has no field for the reaction minimum here. [Issue 654](https://github.com/lefttosolve-bio/left-to-solve-biology/issues/654) requests a separate target, proposed id `planar-two-nest-minimum`. This package is locally verified. Maintainer approval of the statement, the dependency and the toolchain arrangement is outstanding. [Issue 629](https://github.com/lefttosolve-bio/left-to-solve-biology/issues/629) concerns the separate order-two maximum in Question 7.1.

To reproduce the local statement check with a prepared [biology checkout](https://github.com/lefttosolve-bio/left-to-solve-biology/tree/40df138ebc9826807c54e5fa3d291dab0bddc7f5) named `biology`, run `python3 -I check-statement.py biology biology`. This invokes the unmodified guard on Lean 4.33.1 using a temporary proposed problem id. No upstream entry is created by that check.

Prepared by bigdog69-lab with OpenAI Codex (GPT-6), 14 December 2026. Dave Goel posed the question and developed the distribution theorem and polynomial energy approach. Gerko supplied the quadratic geometry, return maps and formal tools for certifying annuli. Adapted modules retain the [permission notice](GERKO-LICENSE). Earlier proofs are included as needed, including the formalization of Goel’s distribution theorem. The statements concern mathematical mass-action models.
