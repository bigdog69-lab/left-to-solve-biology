# The sharp order-two chemical Hilbert number

Research evidence for [biology review #629](https://github.com/lefttosolve-bio/left-to-solve-biology/issues/629), extending [research note #617](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/617). Prepared by bigdog69-lab with OpenAI Codex (GPT-6), 14 December 2026.

**Every two-species mass-action system with reactant order at most two has at most three positive limit cycles. Some such system with rational rates has exactly three.** This rules out option (a) of the [original problem](https://lefttosolve.com/biology/p/planar-mass-action-hilbert-number). Option (b) concerns another class.

## What to check first

* [S2Model.lean](lean/S2Model.lean) states the proposed target using only Mathlib. A channel has two natural-number reactant counts with sum at most two, two unrestricted natural-number product counts and a strictly positive real rate. We sum the mass-action vector fields of all entries in a finite list. We count **images** of nonconstant periodic solutions, isolated among all periodic images by a neighbourhood, with the entire image in the open positive quadrant.
* [S2Bridge.lean](lean/S2Bridge.lean) proves `PlanarOrderTwo.solved : PlanarOrderTwo.goal`. Both translations between count pairs and the six possible source types preserve the vector field identically. The upper bound includes arbitrary real rates. The lower bound exhibits an attaining network with rational rates.
* [Sharp13.lean](lean/Sharp13.lean) proves `Chemical.goelB_unconditional`, `Chemical.optionA_impossible`, `Chemical.quadraticChemicalHilbert` and `Chemical.S2_eq_three`. The supremum is taken in the extended natural numbers, so an infinite family cannot escape the assertion. The proof does not assume a distribution theorem, a bound on the number of reactions, an interval certificate, or the validity of the application in the earlier note.

The [earlier files](../planar-quadratic-round12/lean) are included for reproducibility. In particular, [Result.lean](lean/Result.lean) intentionally preserves its old theorem with an explicit distribution argument. The application in Sharp13 now **supplies a proof of that argument**. The lower bound `Chemical.exactThree` comes from transporting the primary nest of the modified Shi example. That construction also bounds every product size by three.

## Why the upper bound holds

The distribution statement we need is the conclusion of [Dave Goel, Corollary B](https://hexagonmath.org/pdf/2612.01344v1). We give a direct proof using tools from [Alex Gerko's quadratic formalization](https://github.com/agerko1729/hilbert-16-quadratic/tree/01071278ca1967fa0933a0a9ba58d9a193069f71). [GoelA.lean](lean/GoelA.lean) also proves Theorem A in its own right. With two distinct occupied positive nests, each has exactly one positive limit cycle and the entire plane has exactly two limit cycles. Its proof allows the normal component to vanish along an axis. The [technical guide](review/Outside.md) covers the matched roots and vanishing residues.

1. A reaction consuming a species vanishes on that species' zero axis. Thus the vector field has weakly inward normal components on both nonnegative axes. A positive orbit can surround only a positive point. Gerko's disk theorem assigns each cycle its unique equilibrium. If three or more positive cycles occupy different nests, there are two occupied nests. When the homogeneous Jacobian determinant is not positive definite, Gerko's two-nest result already bounds each by one.
2. Suppose this determinant is positive definite. Let the two enclosed equilibria be $a,b$, put $d=b-a$ and let $Q$ be the homogeneous part. On their line the field is $t(t-1)Q(d)$ at $a+td$. Assuming there is no third real equilibrium, [Pencil](lean/Pencil.lean) constructs a transverse line crossing the open segment on which the field is always a **negative** multiple of $Q(d)$. The first line gives a **positive** multiple where it meets the quadrant boundary. [Boundary](lean/Boundary.lean), [BoundaryZero](lean/BoundaryZero.lean), [AxisCone](lean/AxisCone.lean) and [Third](lean/Third.lean) combine the axis inequalities and the orientation of the homogeneous map to contradict these signs. Tangencies and the corner of the quadrant are included.
3. A third equilibrium anywhere in the plane forces both occupied nests to have size one. [WeakChart](lean/WeakChart.lean) handles normalization without a genericity assumption. [NoCenter](lean/NoCenter.lean) treats vanishing trace and both vanishing residues via two invariant factors and the return map. [Projection](lean/Projection.lean) locates the extra root relative to a matched pair. [ExtraRoot](lean/ExtraRoot.lean), [MatchShift](lean/MatchShift.lean) and [OutsideRoot](lean/OutsideRoot.lean) use the flight comparison in the two orientations. No simplicity or positivity is imposed on the extra equilibrium.
4. [Distribution13](lean/Distribution13.lean) combines these alternatives. Three positive cycles must occupy one nest. Gerko's bound of three per nest finishes the proof.

A shortcut fails. [TwoFoci](lean/TwoFoci.lean) gives an actual rational mass-action field with the determinant condition and two positive foci at $(1,1)$ and $(3,7)$. The existence of two foci alone says nothing about the occupancy of their nests.

## Minimum number of reactions

[Round13.lean](lean/Round13.lean) gives the combined result `PlanarOrderTwo.sharp_count` in the count-pair language of the proposed statement. All results in the table hold with positive real rates, and the minima are attained with positive rational rates.

| Required outcome | Product restriction | Minimum directed reactions | Lean result |
|---|---|---:|---|
| At least one positive limit cycle | Unrestricted | 3 | [minimumThree](lean/ThreeSharp.lean) |
| At least one positive limit cycle | At most three molecules | 4 | [minimumFourBounded](lean/ThreeSharp.lean) |
| At least two positive limit cycles | Unrestricted | 4 | [minimum](lean/FourSharp.lean) |
| Exactly three positive limit cycles | Unrestricted | 4 | [minimum_for_maximum](lean/FourSharp.lean) |

The third row permits a witness with three cycles. We make no assertion here about the minimum for exactly two cycles or for two cycles with disjoint interiors. The largest product in the new four-channel example has a **671-digit** molecule count, [checked in Lean](lean/FourDigits.lean). Its three cycles surround the same equilibrium. It is distinct both from the product-bounded attainment proof in Result and from the [previous four-reaction example](../planar-quadratic-round12) with products of size at most nine and a separate interval calculation.

* [Why three reactions give at most one cycle](review/Minimum.md) explains the reduction of arbitrary reaction lists. [ThreeResolved](lean/ThreeResolved.lean) proves the bound and strict attraction without assuming an external Liénard uniqueness theorem. [Dilation](review/Dilation.md) explains the comparison and [Positive](review/Positive.md) examines a tempting but false monotonicity claim. The [small counterexample](lean/SlopeTest.lean) has integer products and rational rates. The separate implications in ThreeEnd and `minimumFourCompact` preserve the earlier conditional routes for comparison. No table entry needs those hypotheses.
* [Construction and barriers](review/Barriers.md) and [exact realization](review/Realization.md) describe a new perturbation with three disjoint trapping annuli. The [four-source certificate](lean/FourBarrier.lean) uses Gerko's polynomial barrier checker and annulus theorem. [FourSharp](lean/FourSharp.lean) transfers those cycles to a rational network and applies the sharp upper bound. Run `python3 -I lean/four_barrier.py` to regenerate and compare the certificate. Add `--network` for the [exact reaction list](review/network.json). Use arbitrary-precision integer parsing. [WitnessValues](lean/WitnessValues.lean) separately checks the exported numbers against the Lean network definition.

## The two-species Hopf question

[Banaji, Boros and Hofbauer, §6, p. 275](https://homepage.univie.ac.at/josef.hofbauer/24StAM-BBH.pdf#page=27) ask whether a network in cases 9 or 10 admitting no Hopf bifurcation can nonetheless support a limit cycle. **No.** With at most three reactions in this order-two, two-species class, the existence of a positive limit cycle at some rates is equivalent to admitting an explicit supercritical crossing at possibly different rates on the same list of channels. See [the proof guide](review/Hopf.md), [oscillates_iff](lean/ThreeSharp.lean) and [the near-crossing construction](lean/TraceHopf.lean). Their displayed example admits no nonconstant positive periodic solution for any positive rates. This leaves the paper's separate three-species question untouched.

[ThreeTest](lean/ThreeTest.lean) eliminates the rates from the existence test. [ThreeDecide](lean/ThreeDecide.lean) implements it using at most twelve orderings and exact integer tests. [DecideRational](lean/DecideRational.lean) proves the test directly on unweighted lists. For at most three channels, a pass is equivalent both to existence at some positive real rates and to exactly one positive limit cycle at some positive rational rates. [PositiveHyperbolic](lean/PositiveHyperbolic.lean) and [PositiveRational](lean/PositiveRational.lean) give persistence and arbitrarily close rational rates. The explicit [rate thresholds](lean/TraceRates.lean) are proved for their stated normalizations. The result does not classify every individual rate vector below a threshold.

## Independent verification

Use the pinned [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000041&version=1) for Gerko's proof. This application depends on the internal geometry and return-map modules in that revision. Its Lean version is 4.35.0. From this directory with Git, Python 3, Elan and the toolchain installed, run the following.

```sh
git clone https://github.com/agerko1729/hilbert-16-quadratic.git quadratic
git -C quadratic checkout --detach 01071278ca1967fa0933a0a9ba58d9a193069f71
(cd quadratic && lake exe cache get)
python3 -I check.py quadratic --replay
```

The checker verifies the file hashes and the pinned source revision, builds Solution and compiles all local files to a new temporary directory. Use `--built` for an already prepared dependency, `--jobs 2` to compile two independent modules at a time, and `--fresh` for the longer kernel replay of Sharp13 including its dependency graph. The final axiom reports should contain only `propext`, `Classical.choice` and `Quot.sound`.

For an optional local test of the **statement** form, use a clean [biology checkout](https://github.com/lefttosolve-bio/left-to-solve-biology/tree/40df138ebc9826807c54e5fa3d291dab0bddc7f5) and run `python3 -I check-statement.py quadratic /path/to/biology`. This invokes the unmodified guard on a temporary proposed id and the standard statement placeholder. No proof imports this template. This test uses the quadratic project's Lean 4.35.0 environment. The biology checkout pins 4.33.1 and restricts proof imports. An official target and approval of the dependency arrangement are pending. This package is supporting evidence for review.

## Acknowledgements

The classical chemical lower bound is due to Escher (1981), cited in [Craciun and Erban, Lemma 6](https://arxiv.org/abs/2406.05057). Goel supplied the distribution result that motivated this deduction. Gerko supplied the quadratic bound, the lower-bound construction used in the main proof and many of the underlying proof techniques. Several local files adapt his Lean arguments under the [original permission notice](GERKO-LICENSE). The [Round 12 supplement](../planar-quadratic-round12) records the earlier argument, its references and its separate numerical checks.
