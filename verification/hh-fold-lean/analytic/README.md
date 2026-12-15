# Hodgkin–Huxley fold in Lean

**Status on 14 December 2026** — The kernel checks `HHFold.classify : HHFold.Validation → HHFold.Target` and additional reductions from local flight data. A proof of `HHFold.Validation` remains open. The unconditional physical fold therefore remains open in Lean. The only axioms used by the implication are `propext`, `Classical.choice` and `Quot.sound`.

## Scope

The [project question](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/problems/hodgkin-huxley-fold-of-cycles.json) concerns a local nondegenerate saddle-node of periodic orbits of the space-clamped 1952 equations at leak reversal 10.613 mV. The folded branch is parametrized by h on the rising voltage section at 20 mV. The state order is voltage followed by m, n, h. Time is in milliseconds and current density in µA/cm².

The proof uses the [48-arc calculation by AkiRA-COM-FP](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/176) as extended in [PR #269, revision d61b77f](https://github.com/bigdog69-lab/left-to-solve-biology/tree/d61b77ffe1453ab471ed62745f45f6ea967c1d70/evidence/hodgkin-huxley-fold-of-cycles/bigdog69-lab-2). The comparison theorem `same_equations` identifies the field with the equations in the [earlier positive entropy statement](https://github.com/bigdog69-lab/left-to-solve-biology/blob/a8de76674309a0c60c5579c718b2788ff13663a0/Statements/hodgkin-huxley-positive-entropy.lean) under a change of tuple representation. No entropy result is used. The source of the Lean analysis is this research round.

## What the proof checks

1. The exponential divided difference removes both apparent gate-rate singularities. The resulting field is jointly smooth in the state and current. Solutions through a given initial condition agree on their common forward interval, so the local first-return map and its first two derivatives are unique.
2. A Newton contraction argument for 383 scalar shooting coordinates produces a zero within the stated current interval **provided the enclosure hypotheses hold**. The residual equations transport the fixed point and neutral vector through 48 steps.
3. A cross product of two columns of the return residual provides a left eigenvector. Normalization and the dyadic boxes yield a negative quadratic coefficient and positive parameter coefficient. The bordered derivative is invertible.
4. Local inversion constructs the return fixed-point curve and excludes other local fixed points. Twice differentiating the identity gives zero current derivative and strictly positive curvature. The intermediate value theorem and strict monotonicity give exactly two solutions just above the fold, one at the fold, and none just below.
5. Exact cubic factorization and a quadratic Schur test handle complex and real transverse multipliers. The first variation of the characteristic polynomial at one determines the side of the critical multiplier. The upper-h branch is linearly stable and the lower-h branch is a saddle.
6. Gluing the 48 segments and periodically extending each closed return proves the differential equation at all times, including all seams. The first rising return is the least period. Solutions on the two branches cannot be phase shifts.

The local count concerns firing orbits with one rising section state, in the neighborhood produced by the theorem. Stability refers to the three section multipliers. Distant orbits, multiple distinct rising section states, the global continuation up to the Hopf point and positive entropy are outside this theorem.

## From arc derivatives to the return jet

[HHFoldJetChain.lean](HHFoldJetChain.lean) differentiates the 48-fold composition. The three initial gate directions propagate by the state Jacobian. A fourth direction adds each local current derivative. A fifth direction adds the Hessian applied twice to the propagated neutral vector. At any shooting zero each such vector agrees with the corresponding stored tangent.

[HHFoldJetBase.lean](HHFoldJetBase.lean) proves a sound interval matrix check and [HHFoldJetData.lean](HHFoldJetData.lean) checks all 48 panels with exact integer arithmetic. The computation in [jet_panels.py](jet_panels.py) supplies proposed dyadic centers and radii. In both generated tables, each packed ball uses one sign bit, 159 magnitude bits and 160 radius bits with 128 fractional bits. Python only proposes the data. Lean checks every step of the recurrence. The direct propagation gives wider intervals than the source's wrapping-control method, so the final matrix, quadratic and current boxes are padded by 2⁻³⁴ in [HHSpectral.lean](../cert/HHSpectral.lean). The tangent uses the original endpoints.

[HHFoldJets.lean](HHFoldJets.lean) proves `HHJet.spectrum`, obtaining all 18 final boxes from the local differential enclosures, the shooting equations and the trial ball. [HHFoldMixed.lean](HHFoldMixed.lean) reduces the quadratic forcing to the mixed derivatives used in the augmented shooting equations. [HHFoldVoltage.lean](HHFoldVoltage.lean) derives the omitted voltage derivatives from the crossing condition in the terminal tube.

## Exact remaining interface

Within this analytic subpackage the shortest interface is `HHShooting.classify_arcs` in [HHFoldArcSmooth.lean](HHFoldArcSmooth.lean). It directly derives `HHFold.Target` from `HHShooting.ArcBounds A R`. The general `HHFold.classify` uses [Validation](HHFoldPhysical.lean) and [CertifiedBounds](../cert/HHCombined.lean) instead. Both specify the physical flight conditions in [ArcPhysical](HHFoldFlights.lean). For the shorter interface, supply arc maps A and a linear preconditioner R satisfying the following.

- On a neighborhood of the initial section boxes, give a positive-duration solution segment for each of the 48 successive arcs, excluding earlier rising crossings and verifying the final one. Initial transversality already follows from the checked trial box. The Lean composition lemma handles the internal joins.
- Establish joint C² regularity of each arc map in the current and initial state at the corresponding nodes of the shooting ball. The differential equation is smooth, as checked in [HHFoldSmooth.lean](HHFoldSmooth.lean). The last arc depends on the section event time. The proof derives differentiability of the augmented residual and C² regularity of the composed return by the chain rule.
- Prove the preconditioned center and derivative bounds on the specified ball and the jet boxes for the resulting section Jacobian, current derivative, second directional derivative and tangent at any zero there. The numerical row and sign checks are already in Lean. The interval computation must still be connected to the exact ODE flow and its variational equations.

The module [HHFoldMicrosteps.lean](HHFoldMicrosteps.lean) further reduces the physical obligation to local tests at each shooting node. Its predicates `Step.Clear` and `Step.RisingTube` express the voltage tests in `fold_box` from the cited Python source. `Step.arrival` proves existence and uniqueness of the final crossing and `HHShooting.physical_from_steps` composes the tests from `NodeSteps`. This proves the logic of the crossing checks. Existence of each ODE step and the inequalities for its tube still require validation.

The raw certificate extension in [HHRawFold.lean](../cert/HHRawFold.lean) uses the same regularity, spectrum and physical requirements with dyadic bounds on the original residual and its derivative. See the companion cert materials for the preconditioner and row certificate. [HHSelect.lean](HHSelect.lean) and [HHSelectTan.lean](HHSelectTan.lean) support the full certificate build by identifying the state, current and tangent columns of the packed Jacobian. These two modules depend on [HHArcResidual.lean](../cert/HHArcResidual.lean) and are separate from the analytic replay below.

The fixed center's current equality is already available as `HHShooting.trial_current`. Running the Python checker on its own cannot discharge the hypotheses above.

## Reproduction

Use the [biology repository at 40df138e](https://github.com/lefttosolve-bio/left-to-solve-biology/tree/40df138ebc9826807c54e5fa3d291dab0bddc7f5), Lean 4.33.1, and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. From its checkout with dependencies prepared, invoke the script with its path in the downloaded package.

```sh
lake env bash /path/to/hh/analytic/replay.sh
```

The script builds 25 Lean modules including the interval and derivative checks in a fresh temporary directory, checks both exact implications and inspects their axioms. It expects the companion cert directory next to analytic. It does not require Python or a previous build of any of these modules. The checked conclusion is `HHFold.Target` in [HHFoldClassification.lean](HHFoldClassification.lean). Review the explicit premise before using the result.
