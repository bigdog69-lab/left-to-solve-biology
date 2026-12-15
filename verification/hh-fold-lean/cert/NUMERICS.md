# Hodgkin–Huxley shooting certificate

## Status

The strongest Lean result is `HHRaw.fold_from_arcs` in [HHFinal.lean](HHFinal.lean). It takes four explicit hypotheses about a family of 48 elementary arc maps and concludes [HHFold.Target](../analytic/HHFoldClassification.lean). **The physical fold is still conditional in Lean.** All 383 preconditioner rows and all 48 propagation steps have kernel proofs. The remaining proof must connect the arc values, derivatives and trajectory enclosures to the actual Hodgkin–Huxley equations.

## Replaying Lean

Use Lean 4.33.1 with the [biology project's pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From the Mathlib-enabled project, with the companion `analytic` directory next to `cert`, run the following with a fresh destination.

```sh
lake env python3 -I /path/to/hh/cert/replay_lean.py /tmp/hh-build --jobs 2
```

The full replay builds 136 modules, including 96 batches for the 383 matrix rows. Each worker checks its own batch in Lean. Omit `--jobs 2` for serial replay. The script stages the sources and stores logs alongside the new oleans. Use `--source-list` to inspect the required files. For a shorter 18-module replay use `--core`, which stops at the conditional `HHShooting.classify_arcs` and assumes the preconditioned bounds and spectral boxes. The full proof uses only the usual Lean axioms of propositional extensionality, classical choice and quotient soundness.

## What Lean checks

The local fold calculation is the one in [PR 269 at d61b77f](https://github.com/bigdog69-lab/left-to-solve-biology/tree/d61b77ffe1453ab471ed62745f45f6ea967c1d70/evidence/hodgkin-huxley-fold-of-cycles/bigdog69-lab-2). Its shooting method and trial data build on AkiRA-COM-FP’s [PR 176](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/176). Coordinates use voltage, m, n, h. Node zero fixes voltage at 20 and its variation at zero.

| File | Kernel-checked content |
|---|---|
| HHNewton.lean | Contraction on a closed ball from a derivative bound. Finite-dimensional injectivity and surjectivity give invertibility of the preconditioner and derivative. |
| HHRows.lean | All 383 center residual bounds and every one of the 383 × 383 preconditioned derivative upper bounds. The latter are packed in base 2³². Lean recomputes and checks every row sum. |
| HHBound.lean | Operator norm in the maximum norm from the entrywise bounds. An ordinary ball of radius 2⁻¹¹⁷ suffices. A second correction for the current proves the original claim.json endpoints from those bounds. |
| HHShooting.lean | The scalar residual equations, closure of all 48 arcs, composition of the arc differentials, fixed-point equation and normalized neutral tangent on the return section. |
| HHSpectral.lean | Interval inequalities for 18 enclosures. The left direction comes from a cross product. The trace and principal minors bound the two remaining multipliers via the Schur inequality used in HHFoldCriterion. |
| HHCombined.lean | Joint implication from CertifiedBounds to an enclosed shooting solution and the local fold conclusions. |
| HHStart.lean | All 383 exact trial center coordinates. The voltage speed exceeds 18 at the starting section throughout an open box containing the proposed solution. |

The maximum row sum is bounded by 174324252 / 2⁶⁴, less than 10⁻¹¹. The center residual in the same norm is bounded by 19010327736826136723706 / 2¹⁹². The component for current has the sharper numerator 718637095094677634. These estimates allow a uniform norm and a much smaller trial ball than the radius 2⁻⁹² used to enclose the derivatives numerically.

## Scope of the conclusion

The four remaining obligations in `HHRaw.LocalInputs A` are as follows.

1. Prove the individual maps jointly C² in current and state at every point of the shooting ball. The 48th map includes the time of the rising crossing. The earlier 47 maps use fixed durations.
2. At the trial center prove 382 real inequalities for each arc's output and transported tangent relative to the following node. [HHCenter.lean](HHCenter.lean) handles the exact normalization separately.
3. Over the ball prove 1,902 local derivative enclosures in [HHAssembly.lean](HHAssembly.lean). Node zero has 4 input directions including current and 4 outputs. The 46 interior nodes have 5 inputs and 4 outputs each. The last has 5 inputs and 3 outputs. For each pair, bound both the first derivative and the mixed second derivative with the stored tangent. The total is 2 × (16 + 46 × 20 + 15). The kernel derives every remaining entry of the full matrix and every return-jet bound from these and the tube properties.
4. At any zero in the ball, prove [NodeSteps](../analytic/HHFoldMicrosteps.lean) in the required local neighborhoods. It supplies the actual ODE trajectories, rising and noncrossing tests, and event condition for the elementary steps. The actual solutions and tube estimates remain open.

[HHArcResidual.lean](HHArcResidual.lean) differentiates the 383 equations. [HHSupport.lean](HHSupport.lean) and [HHAssembly.lean](HHAssembly.lean) handle incidence, linking coefficients, zeros, repeated tangent inputs and normalization. [HHLookup.lean](HHLookup.lean) and [HHReuse.lean](HHReuse.lean) recover all required local jet boxes from the same columns. [RAW-NOTES.md](RAW-NOTES.md) details the sparse integer computation. [The analytic notes](../analytic/README.md) cover the jet propagation, physical return and branch classification.

## Independent comparison with the numerical source

Use Python 3.12 and the exact [run.py](https://github.com/bigdog69-lab/left-to-solve-biology/blob/d61b77ffe1453ab471ed62745f45f6ea967c1d70/evidence/hodgkin-huxley-fold-of-cycles/bigdog69-lab-2/run.py) for the pinned revision. The comparison needs only the standard library and reads the Lean sources beside the script. It checks the source SHA-256 before executing the local fold portion with four observation hooks. No unrelated saddles or supplemental continuations are needed.

```sh
python3.12 -I replay_inputs.py /path/to/run.py
```

The comparison covers every trial coordinate, raw center entry, sparse derivative coefficient, and preconditioner entry. It checks all 383 residual upper bounds and 146,689 preconditioned derivative bounds. It also checks all 48 local derivative panels, all 48 mixed derivative and tangent panels, the propagated data and all 18 spectral boxes. The matrix, quadratic direction and current boxes are deliberately padded by 2⁻³⁴ for direct propagation. The three tangent boxes retain the original endpoints.

This is a transcription and provenance test outside Lean. Its output cannot establish the remaining ODE estimates.
