# SAIRS global stability in Lean 4

**Local verification completed on December 15, 2026.** The general theorem for [Ottaviano, Sensi and Sottile, Conjecture 15](https://arxiv.org/abs/2109.05122) passes the [Left to Solve biology](https://lefttosolve.com/biology/p/sairs-global-stability-conjecture) Lean checker locally. Project acceptance still requires review of the formal statement.

## What the theorem proves

Suppose μ and α are positive, the other six constant rates are nonnegative, and R₀ > 1. There is no restriction comparing βA and δI. For every initial state with S, A, I, R strictly positive and summing to one, a forward solution exists. Every such solution stays in the relative interior, and every compartment converges to its coordinate of the same unique endemic equilibrium. The theorem also proves Lyapunov stability in the maximum norm.

The formalization uses the four equations in system (1) and the threshold in equation (5). It imposes simplex membership only at time zero. The infected-free boundary is outside the conjecture. The endemic R coordinate is positive if any of vaccination or the two recovery rates is positive. It can vanish in the extra degenerate case in which all three are zero.

## Files and verification

| File | Purpose |
| --- | --- |
| [standalone/SAIRS.lean](standalone/SAIRS.lean) | Complete theorem and proof in one file. No placeholders. Imports Mathlib modules only. |
| [Statements/sairs-global-stability-conjecture.lean](Statements/sairs-global-stability-conjecture.lean) | Proposed formal statement. The project requires a single `sorry` here so the statement can be reviewed separately. |
| [proofs/sairs-global-stability-conjecture.lean](proofs/sairs-global-stability-conjecture.lean) | Complete proof of exactly the proposed type. There is no `sorry` in the proof. |
| [checks/proof.json](checks/proof.json) | Clean local kernel verdict and axiom report. |
| [checks/statement.json](checks/statement.json) | Separate local check of the reviewable statement. |
| [checks/standalone.log](checks/standalone.log) | Axiom report for the single-file version. |

Both forms of the proof use only `propext`, `Classical.choice` and `Quot.sound`. The separate statement's placeholder does not occur in the proof's axiom report. The local clean proof check took 9.65 seconds with the pinned dependencies already installed. Wall time depends on the machine.

## Reproducing the checks

Use a clean checkout of [lefttosolve-bio/left-to-solve-biology](https://github.com/lefttosolve-bio/left-to-solve-biology/tree/40df138ebc9826807c54e5fa3d291dab0bddc7f5) at `40df138ebc9826807c54e5fa3d291dab0bddc7f5`. The checkout pins Lean and Mathlib v4.33.1. Copy the two project files to their matching directories and the standalone folder to the checkout root. Run the following from that root.

```bash
lake exe cache get
python3 -I tools/guard.py --timeout 1200 Statements/sairs-global-stability-conjecture.lean
lake build 'Statements.«sairs-global-stability-conjecture»'
python3 -I tools/guard.py --timeout 1200 proofs/sairs-global-stability-conjecture.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false standalone/SAIRS.lean
```

The two Lean versions are alternatives. The standalone file declares its own copy of the definitions, so it should be compiled separately.

## Guide to the argument

Write a = α + δA + μ, b = δI + μ, P = b βA + α βI, k = b + α, m = μ + ν + γ, C = a + b + γ, D = ab + γk, e = βA/P, M = max(a,b), n = min(a,b) and ℓ = a + b − abe. The threshold implies P > 0 and L = (P(γ + μ) − mab)/D > 0.

The new coordinates X = PS − ab, Z = PI/α and v = PA − bZ give

- Z′ = v
- v′ = (Z + ev)X − ℓv
- X′ = −mX − v′ − Cv − D(Z − L)

The endemic point in these coordinates is (X,v,Z) = (0,0,L). The proof derives the change of variables and equilibrium directly, obtains global existence from local existence and a compact invariant simplex, and proves local stability by bounding the cubic remainder in the derivative of a positive quadratic form.

The convergence proof uses four exhaustive cases. The inequalities on the boundaries are intentional.

| Region | Key Lean declaration | Argument |
| --- | --- | --- |
| 1 ≤ Me | `low_case` | Force-of-infection entropy and a quadratic correction yield Z → L. |
| Me < 1 and D ≤ mC | `middle_case_v` | A kinetic estimate gives v → 0. A separate argument excludes convergence to the disease-free state. |
| Me < 1, mC < D and ke ≤ 1 | `positive_case` | A logarithmic energy depends on the instantaneous growth rate v/Z. The proof derives the bounds needed for dissipation. |
| Me < 1, mC < D and 1 ≤ ke | `negative_case` | A scalar tangent inequality and a quadratic correction give strict dissipation without a numerical certificate. |

For the last region let J = γ(1 − ke), Y = X + v and z = Z − L. The concave multiplier is f(x) = ℓex + (1 − ℓe)ℓMx/(ℓM + x). The correction uses Q(Y,z) = 3Y²/(C − m) + 3Yz + 3(C − m)z²/2. Its derivative satisfies Q′ ≤ X² − Xv − 2v². Combining these estimates gives an energy derivative bounded above by −(mℓe + J)X² with mℓe + J > 0. The declarations `neg_filter` and `neg_estimate` contain these inequalities.

The uniform continuity and decay lemmas convert the energy bounds to limits. The final steps `complete_limit`, `transfer_stable` and `transfer_limit` return to the four original compartments.

## Attribution

The proof builds on [CaseyRDolan's general argument in PR #769](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/769) at `8a3eef58487ce5bcca1a210238662a5a1842ef35`, with earlier work from [dhirabhishek #389](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/389), [mrcoven94 #442](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/442), [mrcoven94 #563](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/563), and keiichisince1986-bot's desk notes 6902 and 7274. The negative-J argument above replaces the finite certificate in Sections 6 and 7 of #769. All four cases are checked in Lean.
