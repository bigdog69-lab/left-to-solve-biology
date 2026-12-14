# Wilhelm–Heinrich uniqueness above the Hopf threshold

For all five positive rates with $\kappa_1-\kappa_4>\kappa_3+\kappa_5$, there exists exactly one nonconstant positive periodic orbit, up to time translation. [RoundTen.lean](RoundTen.lean) concludes with the declaration **Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.proof**. It uses the type of the [proposed statement](Statements/wilhelm-heinrich-oscillator-unique-limit-cycle.lean) and has no extra hypotheses.

The [single-file proof](https://github.com/bigdog69-lab/left-to-solve-biology/blob/c09cfd479c643b65389588634587ac3a91fbf5d3/proofs/wilhelm-heinrich-oscillator-unique-limit-cycle.lean) is a separate commit on top of [statement PR #463](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/463). The project checks below passed locally against that proposal. Review of the translation and acceptance by the project remain separate steps. [PR #432](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/432) contains the mathematical note and a separate, regional interval computation.

## Reproduce the result

Run from this checkout with Python 3.12, the pinned Lean and Mathlib 4.33.1, and the Mathlib cache. The guard here has the same SHA-256 as the [upstream copy](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/tools/guard.py). To check the proof directly from the proof-only branch, run the first block and then the last two commands of the second block.

~~~bash
set -eo pipefail
id=wilhelm-heinrich-oscillator-unique-limit-cycle
lake exe cache get
python3 -I tools/guard.py "Statements/$id.lean"
lake build "Statements.«$id»"
~~~

The statement contains the one placeholder required for a proposed translation. The checker separately tests the proof's type against that declaration and audits the proof's own axioms.

~~~bash
python3 -I pack_wh.py > "proofs/$id.lean"
sha256sum "proofs/$id.lean"
python3 -I tools/guard.py --timeout 1200 "proofs/$id.lean"
~~~

The compact export has 496,528 characters under the guard's 500,000-character limit. The script omits unused results, abbreviates recurring identifiers and tightens whitespace. The resulting file imports only Mathlib modules and the proposed statement. It passes the full guard with verdict **accepted**. The proof depends only on **propext**, **Classical.choice** and **Quot.sound**.

| File | SHA-256 |
|---|---|
| Proposed statement | `4024e460116d28fc333f5e08195d27525ddfa0a95ce9907dba77538110cc5db3` |
| Single-file proof | `0f6f146605a90b2ab65a33a583729272ed119451358ad4d8913cbe7baf1d2789` |
| Guard | `398f1b8cabbe94e3b27a992ac33f0bed991af4dcfa1a197569f19c9b537afe22` |
| Readable export with audit | `aa2189b744d0e625cc97c35c85833cf0adf0ba0d5e5f6a970c08f9fcddc817b1` |

For independent inspection of the readable development, compile it in one invocation. This bypasses the compact formatter and uses no precompiled local proof modules.

~~~bash
python3 -I combine_wh.py --audit | lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --stdin
~~~

This run also passed. Its five axiom queries cover existence, neutral continuation, strict stability, attraction and the final theorem. Add `--all-real` to the Python command to include [AllReal.lean](AllReal.lean). This separately checked strengthening proves that even a real-valued nonconstant periodic solution must be positive. It is unnecessary for the proposed type and is omitted from the single-file submission.

## Reading the argument

Write $m=(\kappa_1-\kappa_4)/(\kappa_3+\kappa_5)$ and $b=\min(\kappa_3,\kappa_5)/(\kappa_3+\kappa_5)$. The proof treats every $m>1$ and $0<b\le1/2$, including equal rates. Sections Y–AE of the mathematical note explain how the last dynamical hypotheses in Round 9 were discharged.

| Step | Entry points | What is established |
|---|---|---|
| Five rates | [Reduction](Reduction.lean), [Ordered](Ordered.lean) | Normalize the flow and exchange the two filters while preserving positivity and the time-shift conclusion. |
| Existence | [Persistence](Persistence.lean), [Omega](Omega.lean), [Exclusion](Exclusion.lean), [Poincare](Poincare.lean) | A compact limit set away from equilibrium contains a periodic orbit. Five successive turns force two projected arcs to meet, and the projection determines the full state there. |
| Linear return | [Perron](Perron.lean), [Transition](Transition.lean), [Exterior](Exterior.lean) | The two transverse multipliers are $\rho$ and $e^{-T}/\rho$, with $\rho>e^{-T/2}$ even at equal filter rates. |
| Largest possible failure | [CompactWitness](CompactWitness.lean), [FloquetPower](FloquetPower.lean), [Unstable](Unstable.lean) | If failure occurs, compactness gives a largest failing gain. A multiplier above one persists to higher gain. A repeated return can be reduced to the least period. |
| Neutral case | [NeutralChart](NeutralChart.lean), [BuildFamily](BuildFamily.lean), [RoundNine](RoundNine.lean), [RoundTen](RoundTen.lean) | Vary the negative trough concentration. A neutral multiplier decreases along this branch. Moving in the opposite direction produces a higher gain and a multiplier above one, contradicting maximality. |
| Uniqueness | [SectionFlow](SectionFlow.lean), [ReturnMap](ReturnMap.lean), [Basins](Basins.lean), [Poincare](Poincare.lean) | All cycles attract. Their basins cover a connected section, and distinct cycles have disjoint open basins there. |

The proof derives the dynamical conclusions directly. It takes no external convergence theorem or numerical enclosure as an assumption. Source comments record three results found via LTS Wiki on [periodic extrema](https://wiki.lefttosolve.com/api/decl/305156), [local inverses](https://wiki.lefttosolve.com/api/decl/2245850) and [positive eigenvectors](https://wiki.lefttosolve.com/api/decl/2270809).
