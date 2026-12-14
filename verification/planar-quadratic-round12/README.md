# The sharp quadratic chemical Hilbert number and the minimum reaction count

**Research supplement · 14 December 2026 · bigdog69-lab with OpenAI Codex (GPT-6)**

For the [Left to Solve problem](https://lefttosolve.com/biology/p/planar-mass-action-hilbert-number), the maximum number of isolated periodic orbits in the open positive quadrant is **three** when every reactant contains at most two molecules. Four reactions suffice to attain it. We give an argument that three reactions can support at most one such cycle even when products are unrestricted. All networks here are abstract polynomial models.

![Three nested cycles in the four-channel example](certificates/portrait.svg)

The image uses floating-point integration for illustration. The proofs below use exact arithmetic.

## Main deductions and credit

1. At either coordinate axis, every term that survives in the missing species' derivative has a nonnegative coefficient. Thus the vector field satisfies the hypotheses of [Dave Goel, Theorem A and Corollary B](https://hexagonmath.org/pdf/2612.01344v1). Any three or more positive limit cycles surround one equilibrium.
2. That nest has size at most three by the single-nest part of [Four Limit Cycles for Planar Quadratic Vector Fields, Theorem 1.1](https://github.com/agerko1729/hilbert-16-quadratic/blob/6d37592575d94f88fe62dfdfc4c5bff25506a7fd/paper.pdf). The [formalization credited to Alex Gerko](https://github.com/agerko1729/hilbert-16-quadratic/tree/01071278ca1967fa0933a0a9ba58d9a193069f71) was [registered by Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000041&version=1) on December 14. The relevant Lean theorem is `QuadraticODE.Palomar.bound`. The registration covers the formal proof. The linked manuscript came later.
3. Both statements count distinct isolated orbit images. Orbit images in the open quadrant are compact and have neighborhoods there that are open in the plane. For an inward field any periodic trajectory meeting the open quadrant stays there, by the face inequalities and periodicity. The two isolation conventions for quadratic fields agree by [CycleIsolation.lean](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/CycleIsolation.lean).
4. The lower bound goes back to [Escher (1981)](https://doi.org/10.1016/0301-0104(81)87009-7), as cited by [Craciun and Erban, Lemma 6](https://arxiv.org/abs/2406.05057). We give sparse rational examples and a separate, formally checked mass-action realization of Gerko's perturbation of Shi's example. Its coordinate change adapts Goel §4.2.

The universal upper bound is a deduction from two recent works. The reaction minimum uses the additional three-reaction argument below. The project asks for four cycles in one of two classes. This rules out the quadratic option and is independent of the trimolecular option. There is no claim of a four-cycle certificate in this supplement.

## Where to start

| Question | Proof or check | Scope |
|---|---|---|
| Why are three reactions insufficient? | [Full argument](analysis/three-reactions.md) · [integer check](analysis/direct_boxes.py) | At most one positive limit cycle. Includes the no-Hopf question of Banaji, Boros and Hofbauer, §6. |
| Can four reactions reach three? | [Rates, return map and error analysis](certificates/verify9.md) · [checker](certificates/verify9.py) · [output](logs/verify9.txt) | Largest product size nine. All three cycles are hyperbolic. |
| Is the count robust to the proof method? | [Taylor proof](certificates/verify15.md) · [Fourier proof](certificates/FOURIER.md) | Two calculations for the same second four-reaction network with largest product size 15. |
| Can products be kept at size three or less? | [Five reactions](certificates/bounded_five.md) · [checker](certificates/bounded_five.py) | Three cycles. Also an algebraic weak focus with a transverse three-parameter unfolding. Whether four bounded-product reactions can give three cycles by any mechanism remains open here. |
| What if all six face coefficients are required to be strictly positive? | [Strict example and radial certificate method](certificates/README.md) | Six reactions are necessary and sufficient. This file also contains another four-reaction example. |
| What does Lean prove? | [Theorems](lean/Result.lean) · [proof audit](logs/result.txt) | Unconditional exact attainment in a rational network. All-network upper bound has Goel's statement as an explicit hypothesis. |
| Can one transport an arbitrary nest? | [Geometric proof](geometry/single-nest.md) · [examples](geometry/songling.md) | Independent sparse affine construction. This appendix is unnecessary for the sharp bound. |

The reaction counts refer to directed channels. Product size is the sum of the two product coefficients. We make no optimality claim for the number nine.

## Reproduction

Run commands from this directory. Python 3.12 with the standard library suffices for the principal certificates.

```sh
python3 -I -B -S certificates/verify9.py
python3 -B -S certificates/test9.py
python3 -I -B -S analysis/direct_boxes.py
python3 -I -B -S certificates/verify15.py
python3 -B -S certificates/fourier15.py
python3 -I -B -S certificates/verify.py
python3 -I -B -S certificates/bounded_five.py
python3 -I -B -S geometry/check_geometry.py
```

The [alternate run](logs/alternate9.txt) tests three intentionally invalid inputs, then changes precision to 248 bits, Taylor order to 54 and step size to 1/40. The same three return-map brackets pass.

The independent check in `analysis/verify_three.py` uses NumPy and SymPy. The symbolic identities in `analysis/verify_identities.py` use SymPy. The optional plot requires SciPy, Matplotlib and NumPy. Run `python3 -B portrait.py` from `certificates`. The plot has no role in the inference. The optional `python3 -I check_record.py` checks the registry report and two pinned source files over the network. Its offline mode is documented in the script.

### Formalization

With Git and elan, use a clean clone at the registered revision. The supplemental Lean code uses Lean 4.35.0 and the Mathlib revision in that clone. The build can take substantial time and disk space.

```sh
git clone https://github.com/agerko1729/hilbert-16-quadratic.git quadratic
git -C quadratic checkout --detach 01071278ca1967fa0933a0a9ba58d9a193069f71
(cd quadratic && lake exe cache get)
(cd lean && bash check.sh ../quadratic)
```

The `Solution` dependency uses the proof environment. The separate challenge file contains statement placeholders. The local audit prints the relevant definitions and axiom dependencies. `Network` models all six possible reactants and arbitrary pairs of natural numbers for products. `Chart`, `Realize`, `Persistence`, `Rationality` and `Attain` convert the modified Shi system into an explicit network. The first nest is inside the quadrant. An equilibrium enclosed by the remaining cycle has negative first coordinate, so that cycle cannot lie there. The global cap of four then gives exactly three positive cycles in the constructed network.

`Compact` derives the ODE and the vanishing homogeneous Jacobian determinant at (1,0) for the size-nine four-channel topology. Corollary 1.2 gives an unconditional upper bound of three on the entire plane for all its positive rates. `Sparse` and `Instances` supply upper bounds for the other examples. The general bound `Chemical.sharp` takes `Chemical.goelB` as input. The three-reaction uniqueness proof and the numerical existence certificates are separate mathematical arguments. No Lean proof of these is claimed.

### Project interface

Use the [biology repository](https://github.com/lefttosolve-bio/left-to-solve-biology/tree/40df138ebc9826807c54e5fa3d291dab0bddc7f5) at the indicated revision as BIO. From this directory, run `bash sandbox.sh "$BIO"` with the project's runner set up. The wrapper appends the certified count to the Taylor checker's output. The [local run](logs/sandbox.txt) used the project's unshare mode. Status 3 means agreement with the interval and a human review requirement. This problem has no machine-readable target. The exercise checks reproducibility only.

The biology problem is on the certified lane. Its pinned Lean version is 4.33.1. From this directory, run `(cd guard && bash guardcheck "$BIO")` to check an auxiliary algebra contract under the project's guard in an isolated copy. The contract covers identities in the three-reaction proof and the geometric appendix. The statement file has the placeholder prescribed by the guard. The proof file discharges the statement exactly. This is a local auxiliary contract, separate from the upstream problem. The full quadratic proof uses the different, pinned 4.35.0 environment above.

The research note and checks were prepared using OpenAI Codex (GPT-6) with parallel mathematical searches and cross-checks. All primary results and dependencies are identified above. No project review is implied.

### Sources and proof boundaries

The sparse proof uses [Banaji, Boros and Hofbauer (2024)](https://doi.org/10.1111/sapm.12639) for context and [Zegeling (2024), Theorem 3.3](https://doi.org/10.1515/anona-2024-0012) for the analytic uniqueness criterion. The argument is submitted for review. The exact sign checks verify only its polynomial subclaims. The supplementary affine appendix gives an alternative derivation of sparse representations and cites Galias and Tucker for the original Songling cycle count. The examples in the main table have their own independent certificates.
