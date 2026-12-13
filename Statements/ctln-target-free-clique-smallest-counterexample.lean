import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic

namespace Five

/-- CTLN weights in the missing-edge convention. -/
noncomputable def weight (N : Fin 5 → Fin 5 → ℤ) (ε δ : ℝ) (i j : Fin 5) : ℝ :=
  if i = j then 0 else if N i j = 1 then -1-δ else -1+ε

/-- zI − J for the active CTLN Jacobian J = −I + W. -/
noncomputable def charMatrix (N : Fin 5 → Fin 5 → ℤ) (ε δ : ℝ) (z : ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => (if i = j then z+1 else 0) - (weight N ε δ i j : ℂ)

end Five

open Five

/-- Part (a) only. A 1 in N i j represents a missing arc j → i.
Every linearly stable full-support fixed point on five neurons is
supported on a clique, automatically target-free on all five vertices.
The weights may be real. The question for smaller supports is already
known and the standard-parameter existence question is separate. -/
theorem Bio.ctln_target_free_clique_smallest_counterexample.statement (N : Fin 5 → Fin 5 → ℤ) (ε δ θ : ℝ) (x : Fin 5 → ℝ)
    (hdiag : ∀ i, N i i = 0) (hbits : ∀ i j, N i j = 0 ∨ N i j = 1)
    (he : 0 < ε) (hd : 0 < δ) (hl : ε < δ / (1 + δ)) (_hθ : 0 < θ)
    (hx : ∀ i, 0 < x i)
    (hfix : ∀ i, x i = max 0 (θ + ∑ j, weight N ε δ i j * x j))
    (hst : ∀ z : ℂ, (charMatrix N ε δ z).det = 0 → z.re < 0) :
    ∀ i j, N i j = 0 := by sorry
