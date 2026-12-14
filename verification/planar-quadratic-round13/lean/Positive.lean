import PositiveNine
import PositiveTen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Explicit primitives and paired-point uniqueness for positive trace.

The two results below prove the analytic comparison tests for the actual
functions in equations (11) and (12). They do not use a limit-cycle theorem.
-/

namespace Chemical.Positive
open Chemical.Matching Set
noncomputable section

def F9 (c d e x : ℝ) :=
  let A := (1+c)*x-c
  (-(1+e)*(A-1) + ((1+c)*d+e)*Real.log A + c^2*(1-1/A))/(1+c)^2

def F10 (c e x : ℝ) := ((e-1)*(x-1)+c*(1-1/x))/(1+c)

theorem Nine.primitive {c d e : ℝ} (h : Nine c d e) (x : ℝ) (hx : c/(1+c) < x) :
    HasStrictDerivAt (F9 c d e) (f9 c d e x) x := by
  let A := fun t : ℝ => (1+c)*t-c
  have hp : 0 < A x := (h.stripPos hx).2
  have hc := h.hc
  have hA : HasStrictDerivAt A (1+c) x := by
    convert (((hasStrictDerivAt_id x).const_mul (1+c)).fun_sub (hasStrictDerivAt_const x c))
      using 1
    · rfl
    ring
  have h1 := hasStrictDerivAt_const x (1:ℝ)
  have hu := (hA.fun_sub h1).const_mul (-(1+e))
  have hv := (hA.log hp.ne').const_mul ((1+c)*d+e)
  have hw := ((h1.div hA hp.ne').const_sub 1).const_mul (c^2)
  convert (((hu.fun_add hv).fun_add hw).div_const ((1+c)^2)) using 1
  · rfl
  unfold f9
  unfold A at *
  field_simp
  ring

theorem tenPrimitive (c e x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    HasStrictDerivAt (F10 c e) (f10 c e x) x := by
  have hi := hasStrictDerivAt_id x
  have h1 := hasStrictDerivAt_const x (1:ℝ)
  have hu := (hi.fun_sub h1).const_mul (e-1)
  have hv := ((h1.div hi hx.ne').const_sub 1).const_mul c
  convert (hu.fun_add hv).div_const (1+c) using 1
  · rfl
  unfold f10
  simp only [id_eq]
  field_simp
  ring

theorem test9 {c d e : ℝ} (h : Nine c d e) :
    (∀ ⦃a b p q : ℝ⦄, Pair (c/(1+c)) (F9 c d e) (Q9 c d e) a b →
      Pair (c/(1+c)) (F9 c d e) (Q9 c d e) p q → a = p ∧ b = q) ∧
    (∀ x : ℝ, 1 < x → 0 < deriv (fun z => Q9 c d e z * F9 c d e z) x) := by
  apply h.criteria h.primitive
  simp [F9]

theorem test10 {c d e : ℝ} (h : Ten c d e) :
    (∀ ⦃a b p q : ℝ⦄, Pair 0 (F10 c e) (Q10 c e) a b →
      Pair 0 (F10 c e) (Q10 c e) p q → a = p ∧ b = q) ∧
    (∀ x : ℝ, 1 < x → 0 < deriv (fun z => Q10 c e z * F10 c e z) x) := by
  apply h.criteria (fun _ hx => tenPrimitive _ _ _ h.hc hx)
  simp [F10]

end
#print axioms test9
#print axioms test10
end Chemical.Positive
