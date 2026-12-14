import PositiveChange
import Matched

/-! Zegeling's paired-point and derivative tests for case (10). -/

namespace Chemical.Positive
open Chemical.Matching Set
noncomputable section

def f10 (c e x : ℝ) := (e-1+c/x^2)/(1+c)
def g10 (c d e x : ℝ) := ((1+c)*d-e)*(x-1/x)/(1+c)^2
def Q10 (c e x : ℝ) := -c/x - (1-c-e)*x/(x^2-1)

structure Ten (c d e : ℝ) : Prop where
  hc : 0 < c
  trace : 0 < 1-c-e
  det : 0 < (1+c)*d-e

theorem diffQ10 {c e x : ℝ} (hx : 0 < x) (h : x ≠ 1) :
    HasDerivAt (Q10 c e) (c/x^2 + (1-c-e)*(x^2+1)/(x^2-1)^2) x := by
  have h1 : x^2-1 ≠ 0 := by
    rw [show x^2-1=(x-1)*(x+1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h) (by positivity)
  have hi := hasDerivAt_id' x
  have ha := (hasDerivAt_const x (-c)).div hi hx.ne'
  have hb := (hi.const_mul (1-c-e)).div ((hi.pow 2).sub_const 1) h1
  convert ha.sub hb using 1
  · rfl
  simp only [Nat.cast_ofNat, Pi.pow_apply, pow_one, Nat.reduceSub]
  field_simp
  ring

namespace Ten
variable {c d e : ℝ} (h : Ten c d e)
include h

theorem gl {x : ℝ} (hx : 0 < x) (hx' : x < 1) : g10 c d e x < 0 := by
  have hc := h.hc
  have hlt : x < 1/x :=
    (lt_div_iff₀ hx).mpr (by nlinarith)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.det (sub_neg.mpr hlt)) (by positivity)

theorem gr {x : ℝ} (hx : 1 < x) : 0 < g10 c d e x := by
  have hc := h.hc
  have hx' : 0 < x := by linarith
  have hlt : 1/x < x :=
    (div_lt_iff₀ hx').mpr (by nlinarith)
  exact div_pos (mul_pos h.det (sub_pos.mpr hlt)) (by positivity)

theorem falling : StrictAntiOn (f10 c e) (Ioi 0) := by
  intro x ha y hb hxy
  have hc := h.hc
  change 0 < x at ha
  unfold f10
  apply div_lt_div_of_pos_right _ (by positivity)
  exact add_lt_add_right (div_lt_div_of_pos_left hc (by positivity) (by gcongr)) _

theorem well {F : ℝ → ℝ} (hF : ∀ x, 0 < x → HasStrictDerivAt F (f10 c e x) x) :
    Well 0 (((1+c)*d-e)/(1+c)) F (f10 c e) (g10 c d e) (Q10 c e) := by
  have hc := h.hc
  refine ⟨zero_lt_one, div_pos h.det (by positivity), hF, h.falling, ?_, fun _ => h.gl,
    fun _ => h.gr, ?_, fun _ hx hx' => (diffQ10 hx hx').differentiableAt⟩
  · unfold f10
    rw [one_pow, div_one]
    exact div_neg_of_neg_of_pos (by linarith only [h.trace]) (by positivity)
  · intro x hx hx'
    have h1 : x^2-1 ≠ 0 := by
      rw [show x^2-1=(x-1)*(x+1) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hx') (by positivity)
    unfold Q10 g10 f10
    field_simp
    ring

omit h in
theorem productNeg {c e : ℝ} (hc : 0 < c) (hτ : 0 < 1-c-e) (x : ℝ) (hx : 1 < x) :
    deriv (fun z => (z-1)*Q10 c e z) x < 0 := by
  have hx' : 0 < x := by linarith
  have h1 := sub_pos.mpr hx
  have hn : x^2-1 ≠ 0 := by
    rw [show x^2-1=(x-1)*(x+1) by ring]
    positivity
  change deriv ((fun z : ℝ => z - 1) * Q10 c e) x < 0
  rw [(((hasDerivAt_id' x).sub_const 1).mul (diffQ10 (c:=c) (e:=e) hx' hx.ne')).deriv]
  apply lt_of_eq_of_lt _ (show -(c/x^2 + (1-c-e)/(x+1)^2) < 0 by
    exact neg_neg_of_pos (by positivity))
  unfold Q10
  field_simp
  ring

omit h in
theorem derivPos {c e x : ℝ} (hc : 0 < c) (hτ : 0 < 1-c-e) (hx : 0 < x) (hn : x ≠ 1) :
    0 < deriv (Q10 c e) x := by
  have h1 : x^2-1 ≠ 0 := by
    rw [show x^2-1=(x-1)*(x+1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hn) (by positivity)
  rw [(diffQ10 hx hn).deriv]
  positivity

theorem slopes (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 1 < b)
    (_he : Q10 c e a = Q10 c e b) :
    deriv (Q10 c e) a / g10 c d e a < deriv (Q10 c e) b / g10 c d e b :=
  lt_trans (div_neg_of_pos_of_neg (derivPos h.hc h.trace ha ha'.ne) (h.gl ha ha'))
    (div_pos (derivPos h.hc h.trace (by linarith) hb.ne') (h.gr hb))

theorem criteria {F : ℝ → ℝ} (hF : ∀ x, 0 < x → HasStrictDerivAt F (f10 c e x) x)
    (h1 : F 1 = 0) :
    (∀ ⦃a b p q : ℝ⦄, Pair 0 F (Q10 c e) a b →
      Pair 0 F (Q10 c e) p q → a = p ∧ b = q) ∧
    (∀ x : ℝ, 1 < x → 0 < deriv (fun z => Q10 c e z * F z) x) :=
  (h.well hF).criteria h.slopes h1
    (fun _ hx => derivPos h.hc h.trace (by linarith) hx.ne') (productNeg h.hc h.trace)

end Ten
end
#print axioms Ten.criteria
end Chemical.Positive
