import PositiveChange
import Matched

/-! Zegeling's paired-point and derivative tests for case (9). -/

namespace Chemical.Positive
open Chemical.Matching Set
noncomputable section

def f9 (c d e x : ℝ) :=
  (-(1+e) + ((1+c)*d+e)/((1+c)*x-c) + c^2/((1+c)*x-c)^2)/(1+c)
def g9 (c d e : ℝ) := restoring ((1+c)*d+e) c
def Q9 (c d e : ℝ) := raw (1-c-d) (2*c+d+(1+c)*e) (c*(d+e))

/-- The final condition is the arithmetic dichotomy for integer products. -/
structure Nine (c d e : ℝ) : Prop where
  hc : 0 ≤ c
  hd : 0 ≤ d
  trace : 0 < 1-c-d
  focus : (1-c-d)^2 < 4*((1+c)*d+e)
  arith : 0 < c → 0 < d+e → e = 0 ∨ (1+c)*(d+e) ≤ c*d

namespace Nine
variable {c d e : ℝ} (h : Nine c d e)
include h

theorem determinant : 0 < (1+c)*d+e := by
  linarith only [h.focus,sq_nonneg (1-c-d)]

theorem strip : c/(1+c) < 1 :=
  (div_lt_iff₀ (by linarith only [h.hc] : 0 < 1+c)).mpr (by linarith)

theorem stripPos {x : ℝ} (hx : c/(1+c) < x) : 0 < x ∧ 0 < (1+c)*x-c := by
  have hc := h.hc
  exact ⟨lt_of_le_of_lt (by positivity) hx,
    by linarith only [(div_lt_iff₀ (by positivity : 0 < 1+c)).mp hx]⟩

theorem gl {x : ℝ} (hx : c/(1+c) < x) (hx' : x < 1) : g9 c d e x < 0 := by
  have ⟨hx0,hA⟩ := h.stripPos hx
  have hp := h.determinant
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hx')) (by positivity)

theorem gr {x : ℝ} (hx : 1 < x) : 0 < g9 c d e x := by
  have ⟨hx0,hA⟩ := h.stripPos (h.strip.trans hx)
  have hp := h.determinant
  have hz := sub_pos.mpr hx
  unfold g9 restoring
  positivity

theorem falling : StrictAntiOn (f9 c d e) (Ioi (c/(1+c))) := by
  intro x ha y hb hxy
  have hc := h.hc
  have hp := h.determinant
  have hA := (h.stripPos ha).2
  have hB := (h.stripPos hb).2
  have hab : (1+c)*x-c < (1+c)*y-c := by gcongr
  unfold f9
  apply div_lt_div_of_pos_right _ (by positivity)
  apply add_lt_add_of_lt_of_le
  · exact add_lt_add_right (div_lt_div_of_pos_left hp hA hab) _
  · gcongr

theorem well {F : ℝ → ℝ} (hF : ∀ x, c/(1+c) < x → HasStrictDerivAt F (f9 c d e x) x) :
    Well (c/(1+c)) ((1+c)*d+e) F (f9 c d e) (g9 c d e) (Q9 c d e) := by
  have hc := h.hc
  refine ⟨h.strip, h.determinant, hF, h.falling, ?_, fun _ => h.gl, fun _ => h.gr, ?_, ?_⟩
  · unfold f9
    rw [show (1+c)*1-c=1 by ring, one_pow, div_one, div_one]
    apply div_neg_of_neg_of_pos _ (by positivity)
    linarith only [mul_pos (by positivity : 0 < 1+c) h.trace]
  · intro x hx hx'
    have ⟨hx0,hA⟩ := h.stripPos hx
    have h1 := sub_ne_zero.mpr hx'
    unfold Q9 raw g9 restoring f9
    field_simp
    ring
  · intro x hx hx'
    exact (diffRaw (τ := 1-c-d) (C := 2*c+d+(1+c)*e)
      (B := c*(d+e)) (h.stripPos hx).1.ne' hx').differentiableAt

private theorem coefficientFacts :
    0 < 2*c+d+(1+c)*e + c*(d+e) ∧
    0 < 2*c+d+(1+c)*e - c*(d+e) ∧
    0 < 2*c+d+(1+c)*e - 2*c*(d+e) := by
  have hc := h.hc
  have hd := h.hd
  have ht := h.trace
  have hk := h.determinant
  have hd1 : 0 < 1-d := by linarith
  have hc1 : 0 < 1-c := by linarith
  have hl : 0 < 1-(1+c)*d := by linarith only [ht,mul_nonneg hc hd1.le]
  refine ⟨?_,?_,?_⟩
  · linarith only [show 0 < (1+2*c)*((1+c)*d+e) + 2*c*(1-(1+c)*d) by positivity]
  · linarith only [show 0 < ((1+c)*d+e) + 2*c*(1-d) by positivity]
  · linarith only [show 0 < (1-c)*((1+c)*d+e) + c*(2*(1-d)+c*d) by positivity]

theorem productNeg (x : ℝ) (hx : 1 < x) :
    deriv (fun z => (z-1)*Q9 c d e z) x < 0 := by
  have hx' : 0 < x := by linarith
  obtain ⟨h1,h2,_⟩ := h.coefficientFacts
  unfold Q9
  rw [diffRawProduct hx'.ne' hx.ne']
  apply div_neg_of_neg_of_pos _ (by positivity)
  linarith only [h2,mul_pos h1 (sub_pos.mpr hx)]

theorem derivPos (x : ℝ) (hx : 1 < x) : 0 < deriv (Q9 c d e) x := by
  have hx' : 0 < x := by linarith
  obtain ⟨h1,h2,h3⟩ := h.coefficientFacts
  have C : 0 < 2*c+d+(1+c)*e := by linarith
  have hτ := h.trace
  have hnx := sub_pos.mpr hx
  have hn : 0 < (2*c+d+(1+c)*e)*x-2*(c*(d+e)) :=
    by linarith only [h3,mul_pos C hnx]
  unfold Q9
  rw [(diffRaw hx'.ne' hx.ne').deriv]
  positivity

theorem slopes (a b : ℝ) (ha : c/(1+c) < a) (ha' : a < 1)
    (hb : 1 < b) (he : Q9 c d e a = Q9 c d e b) :
    deriv (Q9 c d e) a / g9 c d e a < deriv (Q9 c d e) b / g9 c d e b := by
  by_cases hs : 0 < c ∧ 0 < d+e ∧ e = 0
  · obtain ⟨hc,hd,rfl⟩ := hs
    have hf : (1-c-d)^2 < 4*(1+c)*d := by linarith only [h.focus]
    simp only [Q9,mul_zero,add_zero] at he ⊢
    exact exceptionalSlopes hc (by linarith) h.determinant ha ha' hb h.trace hf he
  have hτ := h.trace
  have hc := h.hc
  have hd := h.hd
  obtain ⟨h1,h2,_⟩ := h.coefficientFacts
  have C : 0 < 2*c+d+(1+c)*e := by linarith
  have ⟨ha0,hA⟩ := h.stripPos ha
  have hn : 0 < (2*c+d+(1+c)*e)*a-2*(c*(d+e)) := by
    rcases le_or_gt (c*(d+e)) 0 with hlo|hhi
    · linarith only [hlo,mul_pos C ha0]
    have hc' : 0 < c := lt_of_le_of_ne hc (fun heq => by rw [← heq,zero_mul] at hhi; exact lt_irrefl _ hhi)
    have hk := pos_of_mul_pos_right hhi hc
    have hj := (h.arith hc' hk).resolve_left (fun he0 => hs ⟨hc',hk,he0⟩)
    have hJ : 0 < 2*c-c*d-(1+c)*(d+e) :=
      by linarith only [hj,mul_pos hc' (show 0 < 1-d by linarith)]
    apply pos_of_mul_pos_right _ (show 0 ≤ 1+c by positivity)
    linarith only [mul_pos C hA,mul_pos hc' hJ]
  have haQ : 0 < deriv (Q9 c d e) a := by
    have ha1 := sub_ne_zero.mpr ha'.ne
    unfold Q9
    rw [(diffRaw ha0.ne' ha'.ne).deriv]
    positivity
  exact lt_trans (div_neg_of_pos_of_neg haQ (h.gl ha ha'))
    (div_pos (h.derivPos b hb) (h.gr hb))

theorem criteria {F : ℝ → ℝ} (hF : ∀ x, c/(1+c) < x → HasStrictDerivAt F (f9 c d e x) x)
    (h1 : F 1 = 0) :
    (∀ ⦃a b p q : ℝ⦄, Pair (c/(1+c)) F (Q9 c d e) a b →
      Pair (c/(1+c)) F (Q9 c d e) p q → a = p ∧ b = q) ∧
    (∀ x : ℝ, 1 < x → 0 < deriv (fun z => Q9 c d e z * F z) x) :=
  (h.well hF).criteria h.slopes h1 h.derivPos h.productNeg

end Nine
end
#print axioms Nine.criteria
end Chemical.Positive
