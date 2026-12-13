import Coefficient

/-!
The pointwise estimates for both choices of weight in S.
The orbital upper bounds on q' and q' B / D are hypotheses.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.SecondWeight
open Coefficient

/-- Positivity of the bracket in the shifted weight integral of S3. -/
theorem high_bracket {c L m s w B D : ℝ}
    (hc : 1/2 ≤ c) (hl : 0 < L) (hs : s = c + L) (hm : m ≤ 7*c)
    (hw : w < L*(m+1/8-L)) (hb : 0 ≤ B) (hd : 0 < D) (hg : w*B < 4*D) :
    0 < D + (s - 3*w/(2*s+1))*B/2 := by
  have hc0 : 0 < c := by linarith only [hc]
  have hs0 : 0 < s := by linarith only [hs,hc,hl]
  have hden : 0 < 2*s+1 := by positivity
  by_cases h : w ≤ 0
  · have h1 : 3*w/(2*s+1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (by linarith only [h]) hden.le
    linarith only [hd,mul_nonneg (sub_nonneg.mpr (h1.trans hs0.le)) hb]
  have hw0 : 0 < w := lt_of_not_ge h
  have h1 : w < 5*s^2/3 := by
    have hU : m+1/8-L ≤ 15/2*c-L := by linarith only [hc,hm]
    have hh : 0 < (32*L-25*c)^2+15*c^2 := by positivity
    rw [hs]
    linarith only [hw,mul_le_mul_of_nonneg_left hU hl.le,hh]
  have h2 : s * (3/(2*s+1)-1/2) < 3/5 := by
    have hh : 0 < (20*s-13)^2+71 := by positivity
    field_simp
    linarith only [hh]
  have h3 : 3*w/(2*s+1) - w/2 < s := by
    have aux : w * (s * (3/(2*s+1)-1/2)) < s^2 := by
      linarith only [mul_lt_mul_of_pos_left h2 hw0,h1]
    apply lt_of_mul_lt_mul_left _ hs0.le
    have eq : s*(3*w/(2*s+1)-w/2) = w*(s*(3/(2*s+1)-1/2)) := by ring
    rw [eq, ← sq]
    exact aux
  linarith only [mul_le_mul_of_nonneg_right h3.le hb,hg]

private def pol (s L k : ℝ) :=
  2*s^2*(s^2+k) - L*(13/8-L)*(3*(9/100)*s^2 + ((9/100)^2+8*k)*s + 3*(9/100)*k)

private theorem pos_aux {L z : ℝ} (hl : 0 < L) (hz : 0 ≤ z) :
    0 < pol (1/2+L+z) L (7/20) := by
  by_cases h : L ≤ 1/3
  · have hx : 0 < (3:ℝ)/10-135173*L/160000 := by linarith only [h]
    have hp : 0 ≤ pol (1/2+L+z) L (7/20) - (3/10-135173*L/160000) := by
      unfold pol
      ring_nf
      positivity
    linarith only [hx,hp]
  · have hy : 0 < L-1/3 := by linarith only [h]
    suffices h' : ∀ y : ℝ, 0 < y → 0 < pol (1/2+(1/3+y)+z) (1/3+y) (7/20) by
      simpa using h' (L-1/3) hy
    intro y hy'
    unfold pol
    ring_nf
    positivity

private theorem pos_pol {s L k : ℝ} (hl : 0 < L) (hs : 1/2+L ≤ s) (hk : 0 < k)
    (hk' : k < 7/20) : 0 < pol s L k := by
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le hs
  have h1 : 0 < pol (1/2+L+z) L 0 := by
    unfold pol
    ring_nf
    positivity
  have h2 := pos_aux hl hz
  have h3 := mul_pos h1 (sub_pos.mpr hk')
  have h4 := mul_pos h2 hk
  unfold pol at *
  linarith only [h3,h4]

/-- Coefficient comparison for the original weight in S5. -/
theorem low_coefficient {p d k m s L w : ℝ} (hp : 0 < p) (hp' : p ≤ 1/4)
    (hm : m ≤ 3/2) (hd : 0 < d) (he : (1+d)*(d^2+d+p) = p*m)
    (hk : k = d^2+d+p) (hl : 0 < L) (hs : 1/2+L ≤ s) (hw : w < L*(m+1/8-L)) :
    w * numer d k s < s*(2*s+d)*denom d k s := by
  have hd' : d < 9/100 := by
    by_contra! h
    have h1 : (9/100:ℝ)^2 ≤ d^2 := by nlinarith only [h]
    have h2 := mul_le_mul (add_le_add_right h (1:ℝ))
      (add_le_add_left (add_le_add h1 h) p) (by positivity) (by positivity)
    linarith only [he,h2,hp',mul_le_mul_of_nonneg_left hm hp.le]
  have hk0 : 0 < k := by rw [hk]; positivity
  have hku : k < 7/20 := by nlinarith only [hd,hd',hp',hk]
  have hs0 : 0 < s := by linarith only [hl,hs]
  have hn : 0 < numer d k s := by unfold numer; positivity
  have hr : 0 < s*(2*s+d)*denom d k s := by unfold denom; positivity
  by_cases h : w ≤ 0
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h hn.le) hr
  have hw' : w < L*(13/8-L) := by
    linarith only [hw,mul_le_mul_of_nonneg_left hm hl.le]
  have hx : numer d k s ≤ 3*(9/100)*s^2 + ((9/100)^2+8*k)*s + 3*(9/100)*k := by
    unfold numer
    have h2 : d^2 ≤ (9/100)^2 := by nlinarith only [hd,hd']
    linarith only [mul_le_mul_of_nonneg_right hd'.le (sq_nonneg s),
      mul_le_mul_of_nonneg_right h2 hs0.le,mul_le_mul_of_nonneg_right hd'.le hk0.le]
  have hxx := mul_le_mul_of_nonneg_left hx (le_of_not_ge h)
  have hp0 := pos_pol hl hs hk0 hku
  unfold pol at hp0
  have hu : 2*s^2*(s^2+k) ≤ s*(2*s+d)*denom d k s := by
    unfold denom
    rw [← sub_nonneg]
    ring_nf
    positivity
  linarith only [hp0,hu,hxx,mul_lt_mul_of_pos_right hw' (hn.trans_le hx)]

#print axioms high_bracket
#print axioms low_coefficient
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.SecondWeight
