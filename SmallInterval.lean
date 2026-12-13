import Fast
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
In the filter gap the switched-off response has a decreasing weighted
derivative. This puts its minimum at an endpoint. When the response at
the left endpoint is above one, the same property holds for a primitive
of the response minus one. The two endpoint estimates then control the
input everywhere in the gap.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain

open Set Real

/-- The positive weight preserves the sign of the derivative, so a
nonnegative derivative forces increase to the left and a nonpositive
one forces decrease to the right. -/
theorem endpoints {W D : Path} {h l t : ℝ}
    (dW : ∀ x, HasDerivAt W (D x) x)
    (mono : AntitoneOn (fun x => exp (h*x)*D x) (Icc l t))
    {r : ℝ} (hr : r ∈ Icc l t) : W l ≤ W r ∨ W t ≤ W r := by
  rcases le_total 0 (D r) with ge|le
  · left
    have up : MonotoneOn W (Icc l r) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l r)
        (fun x _ => (dW x).continuousAt.continuousWithinAt)
        (fun x _ => (dW x).hasDerivWithinAt) ?_
      intro x hx
      have hs : x ∈ Icc l r := interior_subset hx
      exact nonneg_of_mul_nonneg_right
        ((mul_nonneg (exp_pos (h*r)).le ge).trans
          (mono ⟨hs.1,hs.2.trans hr.2⟩ hr hs.2)) (exp_pos _)
    exact up ⟨le_rfl,hr.1⟩ ⟨hr.1,le_rfl⟩ hr.1
  · right
    have down : AntitoneOn W (Icc r t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc r t)
        (fun x _ => (dW x).continuousAt.continuousWithinAt)
        (fun x _ => (dW x).hasDerivWithinAt) ?_
      intro x hx
      have hs : x ∈ Icc r t := interior_subset hx
      exact nonpos_of_mul_nonpos_right
        ((mono hr ⟨hr.1.trans hs.1,hs.2⟩ hs.1).trans
          (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le le)) (exp_pos _)
    exact down ⟨le_rfl,hr.2⟩ ⟨hr.2,le_rfl⟩ hr.2

/-- Once the switched-off response falls below one it stays below one.
Thus the accumulated excess above one is bounded from below by the
lesser of its two endpoint values. -/
theorem integral_endpoints {W D : Path} {h l t : ℝ}
    (hw : 1 ≤ W l) (dW : ∀ x, HasDerivAt W (D x) x)
    (mono : AntitoneOn (fun x => exp (h*x)*D x) (Icc l t))
    {r : ℝ} (hr : r ∈ Icc l t) :
    (0 ≤ ∫ x in l..r, W x - 1) ∨
    (∫ x in l..t, W x - 1) ≤ ∫ x in l..r, W x - 1 := by
  rcases le_or_gt 1 (W r) with ge|lt
  · left
    apply intervalIntegral.integral_nonneg hr.1
    intro x hx
    have sub : Icc l r ⊆ Icc l t := Icc_subset_Icc le_rfl hr.2
    exact sub_nonneg.mpr ((endpoints dW (mono.mono sub) hx).elim hw.trans ge.trans)
  · right
    have cw : Continuous W := continuous_iff_continuousAt.mpr fun x => (dW x).continuousAt
    have p : 0 ≤ ∫ x in r..t, -(W x - 1) := by
      apply intervalIntegral.integral_nonneg hr.2
      intro x hx
      have sub : Icc l x ⊆ Icc l t := Icc_subset_Icc le_rfl hx.2
      have e := endpoints dW (mono.mono sub) (show r ∈ Icc l x from ⟨hr.1,hx.1⟩)
      exact neg_nonneg.mpr (sub_nonpos.mpr
        ((e.resolve_left (fun g => lt.not_ge (hw.trans g))).trans lt.le))
    rw [intervalIntegral.integral_neg,neg_nonneg] at p
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((show Continuous (fun x => W x - 1) from cw.sub continuous_const).intervalIntegrable l r)
      ((show Continuous (fun x => W x - 1) from cw.sub continuous_const).intervalIntegrable r t)]
    exact add_le_of_nonpos_right p

private theorem exponential_square {x : ℝ} (hx : 11 ≤ x) :
    (10*x)^2 < exp (864/1000*x) := by
  have h₁ : 110 < exp (432/1000*11) := by
    have he : 271/100 ≤ exp 1 := by linarith only [exp_one_gt_d9]
    have h₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 271/100) he 4
    have h₈ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 94/1000+1)
      (add_one_le_exp (94/1000)) 8
    rw [show (432:ℝ)/1000*11 = (4:ℕ)*(1:ℝ)+(8:ℕ)*(94/1000:ℝ) by norm_num,
      exp_add, exp_nat_mul, exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num : (110:ℝ) < (271/100)^4*(94/1000+1)^8)
      (mul_le_mul h₄ h₈ (by norm_num) (by positivity))
  have h₂ : 10*x < exp (432/1000*x) := by
    rw [show 432/1000*x = 432/1000*11+432/1000*(x-11) by ring, exp_add]
    have e := mul_lt_mul_of_pos_right h₁ (exp_pos (432/1000*(x-11)))
    linarith only [hx,e,add_one_le_exp (432/1000*(x-11))]
  rw [show 864/1000*x = (2:ℕ)*(432/1000*x) by norm_num; ring,exp_nat_mul]
  exact pow_lt_pow_left₀ h₂ (by linarith only [hx]) (by norm_num)

private theorem exponential_decay {h a : ℝ} (hh : 0 < h) (ha : h ≤ a) (ha' : a ≤ 1/11) :
    12/10*exp (-(864/1000/h)) < 12/1000*a*h := by
  have hx : 11 ≤ 1/h := (le_div_iff₀ hh).mpr (by linarith only [ha,ha'])
  have big : 100 < h^2 * exp (864/1000/h) := by
    have e := mul_lt_mul_of_pos_left (exponential_square hx) (pow_pos hh 2)
    rw [show 864/1000*(1/h) = 864/1000/h by ring] at e
    refine lt_of_eq_of_lt ?_ e
    field_simp
    ring
  rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hh.le)
    (exp_pos (864/1000/h)).le
  linarith only [big,g]

/-- Endpoint lower bounds for the integrated inhibition force a small
actual input throughout the interval. This needs no restriction on the
length of the interval relative to the period. -/
theorem small_interval {u w W D : Path} {a h t₀ t : ℝ}
    (hh : 0 < h) (ha : h ≤ a) (ha' : a ≤ 1/11)
    (_ht : 0 ≤ t₀) (hw : 1 ≤ W t₀) (hc : u 0 ≤ 12/10)
    (hu : ∀ r, 0 < u r) (du : ∀ r, HasDerivAt u ((1-w r)*u r) r)
    (cw : Continuous w) (dW : ∀ x, HasDerivAt W (D x) x)
    (mono : AntitoneOn (fun x => exp (h*x)*D x) (Icc t₀ t))
    (le : ∀ r ∈ Icc t₀ t, W r ≤ w r)
    (e₁ : 864/1000 ≤ h*(∫ r in 0..t₀, w r - 1))
    (e₂ : 864/1000 ≤ h*((∫ r in 0..t₀, w r - 1) + ∫ r in t₀..t, W r - 1)) :
    ∀ r ∈ Icc t₀ t, u r ≤ 12/1000*a*h := by
  intro r hr
  have low : 864/1000 ≤ h*((∫ x in 0..t₀, w x - 1) + ∫ x in t₀..r, W x - 1) := by
    rcases integral_endpoints hw dW mono hr with left|right
    · exact e₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right left) hh.le)
    · exact e₂.trans (mul_le_mul_of_nonneg_left (add_le_add_right right _) hh.le)
  have cW : Continuous W := continuous_iff_continuousAt.mpr fun x => (dW x).continuousAt
  have large : 864/1000/h ≤ ∫ x in 0..r, w x - 1 := by
    rw [div_le_iff₀ hh,mul_comm _ h,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((show Continuous (fun x => w x - 1) from cw.sub continuous_const).intervalIntegrable 0 t₀)
        ((show Continuous (fun x => w x - 1) from cw.sub continuous_const).intervalIntegrable t₀ r)]
    refine low.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hh.le)
    exact intervalIntegral.integral_mono_on hr.1 ((show Continuous (fun x => W x - 1) from cW.sub continuous_const).intervalIntegrable _ _)
      ((show Continuous (fun x => w x - 1) from cw.sub continuous_const).intervalIntegrable _ _)
      (fun x hx => sub_le_sub (le x ⟨hx.1,hx.2.trans hr.2⟩) le_rfl)
  have dlog (s : ℝ) : HasDerivAt (fun x => -log (u x)) (w s - 1) s := by
    apply ((du s).log (hu s).ne').neg.congr_deriv
    rw [mul_div_cancel_right₀ _ (hu s).ne',neg_sub]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dlog x)
    ((show Continuous (fun x => w x - 1) from cw.sub continuous_const).intervalIntegrable 0 r)] at large
  have hlog : log (u r) ≤ log (u 0) + -(864/1000/h) := by linarith only [large]
  have h := exp_le_exp.mpr hlog
  rw [exp_log (hu r),exp_add,exp_log (hu 0)] at h
  exact (h.trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)).trans
    (exponential_decay hh ha ha').le

#print axioms endpoints
#print axioms integral_endpoints
#print axioms small_interval

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
