import MomentData
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! U5. Negative-time pulse envelope from the growth equation for u and
the first filter for w. The rising-barrier hypothesis here is the
linear consequence w' ≥ 0.68 (w − 0.05) on the final tenth-to-crest arc. -/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.High
open Real Set

private theorem exp_thirteen : exp (13/10) < 373/100 := by
  have e := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
  have h : exp (1/10) ≤ 10/9 := by linarith only [e]
  have h' := pow_le_pow_left₀ (exp_pos _).le h 3
  rw [show (13:ℝ)/10 = 1 + (3:ℕ)*((1:ℝ)/10) by norm_num,exp_add,exp_nat_mul]
  have he : exp 1 ≤ 2719/1000 := by linarith only [exp_one_lt_d9]
  exact lt_of_le_of_lt (mul_le_mul he h' (pow_nonneg (exp_pos _).le _) (by norm_num))
    (by norm_num)

private theorem exp_nine : exp (9/8) ≤ 325/100 := by
  have e := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
  rw [show (9:ℝ)/8 = 1 + 1/8 by norm_num,exp_add]
  have he : exp 1 ≤ 2719/1000 := by linarith only [exp_one_lt_d9]
  exact le_trans (mul_le_mul he e (exp_pos _).le (by norm_num)) (by norm_num)

private theorem exp_line {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 13/10) :
    exp x ≤ 1 + 21/10*x := by
  rcases hx.eq_or_lt with e|p
  · rw [← e,exp_zero]
    norm_num
  have h := convexOn_exp.secant_mono (mem_univ (0:ℝ)) (mem_univ x) (mem_univ (13/10))
    p.ne' (by norm_num) hx'
  rw [sub_zero,sub_zero,exp_zero,div_le_div_iff₀ p (by norm_num)] at h
  linarith only [h,mul_le_mul_of_nonneg_right exp_thirteen.le hx]

private theorem growth {f d : ℝ → ℝ} {l r : ℝ}
    (h : l ≤ r) (df : ∀ x, HasDerivAt f (d x) x)
    (hp : ∀ x ∈ Icc l r, 0 ≤ d x) : f l ≤ f r := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f' := d)
    (convex_Icc l r) cf.continuousOn
    (fun x _ => (df x).hasDerivWithinAt) (fun x hx => hp x (interior_subset hx))
  exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

private theorem log_deriv {u w : ℝ → ℝ} (hu : ∀ t, 0 < u t)
    (du : ∀ t, HasDerivAt u ((1-w t)*u t) t) (x : ℝ) :
    HasDerivAt (fun y => log (u y)) (1-w x) x := by
  apply ((du x).log (hu x).ne').congr_deriv
  exact mul_div_cancel_right₀ _ (hu x).ne'

/-- Before the one-tenth crossing, the positive forcing in w' + hw = v
bounds w backwards. Convexity then controls the accumulated effect on u. -/
private theorem early {u v w : ℝ → ℝ} {σ h : ℝ} (hh : 0 < h) (hu : ∀ t, 0 < u t) (hv : ∀ t, 0 ≤ v t)
    (du : ∀ t, HasDerivAt u ((1-w t)*u t) t)
    (dw : ∀ t, HasDerivAt w (v t-h*w t) t)
    (hσ : w σ = 1/10) {t : ℝ} (ht : t ∈ Icc (σ-(13/10)/h) σ) :
    log (u t) ≤ log (u σ) + 79/100*(t-σ) := by
  have bound (y : ℝ) (hy : y ≤ σ) : w y ≤ exp (h*(σ-y))/10 := by
    have der (x : ℝ) : HasDerivAt (fun r => exp (h*(r-y))*w r)
        (exp (h*(x-y))*v x) x := by
      apply (((((hasDerivAt_id' x).sub_const y).const_mul h).exp).mul (dw x)).congr_deriv
      ring
    have h' := growth hy der (fun x _ => mul_nonneg (exp_pos _).le (hv x))
    rw [sub_self,mul_zero,exp_zero,one_mul,hσ] at h'
    linarith only [h']
  have der (x : ℝ) : HasDerivAt
      (fun r => log (u r)-r-exp (h*(σ-r))/(10*h))
      (exp (h*(σ-x))/10-w x) x := by
    apply (((log_deriv hu du x).sub (hasDerivAt_id' x)).sub
      (((((hasDerivAt_id' x).const_sub σ).const_mul h).exp).div_const (10*h))).congr_deriv
    field_simp
    ring
  have h' := growth ht.2 der (fun x hx => sub_nonneg.mpr (bound x hx.2))
  rw [sub_self,mul_zero,exp_zero] at h'
  have he := exp_line (mul_nonneg hh.le (sub_nonneg.mpr ht.2))
    ((mul_comm _ _).trans_le ((le_div_iff₀ hh).mp (by linarith only [ht.1])))
  have hd : 0 < 10*h := by positivity
  have hc : exp (h*(σ-t))/(10*h) ≤ 1/(10*h)+21/100*(σ-t) := by
    rw [div_le_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne']
    linarith only [he]
  linarith only [h',hc]

/-- Along the last part of the rise, w − 0.21 ≤ 1.25 w'. This gives
a loss of at most 9/8 in the logarithmic envelope. -/
private theorem final_rise {u v w : ℝ → ℝ} {σ h : ℝ} (hu : ∀ t, 0 < u t)
    (du : ∀ t, HasDerivAt u ((1-w t)*u t) t)
    (dw : ∀ t, HasDerivAt w (v t-h*w t) t)
    (h0 : w 0 = 1)
    (hr : ∀ t ∈ Icc σ 0, w t ∈ Icc (1/10) 1 ∧ 68/100*(w t-5/100) ≤ v t-h*w t)
    {t : ℝ} (ht : t ∈ Icc σ 0) :
    log (u t) ≤ log (u 0) ∧ log (u t) ≤ log (u 0) + 9/8 + 79/100*t := by
  have hsub : Icc t 0 ⊆ Icc σ 0 := Icc_subset_Icc_left ht.1
  have der (x : ℝ) : HasDerivAt
      (fun y => log (u y)-79/100*y+5/4*w y)
      (21/100-w x+5/4*(v x-h*w x)) x := by
    apply (((log_deriv hu du x).sub ((hasDerivAt_id' x).const_mul (79/100))).add
      ((dw x).const_mul (5/4))).congr_deriv
    ring
  refine ⟨growth (f := fun y => log (u y)) ht.2 (log_deriv hu du)
    (fun x hx => sub_nonneg.mpr (hr x (hsub hx)).1.2),?_⟩
  have h' := growth ht.2 der (by
    intro x hx
    obtain ⟨hw,hv⟩ := hr x (hsub hx)
    linarith only [hw.2,hv])
  rw [h0] at h'
  linarith only [h',(hr t ht).1.1]

/-- U5, in the form required by MomentData.before. -/
theorem before {u v w : ℝ → ℝ} {σ h s₀ : ℝ} (hh : 0 < h) (hs : σ ≤ 0) (hs₀ : σ-(13/10)/h ≤ s₀)
    (hu : ∀ t, 0 < u t) (hv : ∀ t, 0 ≤ v t)
    (du : ∀ t, HasDerivAt u ((1-w t)*u t) t)
    (dw : ∀ t, HasDerivAt w (v t-h*w t) t)
    (hc : u 0 ≤ 65/100) (h0 : w 0 = 1) (hσ : w σ = 1/10)
    (hr : ∀ t ∈ Icc σ 0, w t ∈ Icc (1/10) 1 ∧ 68/100*(w t-5/100) ≤ v t-h*w t) :
    ∀ t ∈ Icc s₀ 0, u t ≤ 65/100 * min 1 (325/100 * exp (79/100*t)) := by
  intro t ht
  have hlog : log (u t) ≤ log (u 0) ∧ log (u t) ≤ log (u 0) + 9/8 + 79/100*t := by
    rcases le_total σ t with ht'|ht'
    · exact final_rise hu du dw h0 hr ⟨ht',ht.2⟩
    have he := early hh hu hv du dw hσ (t:=t) ⟨hs₀.trans ht.1,ht'⟩
    have hr' := final_rise hu du dw h0 hr (t:=σ) ⟨le_rfl,hs⟩
    exact ⟨by linarith only [he,ht',hr'.1],by linarith only [he,hr'.2]⟩
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 65/100),mul_one]
  apply le_min (((log_le_log_iff (hu t) (hu 0)).mp hlog.1).trans hc)
  have e := (log_le_iff_le_exp (hu t)).mp hlog.2
  rw [exp_add,exp_add,exp_log (hu 0),mul_assoc] at e
  exact e.trans (mul_le_mul hc (mul_le_mul_of_nonneg_right exp_nine (exp_pos _).le)
    (mul_pos (exp_pos _) (exp_pos _)).le (by norm_num))

#print axioms before
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.High
