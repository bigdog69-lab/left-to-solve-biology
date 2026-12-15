import HHRateIntegral

/-!
## Backward recurrence for the exponential moments

A coarse bound at a large index propagates to all lower indices
without ever dividing by the voltage argument. Each update is a
linear expression in the preceding enclosure and in the exponential.
-/
noncomputable section
open Set
namespace HHRate

def radMoment (k : ℕ) (z : ℝ) := ∫ t in (0:ℝ)..1, t^k * Real.exp (z*t)

theorem ecoef_radMoment (k : ℕ) (z : ℝ) :
    ecoef k z = radMoment k z / k.factorial := ecoef_eq k z

theorem radMoment_bounds (k : ℕ) (z : ℝ) :
    0 ≤ radMoment k z ∧ radMoment k z ≤ max 1 (Real.exp z) := by
  constructor
  · apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    exact mul_nonneg (pow_nonneg ht.1 _) (Real.exp_pos _).le
  · have cm : (∫ _t in (0:ℝ)..1, max 1 (Real.exp z)) = max 1 (Real.exp z) := by
      simp
    refine le_trans ?_ cm.le
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact (by fun_prop : Continuous fun t : ℝ => t^k * Real.exp (z*t)).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
    intro t ht
    apply (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ ht.1 ht.2)).trans
    rcases le_total z 0 with hz|hz
    · exact le_max_of_le_left (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz ht.1))
    · exact le_max_of_le_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right hz ht.2))

theorem radMoment_step (k : ℕ) (z : ℝ) :
    radMoment k z = (Real.exp z - z * radMoment (k+1) z) / ((k:ℝ)+1) := by
  let a (t : ℝ) := ((k:ℝ)+1) * (t^k * Real.exp (z*t))
  let b (t : ℝ) := z * (t^(k+1) * Real.exp (z*t))
  have d (t : ℝ) : HasDerivAt (fun x => x^(k+1) * Real.exp (z*x)) (a t + b t) t := by
    apply (((hasDerivAt_id' t).pow (k+1)).mul ((hasDerivAt_id' t).const_mul z).exp).congr_deriv
    dsimp only [a,b]
    simp only [Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_succ]
    ring
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := by unfold b; fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _ => d t) ((ca.add cb).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (ca.intervalIntegrable _ _) (cb.intervalIntegrable _ _)] at e
  dsimp only [a,b] at e
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,one_pow,mul_one,
    one_mul,zero_pow (Nat.succ_ne_zero _),zero_mul,sub_zero] at e
  rw [eq_div_iff (by positivity)]
  unfold radMoment
  linarith

#print axioms HHRate.radMoment_step
end HHRate
