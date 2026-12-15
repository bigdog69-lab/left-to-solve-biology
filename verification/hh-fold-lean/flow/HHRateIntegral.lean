import HHVolterra
import HHSuper
import HHFoldSmooth
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
## Entire denominator of the two removable gate-rate quotients

The coefficient at degree k around z is the integral of
t^k exp(zt) / k! on the unit interval. This formula is nonsingular and
monotone in z for every k. We differentiate under the integral using
the derivative of superposition on continuous paths.
-/

noncomputable section
open Set HHVolterra HHFlow HHFold
open scoped Nat ContDiff
namespace HHRate
local notation "S" => Set.Icc (0 : ℝ) 1

private def clock : C(S,ℝ) := ⟨fun t => t,continuous_subtype_val⟩
private def lastV : C(S,ℝ) →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ⟨1, zero_le_one, le_rfl⟩).comp V
private def w (k : ℕ) : C(S,ℝ) := ⟨fun t => (t:ℝ)^k,continuous_subtype_val.pow k⟩
private def moment (k : ℕ) (z : ℝ) :=
  lastV (w k * superposition Real.exp Real.continuous_exp (z • clock))

/-- Normalized derivatives of the entire divided difference of exp. -/
def ecoef (k : ℕ) (z : ℝ) := moment k z / k !

private theorem moment_eq (k : ℕ) (z : ℝ) : moment k z =
    ∫ t in (0:ℝ)..1, t^k * Real.exp (z*t) := by
  unfold moment lastV
  rw [ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply, V_apply]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by exact zero_le_one)] at ht
  dsimp only
  rw [projIcc_of_mem _ ht]
  rfl

theorem ecoef_eq (k : ℕ) (z : ℝ) :
    ecoef k z = (∫ t in (0:ℝ)..1, t^k * Real.exp (z*t)) / k ! := by
  rw [ecoef, moment_eq]

private theorem moment_deriv (k : ℕ) (z : ℝ) :
    HasDerivAt (moment k) (moment (k+1) z) z := by
  have he := hasFDerivAt_superposition (K:=S) (f:=Real.exp)
    (show ContDiff ℝ 1 Real.exp from Real.contDiff_exp) (z • clock)
  have du := (hasDerivAt_id' z).smul_const clock
  rw [one_smul] at du
  have hd := lastV.hasFDerivAt.comp_hasDerivAt z ((he.comp_hasDerivAt z du).const_mul (w k))
  apply hd.congr_deriv
  unfold moment
  congr 1
  ext t
  change (t:ℝ)^k * (fderiv ℝ Real.exp (z * (t:ℝ))) (t:ℝ) =
    (t:ℝ)^(k+1) * Real.exp (z * (t:ℝ))
  rw [(Real.hasDerivAt_exp _).hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, pow_succ, mul_assoc]

theorem ecoef_deriv (k : ℕ) (z : ℝ) :
    HasDerivAt (ecoef k) ((k + 1 : ℝ) * ecoef (k+1) z) z := by
  apply ((moment_deriv k z).div_const (k ! : ℝ)).congr_deriv
  rw [ecoef, Nat.factorial_succ]
  push_cast
  field_simp

theorem ecoef_mono (k : ℕ) : Monotone (ecoef k) := by
  intro x y h
  rw [ecoef_eq, ecoef_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (by fun_prop : Continuous (fun t : ℝ => t^k * Real.exp (x*t))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun t : ℝ => t^k * Real.exp (y*t))).intervalIntegrable _ _
  intro t ht
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h ht.1))
    (pow_nonneg ht.1 _)

theorem ecoef_zero (z : ℝ) : ecoef 0 z = (psi z)⁻¹ := by
  rw [ecoef_eq, psi]
  by_cases hz : z = 0
  · simp [hz]
  simp only [pow_zero, one_mul,if_neg hz, inv_div, Nat.factorial_zero, Nat.cast_one, div_one]
  have hd (t : ℝ) : HasDerivAt (fun r => Real.exp (z*r)/z) (Real.exp (z*t)) t := by
    have h := (((hasDerivAt_id' t).const_mul z).exp).div_const z
    simpa only [mul_one,mul_div_cancel_right₀ _ hz] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (z*t)).intervalIntegrable _ _)]
  simp [sub_div]

theorem psi_ne (z : ℝ) : psi z ≠ 0 := by
  by_cases hz : z = 0
  · simp [hz,psi]
  rw [psi, if_neg hz]
  exact div_ne_zero hz (sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp hz))

theorem reciprocal (z : ℝ) : ecoef 0 z * psi z = 1 := by
  rw [ecoef_zero, inv_mul_cancel₀ (psi_ne z)]

theorem smooth_ecoef (k : ℕ) : ContDiff ℝ ∞ (ecoef k) := by
  induction k with
  | zero =>
    rw [show ecoef 0 = fun z => (psi z)⁻¹ from funext ecoef_zero]
    exact smooth_psi.inv psi_ne
  | succ k ih =>
    have e : ecoef (k+1) = fun z => deriv (ecoef k) z / ((k:ℝ)+1) := by
      funext z
      rw [(ecoef_deriv k z).deriv, mul_div_cancel_left₀ _ (by positivity)]
    rw [e]
    exact (contDiff_infty_iff_deriv.mp ih).2.div_const _

end HHRate
