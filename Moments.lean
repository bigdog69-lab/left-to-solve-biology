import Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
open Set MeasureTheory Real

/-!
U6. Integrating factor proof of a moment estimate for the positive linear
system on the pulse interval. Inputs are the exponential kernel bound,
the total input mass, and the two exponential moments.
-/

private theorem partial_bound {u : ℝ → ℝ} {s t r M : ℝ}
    (hu : Continuous u) (pos : ∀ t, 0 ≤ u t)
    (ht : t ≤ r) (hm : (∫ x in s..r, u x) ≤ M) :
    (∫ x in s..t, u x) ≤ M := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hu.intervalIntegrable s t) (hu.intervalIntegrable t r)] at hm
  exact (le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht (fun x _ => pos x))).trans hm

/-- Scalar Gronwall estimate for a primitive with nonnegative forcing.
The integrand f itself need not be nonnegative. -/
theorem weighted_gronwall {u w f : ℝ → ℝ} {s t k : ℝ}
    (hu : Continuous u) (hw : Continuous w) (hf : Continuous f)
    (pu : ∀ t, 0 ≤ u t) (pw : ∀ t, 0 ≤ w t)
    (hk : 0 ≤ k) (hst : s ≤ t)
    (bound : ∀ x ∈ Icc s t, f x ≤ w x + k*u x*(∫ y in s..x, f y)) :
    (∫ x in s..t, f x) ≤ exp (k*(∫ x in s..t, u x)) * (∫ x in s..t, w x) := by
  let A := fun x => ∫ y in s..x, u y
  let B := fun x => ∫ y in s..x, f y
  let F := fun x => exp (-(k*A x)) * B x
  let H := fun x => exp (-(k*A x)) * (f x - k*u x*B x)
  have dA (x : ℝ) : HasDerivAt A (u x) x :=
    intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable s x)
      (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
  have dB (x : ℝ) : HasDerivAt B (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable s x)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have cA : Continuous A := continuous_iff_continuousAt.mpr fun x => (dA x).continuousAt
  have cB : Continuous B := continuous_iff_continuousAt.mpr fun x => (dB x).continuousAt
  have cH : Continuous H := by unfold H; fun_prop
  have dF (x : ℝ) : HasDerivAt F (H x) x := by
    apply ((((dA x).const_mul k).neg.exp).mul (dB x)).congr_deriv
    simp only [H, Pi.neg_apply]
    ring
  have mono : (∫ x in s..t, H x) ≤ ∫ x in s..t, w x := by
    apply intervalIntegral.integral_mono_on hst (cH.intervalIntegrable s t)
      (hw.intervalIntegrable s t)
    intro x hx
    have ha : 0 ≤ A x := intervalIntegral.integral_nonneg hx.1 (fun y _ => pu y)
    have he : exp (-(k*A x)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk ha))
    exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (bound x hx)) (exp_nonneg _)).trans
      (mul_le_of_le_one_left (pw x) he)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => dF x) (cH.intervalIntegrable s t)] at mono
  have hz : F s = 0 := by simp [F,B]
  rw [hz, sub_zero] at mono
  change exp (-(k*A t)) * B t ≤ _ at mono
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)] at mono
  exact mono

/-- U6. A Volterra estimate with the exponential kernel and the two
moment bounds of U5 control the gain in the third component. -/
theorem weighted_growth {u l : ℝ → ℝ} {s r M : ℝ}
    (hu : Continuous u) (hl : Continuous l) (pos : ∀ t, 0 ≤ u t)
    (hsr : s ≤ r) (hm : (∫ t in s..r, u t) ≤ M)
    (wm : (∫ t in s..r, Real.exp (-(3/5)*t)*u t) ≤ 111/10)
    (wp : (∫ t in s..r, Real.exp ((3/5)*t)*u t) ≤ 6)
    (hv : ∀ t ∈ Set.Icc s r, l t ≤ 1 + ∫ x in s..t,
      (76/100)*Real.exp ((3/5)*(t-x))*(u x*l x)) :
    (∫ t in s..r, u t*l t) < M + 51*Real.exp ((76/100)*M) := by
  let k : ℝ := 76/100
  let z : ℝ := 3/5
  let w := fun x => exp (-z*x)*u x
  let v := fun x => exp (z*x)*u x
  let f := fun x => w x*l x
  let H := exp (k*M)*(111/10)
  have hk : 0 < k := by unfold k; norm_num
  have cw : Continuous w := by unfold w; fun_prop
  have cv : Continuous v := by unfold v; fun_prop
  have cf : Continuous f := cw.mul hl
  have pw (x : ℝ) : 0 ≤ w x := mul_nonneg (exp_nonneg _) (pos x)
  have pv (x : ℝ) : 0 ≤ v x := mul_nonneg (exp_nonneg _) (pos x)
  have vol (t : ℝ) (ht : t ∈ Icc s r) :
      l t ≤ 1 + k*exp (z*t)*(∫ x in s..t, f x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine (hv t ht).trans_eq (congrArg (fun y : ℝ => 1 + y) (intervalIntegral.integral_congr ?_))
    intro x _
    change k*exp (z*(t-x))*(u x*l x) = k*exp (z*t)*(exp (-z*x)*u x*l x)
    rw [show z*(t-x) = z*t + -z*x by ring, exp_add]
    ring
  have bound (t : ℝ) (ht : t ∈ Icc s r) :
      f t ≤ w t + k*u t*(∫ x in s..t, f x) := by
    refine (mul_le_mul_of_nonneg_left (vol t ht) (pw t)).trans_eq ?_
    have he : exp (-z*t)*exp (z*t) = 1 := by
      rw [← exp_add, show -z*t + z*t = 0 by ring, exp_zero]
    unfold w
    linear_combination k*u t*(∫ x in s..t, f x)*he
  have grow (t : ℝ) (ht : t ∈ Icc s r) : (∫ x in s..t, f x) ≤ H := by
    refine (weighted_gronwall hu cw cf pos pw hk.le ht.1
      (fun x hx => bound x ⟨hx.1,hx.2.trans ht.2⟩)).trans ?_
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (partial_bound hu pos ht.2 hm) hk.le)) (partial_bound cw pw ht.2 wm)
      (intervalIntegral.integral_nonneg ht.1 (fun x _ => pw x)) (exp_nonneg _)
  have hpt (t : ℝ) (ht : t ∈ Icc s r) : u t*l t ≤ u t + (k*H)*v t := by
    have h := mul_le_mul_of_nonneg_left (vol t ht) (pos t)
    have h' := mul_le_mul_of_nonneg_left (grow t ht) (mul_nonneg hk.le (pv t))
    unfold v at h' ⊢
    linarith only [h,h']
  have c : Continuous (fun x => k*H*v x) := continuous_const.mul cv
  have hh : (∫ x in s..r, u x*l x) ≤ (∫ x in s..r, u x + k*H*v x) :=
    intervalIntegral.integral_mono_on hsr ((hu.mul hl).intervalIntegrable s r)
      ((hu.add c).intervalIntegrable s r) hpt
  rw [intervalIntegral.integral_add (hu.intervalIntegrable s r) (c.intervalIntegrable s r),
    intervalIntegral.integral_const_mul] at hh
  refine hh.trans_lt (add_lt_add_of_le_of_lt hm ?_)
  have hH : 0 < H := by unfold H; positivity
  refine (mul_le_mul_of_nonneg_left wp (mul_pos hk hH).le).trans_lt ?_
  change k*H*6 < 51*exp (k*M)
  unfold H
  have hp := exp_pos (k*M)
  unfold k at hp ⊢
  linarith only [hp]

#print axioms weighted_gronwall
#print axioms weighted_growth

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
