import HHRateIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
## Error bounds for finite sums in the gate-rate calculations

At the first omitted term N the hypothesis on the argument ensures
that all subsequent ratios are at most one half. The estimate on the
integrated exponential works across the removable gate singularities.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Nat Topology
namespace HHRate

private theorem half_tail (N : ℕ) (x : ℝ) (hb : 2 * |x| ≤ (N:ℝ) + 1) :
    2 * |x|^(N+1) / ((N+1)!:ℝ) ≤ |x|^N / (N ! : ℝ) := by
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  rw [← div_div, div_le_div_iff_of_pos_right (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hb (pow_nonneg (abs_nonneg x) N)]

theorem exp_error (N : ℕ) (x : ℝ) (hb : 2 * |x| ≤ (N:ℝ) + 1) :
    |Real.exp x - ∑ j ∈ Finset.range N, x ^ j / (j.factorial:ℝ)| ≤
      2 * |x|^N / (N.factorial:ℝ) := by
  let s (m : ℕ) := ∑ j ∈ Finset.range m, x ^ j / (j.factorial:ℝ)
  have approx (m : ℕ) (hm : N ≤ m) :
      |s m - s N| + 2 * |x|^m / (m ! : ℝ) ≤ 2 * |x|^N / (N ! : ℝ) := by
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hstep := half_tail m x (hb.trans (by gcongr))
      have hdiff : |s (m+1) - s m| = |x|^m / (m ! : ℝ) := by
        simp [s,Finset.sum_range_succ,abs_div,abs_pow]
      have htri := abs_sub_le (s (m+1)) (s m) (s N)
      rw [hdiff] at htri
      rw [mul_div_assoc] at ih
      linarith only [ih, htri, hstep]
  have lim : Tendsto s atTop (𝓝 (Real.exp x)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable x).hasSum.tendsto_sum_nat
  apply le_of_tendsto ((lim.sub (tendsto_const_nhds (x := s N))).abs)
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (le_add_of_nonneg_right (by positivity)).trans (approx m hm)

theorem exp_error_succ (N : ℕ) (x : ℝ) (hb : |x| ≤ 1/8) :
    |Real.exp x - ∑ j ∈ Finset.range (N+1), x ^ j / (j.factorial:ℝ)| ≤
      |x|^N / (N.factorial:ℝ) := by
  have h0 : 0 ≤ (N:ℝ) := by positivity
  exact (exp_error _ _ (by push_cast; linarith)).trans (half_tail N x (by linarith))

private theorem poly_integral (k N : ℕ) (z : ℝ) :
    (∫ t in (0:ℝ)..1, t ^ k * ∑ j ∈ Finset.range N, (z*t)^j / (j ! : ℝ)) =
    ∑ j ∈ Finset.range N, z^j / (j.factorial:ℝ) / ((j:ℝ)+k+1) := by
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (f := fun j t => t^k * ((z*t)^j / (j ! : ℝ)))]
  · refine Finset.sum_congr rfl ?_
    intro j _
    have e (t : ℝ) : t^k * ((z*t)^j / (j ! : ℝ)) = z^j / (j ! : ℝ) * t^(j+k) := by
      rw [mul_pow, pow_add]; ring
    simp only [e, intervalIntegral.integral_const_mul, integral_pow,one_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add]
    ring
  · intro j _
    exact (by fun_prop : Continuous fun t : ℝ => t^k * ((z*t)^j / (j ! : ℝ))).intervalIntegrable _ _

theorem ecoef_error (k N : ℕ) (z : ℝ) (hb : 2 * |z| ≤ (N:ℝ)+1) :
    |ecoef k z - (∑ j ∈ Finset.range N, z^j / (j.factorial:ℝ) / ((j:ℝ)+k+1)) / (k.factorial:ℝ)| ≤
      (2 * |z|^N / (N.factorial:ℝ)) / (k.factorial:ℝ) := by
  rw [ecoef_eq, ← poly_integral, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < (k.factorial:ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let f (t : ℝ) := t ^ k * Real.exp (z*t)
  let g (t : ℝ) := t ^ k * ∑ j ∈ Finset.range N, (z*t)^j / (j ! : ℝ)
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have err (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) :
      ‖f t - g t‖ ≤ 2 * |z|^N / (N ! : ℝ) := by
    rw [uIoc_of_le zero_le_one] at ht
    have le : |z*t| ≤ |z| := by
      rw [abs_mul,abs_of_pos ht.1]; exact mul_le_of_le_one_right (abs_nonneg z) ht.2
    have he := exp_error N (z*t) (by linarith)
    unfold f g
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans
    exact he.trans (by gcongr)
  have e := intervalIntegral.norm_integral_le_of_norm_le_const err
  rw [intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
    Real.norm_eq_abs, sub_zero, abs_one, mul_one] at e
  exact e

#print axioms HHRate.exp_error
#print axioms HHRate.ecoef_error
end HHRate
