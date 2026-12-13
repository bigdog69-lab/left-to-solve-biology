import Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
U5. From one-sided envelopes of the input to explicit bounds on the
two exponential moments. All constants are rational.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.High
open Real Set MeasureTheory

structure MomentData (u : ℝ → ℝ) (s₀ s₁ : ℝ) : Prop where
  cont : Continuous u
  start : s₀ ≤ -(3/2)
  finish : 4 ≤ s₁
  before : ∀ t ∈ Icc s₀ 0, u t ≤ 65/100 * min 1 (325/100 * exp (79/100*t))
  center : ∀ t ∈ Icc 0 4, u t ≤ 65/100 * exp (-(175/1000)*t^2)
  late : ∀ t ∈ Icc 4 s₁, u t ≤ 65/100 * exp (-(28/10)-14/10*(t-4))

namespace MomentData

private theorem exp09 : exp (9/10) < 2461/1000 := by
  have h := quadratic_le_exp_of_nonneg (show 0 ≤ (1:ℝ)/10 by norm_num)
  rw [show (9:ℝ)/10 = 1 - 1/10 by norm_num, exp_sub, div_lt_iff₀ (exp_pos _)]
  linarith only [h, exp_one_lt_d9]

private theorem exp185 : 325/100 < exp (237/200) := by
  refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

private theorem exp_center : exp (18/35) < 1675/1000 := by
  have h : (1624:ℝ)/1000 < exp (17/35) := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 5)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  rw [show (18:ℝ)/35 = 1 - 17/35 by norm_num, exp_sub, div_lt_iff₀ (exp_pos _)]
  linarith only [h, exp_one_lt_d9]

private theorem exp_late : exp (-(2/5)) < 675/1000 := by
  have h : (149:ℝ)/100 < exp (2/5) := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 4)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  linarith only [h]

private theorem exponential {f : ℝ → ℝ} {a b C k : ℝ}
    (cf : Continuous f) (hab : a ≤ b) (hk : k ≠ 0)
    (h : ∀ t ∈ Icc a b, f t ≤ C * exp (k*t)) :
    (∫ t in a..b, f t) ≤ C / k * exp (k*b) - C / k * exp (k*a) := by
  have cg : Continuous (fun t => C * exp (k*t)) :=
    continuous_const.mul (continuous_const.mul continuous_id).rexp
  have d (t : ℝ) : HasDerivAt (fun y => C/k * exp (k*y)) (C*exp (k*t)) t := by
    apply ((((hasDerivAt_id' t).const_mul k).exp).const_mul (C/k)).congr_deriv
    field_simp
  apply (intervalIntegral.integral_mono_on hab (cf.intervalIntegrable a b)
    (cg.intervalIntegrable a b) h).trans_eq
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (cg.intervalIntegrable a b)

theorem upper {u : ℝ → ℝ} {s₀ s₁ : ℝ} (d : MomentData u s₀ s₁) (t : ℝ) (ht : t ∈ Icc s₀ s₁) : u t ≤ 65/100 := by
  rcases le_total t 0 with h|h
  · exact (d.before t ⟨ht.1,h⟩).trans (mul_le_of_le_one_right (by norm_num) (min_le_left _ _))
  rcases le_total t 4 with r|r
  · apply (d.center t ⟨h,r⟩).trans
    exact mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))
  · apply (d.late t ⟨r,ht.2⟩).trans
    exact mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith only [r]))

/-- The early moment. Use the constant crest bound on the whole interval
from time -3/2 until the end. -/
theorem minus {u : ℝ → ℝ} {s₀ s₁ : ℝ} (d : MomentData u s₀ s₁) : (∫ t in s₀..s₁, exp (-(3/5)*t) * u t) < 111/10 := by
  let f := fun t => exp (-(3/5)*t) * u t
  have cf : Continuous f := (continuous_const.mul continuous_id).rexp.mul d.cont
  have h₁ : (∫ t in s₀..-(3/2), f t) ≤ 65/100 / (19/100) * exp (9/10) := by
    apply (exponential (C := 65/100 * (325/100)) (k := 19/100)
      cf d.start (by norm_num) ?_).trans
    · have hx := mul_le_mul_of_nonneg_right exp185.le (exp_pos (19/100 * -(3/2))).le
      rw [← exp_add, show (237:ℝ)/200 + 19/100 * -(3/2) = 9/10 by norm_num] at hx
      linarith only [hx,exp_pos (19/100*s₀)]
    · intro t ht
      have hu := (d.before t ⟨ht.1,ht.2.trans (by norm_num)⟩).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      apply (mul_le_mul_of_nonneg_left hu (exp_pos (-(3/5)*t)).le).trans_eq
      rw [show (19:ℝ)/100*t = -(3/5)*t+79/100*t by ring,exp_add]
      ring
  have h₂ : (∫ t in -(3/2)..s₁, f t) ≤ 65/100 / (3/5) * exp (9/10) := by
    apply (exponential (C := 65/100) (k := -(3/5))
      cf (by linarith only [d.finish]) (by norm_num) ?_).trans
    · rw [show -(3/5:ℝ)*-(3/2) = 9/10 by norm_num]
      linarith only [exp_pos (-(3/5)*s₁)]
    · intro t ht
      rw [mul_comm (65/100:ℝ)]
      exact mul_le_mul_of_nonneg_left (d.upper t ⟨d.start.trans ht.1,ht.2⟩) (exp_pos _).le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable s₀ (-(3/2))) (cf.intervalIntegrable (-(3/2)) s₁)]
  linarith only [h₁,h₂,exp09]

/-- The late moment. On the middle interval use the maximum of the
exponential quadratic on the entire real line. -/
theorem plus {u : ℝ → ℝ} {s₀ s₁ : ℝ} (d : MomentData u s₀ s₁) : (∫ t in s₀..s₁, exp (3/5*t) * u t) < 6 := by
  let f := fun t => exp (3/5*t) * u t
  have cf : Continuous f := (continuous_const.mul continuous_id).rexp.mul d.cont
  have h₁ : (∫ t in s₀..0, f t) ≤ 65/100 / (3/5) := by
    apply (exponential (C := 65/100) (k := 3/5)
      cf (by linarith only [d.start]) (by norm_num) ?_).trans
    · rw [mul_zero,exp_zero]
      linarith only [exp_pos (3/5*s₀)]
    · intro t ht
      rw [mul_comm (65/100:ℝ)]
      exact mul_le_mul_of_nonneg_left (d.upper t ⟨ht.1,ht.2.trans
        (by linarith only [d.finish])⟩) (exp_pos _).le
  have h₂ : (∫ t in (0:ℝ)..4, f t) ≤ 4*(65/100*exp (18/35)) := by
    let C := 65/100*exp (18/35)
    have hi : (∫ t in (0:ℝ)..4, f t) ≤ ∫ _t in (0:ℝ)..4, C := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (cf.intervalIntegrable _ _) intervalIntegrable_const
      intro t ht
      apply (mul_le_mul_of_nonneg_left (d.center t ht) (exp_pos (3/5*t)).le).trans
      rw [mul_left_comm, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (by linarith only [sq_nonneg (t - 12/7)])) (by norm_num)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,C] using hi
  have h₃ : (∫ t in (4:ℝ)..s₁, f t) ≤ 65/100 / (4/5) * exp (-(2/5)) := by
    apply (exponential (C := 65/100*exp (28/10)) (k := -(4/5))
      cf d.finish (by norm_num) ?_).trans
    · have he : exp (28/10) * exp (-(4/5)*4) = exp (-(2/5)) := by
        rw [← exp_add]
        norm_num
      linarith only [he, mul_pos (exp_pos (28/10)) (exp_pos (-(4/5)*s₁))]
    · intro t ht
      apply (mul_le_mul_of_nonneg_left (d.late t ht) (exp_pos (3/5*t)).le).trans_eq
      rw [mul_left_comm, ← exp_add, mul_assoc (65/100:ℝ), ← exp_add]
      congr 2
      ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable s₀ 0) (cf.intervalIntegrable 0 s₁),
    ← intervalIntegral.integral_add_adjacent_intervals
      (cf.intervalIntegrable 0 4) (cf.intervalIntegrable 4 s₁)]
  linarith only [h₁,h₂,h₃,exp_center,exp_late]

#print axioms minus
#print axioms plus

end MomentData
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.High
