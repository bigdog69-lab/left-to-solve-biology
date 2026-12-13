import Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
Part P. The zero-input inhibitor response is a difference of two decaying
exponentials. From the initial value and the final integral, infer a bound
on the integral at every intermediate time. No estimate on the period is
needed. The initial value and final integral tests are explicit inputs.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Return
open Real Set

def free (w B a h t : ℝ) := (w+B)*exp (-h*t) - B*exp (-a*t)

private theorem chord (k : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < y) :
    exp (k*x) ≤ (1-x/y) + (x/y)*exp (k*y) := by
  have h1 := div_nonneg hx hy.le
  have h2 := sub_nonneg.mpr ((div_le_one hy).mpr hxy)
  have e := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (k*y)) h2 h1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at e
  rwa [show x / y * (k*y) = k*x by field_simp] at e

private theorem factor (w B a h K t : ℝ) :
    K ≤ free w B a h t ↔ K*exp (h*t) + B*exp ((h-a)*t) ≤ w+B := by
  rw [← mul_le_mul_iff_left₀ (exp_pos (h*t))]
  unfold free
  rw [sub_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show -h*t+h*t=0 by ring, Real.exp_zero, mul_one,
      show -a*t+h*t=(h-a)*t by ring, le_sub_iff_add_le]

theorem superlevel {w B a h K x y : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hw : K ≤ w) (hx : 0 ≤ x) (hxy : x ≤ y) (hend : K ≤ free w B a h y) :
    K ≤ free w B a h x := by
  obtain he | hy := (hx.trans hxy).eq_or_lt
  · rwa [show x = y by linarith only [hx, hxy, he]]
  rw [factor] at hend ⊢
  have e1 := mul_le_mul_of_nonneg_left (chord h hx hxy hy) hK
  have e2 := mul_le_mul_of_nonneg_left (chord (h-a) hx hxy hy) hB
  have e3 := mul_le_mul_of_nonneg_left hend (div_nonneg hx hy.le)
  have e4 := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ((div_le_one hy).mpr hxy))
  linarith only [e1, e2, e3, e4]

theorem all_prefixes {w B a h K T : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hw : K ≤ w) (hall : 0 ≤ ∫ t in (0:ℝ)..T, (free w B a h t - K))
    {x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ T) :
    0 ≤ ∫ t in (0:ℝ)..x, (free w B a h t - K) := by
  by_cases ok : K ≤ free w B a h x
  · exact intervalIntegral.integral_nonneg hx fun t ht =>
      sub_nonneg.mpr (superlevel hB hK hw ht.1 ht.2 ok)
  have hc : Continuous (fun t => free w B a h t - K) := by unfold free; fun_prop
  have hnon : (∫ t in x..T, (free w B a h t - K)) ≤ 0 := by
    have hn : 0 ≤ ∫ t in x..T, -(free w B a h t - K) := by
      refine intervalIntegral.integral_nonneg hxt ?_
      intro t ht
      exact neg_nonneg.mpr (sub_nonpos.mpr (le_of_not_ge
        (fun h => ok (superlevel hB hK hw hx ht.1 h))))
    rwa [intervalIntegral.integral_neg, neg_nonneg] at hn
  have e := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x T)
  linarith only [e, hnon, hall]

#print axioms superlevel
#print axioms all_prefixes
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Return
