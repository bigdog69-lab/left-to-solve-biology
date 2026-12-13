import Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Upper-gain stability in U6. The exponential comparisons use only finite
Taylor lower bounds at three positive rationals and concavity of log.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.High
open Real Set MeasureTheory

private theorem log52 : log 52 < 396/100 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 10)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

private theorem log11 : log 11 < 24/10 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

private theorem log10 : log 10 < 231/100 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 8)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

private theorem log_den {μ : ℝ} (hl : 0 ≤ μ) (hu : μ ≤ 1) :
    -(231/100) * μ ≤ log (1 - 9/10 * μ) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Ioi (0:ℝ) from by norm_num)
    (show (1:ℝ)/10 ∈ Ioi (0:ℝ) from by norm_num)
    (sub_nonneg.mpr hu) hl (sub_add_cancel (1:ℝ) μ)
  simp only [smul_eq_mul, log_one, one_div, log_inv] at h
  rw [show (1-μ)*1 + μ*(10:ℝ)⁻¹ = 1-9/10*μ by ring] at h
  linarith only [h,mul_le_mul_of_nonneg_right log10.le hl]

/-- The endpoint comparison with a strict affine lower margin. -/
theorem margin {L μ : ℝ} (hL : 11 ≤ L) (hl : 0 ≤ μ) (hu : μ ≤ 1) :
    65/100 + 3/2*(1-μ) <
      (9/10*L - 76/100)*(111/100 + 95/100*(1+μ)/L)
        - 2*log L + log (1-9/10*μ) - log 52 := by
  have pl : 0 < L := by linarith only [hL]
  have hlL := log_le_sub_one_of_pos (show 0 < L/11 by positivity)
  rw [log_div pl.ne' (by norm_num)] at hlL
  have hs : 457/550 ≤ (9/10*L - 76/100)/L := by
    rw [le_div_iff₀ pl]
    linarith only [hL]
  have hc := mul_le_mul_of_nonneg_right hs (show 0 ≤ 95/100*(1+μ) by positivity)
  rw [show (9/10*L - 76/100)*(111/100 + 95/100*(1+μ)/L) =
    (9/10*L - 76/100)*(111/100) + (9/10*L - 76/100)/L * (95/100*(1+μ)) by ring]
  linarith only [hc, hlL, hL, hu, log_den hl hu, log11, log52]

/-- L = 1/α, μ = h/α, A = αhT. The assumed growth estimate is for the
solution shifted by 0.9h. -/
theorem multiplier {L μ A ρ : ℝ} (hL : 11 ≤ L) (hl : 0 ≤ μ) (hu : μ ≤ 1)
    (hA : 111/100 + 95/100*(1+μ)/L ≤ A)
    (hg : ρ * exp (9/10*L*A) ≤ 52 * L^2 / (1 - 9/10*μ) * exp (76/100*A)) :
    ρ < 1 := by
  have pl : 0 < L := by linarith only [hL]
  have pd : 0 < 1-9/10*μ := by linarith only [hu]
  have u := mul_le_mul_of_nonneg_left hA (show 0 ≤ 9/10*L - 76/100 by linarith only [hL])
  have he : 52 * L^2 / (1 - 9/10*μ) * exp (76/100*A) < exp (9/10*L*A) := by
    rw [← log_lt_iff_lt_exp (by positivity), log_mul (by positivity) (exp_pos _).ne',
      log_exp, log_div (by positivity) pd.ne', log_mul (by norm_num) (by positivity), log_pow]
    norm_num
    linarith only [margin hL hl hu, hu, u]
  exact lt_of_mul_lt_mul_right ((hg.trans_lt he).trans_eq (one_mul _).symm) (exp_pos _).le

#print axioms margin
#print axioms multiplier

/-- Absorb the unforced and linear mass terms by a quadratic Taylor bound. -/
theorem absorb {L μ A α h d : ℝ} (hL : 11 ≤ L) (hl : 0 ≤ μ)
    (hA : 0 ≤ A) (ha : α = 1/L) (hh : h = μ*α) (hd : d = α-9/10*h) :
    α*d + A < exp (76/100*A) := by
  have pl : 0 < L := by linarith only [hL]
  have pa : 0 < α := by rw [ha]; positivity
  have he : α ≤ 1/11 := by
    rw [ha, div_le_iff₀ pl]
    linarith only [hL]
  have hd' : d ≤ α := by rw [hd,hh]; exact sub_le_self _ (by positivity)
  have push : α*d ≤ (1/11:ℝ)*(1/11) :=
    (mul_le_mul_of_nonneg_left hd' pa.le).trans (mul_le_mul he he pa.le (by norm_num))
  have hx := quadratic_le_exp_of_nonneg (show 0 ≤ 76/100*A by positivity)
  linarith only [hx, push, sq_nonneg (A - 1/2), sq_nonneg A]

/-- Final arithmetic directly from the estimate on the shifted norm. -/
theorem raw {L μ A ρ α h d : ℝ} (hL : 11 ≤ L) (hl : 0 ≤ μ) (hu : μ ≤ 1)
    (hA : 111/100 + 95/100*(1+μ)/L ≤ A)
    (ha : α = 1/L) (hh : h = μ*α) (hd : d = α-9/10*h)
    (hg : ρ * exp (9/10*L*A) ≤ 1 + (A + 51 * exp (76/100*A)) / (α*d)) :
    ρ < 1 := by
  have pl : 0 < L := by linarith only [hL]
  have pd : 0 < 1-9/10*μ := by linarith only [hu]
  have pa : 0 ≤ A := le_trans (by positivity) hA
  have had : α*d = (1-9/10*μ)/L^2 := by
    rw [hd, hh, ha]
    field_simp
  have pad : 0 < α*d := by rw [had]; positivity
  apply multiplier hL hl hu hA
  apply hg.trans
  have eq : 52 * L^2 / (1 - 9/10*μ) * exp (76/100*A) =
      52 * exp (76/100*A) / (α*d) := by
    rw [had]
    field_simp
  rw [eq, le_div_iff₀ pad, add_mul, div_mul_cancel₀ _ pad.ne']
  linarith only [absorb hL hl pa ha hh hd]

#print axioms absorb
#print axioms raw
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.High
