import Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Part H4 of the Wilhelm–Heinrich argument. This file proves the algebraic
implication of the mass, growth, and signed moment bounds and the two
certificate inequalities. It does not establish these inputs for an orbit,
verify the mesh computation, or prove the project's uniqueness statement.
-/

namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle

/-- Under the assumptions in H4, the positive system's multiplier is below one.
Here `lam` denotes λ, `ℓ` is the lower mass bound, and `Φ` is the signed moment.
The input `hGrowth` uses the period identity μT = I/λ. -/
theorem pulse_multiplier_lt_one
    {a b D I lam ℓ m η d ρ : ℝ} {Φ : ℝ → ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (hD : 0 < D) (hspan : D = a + b)
    (hI : D ≤ I) (hJ : I / D ≤ 1 + η) (hℓ : 0 < ℓ) (hMass : ℓ ≤ I / a)
    (hGrowth : Real.log ρ + I / lam ≤ m)
    (hMono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t * a < 1 → Φ s ≤ Φ t)
    (hZero : Φ (1 / lam) = 0)
    (hMoment : ∀ z : ℝ, 0 ≤ z → z * a < 1 →
      z^2 * Φ z ≤ Real.log ((1 + z*b) / (1 - z*a)) - z*D + z^2*(I-D)*a / (1-z*a))
    (hd : d = ℓ - (1+η)*m) (hdpos : 0 < d)
    (hExp : 1 + m*ℓ/d < Real.exp (m - η*(1+η)*m^2/d)) :
    ρ < 1 := by
  by_contra! hρ
  have hIm : I / lam ≤ m := by linarith only [Real.log_nonneg hρ, hGrowth]
  have hm : 0 < m := lt_of_lt_of_le (div_pos (hD.trans_le hI) hlam) hIm
  have hcap := (div_le_iff₀ hD).mp hJ
  have hη : 0 ≤ η := by
    apply (mul_le_mul_iff_left₀ hD).mp
    linarith only [hI, hcap]
  let z := m / D
  have hz : 0 < z := div_pos hm hD
  have hzD : z * D = m := div_mul_cancel₀ m hD.ne'
  have hlow : 1 / lam ≤ z := by
    apply (div_le_div_iff₀ hlam hD).mpr
    simpa only [one_mul] using hI.trans ((div_le_iff₀ hlam).mp hIm)

  -- The mass bounds ensure that z is below the pole of the test function.
  have hza : z * (ℓ * a) ≤ (1+η)*m := calc
    _ ≤ z * ((1+η)*D) :=
      mul_le_mul_of_nonneg_left (((le_div_iff₀ ha).mp hMass).trans hcap) hz.le
    _ = (1+η)*(z*D) := by ring
    _ = _ := by rw [hzD]
  have hgap : d ≤ ℓ * (1 - z*a) := by linarith only [hd, hza]
  have hden : 0 < 1 - z*a := (mul_pos_iff_of_pos_left hℓ).mp (hdpos.trans_le hgap)
  have hpole := sub_pos.mp hden
  have hsign : 0 ≤ Φ z :=
    hZero ▸ hMono (1 / lam) z (one_div_pos.mpr hlam).le hlow hpole
  have hupper := (mul_nonneg (sq_nonneg z) hsign).trans (hMoment z hz.le hpole)

  -- Bound the logarithm by rewriting its argument as 1 + m / (1 - z*a).
  have hratio : (1 + z*b)/(1 - z*a) = 1 + m/(1 - z*a) := by
    rw [div_eq_iff hden.ne', add_mul, div_mul_cancel₀ _ hden.ne']
    rw [hspan] at hzD
    linarith only [hzD]
  have hquot : m/(1 - z*a) ≤ m*ℓ/d := by
    rw [div_le_div_iff₀ hden hdpos, mul_assoc]
    exact mul_le_mul_of_nonneg_left hgap hm.le
  have hlog : Real.log (1 + m/(1 - z*a)) < m - η*(1+η)*m^2/d := by
    apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
    exact lt_of_le_of_lt (add_le_add_right hquot 1) hExp

  -- The extra mass I-D contributes at most the correction in the exponent.
  have hcorr : z^2*(I-D)*a/(1 - z*a) ≤ η*(1+η)*m^2/d := by
    have hcross : z*a*d ≤ (1+η)*m*(1-z*a) := by
      rw [hd]
      linarith only [hza]
    apply (div_le_div_iff₀ hden hdpos).mpr
    calc
      _ = (z^2*a*d)*(I-D) := by ring
      _ ≤ (z^2*a*d)*(η*D) :=
        mul_le_mul_of_nonneg_left (by linarith only [hcap]) (by positivity)
      _ = η*(z*D)*(z*a*d) := by ring
      _ = η*m*(z*a*d) := by rw [hzD]
      _ ≤ η*m*((1+η)*m*(1-z*a)) :=
        mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = _ := by ring
  rw [hratio, hzD] at hupper
  linarith only [hupper, hlog, hcorr]

#print axioms pulse_multiplier_lt_one

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle
