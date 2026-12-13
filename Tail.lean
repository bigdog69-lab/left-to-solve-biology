import MomentData

/-!
U5. Both pulse endpoints and the gap between successive pulses.
The early endpoint uses the single pre-crest envelope together with
σ ≤ -2 (since w grows at rate at most w from 1/10 to 1).
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.High.MomentData
open Real Set

private theorem cubic_growth {x : ℝ} (hx : 11 ≤ x) :
    (6*x)^3 < exp (x+7/4) := by
  have h1 : 66 < exp (17/4) := by
    have he : 27/10 < exp 1 := by linarith only [exp_one_gt_d9]
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10) he.le 4
    rw [show (17:ℝ)/4 = (4:ℕ)*(1:ℝ)+1/4 by norm_num, exp_add, exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num : (66:ℝ) < (27/10)^4*(1/4+1))
      (mul_le_mul h4 (add_one_le_exp (1/4)) (by norm_num) (by positivity))
  have h2 : 6*x < exp ((x+7/4)/3) := by
    rw [show (x+7/4)/3 = 17/4+(x-11)/3 by ring, exp_add]
    have ht := mul_lt_mul_of_pos_right h1 (exp_pos ((x-11)/3))
    linarith only [hx,ht,add_one_le_exp ((x-11)/3)]
  rw [show x+7/4 = (3:ℕ)*((x+7/4)/3) by norm_num; ring, exp_nat_mul]
  exact pow_lt_pow_left₀ h2 (by linarith only [hx]) (by norm_num)

private theorem endpoint {h a C : ℝ} (hh : 0 < h) (hu : h ≤ 1/11)
    (hc : 0 ≤ C) (hc' : C ≤ 216/100) (ha : a ≤ -(1/h+7/4)) :
    C*exp a ≤ h^3/100 := by
  have high : 11 ≤ 1/h := (le_div_iff₀ hh).mpr (by linarith only [hu])
  have big : 216 < h^3 * exp (1/h+7/4) := by
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left (cubic_growth high) (pow_pos hh 3))
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ha) hc).trans ?_
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [big,hc']

/-- After the pulse, with no other local maximum before the next crest,
the input is at most one percent of the cube of the slow rate. -/
theorem tail {u : ℝ → ℝ} {s₀ s₁ h T : ℝ} (d : MomentData u s₀ s₁)
    (hh : 0 < h) (hu : h ≤ 1/11)
    (hs : s₀ ≤ -2 - (13/10)/h) (hr : (11/10)/h ≤ s₁)
    (back : u (s₀+T) = u s₀) (single : ∀ t ∈ Ioo 0 T, ¬ IsLocalMax u t) :
    ∀ t ∈ Icc s₁ (s₀+T), u t ≤ h^3/100 := by
  have high : 11 ≤ 1/h := (le_div_iff₀ hh).mpr (by linarith only [hu])
  rw [show (13/10)/h = 13/10*(1/h) by ring] at hs
  rw [show (11/10)/h = 11/10*(1/h) by ring] at hr
  have left : u (s₀+T) ≤ h^3/100 := by
    rw [back]
    refine (d.before _ ⟨le_rfl,by linarith only [d.start]⟩).trans ?_
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact endpoint hh hu (by norm_num) (by norm_num) (by linarith only [high,hs])
  have right : u s₁ ≤ h^3/100 :=
    (d.late _ ⟨d.finish,le_rfl⟩).trans
      (endpoint hh hu (by norm_num) (by norm_num) (by linarith only [high,hr]))
  intro t ht
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ d.cont.continuousOn
  refine (hm ht).trans ?_
  rcases hx.1.eq_or_lt with eq | h₁
  · rwa [← eq]
  rcases hx.2.eq_or_lt with eq | h₂
  · rwa [eq]
  exact (single x ⟨by linarith only [d.finish,h₁], by linarith only [d.start,h₂]⟩
    (hm.isLocalMax (Icc_mem_nhds h₁ h₂))).elim

#print axioms tail

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.High.MomentData
