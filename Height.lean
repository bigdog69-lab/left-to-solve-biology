import Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
U4. Height at the crest and time since the preceding rising crossing of 0.1.
The filter estimates are consequences of periodicity and the equations.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.High
open Real Set Function

/-- A periodic input whose growth rate is at most one can be bounded
by the output of the first-order filter of rate b. -/
theorem filter_bound {x y f : ℝ → ℝ} {T b : ℝ} (hT : 0 < T) (hb : 0 < b)
    (px : Periodic x T) (py : Periodic y T)
    (dx : ∀ t, HasDerivAt x (f t) t) (dy : ∀ t, HasDerivAt y (x t - b*y t) t)
    (hf : ∀ t, f t ≤ x t) (t : ℝ) : x t ≤ (1+b)*y t := by
  let F := fun s => x s - (1+b)*y s
  have dF (s : ℝ) : HasDerivAt F (f s - (1+b)*(x s - b*y s)) s :=
    (dx s).sub ((dy s).const_mul (1+b))
  have cF : Continuous F := continuous_iff_continuousAt.mpr fun s => (dF s).continuousAt
  have pF : Periodic F T := fun s => by simp only [F, px s, py s]
  obtain ⟨s, _, hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_add_of_nonneg_right hT.le : (0:ℝ) ≤ 0+T)) cF.continuousOn
  have ma (u : ℝ) : F u ≤ F s := by
    have h : F u ∈ F '' Icc 0 (0+T) := by
      rw [pF.image_Icc hT]
      exact mem_range_self u
    obtain ⟨r, hr, eq⟩ := h
    exact eq ▸ isMaxOn_iff.mp hm r hr
  have loc : IsLocalMax F s := Filter.Eventually.of_forall ma
  have h0 : b * F s ≤ b*0 := by
    dsimp only [F]
    linarith only [loc.hasDerivAt_eq_zero (dF s), hf s]
  exact sub_nonpos.mp ((ma t).trans (le_of_mul_le_mul_left h0 hb))

private theorem increasing {F f : ℝ → ℝ} {σ : ℝ} (hs : σ ≤ 0)
    (dF : ∀ s, HasDerivAt F (f s) s)
    (hf : ∀ s ∈ Icc σ 0, 0 ≤ f s) : F σ ≤ F 0 := by
  have hm : MonotoneOn F (Icc σ 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc σ 0)
      (fun s _ => (dF s).continuousAt.continuousWithinAt)
      (fun s _ => (dF s).hasDerivWithinAt)
    exact fun s hx => hf s (interior_subset hx)
  exact hm ⟨le_rfl,hs⟩ ⟨hs,le_rfl⟩ hs

private theorem times {w r : ℝ → ℝ} {σ : ℝ}
    (dw : ∀ t, HasDerivAt w (r t) t) (hs : σ ≤ 0) (h0 : w 0 = 1) (hσ : w σ = 1/10)
    (lo : ∀ t ∈ Icc σ 0, 68/100*(w t-5/100) ≤ r t) (hi : ∀ t, r t ≤ w t) :
    σ ≤ -2 ∧ -(44/10) ≤ σ := by
  constructor
  · have dF (t : ℝ) : HasDerivAt (fun s => -(w s * exp (-s)))
        ((w t-r t)*exp (-t)) t := by
      apply ((dw t).mul ((hasDerivAt_id' t).neg.exp)).neg.congr_deriv
      simp only [Pi.neg_apply]
      ring
    have h := increasing hs dF fun t _ =>
      mul_nonneg (sub_nonneg.mpr (hi t)) (exp_pos _).le
    simp only [h0, hσ, neg_zero, exp_zero] at h
    have he : exp 2 ≤ 10 := by
      rw [show (2:ℝ) = 1 + 1 by norm_num, exp_add]
      have h1 : exp 1 ≤ 3 := by linarith only [exp_one_lt_d9]
      exact (mul_le_mul h1 h1 (exp_pos _).le (by norm_num)).trans (by norm_num)
    have hb : 2 ≤ -σ := exp_le_exp.mp (he.trans (by linarith only [h]))
    linarith only [hb]
  · have dF (t : ℝ) : HasDerivAt (fun s => (w s-5/100)*exp (-(68/100)*s))
        ((r t-68/100*(w t-5/100))*exp (-(68/100)*t)) t := by
      apply (((dw t).sub_const (5/100)).mul
        (((hasDerivAt_id' t).const_mul (-(68/100))).exp)).congr_deriv
      ring
    have h := increasing hs dF fun t ht =>
      mul_nonneg (sub_nonneg.mpr (lo t ht)) (exp_pos _).le
    simp only [h0, hσ, mul_zero, exp_zero] at h
    have he : 19 ≤ exp (68/100*(44/10)) := by
      refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 8)
      simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
      norm_num
    have hb : -(68/100)*σ ≤ 68/100*(44/10) :=
      exp_le_exp.mp ((show exp (-(68/100)*σ) ≤ 19 by linarith only [h]).trans he)
    linarith only [hb]

/-- Integrate the upper bound after adding the boundary correction
r(1-w). The derivative is nonnegative throughout the rising interval. -/
private theorem crest {u w r : ℝ → ℝ} {σ α h : ℝ}
    (hh : 0 < h) (ha : h ≤ α) (hal : α ≤ 1/11)
    (du : ∀ t, HasDerivAt u ((1-w t)*u t) t)
    (dw : ∀ t, HasDerivAt w (r t) t)
    (dr : ∀ t, HasDerivAt r (u t-(α+h)*r t-α*h*w t) t)
    (hs : σ ≤ 0) (h0 : w 0 = 1) (hσ : w σ = 1/10)
    (hr : ∀ t ∈ Icc σ 0, w t ∈ Icc (1/10) 1 ∧ 68/100*(w t-5/100) ≤ r t)
    (hi : ∀ t, r t ≤ w t) (he : u σ-9/10*r σ ≤ 3/100) : u 0 ≤ 65/100 := by
  let F := fun t => r t*(1-w t) + w t^2/2 + 1/4*(w t-w t^2/2) - u t
  let f := fun t => r t*(w t-r t) + (1-w t)*((1/4-α-h)*r t - α*h*w t)
  have dF (t : ℝ) : HasDerivAt F (f t) t := by
    have dp := ((dw t).pow 2).div_const 2
    apply (((((dr t).mul ((dw t).const_sub 1)).add dp).add
      (((dw t).sub dp).const_mul (1/4))).sub (du t)).congr_deriv
    dsimp only [f]
    ring
  have hf (t : ℝ) (ht : t ∈ Icc σ 0) : 0 ≤ f t := by
    obtain ⟨⟨hl,hu⟩,hj⟩ := hr t ht
    have pw : 0 ≤ w t := by linarith only [hl]
    have pr : 0 ≤ r t := by linarith only [hl,hj]
    have hj' : 34/100*w t ≤ r t := by linarith only [hl,hj]
    have hm : α*h ≤ (1/11:ℝ)*(1/11) :=
      mul_le_mul hal (ha.trans hal) hh.le (by norm_num)
    refine add_nonneg (mul_nonneg pr (sub_nonneg.mpr (hi t)))
      (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ?_))
    linarith only [hj',pw, mul_le_mul_of_nonneg_right hm pw,
      mul_le_mul_of_nonneg_right hal pr, mul_le_mul_of_nonneg_right (ha.trans hal) pr]
  have hf' := increasing hs dF hf
  dsimp only [F] at hf'
  rw [h0,hσ] at hf'
  linarith only [hf',he]

theorem height {u v w : ℝ → ℝ} {σ α h T : ℝ} (hh : 0 < h) (ha : h ≤ α)
    (hal : α ≤ 1/11) (hT : 0 < T)
    (pu : Periodic u T) (pv : Periodic v T) (pw : Periodic w T)
    (hu : ∀ t, 0 < u t) (hw : ∀ t, 0 < w t)
    (du : ∀ t, HasDerivAt u ((1-w t)*u t) t)
    (dv : ∀ t, HasDerivAt v (u t-α*v t) t)
    (dw : ∀ t, HasDerivAt w (v t-h*w t) t)
    (hs : σ ≤ 0) (h0 : w 0 = 1) (hσ : w σ = 1/10)
    (hr : ∀ t ∈ Icc σ 0, w t ∈ Icc (1/10) 1 ∧ 68/100*(w t-5/100) ≤ v t-h*w t) :
    u 0 ≤ 65/100 ∧ u σ ≤ 12/100 ∧ σ ≤ -2 ∧ -(44/10) ≤ σ := by
  have uv : ∀ t, u t ≤ (1+α)*v t :=
    filter_bound hT (hh.trans_le ha) pu pv du dv
      (fun t => by linarith only [mul_pos (hw t) (hu t)])
  have vw : ∀ t, v t ≤ (1+h)*w t :=
    filter_bound hT hh pv pw dv dw (fun t => by linarith only [uv t])
  let r := fun t => v t-h*w t
  have hi (t : ℝ) : r t ≤ w t := by
    dsimp only [r]
    linarith only [vw t]
  have dr (t : ℝ) : HasDerivAt r (u t-(α+h)*r t-α*h*w t) t := by
    apply ((dv t).sub ((dw t).const_mul h)).congr_deriv
    dsimp only [r]
    ring
  have vb : v σ ≤ (1+1/11)*(1/10) := by
    have h' := vw σ
    rw [hσ] at h'
    linarith only [h',ha,hal]
  have av : α*v σ ≤ 1/11*((1+1/11)*(1/10)) :=
    (mul_le_mul_of_nonneg_left vb (hh.trans_le ha).le).trans
      (mul_le_mul_of_nonneg_right hal (by norm_num))
  have he : u σ-9/10*r σ ≤ 3/100 := by
    dsimp only [r]
    rw [hσ]
    linarith only [av,vb,uv σ,ha,hal]
  exact ⟨crest hh ha hal du dw dr hs h0 hσ hr hi he, by linarith only [av,vb,uv σ],
    times dw hs h0 hσ (fun t ht => (hr t ht).2) hi⟩

#print axioms height
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.High
