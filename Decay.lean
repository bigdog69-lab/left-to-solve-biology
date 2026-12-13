import HighGain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
U4–U5. Lower response of the two filters after the crest, followed by
pointwise upper bounds for the input on both positive-time intervals.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
open Set Real

private theorem compare {f g : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : ∀ y, HasDerivAt f (g y) y)
    (hg : ∀ y ∈ Icc s t, 0 ≤ g y) : f s ≤ f t := by
  have m : MonotoneOn f (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt) ?_
    exact fun x hx => hg x (interior_subset hx)
  exact m ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst

private theorem decay {u w F G : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (du : ∀ y, HasDerivAt u ((1-w y)*u y) y)
    (pu : ∀ y, 0 ≤ u y)
    (dF : ∀ y, HasDerivAt F (G y) y)
    (hw : ∀ y ∈ Icc s t, 1 + G y ≤ w y) :
    u t ≤ u s * exp (F s - F t) := by
  let g := fun x => (w x - 1 - G x) * u x * exp (F x)
  have D (x : ℝ) : HasDerivAt (fun z => -(u z * exp (F z))) (g x) x := by
    apply ((du x).mul (dF x).exp).neg.congr_deriv
    unfold g
    ring
  have H := compare hst D (fun x hx => mul_nonneg
    (mul_nonneg (by linarith only [hw x hx]) (pu x)) (exp_nonneg _))
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _)]
  exact neg_le_neg_iff.mp H

theorem pulse_decay_of_lower {s₁ : ℝ} {u w : ℝ → ℝ}
    (du : ∀ t, HasDerivAt u ((1-w t)*u t) t)
    (pu : ∀ t, 0 ≤ u t) (uc : u 0 ≤ 65/100)
    (early : ∀ t ∈ Icc (0:ℝ) 4, 1+35/100*t ≤ w t)
    (late : ∀ t ∈ Icc (4:ℝ) s₁, 24/10 ≤ w t) :
    (∀ t ∈ Icc (0:ℝ) 4, u t ≤ 65/100 * exp (-(175/1000)*t^2)) ∧
    (∀ t ∈ Icc (4:ℝ) s₁, u t ≤ 65/100 * exp (-(28/10)-14/10*(t-4))) := by
  have dF (x : ℝ) : HasDerivAt (fun y => (175/1000)*y^2) (35/100*x) x := by
    apply (((hasDerivAt_id' x).pow 2).const_mul (175/1000)).congr_deriv
    ring
  have H (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : u t ≤ 65/100 * exp (-(175/1000)*t^2) := by
    refine (decay ht.1 du pu dF (fun x hx => early x ⟨hx.1,hx.2.trans ht.2⟩)).trans ?_
    convert mul_le_mul_of_nonneg_right uc (exp_nonneg (-(175/1000)*t^2)) using 1
    ring_nf
  refine ⟨H,?_⟩
  intro t ht
  have dG (x : ℝ) : HasDerivAt (fun y => (14/10)*y) (14/10) x := by
    simpa using (hasDerivAt_id' x).const_mul (14/10:ℝ)
  have bound (x : ℝ) (hx : x ∈ Icc (4:ℝ) t) : 1+(14/10) ≤ w x := by
    linarith only [late x ⟨hx.1,hx.2.trans ht.2⟩]
  refine (decay ht.1 du pu dG bound).trans
    ((mul_le_mul_of_nonneg_right (H 4 ⟨by norm_num,le_rfl⟩) (exp_nonneg _)).trans_eq ?_)
  rw [mul_assoc, ← exp_add]
  ring_nf

namespace Response

private theorem short_exp {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 4/11) :
    exp x ≤ 1 + 11/8*x := by
  have h₁ : exp (x/2) ≤ 1 + 11/18*x := by
    refine (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1-x/2)]
    nlinarith only [mul_le_mul_of_nonneg_left hu hx]
  have h₂ := pow_le_pow_left₀ (exp_nonneg _) h₁ 2
  rw [sq, ← exp_add, add_halves] at h₂
  nlinarith only [h₂, mul_le_mul_of_nonneg_left hu hx,hx]

private theorem med_exp : exp (11/10) ≤ 31/10 := by
  rw [show (11/10:ℝ) = 1+1/10 by norm_num, exp_add]
  have b := exp_bound_div_one_sub_of_interval (x:=1/10) (by norm_num) (by norm_num)
  exact (mul_le_mul exp_one_lt_d9.le b (exp_nonneg _) (by norm_num)).trans (by norm_num)

private def A (k y : ℝ) := if k = 0 then y else (1 - exp (-k*y))/k

private theorem derivA (k y : ℝ) : HasDerivAt (A k) (exp (-k*y)) y := by
  unfold A
  by_cases hk : k = 0
  · simpa [hk] using hasDerivAt_id' y
  simp only [if_neg hk]
  apply ((((hasDerivAt_id' y).const_mul (-k)).exp.const_sub 1).div_const k).congr_deriv
  field_simp

private theorem along {k y : ℝ} (hk : 0 ≤ k) (hy : 0 ≤ y) :
    exp (-k*y) * (1 + 655/1000*y) ≤ 1 + 655/1000 * A k y := by
  have h₁ := exp_le_one_iff.mpr (by nlinarith : -k*y ≤ 0)
  have h₂ : exp (-k*y)*y ≤ A k y := by
    rcases hk.eq_or_lt with e|p
    · simp [A, ← e]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (k*y)) (exp_nonneg (-k*y))
    rw [← exp_add, show -k*y + k*y = 0 by ring, exp_zero] at h
    rw [A, if_neg p.ne', le_div_iff₀ p]
    linarith only [h]
  linarith only [h₁,h₂]

private theorem long {k y : ℝ} (hk : 0 ≤ k) (hy : 0 ≤ y) :
    y/(1+k*y) ≤ A k y := by
  rcases hk.eq_or_lt with e|p
  · simp [A, ← e]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (k*y)) (exp_nonneg (-k*y))
  rw [← exp_add, show -k*y + k*y = 0 by ring, exp_zero] at h
  rw [A, if_neg p.ne', div_le_div_iff₀ (by positivity) p]
  linarith only [h]

private def J (a h t : ℝ) := 1 + 655/1000 * A (a-h) t

private theorem dj (a h t : ℝ) :
    HasDerivAt (J a h) (655/1000 * exp (-(a-h)*t)) t :=
  ((derivA (a-h) t).const_mul _).const_add _

private theorem first {a h : ℝ} (hh : 0 < h) (hha : h ≤ a) (ha : a ≤ 1/11)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) :
    (1+35/100*t)*exp (h*t) ≤ J a h t := by
  have ht0 := ht.1
  have hi := mul_le_mul_of_nonneg_right ha ht0
  have he : exp (a*t) ≤ 1 + t/8 := by
    have a0 := hh.trans_le hha
    exact (short_exp (by positivity) (by linarith only [hi,ht.2])).trans
      (by linarith only [hi])
  have h₁ : (1+35/100*t)*exp (a*t) ≤ 1 + 655/1000*t := by
    refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 1+35/100*t)).trans ?_
    nlinarith only [ht0, mul_le_mul_of_nonneg_left ht.2 ht0]
  refine le_trans ?_ (along (sub_nonneg.mpr hha) ht0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (exp_nonneg _))
  rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]
  exact le_of_eq (by ring_nf)

private theorem last {a h s : ℝ} (hh : 0 < h) (hha : h ≤ a) (ha : a ≤ 1/11)
    (hs : s = (11/10)/h) :
    24/10 * exp (h*s) ≤ J a h s := by
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have hst : h*s = 11/10 := by rw [hs, mul_div_cancel₀ _ hh.ne']
  have hk := sub_nonneg.mpr hha
  have h₁ : 11 ≤ s/(1+(a-h)*s) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hst,mul_le_mul_of_nonneg_right ha s0]
  unfold J
  rw [hst]
  linarith only [h₁.trans (long hk s0),med_exp]

private theorem de (a y : ℝ) : HasDerivAt (fun x => exp (a*x)) (exp (a*y)*a) y := by
  simpa using ((hasDerivAt_id' y).const_mul a).exp

private theorem later {a h s : ℝ} (hh : 0 < h) (hha : h ≤ a) (ha : a ≤ 1/11)
    (hs : s = (11/10)/h) (t : ℝ) (ht : t ∈ Icc (4:ℝ) s) :
    24/10 * exp (h*t) ≤ J a h t := by
  let f := fun y => J a h y - 24/10 * exp (h*y)
  let g := fun y => 655/1000 * exp (-(a-h)*y) - 24/10 * (exp (h*y)*h)
  have df (y : ℝ) : HasDerivAt f (g y) y := (dj a h y).sub ((de h y).const_mul _)
  have anti : Antitone g := by
    intro x y hxy
    exact sub_le_sub
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hxy (by linarith))) (by norm_num))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hh.le)) hh.le) (by norm_num))
  apply sub_nonneg.mp
  rcases le_total 0 (g t) with h|h
  · have h₀ : 0 ≤ f 4 := by
      unfold f
      linarith only [first hh hha ha 4 ⟨by norm_num,le_rfl⟩]
    exact h₀.trans (compare ht.1 df (fun _ hy => h.trans (anti hy.2)))
  · have h₁ : 0 ≤ f s := sub_nonneg.mpr (last hh hha ha hs)
    have h₂ := compare ht.2 (fun y => (df y).neg)
      (fun _ hy => neg_nonneg.mpr ((anti hy.1).trans h))
    exact h₁.trans (neg_le_neg_iff.mp h₂)

private theorem lower {a h : ℝ} {u v w : ℝ → ℝ}
    (dv : ∀ t, HasDerivAt v (u t-a*v t) t)
    (dw : ∀ t, HasDerivAt w (v t-h*w t) t)
    (pu : ∀ t, 0 ≤ u t)
    (vc : 655/1000 ≤ v 0) (wc : w 0 = 1)
    {t : ℝ} (ht : 0 ≤ t) : J a h t ≤ w t * exp (h*t) := by
  have derV (x : ℝ) : HasDerivAt (fun z => v z * exp (a*z)) (u x * exp (a*x)) x := by
    apply ((dv x).mul (de a x)).congr_deriv
    ring
  have hv (x : ℝ) (hx : 0 ≤ x) : 655/1000 ≤ v x * exp (a*x) := by
    have c := compare hx derV (fun y _ => mul_nonneg (pu y) (exp_nonneg _))
    exact vc.trans (by simpa using c : v 0 ≤ v x * exp (a*x))
  let F := fun x => w x * exp (h*x) - J a h x
  let G := fun x => v x * exp (h*x) - 655/1000 * exp (-(a-h)*x)
  have derW (x : ℝ) : HasDerivAt F (G x) x := by
    apply (((dw x).mul (de h x)).sub (dj a h x)).congr_deriv
    unfold G
    ring
  have pos (x : ℝ) (hx : x ∈ Icc 0 t) : 0 ≤ G x := by
    have hx' := mul_le_mul_of_nonneg_right (hv x hx.1) (exp_nonneg (-(a-h)*x))
    rw [mul_assoc (v x), ← exp_add, show a*x + -(a-h)*x = h*x by ring] at hx'
    exact sub_nonneg.mpr hx'
  have h₀ : F 0 = 0 := by simp [F,J,A,wc]
  exact sub_nonneg.mp (h₀ ▸ compare ht derW pos)

end Response

/-- The positive-time pulse envelopes follow from the three original
filter equations and the two one-sided bounds at the crest. -/
theorem pulse_decay {a h s₁ : ℝ} {u v w : ℝ → ℝ}
    (hh : 0 < h) (hha : h ≤ a) (ha : a ≤ 1/11) (hs : s₁ = (11/10)/h)
    (eqs : ∀ t, HasDerivAt u ((1-w t)*u t) t ∧ HasDerivAt v (u t-a*v t) t ∧
      HasDerivAt w (v t-h*w t) t)
    (pos : ∀ t, 0 ≤ u t ∧ 0 ≤ v t ∧ 0 ≤ w t)
    (uc : u 0 ≤ 65/100) (vc : 655/1000 ≤ v 0) (wc : w 0 = 1) :
    (∀ t ∈ Icc (0:ℝ) 4, u t ≤ 65/100 * exp (-(175/1000)*t^2)) ∧
    (∀ t ∈ Icc (4:ℝ) s₁, u t ≤ 65/100 * exp (-(28/10)-14/10*(t-4))) := by
  have low := fun {t : ℝ} (ht : 0 ≤ t) => Response.lower
    (fun x => (eqs x).2.1) (fun x => (eqs x).2.2) (fun x => (pos x).1) vc wc ht
  refine pulse_decay_of_lower (fun t => (eqs t).1) (fun t => (pos t).1) uc ?_ ?_
  · intro t ht
    exact (mul_le_mul_iff_left₀ (exp_pos _)).mp
      ((Response.first hh hha ha t ht).trans (low ht.1))
  · intro t ht
    exact (mul_le_mul_iff_left₀ (exp_pos _)).mp
      ((Response.later hh hha ha hs t ht).trans (low (by linarith only [ht.1])))

/-- Up to time 3 the response has not fallen below the crest threshold. -/
theorem after {a h : ℝ} {u v w : ℝ → ℝ}
    (hh : 0 < h) (hha : h ≤ a) (ha : a ≤ 1/11)
    (eqs : ∀ t, HasDerivAt u ((1-w t)*u t) t ∧ HasDerivAt v (u t-a*v t) t ∧
      HasDerivAt w (v t-h*w t) t)
    (pos : ∀ t, 0 ≤ u t ∧ 0 ≤ v t ∧ 0 ≤ w t)
    (vc : 655/1000 ≤ v 0) (wc : w 0 = 1) :
    ∀ t ∈ Icc (0:ℝ) 3, 1 ≤ w t := by
  intro t ht
  have low := Response.lower (fun x => (eqs x).2.1) (fun x => (eqs x).2.2)
    (fun x => (pos x).1) vc wc ht.1
  have bound := (Response.first hh hha ha t ⟨ht.1,ht.2.trans (by norm_num)⟩).trans low
  exact le_trans (by linarith only [ht.1]) ((mul_le_mul_iff_left₀ (exp_pos _)).mp bound)

#print axioms after

#print axioms pulse_decay_of_lower
#print axioms pulse_decay

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
