import HighGain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
U6. A backward test for the three positive filters. The terminal weight
selects the first component. The other two weights are positive, bounded
by the initial mass weights, and the last grows at most quadratically.
This proves the Volterra bound without interchanging integrals.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain

open Set Real

namespace Volterra

private def A (d y : ℝ) := (1 - exp (-d*y))/d

private def B (a d y : ℝ) := (A d y - A a y)/(a-d)

private theorem step {f g : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (g y) y)
    (hg : ∀ y, 0 ≤ y → 0 ≤ g y) {y : ℝ} (hy : 0 ≤ y) : f 0 ≤ f y := by
  have m : MonotoneOn f (Icc 0 y) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt) ?_
    exact fun x hx => hg x (interior_subset hx).1
  exact m ⟨le_rfl,hy⟩ ⟨hy,le_rfl⟩ hy

private theorem derivA {d : ℝ} (hd : 0 < d) (y : ℝ) :
    HasDerivAt (A d) (exp (-d*y)) y := by
  apply ((((hasDerivAt_id' y).const_mul (-d)).exp.const_sub 1).div_const d).congr_deriv
  field_simp

private theorem derivB {a d : ℝ} (hd : 0 < d) (hda : d < a) (y : ℝ) :
    HasDerivAt (B a d) (A d y - a*B a d y) y := by
  have ha := hd.trans hda
  have hs := sub_pos.mpr hda
  apply (((derivA hd y).sub (derivA ha y)).div_const (a-d)).congr_deriv
  unfold B A
  field_simp
  ring

private theorem apos {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y) : 0 ≤ A d y :=
  div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))) hd.le

private theorem acap {d : ℝ} (hd : 0 < d) (y : ℝ) : A d y ≤ 1/d :=
  div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) hd.le

private theorem alin {d : ℝ} (hd : 0 < d) (y : ℝ) : A d y ≤ y := by
  exact (div_le_iff₀ hd).mpr (by linarith only [Real.add_one_le_exp (-d*y)])

private theorem slope {a d y : ℝ} (hd : 0 < d) (hda : d < a) (hy : 0 ≤ y) :
    0 ≤ A d y - a*B a d y := by
  have ha := hd.trans hda
  have hs := sub_pos.mpr hda
  have e : A d y - a*B a d y = (exp (-d*y)-exp (-a*y))/(a-d) := by
    unfold B A
    field_simp
    ring
  rw [e]
  exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))) hs.le

private theorem bpos {a d y : ℝ} (hd : 0 < d) (hda : d < a) (hy : 0 ≤ y) :
    0 ≤ B a d y := by
  have h := step (derivB hd hda) (fun _ hx => slope hd hda hx) hy
  simpa only [B, A, mul_zero, exp_zero, sub_self, zero_div] using h

private theorem bcap {a d y : ℝ} (hd : 0 < d) (hda : d < a) (hy : 0 ≤ y) :
    B a d y ≤ 1/(a*d) := by
  have ha := hd.trans hda
  have hi := (sub_nonneg.mp (slope hd hda hy)).trans (acap hd y)
  rw [div_mul_eq_div_div_swap]
  exact (le_div_iff₀ ha).mpr (by linarith only [hi])

private theorem quad {a d y : ℝ} (hd : 0 < d) (hda : d < a) (hy : 0 ≤ y) :
    B a d y ≤ y^2/2 := by
  have der (x : ℝ) : HasDerivAt (fun t => t^2/2 - B a d t)
      (x - (A d x - a*B a d x)) x := by
    apply ((((hasDerivAt_id' x).pow 2).div_const 2).sub (derivB hd hda x)).congr_deriv
    ring
  have h := step der (fun x hx => sub_nonneg.mpr
    ((sub_le_self _ (mul_nonneg (hd.trans hda).le (bpos hd hda hx))).trans (alin hd x))) hy
  apply sub_nonneg.mp
  simpa [B,A] using h

/-- Tangency at the maximizing argument 10/3. -/
theorem exp_kernel {y : ℝ} (hy : 0 ≤ y) : y^2/2 ≤ (76/100)*exp ((3/5)*y) := by
  have h : (3/10)*y ≤ exp ((3/10)*y-1) := by
    linarith only [Real.add_one_le_exp ((3/10)*y-1)]
  have c : (1/2:ℝ) ≤ 76/100 * ((3/10)^2 * (exp 1)^2) := by
    nlinarith only [Real.exp_one_gt_d9]
  calc
    _ = (1/2)*y^2 := by ring
    _ ≤ (76/100 * ((3/10)^2 * (exp 1)^2))*y^2 :=
      mul_le_mul_of_nonneg_right c (sq_nonneg y)
    _ = (76/100)*(exp 1)^2*((3/10)*y)^2 := by ring
    _ ≤ (76/100)*(exp 1)^2*(exp ((3/10)*y-1))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by positivity)
    _ = _ := by
      rw [mul_assoc, sq, sq, ← exp_add, ← exp_add, ← exp_add]
      ring_nf

end Volterra

open Volterra

/-- U6. Solve the backward adjoint with both small diagonal losses
dropped. This preserves an upper bound without dropping the other
two rates in the initial mass. -/
theorem volterra {a d h s t : ℝ} {u l n p : ℝ → ℝ}
    (hd : 0 < d) (hda : d < a) (hh : 0 ≤ h) (hu : Continuous u)
    (pos : ∀ t, 0 ≤ u t ∧ 0 < l t ∧ 0 ≤ n t ∧ 0 ≤ p t)
    (eqs : ∀ t, HasDerivAt l (n t - h/10*l t) t ∧ HasDerivAt n (p t-d*n t) t ∧
      HasDerivAt p (u t*l t-(a+h/10)*p t) t)
    (init : mass a d l n p s = 1) (hst : s ≤ t) :
    l t ≤ 1 + ∫ x in s..t, (t-x)^2/2*(u x*l x) := by
  let F := fun x => l x + A d (t-x)*n x + B a d (t-x)*p x
  let G := fun x => B a d (t-x)*(u x*l x) - h/10*(l x + B a d (t-x)*p x)
  have der (x : ℝ) : HasDerivAt F (G x) x := by
    obtain ⟨dl,dn,dp⟩ := eqs x
    have dy := (hasDerivAt_id' x).const_sub t
    have da : HasDerivAt (fun z => A d (t-z)) (d*A d (t-x) - 1) x := by
      apply ((derivA hd (t-x)).comp x dy).congr_deriv
      unfold A
      field_simp
      ring
    have db := (derivB hd hda (t-x)).comp x dy
    apply ((dl.add (da.mul dn)).add (db.mul dp)).congr_deriv
    dsimp only [G, Function.comp_apply]
    ring
  have ht : F t = l t := by simp [F,B,A]
  have hs : F s ≤ 1 := by
    obtain ⟨_,_,hn,hp⟩ := pos s
    apply le_trans _ init.le
    unfold F mass
    rw [div_eq_inv_mul,div_eq_inv_mul,← one_div,← one_div]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (acap hd _) hn))
      (mul_le_mul_of_nonneg_right (bcap hd hda (sub_nonneg.mpr hst)) hp)
  have hl : Continuous l := continuous_iff_continuousAt.mpr
    (fun x => (eqs x).1.continuousAt)
  have cont : Continuous (fun x => (t-x)^2/2*(u x*l x)) :=
    (((continuous_const.sub continuous_id').pow 2).div_const _).mul (hu.mul hl)
  have bound : F t - F s ≤ ∫ x in s..t, (t-x)^2/2*(u x*l x) := by
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst
      (fun x _ => (der x).continuousAt.continuousWithinAt)
      (fun x _ => (der x).hasDerivWithinAt) (cont.integrableOn_Icc) ?_
    intro x hx
    obtain ⟨ux,lx,_,px⟩ := pos x
    have hy := sub_nonneg.mpr hx.2.le
    have bp := bpos hd hda hy
    dsimp only [G]
    exact (sub_le_self _ (by positivity)).trans
      (mul_le_mul_of_nonneg_right (quad hd hda hy) (mul_nonneg ux lx.le))
  rw [ht] at bound
  linarith only [bound,hs]

/-- Exponentially separable form used in the moment estimate. -/
theorem volterra_exp {a d h s t : ℝ} {u l n p : ℝ → ℝ}
    (hd : 0 < d) (hda : d < a) (hh : 0 ≤ h) (hu : Continuous u)
    (pos : ∀ t, 0 ≤ u t ∧ 0 < l t ∧ 0 ≤ n t ∧ 0 ≤ p t)
    (eqs : ∀ t, HasDerivAt l (n t - h/10*l t) t ∧ HasDerivAt n (p t-d*n t) t ∧
      HasDerivAt p (u t*l t-(a+h/10)*p t) t)
    (init : mass a d l n p s = 1) (hst : s ≤ t) :
    l t ≤ 1 + ∫ x in s..t, (76/100)*Real.exp ((3/5)*(t-x))*(u x*l x) := by
  have hl : Continuous l := continuous_iff_continuousAt.mpr
    (fun x => (eqs x).1.continuousAt)
  have aux : Continuous (fun x => t-x) := continuous_const.sub continuous_id'
  have c₁ : Continuous (fun x => (t-x)^2/2*(u x*l x)) :=
    ((aux.pow 2).div_const _).mul (hu.mul hl)
  have c₂ : Continuous (fun x => (76/100)*Real.exp ((3/5)*(t-x))*(u x*l x)) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul aux))).mul (hu.mul hl)
  refine (volterra hd hda hh hu pos eqs init hst).trans (add_le_add le_rfl ?_)
  apply intervalIntegral.integral_mono_on hst
    (c₁.intervalIntegrable s t) (c₂.intervalIntegrable s t)
  intro x hx
  exact mul_le_mul_of_nonneg_right (exp_kernel (sub_nonneg.mpr hx.2))
    (mul_nonneg (pos x).1 (pos x).2.1.le)

#print axioms volterra
#print axioms volterra_exp

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
