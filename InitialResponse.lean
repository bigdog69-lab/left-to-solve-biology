import HighGain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
A response bound after the first crest. Only the first-row estimate
on v(0) is needed here. The proof handles equal filter rates directly.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
open Set Real MeasureTheory

namespace Initial

private theorem inc {f g : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : ∀ y, HasDerivAt f (g y) y)
    (hg : ∀ y ∈ Icc s t, 0 ≤ g y) : f s ≤ f t := by
  have m : MonotoneOn f (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt) ?_
    exact fun x hx => hg x (interior_subset hx)
  exact m ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst

private theorem de (k t : ℝ) : HasDerivAt (fun x => exp (k*x)) (exp (k*t)*k) t := by
  simpa using ((hasDerivAt_id' t).const_mul k).exp

private def I (k t : ℝ) := ∫ y in (0:ℝ)..t, exp (-k*y)

private theorem ci (k : ℝ) : Continuous (fun x => exp (-k*x)) :=
  continuous_iff_continuousAt.mpr fun x => (de (-k) x).continuousAt

private theorem di (k t : ℝ) : HasDerivAt (I k) (exp (-k*t)) t :=
  intervalIntegral.integral_hasDerivAt_right ((ci k).intervalIntegrable 0 t)
    ((ci k).stronglyMeasurableAtFilter _ _) (ci k).continuousAt

/-- Integral and endpoint bounds valid even when k = 0. -/
private theorem kernel {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    t * exp (-k*t) ≤ I k t ∧ t/(1+k*t) ≤ I k t := by
  have h₁ : t * exp (-k*t) ≤ I k t := by
    have b := intervalIntegral.integral_mono_on (μ := volume) ht
      (intervalIntegrable_const (c := exp (-k*t))) ((ci k).intervalIntegrable 0 t)
      (fun x hx => exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.2 (neg_nonpos.mpr hk)))
    simpa only [I,intervalIntegral.integral_const,sub_zero,smul_eq_mul] using b
  refine ⟨h₁,?_⟩
  have c : Continuous (fun x => exp (-k*x)*(-k)) := (ci k).mul continuous_const
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun y _ => de (-k) y) (c.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_mul_const,mul_zero,exp_zero] at eq
  change I k t * (-k) = _ at eq
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₁,congrArg (fun z : ℝ => t*z) eq]

private def J (a h t : ℝ) := 1 + 483/1000 * I (a-h) t

private theorem dj (a h t : ℝ) :
    HasDerivAt (J a h) (483/1000 * exp (-(a-h)*t)) t :=
  ((di (a-h) t).const_mul _).const_add _

private theorem j0 (a h : ℝ) : J a h 0 = 1 := by simp [J,I]

private theorem response {a h : ℝ} {u v w : ℝ → ℝ}
    (dv : ∀ t, HasDerivAt v (u t-a*v t) t)
    (dw : ∀ t, HasDerivAt w (v t-h*w t) t)
    (pu : ∀ t, 0 ≤ u t)
    (vc : 483/1000 ≤ v 0) (wc : w 0 = 1)
    {t : ℝ} (ht : 0 ≤ t) : J a h t ≤ w t * exp (h*t) := by
  have derV (x : ℝ) : HasDerivAt (fun z => v z * exp (a*z)) (u x * exp (a*x)) x := by
    apply ((dv x).mul (de a x)).congr_deriv
    ring
  have hv (x : ℝ) (hx : 0 ≤ x) : 483/1000 ≤ v x * exp (a*x) := by
    have c := inc hx derV (fun y _ => mul_nonneg (pu y) (exp_nonneg _))
    exact vc.trans (by simpa using c : v 0 ≤ v x * exp (a*x))
  let F := fun x => w x * exp (h*x) - J a h x
  let G := fun x => v x * exp (h*x) - 483/1000 * exp (-(a-h)*x)
  have derW (x : ℝ) : HasDerivAt F (G x) x := by
    apply (((dw x).mul (de h x)).sub (dj a h x)).congr_deriv
    unfold G
    ring
  have pos (x : ℝ) (hx : x ∈ Icc 0 t) : 0 ≤ G x := by
    have hx' := mul_le_mul_of_nonneg_right (hv x hx.1) (exp_nonneg (-(a-h)*x))
    rw [mul_assoc (v x), ← exp_add, show a*x + -(a-h)*x = h*x by ring] at hx'
    exact sub_nonneg.mpr hx'
  have h₀ : F 0 = 0 := by simp [F,j0,wc]
  exact sub_nonneg.mp (h₀ ▸ inc ht derW pos)

/-- J is concave. Subtracting a nonnegative increasing affine function
times exp(h*t) still leaves a minimum at one endpoint. -/
private theorem between {a h b c s t r : ℝ} (hh : 0 < h) (hha : h ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s) (ht : t ∈ Icc s r)
    (left : (b+c*s)*exp (h*s) ≤ J a h s)
    (right : (b+c*r)*exp (h*r) ≤ J a h r) :
    (b+c*t)*exp (h*t) ≤ J a h t := by
  let f := fun y => J a h y - (b+c*y) * exp (h*y)
  let g := fun y => 483/1000 * exp (-(a-h)*y) - (c+(b+c*y)*h)*exp (h*y)
  have df (y : ℝ) : HasDerivAt f (g y) y := by
    apply ((dj a h y).sub ((((hasDerivAt_id' y).const_mul c).const_add b).mul
      (de h y))).congr_deriv
    unfold g
    ring
  have anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : g y ≤ g x := by
    have hy := hx.trans hxy
    have hm : c+(b+c*x)*h ≤ c+(b+c*y)*h :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hc)) hh.le)
    exact sub_le_sub
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hxy (by linarith))) (by norm_num))
      (mul_le_mul hm (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hh.le))
        (exp_nonneg _) (by positivity))
  apply sub_nonneg.mp
  rcases le_total 0 (g t) with h|h
  · exact (sub_nonneg.mpr left).trans
      (inc ht.1 df (fun _ hy => h.trans (anti (hs.trans hy.1) hy.2)))
  · have h₂ := inc ht.2 (fun y => (df y).neg)
      (fun _ hy => neg_nonneg.mpr ((anti (hs.trans ht.1) hy.1).trans h))
    exact (sub_nonneg.mpr right).trans (neg_le_neg_iff.mp h₂)

private theorem exp4 : exp (4/11) ≤ 1465/1000 := by
  have e : exp (1/11) ≤ 11/10 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  rw [show (4/11:ℝ) = (4:ℕ)*(1/11:ℝ) by norm_num, exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_nonneg _) e 4).trans (by norm_num)

private theorem exp125 : exp (125/100) ≤ 35/10 := by
  apply (pow_le_pow_iff_left₀ (exp_nonneg _) (by norm_num : (0:ℝ) ≤ 35/10)
    (by norm_num : (4:ℕ) ≠ 0)).mp
  rw [← exp_nat_mul,show (4:ℕ)*(125/100:ℝ) = (5:ℕ)*(1:ℝ) by norm_num, exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_nonneg _) exp_one_lt_d9.le 5).trans (by norm_num)

private theorem middle {a h : ℝ} (hha : h ≤ a) (ha : a ≤ 1/11) :
    2*exp (h*4) ≤ J a h 4 := by
  have h₁ : 2 * exp (a*4) ≤ 1 + 483/1000*4 := by
    have hi := (exp_le_exp.mpr (by linarith : a*4 ≤ 4/11)).trans exp4
    linarith only [hi]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_nonneg (-(a-h)*4))
  rw [mul_assoc, ← exp_add,show a*4 + -(a-h)*4 = h*4 by ring] at h₂
  have h₃ := exp_le_one_iff.mpr (by linarith : -(a-h)*4 ≤ 0)
  unfold J
  linarith only [h₂,h₃,(kernel (sub_nonneg.mpr hha) (by norm_num : (0:ℝ) ≤ 4)).1]

private theorem last {a h s : ℝ} (hh : 0 < h) (hha : h ≤ a) (ha : a ≤ 1/11)
    (hs : s = (125/100)/h) : 18/10 * exp (h*s) ≤ J a h s := by
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have hst : h*s = 125/100 := by rw [hs, mul_div_cancel₀ _ hh.ne']
  have hk := sub_nonneg.mpr hha
  have h₁ : 11 ≤ s/(1+(a-h)*s) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hst,mul_le_mul_of_nonneg_right ha s0]
  unfold J
  rw [hst]
  linarith only [h₁.trans (kernel hk s0).2,exp125]

private theorem integral_bound {h t₀ : ℝ} {w : ℝ → ℝ} (hh : 0 < h) (hb : h ≤ 1/11)
    (ht : t₀ = (125/100)/h) (cw : Continuous w)
    (early : ∀ t ∈ Icc (0:ℝ) 4, 1+25/100*t ≤ w t)
    (late : ∀ t ∈ Icc (4:ℝ) t₀, 18/10 ≤ w t) :
    (864/1000)/h ≤ ∫ t in (0:ℝ)..t₀, w t - 1 := by
  have ht₀ : 4 ≤ t₀ := by rw [ht,le_div_iff₀ hh]; linarith only [hb]
  have ci : Continuous (fun t => w t - 1) := cw.sub continuous_const
  have cu : Continuous (fun t : ℝ => 25/100*t) := continuous_const.mul continuous_id'
  have du (x : ℝ) : HasDerivAt (fun y => y^2/8) (25/100*x) x := by
    apply (((hasDerivAt_id' x).pow 2).div_const 8).congr_deriv
    ring
  have e := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 4)
    (cu.intervalIntegrable 0 4) (ci.intervalIntegrable 0 4)
    (fun t ht => by linarith only [early t ht])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => du y)
      (cu.intervalIntegrable 0 4)] at e
  have l := intervalIntegral.integral_mono_on (μ := volume) ht₀
    (intervalIntegrable_const (c := (8/10:ℝ))) (ci.intervalIntegrable 4 t₀)
    (fun t ht => by linarith only [late t ht])
  rw [intervalIntegral.integral_const,smul_eq_mul] at l
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ci.intervalIntegrable 0 4) (ci.intervalIntegrable 4 t₀)]
  refine le_trans ?_ (add_le_add e l)
  rw [ht]
  field_simp
  linarith only [hb]

end Initial

/-- First-crest lower envelope before the cutoff in the depth argument. -/
theorem initial_envelope {a h t₀ : ℝ} {u v w : ℝ → ℝ}
    (hh : 0 < h) (hha : h ≤ a) (ha : a ≤ 1/11) (ht : t₀ = (125/100)/h)
    (eqs : ∀ t, HasDerivAt u ((1-w t)*u t) t ∧ HasDerivAt v (u t-a*v t) t ∧
      HasDerivAt w (v t-h*w t) t)
    (pos : ∀ t, 0 ≤ u t ∧ 0 ≤ v t ∧ 0 ≤ w t)
    (vc : 483/1000 ≤ v 0 - h) (wc : w 0 = 1) :
    (∀ t ∈ Icc (0:ℝ) 4, 1+25/100*t ≤ w t) ∧
    (∀ t ∈ Icc (4:ℝ) t₀, 18/10 ≤ w t) := by
  have mid := Initial.middle hha ha
  have low := fun {t : ℝ} (h₀ : 0 ≤ t) => Initial.response
    (fun x => (eqs x).2.1) (fun x => (eqs x).2.2) (fun x => (pos x).1)
    (by linarith only [vc,hh]) wc h₀
  constructor
  · intro t hx
    apply (mul_le_mul_iff_left₀ (exp_pos (h*t))).mp
    refine le_trans ?_ (low hx.1)
    apply Initial.between hh hha (by norm_num) (by norm_num) le_rfl hx
    · simp [Initial.j0]
    · linarith only [mid]
  · intro t hx
    apply (mul_le_mul_iff_left₀ (exp_pos (h*t))).mp
    refine le_trans ?_ (low (by linarith only [hx.1]))
    have L := Initial.last hh hha ha ht
    have outer := Initial.between (b := 18/10) (c := 0) hh hha
      (by norm_num) le_rfl (by norm_num : (0:ℝ) ≤ 4) hx
      (by linarith only [mid,exp_pos (h*4)]) (by simpa using L)
    simpa using outer

theorem initial_response {a h t₀ : ℝ} {u v w : ℝ → ℝ}
    (hh : 0 < h) (hha : h ≤ a) (ha : a ≤ 1/11) (ht : t₀ = (125/100)/h)
    (eqs : ∀ t, HasDerivAt u ((1-w t)*u t) t ∧ HasDerivAt v (u t-a*v t) t ∧
      HasDerivAt w (v t-h*w t) t)
    (pos : ∀ t, 0 ≤ u t ∧ 0 ≤ v t ∧ 0 ≤ w t)
    (vc : 483/1000 ≤ v 0 - h) (wc : w 0 = 1) :
    (∀ t ∈ Icc (0:ℝ) 3, 1 ≤ w t) ∧ 1 < w t₀ ∧
    (864/1000)/h ≤ ∫ t in (0:ℝ)..t₀, w t - 1 := by
  obtain ⟨e,l⟩ := initial_envelope hh hha ha ht eqs pos vc wc
  have hb := hha.trans ha
  have ht₀ : 4 ≤ t₀ := by rw [ht,le_div_iff₀ hh]; linarith only [hb]
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x => (eqs x).2.2.continuousAt
  refine ⟨?_,lt_of_lt_of_le (by norm_num) (l t₀ ⟨ht₀,le_rfl⟩),
    Initial.integral_bound hh hb ht cw e l⟩
  intro t hx
  linarith only [hx.1,e t ⟨hx.1,hx.2.trans (by norm_num)⟩]

#print axioms initial_envelope
#print axioms initial_response

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
