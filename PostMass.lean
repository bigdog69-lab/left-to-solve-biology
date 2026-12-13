import MomentData
import Fast

/-!
U4. Lower bound for the pulse mass after the crest by three supporting
lines of exp. Using the upper bound on the crest height avoids taking
a derivative under the integral sign.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.High
open Set MeasureTheory Real

private theorem tangent {a E : ℝ} (hE : 0 ≤ E) (he : E ≤ exp (-a)) (x : ℝ) :
    E * (1+a-x) ≤ exp (-x) := by
  rcases le_total (1+a-x) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos hE h).trans (exp_nonneg _)
  have h' : 1+a-x ≤ exp (a-x) := by linarith only [add_one_le_exp (a-x)]
  refine (mul_le_mul he h' h (exp_nonneg _)).trans_eq ?_
  rw [← exp_add, show -a+(a-x) = -x by ring]

private theorem first : 882/1000 ≤ exp (-(99/800)) := by
  have h : 24/10 ≤ exp (701/800) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  rw [show -(99/800:ℝ) = 701/800 - 1 by norm_num, exp_sub, le_div_iff₀ (exp_pos _)]
  linarith only [h,exp_one_lt_d9]

private theorem second : 373/1000 ≤ exp (-(2359/2400)) := by
  rw [show -(2359/2400:ℝ) = 41/2400 - 1 by norm_num, exp_sub, le_div_iff₀ (exp_pos _)]
  linarith only [add_one_le_exp (41/2400),exp_one_lt_d9]

private theorem third : 48/1000 ≤ exp (-(7253/2400)) := by
  rw [show -(7253/2400:ℝ) = -(53/2400) - (3:ℕ)*(1:ℝ) by norm_num, exp_sub, exp_nat_mul,
    le_div_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ (exp_nonneg 1) exp_one_lt_d9.le 3
  linarith only [add_one_le_exp (-(53/2400)),he]

def post_prim (r C E a t : ℝ) := C*(E*((1+a)*t-r*t^3/6-C*t^4/24))

theorem post_piece {u : ℝ → ℝ} {r C a E s : ℝ}
    (hu : Continuous u) (hc : 0 ≤ C) (hs : 0 ≤ s) (hs' : s+1 ≤ 3)
    (hE : 0 ≤ E) (he : E ≤ exp (-a))
    (low : ∀ t ∈ Icc (0:ℝ) 3, C*exp (-(r*t^2/2+C*t^3/6)) ≤ u t) :
    post_prim r C E a (s+1) - post_prim r C E a s ≤ ∫ t in s..s+1, u t := by
  let f := fun t : ℝ => C * (E * (1+a-(r*t^2/2+C*t^3/6)))
  have cf : Continuous f := by unfold f; fun_prop
  have der (t : ℝ) : HasDerivAt (post_prim r C E a) (f t) t := by
    have d := hasDerivAt_id' t
    apply (((((d.const_mul (1+a)).sub (((d.pow 3).const_mul r).div_const 6)).sub
      (((d.pow 4).const_mul C).div_const 24)).const_mul E).const_mul C).congr_deriv
    unfold f
    ring
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
      (cf.intervalIntegrable s (s+1))]
  apply intervalIntegral.integral_mono_on (by linarith only) (cf.intervalIntegrable s (s+1))
    (hu.intervalIntegrable s (s+1))
  intro t ht
  exact (mul_le_mul_of_nonneg_left (tangent hE he _) hc).trans
    (low t ⟨hs.trans ht.1,ht.2.trans hs'⟩)

/-- The post-crest portion of the lower estimate of U4. -/
theorem post_mass {u : ℝ → ℝ} {r C : ℝ}
    (hu : Continuous u) (hr : 655/1000 ≤ r)
    (hc : 35/100 ≤ C) (hc' : C ≤ 65/100)
    (low : ∀ t ∈ Icc (0:ℝ) 3, C*exp (-(r*t^2/2+C*t^3/6)) ≤ u t) :
    111/100 < r + ∫ t in (0:ℝ)..3, u t := by
  have hc0 : 0 ≤ C := by linarith only [hc]
  have p0 := post_piece (s := 0) hu hc0 (by norm_num) (by norm_num) (by norm_num) first low
  have p1 := post_piece (s := 1) hu hc0 (by norm_num) (by norm_num) (by norm_num) second low
  have p2 := post_piece (s := 2) hu hc0 (by norm_num) (by norm_num) (by norm_num) third low
  rw [zero_add] at p0
  rw [show (1:ℝ)+1=2 by norm_num] at p1
  rw [show (2:ℝ)+1=3 by norm_num] at p2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hu.intervalIntegrable 0 2) (hu.intervalIntegrable 2 3),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hu.intervalIntegrable 0 1) (hu.intervalIntegrable 1 2)]
  unfold post_prim at p0 p1 p2
  linarith only [p0,p1,p2,hr,hc,
    mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hc'),
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hc')]

private theorem from_zero {f g : ℝ → ℝ}
    (der : ∀ t, HasDerivAt f (g t) t)
    (slope : ∀ t ∈ Icc (0:ℝ) 3, 0 ≤ g t) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 3) :
    f 0 ≤ f t := by
  have mono : MonotoneOn f (Icc (0:ℝ) 3) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
      (fun x _ => (der x).hasDerivWithinAt)
      (fun x hx => slope x (interior_subset hx))
  exact mono ⟨le_rfl,by norm_num⟩ ht ht.1

/-- Pointwise mass estimate valid for any positive crest height. -/
theorem post_lower {a h T : ℝ} {u v w : Path} (z : HighGain.FastCycle a h T u v w)
    (hh : 0 < h) (hha : h ≤ a)
    (after : ∀ t ∈ Set.Icc (0:ℝ) 3, 1 ≤ w t) :
    ∀ t ∈ Icc (0:ℝ) 3, u 0*exp (-((v 0-h)*t^2/2+u 0*t^3/6)) ≤ u t := by
  let r := v 0 - h
  let C := u 0
  have ha : 0 < a := hh.trans_le hha
  have dv (t : ℝ) : HasDerivAt (fun t => C*t - v t) (C - (u t-a*v t)) t := by
    apply (((hasDerivAt_id' t).const_mul C).sub (z.dv t)).congr_deriv
    ring
  have dv0 (t : ℝ) (_ : t ∈ Icc (0:ℝ) 3) : 0 ≤ C - (u t-a*v t) :=
    sub_nonneg.mpr ((sub_le_self _ (mul_pos ha (z.pos t).2.1).le).trans (z.crest _))
  have dw (t : ℝ) : HasDerivAt (fun t => r*t+C*t^2/2 - w t)
      (r+C*t - (v t-h*w t)) t := by
    have dt := hasDerivAt_id' t
    apply (((dt.const_mul r).add (((dt.pow 2).const_mul C).div_const 2)).sub
      (z.dw t)).congr_deriv
    ring
  have dw0 (t : ℝ) (ht : t ∈ Icc (0:ℝ) 3) : 0 ≤ r+C*t - (v t-h*w t) := by
    unfold r
    linarith only [from_zero dv dv0 t ht, mul_le_mul_of_nonneg_left (after t ht) hh.le]
  let F := fun t : ℝ => r*t^2/2+C*t^3/6
  have dF (t : ℝ) : HasDerivAt F (r*t+C*t^2/2) t := by
    have dt := hasDerivAt_id' t
    apply ((((dt.pow 2).const_mul r).div_const 2).add
      (((dt.pow 3).const_mul C).div_const 6)).congr_deriv
    ring
  have de (t : ℝ) : HasDerivAt (fun t => u t * exp (F t))
      ((1+r*t+C*t^2/2-w t)*u t*exp (F t)) t := by
    apply ((z.du t).mul (dF t).exp).congr_deriv
    ring
  have de0 (t : ℝ) (ht : t ∈ Icc (0:ℝ) 3) :
      0 ≤ (1+r*t+C*t^2/2-w t)*u t*exp (F t) := by
    refine mul_nonneg (mul_nonneg ?_ (z.pos t).1.le) (exp_nonneg _)
    linarith only [from_zero dw dw0 t ht,z.w0]
  intro t ht
  have low := from_zero de de0 t ht
  have hz : F 0 = 0 := by simp [F]
  rw [hz,exp_zero,mul_one] at low
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  exact low

/-- The post-crest part of the mass lower bound using the two filters. -/
theorem post {a h T : ℝ} {u v w : Path} (z : HighGain.FastCycle a h T u v w)
    (hh : 0 < h) (hha : h ≤ a) (hr : 655/1000 ≤ v 0 - h)
    (hc : 35/100 ≤ u 0) (hc' : u 0 ≤ 65/100)
    (after : ∀ t ∈ Set.Icc (0:ℝ) 3, 1 ≤ w t) :
    111/100 < v 0 - h + ∫ t in (0:ℝ)..3, u t := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (z.du t).continuousAt
  exact post_mass cu hr hc hc' (post_lower z hh hha after)

#print axioms post_lower
#print axioms post_mass
#print axioms post

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.High
