import Fast

/-!
C2 in fast time. With L = (log w)' and H = u/w, the cubic moment
identity has a periodic primitive. The first-order filters transfer any
upper bound on (log u)' to (log w)'. Were w everywhere at least a+h,
the primitive would increase, strictly so wherever w decreases.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
open Set Real Function Filter

/-- A periodic first-order filter preserves the growth-rate bound K. -/
private theorem filter_rate {x y f : Path} {T k K : ℝ} (hT : 0 < T) (hk : 0 < k)
    (px : Periodic x T) (py : Periodic y T)
    (dx : ∀ t, HasDerivAt x (f t) t) (dy : ∀ t, HasDerivAt y (x t-k*y t) t)
    (hf : ∀ t, f t ≤ K*x t) (t : ℝ) : x t-k*y t ≤ K*y t := by
  let F := fun s => x s - (K+k)*y s
  let D := fun s => f s - (K+k)*(x s-k*y s)
  have dF (s : ℝ) : HasDerivAt F (D s) s := (dx s).sub ((dy s).const_mul _)
  have pF : Periodic F T := fun s => by simp only [F,px s,py s]
  obtain ⟨_,s,_,zero,top⟩ := Phase.extrema pF hT dF
  have neg : k * F s ≤ k*0 := by
    unfold D at zero
    unfold F
    linarith only [zero,hf s]
  have le := (top t).2.trans (le_of_mul_le_mul_left neg hk)
  unfold F at le
  linarith only [le]

private def slope (h : ℝ) (v w : Path) (t : ℝ) : ℝ := v t / w t - h
private def ratio (u w : Path) (t : ℝ) : ℝ := u t / w t

private def primitive (a h : ℝ) (u v w : Path) (t : ℝ) :=
  ratio u w t - slope h v w t + (slope h v w t)^2/2 -
    (a+h-a*h)*log (w t) + v t + a*w t - a*h*log (u t)

private theorem primitive_deriv {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w) (t : ℝ) :
    HasDerivAt (primitive a h u v w) ((1-a-h-slope h v w t)*(slope h v w t)^2) t := by
  have pw := (z.pos t).2.2
  have dL : HasDerivAt (slope h v w)
      (ratio u w t - (a+slope h v w t)*(h+slope h v w t)) t := by
    apply (((z.dv t).div (z.dw t) pw.ne').sub_const h).congr_deriv
    unfold ratio slope
    field_simp
    ring
  have dH : HasDerivAt (ratio u w) ((1-slope h v w t)*ratio u w t - u t) t := by
    apply ((z.du t).div (z.dw t) pw.ne').congr_deriv
    unfold ratio slope
    field_simp
    ring
  have dlw : HasDerivAt (fun s => log (w s)) (slope h v w t) t := by
    apply ((z.dw t).log pw.ne').congr_deriv
    unfold slope
    field_simp
  have dlu : HasDerivAt (fun s => log (u s)) (1-w t) t := by
    apply ((z.du t).log (z.pos t).1.ne').congr_deriv
    exact mul_div_cancel_right₀ _ (z.pos t).1.ne'
  have e := ((dH.sub dL).add ((dL.pow 2).div_const 2)).sub (dlw.const_mul (a+h-a*h))
  apply (((e.add (z.dv t)).add ((z.dw t).const_mul a)).sub (dlu.const_mul (a*h))).congr_deriv
  ring

/-- Strict depth in terms of the two filter rates. Periodicity and one
decreasing segment of w rule out an identically zero moment. -/
theorem rate_low {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w) (hh : 0 < h) (ha : h ≤ a) (sum : a+h ≤ 1) :
    ∃ t, w t < a+h := by
  by_contra! low
  have ku (t : ℝ) : (1-w t)*u t ≤ (1-a-h)*u t :=
    mul_le_mul_of_nonneg_right (by linarith only [low t]) (z.pos t).1.le
  have kv := filter_rate z.posT (hh.trans_le ha) z.pu z.pv z.du z.dv ku
  have kw := filter_rate z.posT hh z.pv z.pw z.dv z.dw kv
  have upper (t : ℝ) : slope h v w t ≤ 1-a-h := by
    unfold slope
    rw [sub_le_iff_le_add,div_le_iff₀ (z.pos t).2.2]
    linarith only [kw t]
  have inc : Monotone (primitive a h u v w) :=
    monotone_of_hasDerivAt_nonneg (f' := fun t => (1-a-h-slope h v w t)*(slope h v w t)^2)
      z.primitive_deriv (fun t => mul_nonneg (sub_nonneg.mpr (upper t)) (sq_nonneg _))
  have per : Periodic (primitive a h u v w) T := by
    intro t
    simp only [primitive,ratio,slope,z.pu t,z.pv t,z.pw t]
  have nn (t : ℝ) : 0 ≤ v t - h*w t := by
    have mx : IsLocalMax (primitive a h u v w) t := by
      apply Eventually.of_forall
      intro y
      obtain ⟨x,hx,e⟩ := per.exists_mem_Ioc z.posT y t
      exact e.trans_le ((inc hx.2).trans_eq (per t))
    have eq := mx.hasDerivAt_eq_zero (z.primitive_deriv t)
    by_contra! neg
    have sl : slope h v w t < 0 := by
      unfold slope
      exact sub_neg.mpr ((div_lt_iff₀ (z.pos t).2.2).mpr (sub_neg.mp neg))
    exact (mul_pos (by linarith only [sum,sl] : 0 < 1-a-h-slope h v w t)
      (sq_pos_of_ne_zero sl.ne)).ne' eq
  have mono : Monotone w := monotone_of_hasDerivAt_nonneg (f' := fun t => v t-h*w t) z.dw nn
  obtain ⟨l,hl,_,wl,left,_⟩ := z.swing
  obtain ⟨x,hx⟩ := exists_between hl
  exact (left x hx).not_ge (wl.symm.trans_le (mono hx.1.le))

theorem initial_low {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w) (hh : 0 < h) (ha : h ≤ a) (hal : a ≤ 1/11) :
    ∃ t, w t < 2/11 := by
  obtain ⟨t,ht⟩ := z.rate_low hh ha (by linarith only [ha,hal])
  exact ⟨t,ht.trans_le (by linarith only [ha,hal])⟩

#print axioms rate_low
#print axioms initial_low
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
