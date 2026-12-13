import Gap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! U3. Compare the actual filters to their zero-input continuation
after the cutoff. The estimates include the case of equal rates. -/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
open Real Set MeasureTheory

private theorem comparison {f g p q : Path} {k s t : ℝ}
    (df : ∀ x, HasDerivAt f (p x - k*f x) x)
    (dg : ∀ x, HasDerivAt g (q x - k*g x) x)
    (h0 : f s ≤ g s) (hd : ∀ x ∈ Icc s t, p x ≤ q x) :
    ∀ x ∈ Icc s t, f x ≤ g x := by
  let F := fun x => exp (k*x)*(g x-f x)
  have d (x : ℝ) : HasDerivAt F (exp (k*x)*(q x-p x)) x := by
    apply (((hasDerivAt_id' x).const_mul k).exp.mul ((dg x).sub (df x))).congr_deriv
    simp only [Pi.sub_apply]
    ring
  have c : Continuous F := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t) c.continuousOn
    (f' := fun x => exp (k*x)*(q x-p x)) (fun x _ => (d x).hasDerivWithinAt)
    (fun x hx => mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hd x (interior_subset hx))))
  intro x hx
  have hF : 0 ≤ F s := mul_nonneg (exp_pos _).le (sub_nonneg.mpr h0)
  have hn := hF.trans (mono ⟨le_rfl,hx.1.trans hx.2⟩ hx hx.1)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (exp_pos _))

private theorem residual_numeric {M : ℝ} (hm : 10 ≤ M) :
    M*(1+(M-215/100))*exp (-(M-215/100)) ≤ 36/1000 := by
  have e : 2460 ≤ exp (785/100) := by
    have h : 271/100 ≤ exp 1 := by linarith only [exp_one_gt_d9]
    have h8 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 271/100) h 8
    rw [show (785:ℝ)/100 = (8:ℕ)*(1:ℝ)+(-(15/100)) by norm_num, exp_add, exp_nat_mul]
    exact le_trans (by norm_num)
      (mul_le_mul h8 (add_one_le_exp (-(15/100))) (by norm_num) (by positivity))
  have hx : 0 ≤ M-10 := by linarith only [hm]
  have hq := quadratic_le_exp_of_nonneg hx
  have hproduct := mul_le_mul hq e (by norm_num) (exp_pos _).le
  rw [←exp_add, show M-10+785/100 = M-215/100 by ring] at hproduct
  rw [exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [hproduct,hx,sq_nonneg (M-10)]

private theorem free_filter {V : Path} (cV : Continuous V) (h s w₀ : ℝ) :
    ∃ W : Path, W s = w₀ ∧ ∀ x, HasDerivAt W (V x-h*W x) x := by
  let g := fun x => exp (h*x)*V x
  let J := fun x => ∫ r in s..x, g r
  let W := fun x => exp (-(h*x)) * (exp (h*s)*w₀+J x)
  have cg : Continuous g := (continuous_const.mul continuous_id).rexp.mul cV
  have dJ (x : ℝ) : HasDerivAt J (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable s x)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt
  refine ⟨W,?_,?_⟩
  · have j : J s = 0 := by simp [J]
    unfold W
    rw [j,add_zero,←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul]
  intro x
  apply (((hasDerivAt_id' x).const_mul h).neg.exp.mul
    ((dJ x).const_add (exp (h*s)*w₀))).congr_deriv
  have e : exp (-(h*x))*exp (h*x) = 1 := by rw [←exp_add,neg_add_cancel,exp_zero]
  unfold W g
  linear_combination V x * e

private theorem residual_bound {V N : Path} {a h s t M : ℝ}
    (hh : 0 < h) (ha : h ≤ a) (hm : 10 ≤ M) (hs : s = (125/100)/h)
    (ht : t = (M-9/10)/h) (hn : N s ≤ M)
    (hv : ∀ x, V x = V s * exp (-(a*(x-s))))
    (hv0 : V s/a ≤ N s)
    (dN : ∀ x, HasDerivAt N (h*(V x/a)-h*N x) x) :
    N t ≤ 36/1000 := by
  let B := fun x => M*(1+h*(x-s))*exp (-(h*(x-s)))
  have dB (x : ℝ) : HasDerivAt B (h*(M*exp (-(h*(x-s))))-h*B x) x := by
    have dx := ((hasDerivAt_id' x).sub_const s).const_mul h
    apply (((dx.const_add 1).const_mul M).mul dx.neg.exp).congr_deriv
    unfold B
    simp only [Pi.neg_apply]
    ring
  have bs : B s = M := by simp [B]
  have hst : s ≤ t := by
    rw [hs,ht]
    exact div_le_div_of_nonneg_right (by linarith only [hm]) hh.le
  have hle : N t ≤ B t := by
    refine comparison (p := fun x => h*(V x/a)) (q := fun x => h*(M*exp (-(h*(x-s)))))
      dN dB (hn.trans_eq bs.symm) ?_ t ⟨hst,le_rfl⟩
    intro x hx
    have he : exp (-(a*(x-s))) ≤ exp (-(h*(x-s))) :=
      exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx.1)))
    apply mul_le_mul_of_nonneg_left _ hh.le
    rw [hv x,mul_div_right_comm]
    exact mul_le_mul (hv0.trans hn) he (exp_pos _).le (by linarith only [hm])
  have e : h*(t-s) = M-215/100 := by
    rw [ht,hs,mul_sub,mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hh.ne']
    ring
  apply hle.trans
  unfold B
  rw [e]
  exact residual_numeric hm

private theorem free_mono {V W : Path} {a h s t : ℝ}
    (pa : 0 < a) (pv : ∀ x, 0 < V x)
    (dV : ∀ x, HasDerivAt V (-a*V x) x)
    (dW : ∀ x, HasDerivAt W (V x-h*W x) x) :
    AntitoneOn (fun x => exp (h*x)*(V x-h*W x)) (Icc s t) := by
  let F := fun x => exp (h*x)*(V x-h*W x)
  have dF (x : ℝ) : HasDerivAt F (-(exp (h*x)*a*V x)) x := by
    apply (((hasDerivAt_id' x).const_mul h).exp.mul
      ((dV x).sub ((dW x).const_mul h))).congr_deriv
    simp only [Pi.sub_apply]
    ring
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun x => (dF x).continuousAt
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t) cf.continuousOn
    (f' := fun x => -(exp (h*x)*a*V x)) (fun x _ => (dF x).hasDerivWithinAt)
    (fun x _ => neg_nonpos.mpr (mul_pos (mul_pos (exp_pos _) pa) (pv x)).le)

/-- The free solution controls the true one from below. If the remaining
input is small, the opposite estimate has an additive error of 0.012. -/
theorem residual {a h T s t M : ℝ} {u v w : Path} (z : FastCycle a h T u v w)
    (hh : 0 < h) (ha : h ≤ a) (hm : 10 ≤ M) (hs : s = (125/100)/h)
    (ht : t = (M-9/10)/h) (hn : w s + v s/a ≤ M) : Nonempty (Gap a h s t u v w) := by
  have pa := hh.trans_le ha
  let V := fun x => v s*exp (-(a*(x-s)))
  have vs : V s = v s := by simp [V]
  have pv (x : ℝ) : 0 < V x := mul_pos (z.pos s).2.1 (exp_pos _)
  have dV (x : ℝ) : HasDerivAt V (-a*V x) x := by
    apply (((((hasDerivAt_id' x).sub_const s).const_mul a).neg.exp).const_mul (v s)).congr_deriv
    unfold V
    simp only [Pi.neg_apply]
    ring
  have dV₀ (x : ℝ) : HasDerivAt V (0-a*V x) x := by
    simpa only [zero_sub,neg_mul] using dV x
  have cV : Continuous V := continuous_iff_continuousAt.mpr fun x => (dV x).continuousAt
  obtain ⟨W,ws,dW⟩ := free_filter cV h s (w s)
  let N := fun x => W x + V x/a
  have ns : N s = w s+v s/a := by unfold N; rw [vs,ws]
  have dN (x : ℝ) : HasDerivAt N (-h*W x) x := by
    apply ((dW x).add ((dV x).div_const a)).congr_deriv
    field_simp
    ring
  have bound : N t ≤ 36/1000 := by
    refine residual_bound (V:=V) hh ha hm hs ht (ns.le.trans hn) ?_ ?_ ?_
    · intro x
      rw [vs]
    · exact le_add_of_nonneg_left ((z.pos s).2.2.le.trans_eq ws.symm)
    · intro x
      apply (dN x).congr_deriv
      unfold N
      ring
  have hst : s ≤ t := by
    rw [hs,ht]
    exact div_le_div_of_nonneg_right (by linarith only [hm]) hh.le
  have lowV : ∀ x ∈ Icc s t, V x ≤ v x :=
    comparison (p:=fun _ => 0) dV₀ z.dv vs.le (fun x _ => (z.pos x).1.le)
  have lowW : ∀ x ∈ Icc s t, W x ≤ w x :=
    comparison dW z.dw ws.le lowV
  refine ⟨⟨W,N,(fun x => V x-h*W x),ws,ns,dN,dW,free_mono pa pv dV dW,lowW,bound,?_⟩⟩
  intro small
  have highV : ∀ x ∈ Icc s t, v x-12/1000*h ≤ V x := by
    apply comparison (f:=fun x => v x-12/1000*h) (p:=fun x => u x-12/1000*a*h)
      (q:=fun _ => 0) _ dV₀ _ (fun x hx => sub_nonpos.mpr (small x hx))
    · intro x
      apply ((z.dv x).sub_const _).congr_deriv
      ring
    · rw [vs]
      linarith only [hh]
  have highW : ∀ x ∈ Icc s t, w x-12/1000 ≤ W x := by
    apply comparison (f:=fun x => w x-12/1000) (p:=fun x => v x-12/1000*h)
      _ dW _ highV
    · intro x
      apply ((z.dw x).sub_const _).congr_deriv
      ring
    · rw [ws]
      linarith
  unfold N at bound
  linarith only [highW t ⟨hst,le_rfl⟩,bound,div_pos (pv t) pa]

#print axioms residual
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
