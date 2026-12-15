import HHEnclose
noncomputable section
open scoped ContDiff
namespace HHRate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taylor coefficients in physical time for a scalar observation along an autonomous flow. -/
def jet (G : E → E) (f : E → ℝ) : ℕ → E → ℝ
  | 0 => f
  | k+1 => fun x => ((k : ℝ)+1)⁻¹ * fderiv ℝ (jet G f k) x (G x)

variable {G : E → E} {f g : E → ℝ}

@[simp] theorem jet_zero (G : E → E) (f : E → ℝ) (x : E) : jet G f 0 x = f x := rfl

theorem smooth_jet (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) (k : ℕ) : ContDiff ℝ ∞ (jet G f k) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    exact contDiff_const.mul ((ih.fderiv_right (m := ∞) (by simp)).clm_apply hG)

theorem jet_eq_coeff (hG : ContDiff ℝ ∞ G) (L : E →L[ℝ] ℝ) (k : ℕ) (x : E) :
    jet G L k x = L (HHEnclose.coeff G k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have d := (HHEnclose.smooth_coeff hG k).differentiable (by simp) x
    rw [jet, funext ih, HHEnclose.coeff, map_smul, smul_eq_mul]
    rw [show (fun y => L (HHEnclose.coeff G k y)) = L ∘ HHEnclose.coeff G k from rfl]
    dsimp only
    rw [(L.hasFDerivAt.comp x d.hasFDerivAt).fderiv]
    rfl

theorem jet_add (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (k : ℕ) (x : E) :
    jet G (fun z => f z + g z) k x = jet G f k x + jet G g k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [jet, funext ih, fderiv_fun_add ((smooth_jet hG hf k).differentiable (by simp) x)
      ((smooth_jet hG hg k).differentiable (by simp) x), add_apply, mul_add]

theorem jet_sub (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (k : ℕ) (x : E) :
    jet G (fun z => f z - g z) k x = jet G f k x - jet G g k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [jet, funext ih, fderiv_fun_sub ((smooth_jet hG hf k).differentiable (by simp) x)
      ((smooth_jet hG hg k).differentiable (by simp) x), sub_apply, mul_sub]

theorem jet_d (G : E → E) (f : E → ℝ) (k : ℕ) (x : E) :
    fderiv ℝ (jet G f k) x (G x) = ((k:ℝ)+1) * jet G f (k+1) x := by
  rw [jet, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private theorem weight (k : ℕ) (a b : ℕ → ℝ) :
    (∑ i ∈ Finset.range (k + 1), (a i * (((k-i:ℕ):ℝ)+1) * b (k-i+1) +
      b (k-i) * ((i:ℝ)+1) * a (i+1))) =
    ((k:ℝ)+1) * ∑ i ∈ Finset.range (k+1+1), a i * b (k+1-i) := by
  let f (i : ℕ) := a i * ((k:ℝ)+1-i) * b (k+1-i)
  let g (i : ℕ) := b (k+1-i) * (i:ℝ) * a i
  calc
    _ = (∑ i ∈ Finset.range (k+1+1), f i) + ∑ i ∈ Finset.range (k+1+1), g i := by
      rw [Finset.sum_range_succ f, Finset.sum_range_succ' g]
      simp only [show f (k+1) = 0 by simp [f],show g 0 = 0 by simp [g],add_zero,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have ik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      simp only [f,g,Nat.cast_sub ik,Nat.cast_succ,Nat.succ_sub_succ_eq_sub,
        show k+1-i=k-i+1 by omega]
      ring
    _ = _ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [f,g]
      ring

theorem jet_mul (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (k : ℕ) (x : E) :
    jet G (fun z => f z * g z) k x =
      ∑ i ∈ Finset.range (k+1), jet G f i x * jet G g (k-i) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have df := fun i => ((smooth_jet hG hf i).differentiable (by simp) x).hasFDerivAt
    have dg := fun i => ((smooth_jet hG hg i).differentiable (by simp) x).hasFDerivAt
    have der := HasFDerivAt.fun_sum (u := Finset.range (k+1))
      (fun i _ => (df i).fun_mul (dg (k-i)))
    simp only [jet,funext ih,der.fderiv,sum_apply]
    simp only [add_apply, smul_apply, smul_eq_mul,
      jet_d, ← mul_assoc]
    rw [weight k (fun j => jet G f j x) (fun j => jet G g j x),← mul_assoc,
      inv_mul_cancel₀ (by positivity),one_mul]

#print axioms jet_mul
end HHRate
