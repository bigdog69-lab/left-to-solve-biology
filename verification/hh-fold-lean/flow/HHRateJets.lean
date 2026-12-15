import HHEncloseJet
import HHRateTail

/-!
## Scalar composition and reciprocal recursions

All coefficients are in physical time and normalized by the factorial.
Only lower degrees of the unknown occur on the right of each recursion.
The divided difference and its shifted coefficient rows handle the
apparent singularities of the alpha-m and alpha-n rates.
-/

noncomputable section
open scoped ContDiff Nat
open HHFold
namespace HHRate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : E → E} {f g : E → ℝ}

theorem jet_constant (G : E → E) (c : ℝ) (k : ℕ) (x : E) :
    jet G (fun _ => c) (k+1) x = 0 := by
  induction k generalizing x with
  | zero => simp [jet]
  | succ k ih =>
    rw [jet, funext ih]
    simp

theorem jet_scale (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f)
    (c : ℝ) (k : ℕ) (x : E) :
    jet G (fun y => c * f y) k x = c * jet G f k x := by
  rw [jet_mul hG contDiff_const hf, Finset.sum_range_succ']
  simp [jet_constant]

theorem jet_shift (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (x : E) :
    jet G (jet G f 1) k x = ((k:ℝ)+1) * jet G f (k+1) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [jet,funext ih]
    have d := ((smooth_jet hG hf (k+1)).differentiable (by simp) x).hasFDerivAt
    have val := (d.fun_const_smul ((k:ℝ)+1)).fderiv
    simp only [smul_eq_mul] at val
    dsimp only
    rw [val]
    rw [smul_apply, smul_eq_mul, jet_d, Nat.cast_succ]
    field_simp

theorem jet_comp (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hd : ∀ z, HasDerivAt a (b z) z) (k : ℕ) (x : E) :
    jet G (a ∘ f) (k+1) x =
      ((k:ℝ)+1)⁻¹ * ∑ j ∈ Finset.range (k+1),
        jet G (b ∘ f) j x * ((((k-j:ℕ):ℝ)+1) * jet G f (k-j+1) x) := by
  have df (y : E) : jet G (a ∘ f) 1 y = (b ∘ f) y * jet G f 1 y := by
    have d := (hd (f y)).hasFDerivAt.comp y ((hf.differentiable (by simp) y).hasFDerivAt)
    simp only [jet, d.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Function.comp_apply]
    ring
  have q := (jet_shift hG (ha.comp hf) k x).symm
  rw [funext df, jet_mul hG (hb.comp hf) (smooth_jet hG hf 1)] at q
  simp only [jet_shift hG hf] at q
  rw [← q, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem jet_exp (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : E) :
    jet G (Real.exp ∘ f) (k+1) x =
      ((k:ℝ)+1)⁻¹ * ∑ j ∈ Finset.range (k+1),
        jet G (Real.exp ∘ f) j x * ((((k-j:ℕ):ℝ)+1) * jet G f (k-j+1) x) :=
  jet_comp hG hf Real.contDiff_exp Real.contDiff_exp Real.hasDerivAt_exp k x

theorem jet_ecoef (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) (i k : ℕ) (x : E) :
    jet G (ecoef i ∘ f) (k+1) x =
      ((k:ℝ)+1)⁻¹ * ∑ j ∈ Finset.range (k+1),
        ((i+1:ℝ) * jet G (ecoef (i+1) ∘ f) j x) *
        ((((k-j:ℕ):ℝ)+1) * jet G f (k-j+1) x) := by
  rw [jet_comp hG hf (smooth_ecoef i) (contDiff_const.mul (smooth_ecoef (i+1))) (ecoef_deriv i)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← jet_scale hG ((smooth_ecoef (i+1)).comp hf)]
  rfl

theorem jet_recip (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ z, f z * g z = 1) (k : ℕ) (x : E) :
    jet G g (k+1) x =
      -g x * ∑ j ∈ Finset.range (k+1), jet G f (j+1) x * jet G g (k-j) x := by
  have q := jet_mul hG hf hg (k+1) x
  rw [funext h, jet_constant, Finset.sum_range_succ'] at q
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, jet_zero] at q
  rw [eq_neg_of_add_eq_zero_left q.symm, mul_neg, neg_mul, neg_neg, ← mul_assoc,
    mul_comm (g x), h,one_mul]

theorem jet_psi (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : E) :
    jet G (psi ∘ f) (k+1) x =
      -psi (f x) * ∑ j ∈ Finset.range (k+1),
        jet G (ecoef 0 ∘ f) (j+1) x * jet G (psi ∘ f) (k-j) x :=
  jet_recip hG ((smooth_ecoef 0).comp hf) (smooth_psi.comp hf)
    (fun z => reciprocal (f z)) k x

#print axioms HHRate.jet_exp
#print axioms HHRate.jet_ecoef
#print axioms HHRate.jet_psi
end HHRate
