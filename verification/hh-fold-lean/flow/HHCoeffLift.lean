import HHJetSteps

/-!
# Reducing center and state Taylor coefficients to the mixed field

An intertwining linear map preserves each normalized Lie derivative.
Adding zero variational columns is such a map, including for the mixed
second variation since its inhomogeneous term is bilinear.
-/
noncomputable section
open HHMesh HHBundle HHEnclose HHShooting
open scoped ContDiff

namespace HHVar

theorem coeff_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → E} {H : F → F}
    (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (L : E →L[ℝ] F)
    (h : ∀ x, H (L x) = L (G x)) (k : ℕ) (x : E) :
    coeff H k (L x) = L (coeff G k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have dG := ((smooth_coeff hG k).differentiable (by simp) x).hasFDerivAt
    have dH := ((smooth_coeff hH k).differentiable (by simp) (L x)).hasFDerivAt
    have e : coeff H k ∘ L = L ∘ coeff G k := funext ih
    have q := dH.comp x L.hasFDerivAt
    rw [e] at q
    have d := congrArg (fun f : E →L[ℝ] F => f (G x))
      (q.unique (L.hasFDerivAt.comp x dG))
    simp only [ContinuousLinearMap.comp_apply] at d
    simp only [coeff,h x,map_smul,d]

def embed : Pair →L[ℝ] Quad := ContinuousLinearMap.inl ℝ Pair Pair

theorem coeff_embed (J : ℝ) (k : ℕ) (x : Pair) :
    coeff (mixedField J 0) k (embed x) = embed (coeff (centerField J) k x) := by
  apply coeff_map (smooth_center J) (smooth_mixed J 0) embed _ k x
  intro z
  change mixedField J 0 (z,0) = (centerField J z,0)
  simp only [mixedField,centerField,Prod.fst_zero,Prod.snd_zero,Prod.mk_zero_zero,
    map_zero,add_zero]

def embedState : Phase →L[ℝ] Pair := ContinuousLinearMap.inl ℝ Phase Phase

theorem coeff_embedState (J : ℝ) (k : ℕ) (x : Phase) :
    coeff (centerField J) k (embedState x) = embedState (coeff (HHFold.rhs J) k x) := by
  apply coeff_map (HHFold.smooth_at_current J) (smooth_center J) embedState _ k x
  intro z
  change centerField J (z,0) = (HHFold.rhs J z,0)
  simp only [centerField,Prod.mk_zero_zero,map_zero,Prod.snd_zero]

#print axioms coeff_embed
#print axioms coeff_embedState

end HHVar
