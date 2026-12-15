import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Rules for mixed second variations on Banach spaces

Both directions are arbitrary. These rules use equality in a neighborhood,
which lets one compute derivatives of a locally defined trajectory without
making any assertion about its continuation outside the neighborhood.
-/
noncomputable section
open Filter Topology
namespace HHFlow
variable {P E G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : P → E} {g : E → G} {x : P}

theorem mixed_comp (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) (u v : P) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) x u v =
      fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x u v) +
      fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right le_rfl
  have hdg : ContDiffAt ℝ 1 (fderiv ℝ g) (f x) := hg.fderiv_right le_rfl
  have ld := (hdg.differentiableAt one_ne_zero).hasFDerivAt.comp x
    (hf.differentiableAt two_ne_zero).hasFDerivAt
  have h := ld.clm_comp (hdf.differentiableAt one_ne_zero).hasFDerivAt
  have eq : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun z => (fderiv ℝ g (f z)).comp (fderiv ℝ f z) := by
    filter_upwards [hf.eventually (by decide),
      hf.continuousAt.eventually (hg.eventually (by decide))] with z h₁ h₂
    exact ((h₂.differentiableAt two_ne_zero).hasFDerivAt.comp z
      (h₁.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  rw [(h.congr_of_eventuallyEq eq).fderiv]
  rfl

theorem mixed_linear (hf : ContDiffAt ℝ 2 f x) (L : E →L[ℝ] G) (u v : P) :
    fderiv ℝ (fderiv ℝ (L ∘ f)) x u v = L (fderiv ℝ (fderiv ℝ f) x u v) := by
  have m := mixed_comp hf (g:=L) L.contDiff.contDiffAt u v
  rw [show fderiv ℝ (⇑L) = fun _ => L from funext fun _ => L.fderiv, fderiv_fun_const] at m
  simpa using m

theorem first_linear (hf : ContDiffAt ℝ 2 f x) (L : E →L[ℝ] G) (u : P) :
    fderiv ℝ (L ∘ f) x u = L (fderiv ℝ f x u) := by
  rw [(L.hasFDerivAt.comp x (hf.differentiableAt two_ne_zero).hasFDerivAt).fderiv]
  rfl

theorem mixed_add_linear (L : P →L[ℝ] E) (hf : ContDiffAt ℝ 2 f x) (u v : P) :
    fderiv ℝ (fderiv ℝ (fun z => L z + f z)) x u v =
      fderiv ℝ (fderiv ℝ f) x u v := by
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right le_rfl
  have eq : fderiv ℝ (fun z => L z + f z) =ᶠ[𝓝 x] fun z => L + fderiv ℝ f z := by
    filter_upwards [hf.eventually (by decide)] with z h
    exact (L.hasFDerivAt.add (h.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  rw [eq.fderiv_eq, fderiv_fun_add (differentiableAt_const _) (hdf.differentiableAt one_ne_zero)]
  simp

theorem first_smul_linear (L : P →L[ℝ] ℝ) (hf : ContDiffAt ℝ 2 f x) (u : P) :
    fderiv ℝ (fun z => L z • f z) x u = L x • fderiv ℝ f x u + L u • f x := by
  exact DFunLike.congr_fun (L.hasFDerivAt.smul (hf.differentiableAt two_ne_zero).hasFDerivAt).fderiv u

theorem mixed_smul_linear (L : P →L[ℝ] ℝ) (hf : ContDiffAt ℝ 2 f x) (u v : P) :
    fderiv ℝ (fderiv ℝ (fun z => L z • f z)) x u v =
      L x • fderiv ℝ (fderiv ℝ f) x u v +
      L u • fderiv ℝ f x v + L v • fderiv ℝ f x u := by
  let e := ContinuousLinearMap.apply ℝ E v
  have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right le_rfl
  have h : ContDiffAt ℝ 2 (fun z => L z • f z) x := L.contDiff.contDiffAt.smul hf
  have h' : ContDiffAt ℝ 1 (fderiv ℝ (fun z => L z • f z)) x := h.fderiv_right le_rfl
  have eq : e ∘ fderiv ℝ (fun z => L z • f z) =ᶠ[𝓝 x]
      (fun z => L z • e (fderiv ℝ f z) + L v • f z) := by
    filter_upwards [hf.eventually (by decide)] with z hz
    exact first_smul_linear L hz v
  have left := e.hasFDerivAt.comp x (h'.differentiableAt one_ne_zero).hasFDerivAt
  have right := (L.hasFDerivAt.smul
    (e.hasFDerivAt.comp x (hf'.differentiableAt one_ne_zero).hasFDerivAt)).add
      ((hf.differentiableAt two_ne_zero).hasFDerivAt.const_smul (L v))
  exact DFunLike.congr_fun (left.unique (right.congr_of_eventuallyEq eq)) u

#print axioms HHFlow.mixed_comp
#print axioms HHFlow.mixed_smul_linear
end HHFlow
