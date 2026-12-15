import HHFoldMixed
import HHFoldMicrosteps

/-!
# The omitted voltage row

The final section condition for the 48th flight is local in all the
input variables at its starting node. Both derivatives of the projected
voltage component therefore vanish.
-/
noncomputable section
namespace HHJet
open HHShooting
open HHBound (V)
open Filter Topology

theorem voltageZero {A : Arcs} {z : V} (h : NodeSteps A z) (s : ArcSmooth A z) :
    ∀ x : ℝ × Phase, row 0 (d1 A z 47 x) = 0 ∧
      row 0 (fderiv ℝ (fderiv ℝ (joint A 47)) (z 3,state z 47) x (0,variation z 47)) = 0 := by
  let p := (z 3,state z 47)
  let F := joint A 47
  have fixed : ∀ᶠ y in 𝓝 p, row 0 (F y) = 20 := by
    filter_upwards [h 47 (by decide)] with y hy
    exact ((hy (by intro bad; omega)).sound.2.mpr rfl).1
  have sm : ContDiffAt ℝ 2 F p := s 47 (by decide)
  have d : ∀ᶠ y in 𝓝 p, ∀ v, row 0 (fderiv ℝ F y v) = 0 := by
    filter_upwards [sm.eventually (by decide),eventually_eventually_nhds.mpr fixed] with y sy ey
    intro v
    have d₁ := (row 0).hasFDerivAt.comp y ((sy.differentiableAt (by decide)).hasFDerivAt)
    have d₂ : HasFDerivAt (row 0 ∘ F) (0 : (ℝ × Phase) →L[ℝ] ℝ) y :=
      (hasFDerivAt_const (𝕜:=ℝ) (20:ℝ) y).congr_of_eventuallyEq ey
    exact DFunLike.congr_fun (d₁.unique d₂) v
  intro x
  refine ⟨d.self_of_nhds x,?_⟩
  let e := (row 0).comp (ContinuousLinearMap.apply ℝ Phase ((0:ℝ),variation z 47))
  have s₁ : ContDiffAt ℝ 1 (fderiv ℝ F) p := sm.fderiv_right le_rfl
  have left := e.hasFDerivAt.comp p (s₁.differentiableAt one_ne_zero).hasFDerivAt
  have right : HasFDerivAt (e ∘ fderiv ℝ F) (0 : (ℝ × Phase) →L[ℝ] ℝ) p :=
    (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) p).congr_of_eventuallyEq
      (d.mono fun _ hv => hv (0,variation z 47))
  exact DFunLike.congr_fun (left.unique right) x

#print axioms HHJet.voltageZero
end HHJet
