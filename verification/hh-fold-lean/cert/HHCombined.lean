import HHShooting
import HHFoldCriterion

/-!
# Joint fold theorem for the 48 shooting arcs

`CertifiedBounds` names the remaining integration obligations. In particular,
neither the existence of a shooting solution, a unit multiplier, a fold, nor
the signs of its normal-form coefficients are assumed. To instantiate this
theorem for the physical equations, the Taylor integrations must still be
validated and the arcs must constitute the transverse return.
-/
noncomputable section
namespace HHShooting
open Metric Filter Topology
open HHBound (V radius Jc Jlo Jhi Linear)

/-- The pointwise enclosures and smoothness data that the numerical validation
has to supply, plus an arbitrary neighborhood predicate for the return domain.
The residual in this record is the explicit system on 383 real coordinates. -/
structure CertifiedBounds (A : Arcs) (c : V) (R : Linear) (B : Point → Prop) : Prop where
  center : c 3 = Jc
  diff : ∀ z ∈ closedBall c radius, DifferentiableAt ℝ (residual A) z
  centerError : ∀ i, |R (residual A c) i| ≤ HHBound.residual i
  matrixError : ∀ z ∈ closedBall c radius, ∀ i j,
    |HHBound.e j i - R (fderiv ℝ (residual A) z (HHBound.e j)) i| ≤ HHBound.g i j
  arcDiff : ∀ z ∈ closedBall c radius, ∀ k, k < 48 →
    DifferentiableAt ℝ (A k (z 3)) (state z k)
  smooth : ∀ z ∈ closedBall c radius, ContDiffAt ℝ 2 (returnMap A) (start z)
  spectrum : ∀ z ∈ closedBall c radius, residual A z = 0 →
    HHFold.Enclosed (returnMap A) (start z) (tangent z)
  domain : ∀ z ∈ closedBall c radius, ∀ᶠ p in 𝓝 (start z), B p

theorem fold (A : Arcs) (c : V) (R : Linear) (B : Point → Prop)
    (bounds : CertifiedBounds A c R B) :
    ∃ z ∈ closedBall c radius, residual A z = 0 ∧
      (6 < Jlo ∧ Jlo < z 3 ∧ z 3 < Jhi ∧ Jhi < 13/2) ∧
      HHFold.Result (returnMap A) (start z) (tangent z) B := by
  obtain ⟨z,hz,hzero,_,_,hloc⟩ := HHBound.shooting (residual A)
    (fderiv ℝ (residual A)) R c bounds.center (fun x hx ↦ (bounds.diff x hx).hasFDerivAt)
    bounds.centerError bounds.matrixError
  obtain ⟨hfix,hneutral,_⟩ :=
    closure hzero (bounds.arcDiff z hz) ((bounds.smooth z hz).differentiableAt (by decide))
  exact ⟨z,hz,hzero,hloc,HHFold.section_fold (bounds.smooth z hz) hfix hneutral
    (bounds.spectrum z hz hzero) (bounds.domain z hz)⟩

#print axioms HHShooting.fold
end HHShooting
