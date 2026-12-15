import HHCenter
import HHRawCertificates

/-!
# A single conditional theorem for the physical Hodgkin–Huxley fold

The remaining obligations are on the 48 elementary arc maps and the
steps of their physical trajectories. No hypothesis about existence of
a critical point or the spectrum of a return map is used.
-/
noncomputable section
namespace HHRaw
open HHShooting Metric
open HHBound (radius e)

/-- The required inequalities are *before* preconditioning. The 1,902 derivative
enclosures concern only individual arcs and include the current direction.
For the event arc the output voltage is identically 20 on the section. -/
structure LocalInputs (A : Arcs) : Prop where
  smooth : ∀ z ∈ closedBall trial radius, ArcSmooth A z
  center : CenterBoxes A
  derivative : ∀ z ∈ closedBall trial radius, FlightBoxes A z
  tubes : ∀ z ∈ closedBall trial radius, residual A z = 0 → NodeSteps A z

theorem fold_from_columns {A : Arcs} (h : Inputs A) : HHFold.Target :=
  fold_from_raw (translate h)

theorem fold_from_arcs {A : Arcs} (h : LocalInputs A) : HHFold.Target := by
  apply fold_from_columns (A:=A)
  have atTrial : trial ∈ closedBall trial radius :=
    Metric.mem_closedBall_self HHBound.all_budgets.1.le
  refine ⟨h.smooth,centerBoxes (h.smooth trial atTrial) h.center,?_,?_,h.tubes⟩
  · intro z hz j i
    rw [jacobian (e j) (h.smooth z hz)]
    exact assemble (h.derivative z hz) j i
  · intro z hz zero
    have m := reuse (h.smooth z hz) (assemble (h.derivative z hz)) (h.tubes z hz zero)
    exact HHJet.spectrum hz (h.smooth z hz) zero (HHJet.local_jets hz zero m)

#print axioms HHRaw.fold_from_arcs
end HHRaw
