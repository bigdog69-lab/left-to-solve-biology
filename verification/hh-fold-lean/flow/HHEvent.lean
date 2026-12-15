import HHEventLocal
import HHFlow

/-!
# Joint smoothness for the actual Hodgkin–Huxley arcs

Current is an extra coordinate with zero velocity. A trajectory of the
four physical equations lifts to a trajectory of this five-dimensional
autonomous field. Smooth dependence on initial data in the lifted field
therefore includes smooth dependence on current.
-/
noncomputable section
open Set Filter Topology
namespace HHShooting
open HHFold (Step rhs)

def augmented (p : StartData) : StartData := (0, rhs p.1 p.2)

theorem smooth_augmented : ContDiff ℝ 2 augmented :=
  contDiff_const.prodMk HHFold.smooth_field

theorem lifted {p : StartData} {T : ℝ} {γ : ℝ → Phase} (h : Step p.1 T γ) :
    ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun s => (p.1,γ s)) (augmented (p.1,γ t)) t :=
  fun t ht => (hasDerivAt_const t p.1).prodMk (h.ode _ ht)

/-- Endpoint of the physical HH flow on its positive-time domain. -/
def physicalEnd (u : StartData × ℝ) := (HHFlow.endpoint augmented u).2

theorem physical_flow : FlowCalculus physicalEnd := by
  constructor
  · intro p T γ d e
    have s := HHFlow.smooth_endpoint smooth_augmented d.pos (lifted (p:=p) d)
    change ContDiffAt ℝ 2 (HHFlow.endpoint augmented) ((p.1,γ 0),T) at s
    rw [e, Prod.mk.eta] at s
    exact s.snd
  · intro p T γ d e
    have s := HHFlow.endpoint_eq smooth_augmented d.pos (lifted (p:=p) d)
    change HHFlow.endpoint augmented ((p.1,γ 0),T) = (p.1,γ T) at s
    rw [e, Prod.mk.eta] at s
    exact congrArg Prod.snd s

/-- Smoothness of all 48 maps follows from ordinary trajectories and
a positive-velocity bracket for the last return. -/
theorem PhysicalFlows.smooth {A : Arcs} {z : HHBound.V}
    (h : PhysicalFlows A z) : ArcSmooth A z :=
  h.smooth_of_flow physical_flow

#print axioms PhysicalFlows.smooth
end HHShooting
