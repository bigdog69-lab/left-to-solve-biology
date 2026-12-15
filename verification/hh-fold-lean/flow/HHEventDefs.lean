import HHEventStep

/-!
# Local endpoint tests

An ordinary arc has a fixed integration time. For the last arc the rising
crossing is located on a bracket inside a trajectory of the unmodified
vector field. The angle of arrival need only be transverse on that bracket.
-/
noncomputable section
open Set Filter Topology
namespace HHShooting
open HHBound (V)

def FixedSegment (p : ℝ × Phase) (T : ℝ) (y : Phase) : Prop :=
  ∃ γ : ℝ → Phase, HHFold.Step p.1 T γ ∧ γ 0 = p.2 ∧ γ T = y

def ArrivalSegment (p : ℝ × Phase) (L U : ℝ) (y : Phase) : Prop :=
  ∃ γ : ℝ → Phase, HHFold.Step p.1 U γ ∧ γ 0 = p.2 ∧
    (∀ t ∈ Icc L U, 0 < (HHFold.rhs p.1 (γ t)).1) ∧
    ∃ t ∈ Ioo L U, (γ t).1 = 20 ∧ γ t = y

/-- Each fixed endpoint and each bracketed arrival is tested at nearby
initial conditions. The voltage at the first initial condition is allowed
to vary here because the conclusion is full, joint smoothness. -/
def PhysicalFlows (A : Arcs) (z : V) : Prop :=
  ∀ k, k < 48 →
    ((k < 47 ∧ ∃ T, ∀ᶠ p : ℝ × Phase in 𝓝 (z 3,state z k), FixedSegment p T (joint A k p)) ∨
     (k = 47 ∧ ∃ L U, 0 ≤ L ∧
        ∀ᶠ p : ℝ × Phase in 𝓝 (z 3,state z k), ArrivalSegment p L U (joint A k p)))

end HHShooting
