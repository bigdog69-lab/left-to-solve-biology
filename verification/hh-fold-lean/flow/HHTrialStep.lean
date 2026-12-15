import HHTrialBridge
import HHDyadicFirst
import HHMeshBounds

/-! The first state step and its place in the complete state trajectory. -/
noncomputable section
open HHMesh HHFold
namespace HHTrial

def Remaining : Prop :=
  ∀ J : ℝ, |J - HHShooting.trial 3| ≤ HHWindow.width →
    (∀ k < 48, Local J (if k=0 then (prefixBoxes k).tail else prefixBoxes k)
      (if k=0 then (packets k).tail else packets k)) ∧
    ∀ x, (output 47).In x → endBox.Cert (table lastPacket) J x

theorem state_bounds_of_remainder (r : RemainderRates) (h : Remaining) : HHActual.StateBounds := by
  apply HHMesh.state_bounds
  intro J hj
  obtain ⟨ho,hf⟩ := h J hj
  refine ⟨?_,hf⟩
  intro k hk
  have q := ho k hk
  by_cases e : k = 0
  · subst k
    rw [if_pos rfl,if_pos rfl] at q
    change (∀ x, (initial 0).In x → w.Cert (table n0) J x) ∧
      Local J (prefixBoxes 0).tail (packets 0).tail
    exact ⟨fun x hx => certificate firstRates_in r hj hx,q⟩
  · rwa [if_neg e,if_neg e] at q

#print axioms state_bounds_of_remainder
end HHTrial
