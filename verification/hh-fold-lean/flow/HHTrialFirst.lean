import HHTrialStep
import HHRateWideSound

/-!
# The first closed physical integration step

Every state in the initial box and every current in the shooting interval
admits a trajectory up to 467/16384. The full trajectory remains in the
specified tube and lands in the prescribed next box.
-/
noncomputable section
open HHMesh HHFold
namespace HHTrial

theorem rates : RemainderRates := fun i k hk _ hu => wideRates_in i k hk hu

theorem physical {J : ℝ} (hj : |J - HHShooting.trial 3| ≤ HHWindow.width) {x : Phase}
    (hx : (initial 0).In x) :
    ∃ γ, γ 0 = x ∧ Step J w.time γ ∧ (∀ t ∈ Set.Icc (0:ℝ) w.time, w.In (γ t)) ∧
      next.In (γ w.time) :=
  solve firstRates_in rates hj hx

theorem state_bounds (h : Remaining) : HHActual.StateBounds :=
  state_bounds_of_remainder rates h

#print axioms physical
#print axioms state_bounds
end HHTrial
