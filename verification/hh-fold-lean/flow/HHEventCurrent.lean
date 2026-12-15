import HHEventData

/-! The adjoined current is constant along the trajectory. -/
noncomputable section
namespace HHArrival
open HHQ HHShooting Metric
open HHBound (V radius)

theorem currentC_mem : currentC.In 192 (trial 3) := by
  rw [trial_3]
  norm_num [B.In,B.Near,currentC]

theorem currentD_mem {z : V} (hz : z ∈ closedBall trial radius) :
    currentD.In 128 (z 3) := by
  have h : dist (z 3) (trial 3) ≤ radius := (dist_le_pi_dist z trial 3).trans hz
  rw [Real.dist_eq,trial_3,abs_le] at h
  unfold radius at h
  rw [B.In,B.Near,abs_le]
  norm_num [currentD] at h ⊢
  constructor <;> linarith

end HHArrival
