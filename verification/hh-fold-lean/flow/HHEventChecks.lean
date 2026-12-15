import HHEventData

/-!
# The thirty-six final cells

The six center residual entries use 192 fractional bits. The thirty
sensitivity entries use 128 fractional bits. The integer tests use the
very same ordered sparse columns as the preconditioned contraction.
-/
noncomputable section
namespace HHArrival
open HHQ HHJet HHRaw HHShooting

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def destNum (i q : ℕ) : ℤ :=
  (trialNums[(if q = 0 then i-1 else 4+(i-1))]?).getD 0

def centerValue (q : ℕ) : Panel :=
  if q = 0 then endC 0 else projectB 192 (fC 0) (endC 1)

def columnValue (j q : ℕ) : Panel :=
  if q = 0 then projectB 128 (fD 0) (endD (2+j))
  else mixedB 128 (fD 0) (endD (2+j)) (endD 1) (endD (7+j)) (fD (2+j)) (fD 1) accD

def centerTest (i q : ℕ) : Bool :=
  contained ((centerValue q i).sub ⟨destNum i q,0⟩) (pick (dst 47 i q) f0)

theorem centerChecks : (List.range 2).all (fun q =>
    (List.range 3).all (fun n => centerTest (n+1) q)) = true := by decide +kernel

theorem columnChecks : (List.range 2).all (fun q =>
    (List.range 3).all (fun n => (List.range 5).all (fun j =>
      contained (columnValue j q (n+1)) (pull 47 (n+1) j q)))) = true := by decide +kernel

theorem velocity : 0 < (fD 0 0).lo ∧ 0 < (fC 0 0).lo := by decide +kernel

structure CenterInput (X U : StartData) : Prop where
  state : Includes 192 (endC 0) X.2
  tangent : Includes 192 (endC 1) U.2
  field : Includes 192 (fC 0) (augmented X).2

structure PanelInput (j : ℕ) (X U V W : StartData) : Prop where
  state : Includes 128 (endD 0) X.2
  first : Includes 128 (endD (2+j)) U.2
  tangent : Includes 128 (endD 1) V.2
  mixed : Includes 128 (endD (7+j)) W.2
  field : Includes 128 (fD 0) (augmented X).2
  dfirst : Includes 128 (fD (2+j)) (fderiv ℝ augmented X U).2
  dtangent : Includes 128 (fD 1) (fderiv ℝ augmented X V).2
  accel : Includes 128 accD (fderiv ℝ augmented X (augmented X)).2

private theorem destination_num {i q : ℕ} (hi : i < 4) (hp : 0 < i) :
    row i (destination 47 q) = (destNum i q : ℝ) / (2:ℝ)^192 := by
  by_cases h : q = 0
  · subst q
    interval_cases i <;> rfl
  · simp only [destination,destNum,if_neg h,if_true]
    interval_cases i <;> rfl

variable {X U V W : StartData} {j i q : ℕ}

theorem center_image (h : CenterInput X U) (hi : i < 4) (hp : 0 < i) (hq : q < 2) :
    encl ((2:ℝ)^192 *
      (row i (if q = 0 then X.2 else Event.project (augmented X).2 U.2) -
      row i (destination 47 q))) (pick (dst 47 i q) f0) := by
  have checked := List.all_eq_true.mp (List.all_eq_true.mp centerChecks q (List.mem_range.mpr hq))
    (i-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hp] at checked
  let b : B := ⟨destNum i q,0⟩
  have hd : b.In 192 (row i (destination 47 q)) := by
    rw [destination_num hi hp,B.In,div_mul_cancel₀ _ (by positivity)]
    simp [B.Near,b]
  have hv : Includes 192 (centerValue q)
      (if q = 0 then X.2 else Event.project (augmented X).2 U.2) := by
    unfold centerValue; split
    · exact h.state
    · exact project_in h.field velocity.2 h.tangent
  rw [mul_comm]
  exact contained_sound ((hv i hi).sub hd) checked

theorem panel_image (h : PanelInput j X U V W)
    (hi : i < 4) (hp : 0 < i) (hj : j < 5) (hq : q < 2) :
    holds (row i (if q = 0 then Event.project (augmented X).2 U.2 else Event.mixed X U V W))
      (pull 47 i j q) := by
  have checked := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    columnChecks q (List.mem_range.mpr hq)) (i-1) (List.mem_range.mpr (by omega)))
    j (List.mem_range.mpr hj)
  rw [Nat.sub_add_cancel hp] at checked
  have hv : Includes 128 (columnValue j q)
      (if q = 0 then Event.project (augmented X).2 U.2 else Event.mixed X U V W) := by
    unfold columnValue; split
    · exact project_in h.field velocity.1 h.first
    · exact mixed_in h.field velocity.1 h.first h.tangent h.mixed h.dfirst h.dtangent h.accel
  exact holds_sound (hv i hi) checked

#print axioms center_image
#print axioms panel_image
end HHArrival
