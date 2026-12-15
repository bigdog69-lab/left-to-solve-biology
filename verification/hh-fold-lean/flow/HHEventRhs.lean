import HHEventRhsTest
import HHDyadicFirst

/-! Bounds on the physical field, first derivative and acceleration at
the event, from the fixed-duration columns. -/
namespace HHArrival
open HHQ HHJet HHShooting HHRate HHTrial Eval

private theorem copy {p : ℕ} {a b : Panel} {x : Phase} (h : eqPanel a b = true)
    (hx : Includes p a x) : Includes p b x := by
  intro i hi
  rw [← of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))]
  exact hx i hi

private theorem zeros (p : ℕ) : Includes p Eval.zero 0 := by
  intro i _
  rw [map_zero]
  exact B.In.zero p

private theorem low {k : ℕ} (hk : k ≤ 1) (i : Fin 6) :
    (panelRates k i).In 128 (16^k * rate (rows i) k 20) :=
  firstRates_in i k (by omega)

variable {X U : StartData}

theorem center_field (hj : currentC.In 192 X.1) (hu : X.2.1 = 20)
    (hx : Includes 192 (endC 0) X.2) : Includes 192 (fC 0) (augmented X).2 :=
  copy center_ok (eval_valid (r:=centerRates) (j:=(currentC,B.zero)) (x:=X) (y:=0)
    (by decide : (0:ℤ)<1) (fun k hk i => highRates_in i k hk) hj (B.In.zero 192) hu hx (zeros 192)).1

theorem panel_field (hj : currentD.In 128 X.1) (hu : X.2.1 = 20)
    (hx : Includes 128 (endD 0) X.2) : Includes 128 (fD 0) (augmented X).2 :=
  copy panel_ok (eval_valid (r:=panelRates) (j:=(currentD,B.zero)) (x:=X) (y:=0)
    (by decide : (0:ℤ)<1) (fun _ => low) hj (B.In.zero 128) hu hx (zeros 128)).1

theorem panel_dfirst {j : ℕ} (hj : j < 5) (hJ : currentD.In 128 X.1)
    (hu : X.2.1 = 20) (hx : Includes 128 (endD 0) X.2)
    (hdir : U.1 = (HHRaw.drive 47 j).1) (hU : Includes 128 (endD (2+j)) U.2) :
    Includes 128 (fD (2+j)) (fderiv ℝ augmented X U).2 := by
  have hinc : (currInc j).In 128 U.1 := by
    rw [hdir,HHRaw.drive,currInc]
    split
    · simpa using rat_in 128 1 (by decide : (0:ℤ)<1)
    · exact B.In.zero 128
  exact copy (List.all_eq_true.mp variation_ok j (List.mem_range.mpr hj))
    (eval_valid (r:=panelRates) (j:=(currentD,currInc j)) (x:=X) (y:=U)
      (by decide : (0:ℤ)<1) (fun _ => low) hJ hinc hu hx hU).2

theorem panel_dtangent (hJ : currentD.In 128 X.1) (hu : X.2.1 = 20)
    (hx : Includes 128 (endD 0) X.2) (hdir : U.1 = 0) (hU : Includes 128 (endD 1) U.2) :
    Includes 128 (fD 1) (fderiv ℝ augmented X U).2 :=
  copy tangent_ok (eval_valid (r:=panelRates) (j:=(currentD,⟨0,2⟩)) (x:=X) (y:=U)
    (by decide : (0:ℤ)<1) (fun _ => low) hJ (by norm_num [B.In,B.Near,hdir]) hu hx hU).2

theorem panel_accel (hJ : currentD.In 128 X.1) (hu : X.2.1 = 20)
    (hx : Includes 128 (endD 0) X.2) (hf : Includes 128 (fD 0) (augmented X).2) :
    Includes 128 accD (fderiv ℝ augmented X (augmented X)).2 :=
  copy accel_ok (eval_valid (r:=panelRates) (j:=(currentD,B.zero)) (x:=X) (y:=augmented X)
    (by decide : (0:ℤ)<2) (fun _ => low) hJ (B.In.zero 128) hu hx hf).2

end HHArrival
