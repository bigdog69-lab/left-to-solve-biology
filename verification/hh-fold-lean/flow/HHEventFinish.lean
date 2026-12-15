import HHEventTargets
import HHEventCurrent
import HHEventRhs

/-! The terminal inequalities now depend only on the Taylor enclosures
of the state and the variations at their common section-crossing time. -/
noncomputable section
namespace HHArrival
open HHQ HHJet HHShooting HHActual Metric
open HHBound (V radius)

theorem center_raw {r : ℝ} {x a : Phase}
    (hr : timeC.In 192 r) (s : x.1 = 20)
    (hx : Bounded 192 (ending 192 0) r x)
    (ha : Bounded 192 (ending 192 1) r a) :
    CenterResult 47 x a :=
  center_start hr s hx ha <| center_field (X:=(trial 3,x)) currentC_mem s
    (endC_eval (c:=0) (by decide) hr hx (fun _ => s))

theorem panel_raw {z : V} {r : ℝ} {x : Phase} {a b c : StartData} {j : ℕ}
    (hz : z ∈ closedBall trial radius) (hj : j < 5)
    (hr : timeD.In 128 r) (s : x.1 = 20)
    (ea : a.1 = (HHRaw.drive 47 j).1) (eb : b.1 = 0)
    (hx : Bounded 128 (ending 128 0) r x)
    (ha : Bounded 128 (ending 128 (2+j)) r a.2)
    (hb : Bounded 128 (ending 128 1) r b.2)
    (hc : Bounded 128 (ending 128 (7+j)) r c.2) :
    ColumnResult 47 j (z 3) x a b c := by
  have state := endD_eval (c:=0) (by decide) hr hx (fun _ => s)
  have field := panel_field (X:=(z 3,x)) (currentD_mem hz) s state
  exact panel_start hj hr s hx ha hb hc field
    (panel_dfirst (X:=(z 3,x)) (U:=a) hj (currentD_mem hz) s state ea
      (endD_eval (c:=2+j) (by omega) hr ha (by omega)))
    (panel_dtangent (X:=(z 3,x)) (U:=b) (currentD_mem hz) s state eb
      (endD_eval (c:=1) (by decide) hr hb (by simp)))
    (panel_accel (X:=(z 3,x)) (currentD_mem hz) s state field)

#print axioms center_raw
#print axioms panel_raw
end HHArrival
