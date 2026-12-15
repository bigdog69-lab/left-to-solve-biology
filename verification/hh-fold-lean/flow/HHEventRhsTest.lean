import HHEventRhsCalc
import HHDyadicTable

/-! Point and directional checks for the terminal vector field.
Acceleration uses twice the degree-two coefficient. -/
namespace HHArrival.Eval
open HHQ HHTrial

def centerRates (k : ℕ) (i : Fin 6) := highRates i k
def panelRates (k : ℕ) (i : Fin 6) := firstRates i k
def zero : Panel := fun _ => B.zero
def currInc (j : ℕ) := if j = 4 then rat 128 1 1 else B.zero

def eqPanel (v w : Panel) : Bool :=
  (List.range 4).all fun i => decide (v i = w i)

def centerCheck := eqPanel (fun i =>
  (eval 192 1 centerRates (currentC,B.zero) (endC 0) zero i).1) (fC 0)
def panelCheck := eqPanel (fun i =>
  (eval 128 1 panelRates (currentD,B.zero) (endD 0) zero i).1) (fD 0)
def variationCheck (j : ℕ) := eqPanel (fun i =>
  (eval 128 1 panelRates (currentD,currInc j) (endD 0) (endD (2+j)) i).2) (fD (2+j))
def tangentCheck := eqPanel (fun i =>
  (eval 128 1 panelRates (currentD,⟨0,2⟩) (endD 0) (endD 1) i).2) (fD 1)
def accelCheck := eqPanel (fun i =>
  (eval 128 2 panelRates (currentD,B.zero) (endD 0) (fD 0) i).2) accD

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
theorem center_ok : centerCheck = true := by decide +kernel
theorem panel_ok : panelCheck = true := by decide +kernel
theorem variation_ok : (List.range 5).all variationCheck = true := by decide +kernel
theorem tangent_ok : tangentCheck = true := by decide +kernel
theorem accel_ok : accelCheck = true := by decide +kernel

end HHArrival.Eval
