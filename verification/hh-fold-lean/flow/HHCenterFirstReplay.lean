import HHCenterLong
import HHCenterFirstData
import HHCenterRateData

/-! Recheck every recurrence for the first two center tables. -/
namespace HHMixed.Center
set_option maxHeartbeats 90000000
set_option maxRecDepth 65536

theorem input_checked : (List.range 35).all
    (Long.passesF input 192 467 32768 current inputRates) = true := by decide +kernel

theorem tube_checked : (List.range 36).all
    (Long.passesF tube 192 467 32768 current tubeRates) = true := by decide +kernel

#print axioms input_checked
#print axioms tube_checked
end HHMixed.Center
