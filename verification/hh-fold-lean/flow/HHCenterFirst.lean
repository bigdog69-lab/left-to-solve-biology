import HHBatch
import HHCenterFirstReplay
import HHCenterFirstRates

/-! The first center microstep, from the actual folded shooting data. -/
namespace HHMixed.Center
open HHQ HHBatch
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem input_proved : Proved input 192 467 32768 35 curC := by
  intro J a h
  exact Long.tracks_of_fast (by decide) (by decide) (j:=current) h
    (inputRates_rates _ (by decide +kernel))
    (fun _ hi => List.all_eq_true.mp input_checked _ (List.mem_range.mpr hi))

theorem tube_proved : Proved tube 192 467 32768 36 curC := by
  intro J a h
  exact Long.tracks_of_fast (by decide) (by decide) (j:=current) h
    (tubeRates_rates _ (by decide +kernel))
    (fun _ hi => List.all_eq_true.mp tube_checked _ (List.mem_range.mpr hi))

theorem first : HHBatch.Center 0 0 :=
  certifyC input_proved tube_proved (by decide +kernel)

#print axioms first
end HHMixed.Center
