import HHTrialData
import HHDyadicTwenty
namespace HHTrial
open HHQ
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

def grid : Bool :=
  (List.range 24).all fun k => (List.finRange 6).all fun i => decide (rates20 128 k i = firstRates i k)
theorem grid_check : grid = true := by decide +kernel
end HHTrial
