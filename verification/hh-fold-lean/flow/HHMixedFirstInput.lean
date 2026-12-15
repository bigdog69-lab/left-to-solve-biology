import HHMixedFast
import HHMixedFirst
import HHRateStart
namespace HHMixed.First
set_option maxHeartbeats 50000000
set_option maxRecDepth 32768
theorem check_input1 :
    ((List.range 24).all ((input 1).passesF 128 467 16384 (current 1) HHTrial.startRates)) = true := by
  decide +kernel
end HHMixed.First
