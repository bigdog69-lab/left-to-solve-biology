import HHMixedFast
import HHMixedFirst
import HHRateStart
namespace HHMixed.First
set_option maxHeartbeats 50000000
set_option maxRecDepth 32768
theorem check_input3 :
    ((List.range 24).all ((input 3).passesF 128 467 16384 (current 3) HHTrial.startRates)) = true := by
  decide +kernel
end HHMixed.First
