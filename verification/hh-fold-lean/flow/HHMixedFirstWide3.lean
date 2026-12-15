import HHMixedFast
import HHMixedFirst
import HHRateWideExtended
namespace HHMixed.First
set_option maxHeartbeats 50000000
set_option maxRecDepth 32768
theorem check_wide3 :
    ((List.range 25).all ((tube 3).passesF 128 467 16384 (current 3) HHTrial.wideRates27)) = true := by
  decide +kernel
end HHMixed.First
