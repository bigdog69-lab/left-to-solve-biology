import HHMixedFast
import HHMixedFirst
import HHRateWideExtended
namespace HHMixed.First
set_option maxHeartbeats 50000000
set_option maxRecDepth 32768
theorem check_wide1 :
    ((List.range 25).all ((tube 1).passesF 128 467 16384 (current 1) HHTrial.wideRates27)) = true := by
  decide +kernel
end HHMixed.First
