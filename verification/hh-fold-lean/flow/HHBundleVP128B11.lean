import HHBundleDP128B11

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B11 : ∀ i : Fin 12,
    checkList 128 ((11 * 12 + i.val) % 48) (blockP128B11 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B11
end HHBundle
