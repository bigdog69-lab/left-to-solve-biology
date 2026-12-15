import HHBundleDP128B17

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B17 : ∀ i : Fin 12,
    checkList 128 ((17 * 12 + i.val) % 48) (blockP128B17 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B17
end HHBundle
