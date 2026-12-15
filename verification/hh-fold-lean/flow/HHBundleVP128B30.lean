import HHBundleDP128B30

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B30 : ∀ i : Fin 12,
    checkList 128 ((30 * 12 + i.val) % 48) (blockP128B30 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B30
end HHBundle
