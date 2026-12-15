import HHBundleDP128B28

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B28 : ∀ i : Fin 12,
    checkList 128 ((28 * 12 + i.val) % 48) (blockP128B28 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B28
end HHBundle
