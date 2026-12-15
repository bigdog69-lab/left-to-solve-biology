import HHBundleDP128B1

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B1 : ∀ i : Fin 12,
    checkList 128 ((1 * 12 + i.val) % 48) (blockP128B1 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B1
end HHBundle
