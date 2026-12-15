import HHBundleDP128B21

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B21 : ∀ i : Fin 12,
    checkList 128 ((21 * 12 + i.val) % 48) (blockP128B21 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B21
end HHBundle
