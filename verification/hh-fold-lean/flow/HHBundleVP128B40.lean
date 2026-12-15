import HHBundleDP128B40

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B40 : ∀ i : Fin 12,
    checkList 128 ((40 * 12 + i.val) % 48) (blockP128B40 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B40
end HHBundle
