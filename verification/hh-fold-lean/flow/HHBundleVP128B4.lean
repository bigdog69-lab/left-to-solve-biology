import HHBundleDP128B4

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B4 : ∀ i : Fin 12,
    checkList 128 ((4 * 12 + i.val) % 48) (blockP128B4 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B4
end HHBundle
