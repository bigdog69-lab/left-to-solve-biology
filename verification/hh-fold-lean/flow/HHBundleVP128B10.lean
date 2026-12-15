import HHBundleDP128B10

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B10 : ∀ i : Fin 12,
    checkList 128 ((10 * 12 + i.val) % 48) (blockP128B10 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B10
end HHBundle
