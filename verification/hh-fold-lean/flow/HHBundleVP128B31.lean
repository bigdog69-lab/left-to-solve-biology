import HHBundleDP128B31

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B31 : ∀ i : Fin 12,
    checkList 128 ((31 * 12 + i.val) % 48) (blockP128B31 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B31
end HHBundle
