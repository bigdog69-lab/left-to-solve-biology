import HHBundleDP128B32

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B32 : ∀ i : Fin 12,
    checkList 128 ((32 * 12 + i.val) % 48) (blockP128B32 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B32
end HHBundle
