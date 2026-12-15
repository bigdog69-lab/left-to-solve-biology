import HHBundleDP128B2

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B2 : ∀ i : Fin 12,
    checkList 128 ((2 * 12 + i.val) % 48) (blockP128B2 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B2
end HHBundle
