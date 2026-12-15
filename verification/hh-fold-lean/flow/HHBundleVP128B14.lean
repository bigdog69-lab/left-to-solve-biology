import HHBundleDP128B14

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B14 : ∀ i : Fin 12,
    checkList 128 ((14 * 12 + i.val) % 48) (blockP128B14 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B14
end HHBundle
