import HHBundleDP128B6

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B6 : ∀ i : Fin 12,
    checkList 128 ((6 * 12 + i.val) % 48) (blockP128B6 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B6
end HHBundle
