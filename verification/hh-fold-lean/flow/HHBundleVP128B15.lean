import HHBundleDP128B15

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B15 : ∀ i : Fin 12,
    checkList 128 ((15 * 12 + i.val) % 48) (blockP128B15 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B15
end HHBundle
