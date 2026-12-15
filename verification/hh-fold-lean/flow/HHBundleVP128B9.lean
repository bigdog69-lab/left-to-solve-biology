import HHBundleDP128B9

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B9 : ∀ i : Fin 12,
    checkList 128 ((9 * 12 + i.val) % 48) (blockP128B9 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B9
end HHBundle
