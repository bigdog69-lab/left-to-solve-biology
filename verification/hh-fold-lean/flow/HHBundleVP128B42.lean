import HHBundleDP128B42

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B42 : ∀ i : Fin 12,
    checkList 128 ((42 * 12 + i.val) % 48) (blockP128B42 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B42
end HHBundle
