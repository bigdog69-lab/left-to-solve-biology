import HHBundleDP128B24

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B24 : ∀ i : Fin 12,
    checkList 128 ((24 * 12 + i.val) % 48) (blockP128B24 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B24
end HHBundle
