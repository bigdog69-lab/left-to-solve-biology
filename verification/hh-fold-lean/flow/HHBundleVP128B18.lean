import HHBundleDP128B18

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B18 : ∀ i : Fin 12,
    checkList 128 ((18 * 12 + i.val) % 48) (blockP128B18 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B18
end HHBundle
