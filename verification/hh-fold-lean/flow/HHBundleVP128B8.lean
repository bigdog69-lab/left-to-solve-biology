import HHBundleDP128B8

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B8 : ∀ i : Fin 12,
    checkList 128 ((8 * 12 + i.val) % 48) (blockP128B8 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B8
end HHBundle
