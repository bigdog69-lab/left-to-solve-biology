import HHBundleDP128B20

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B20 : ∀ i : Fin 12,
    checkList 128 ((20 * 12 + i.val) % 48) (blockP128B20 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B20
end HHBundle
