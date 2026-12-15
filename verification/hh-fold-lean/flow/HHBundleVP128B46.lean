import HHBundleDP128B46

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B46 : ∀ i : Fin 12,
    checkList 128 ((46 * 12 + i.val) % 48) (blockP128B46 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B46
end HHBundle
