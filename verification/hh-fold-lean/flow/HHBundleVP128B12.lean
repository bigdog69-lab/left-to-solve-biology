import HHBundleDP128B12

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B12 : ∀ i : Fin 12,
    checkList 128 ((12 * 12 + i.val) % 48) (blockP128B12 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B12
end HHBundle
