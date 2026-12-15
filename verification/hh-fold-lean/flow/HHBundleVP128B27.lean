import HHBundleDP128B27

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B27 : ∀ i : Fin 12,
    checkList 128 ((27 * 12 + i.val) % 48) (blockP128B27 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B27
end HHBundle
