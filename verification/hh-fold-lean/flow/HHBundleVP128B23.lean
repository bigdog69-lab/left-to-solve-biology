import HHBundleDP128B23

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B23 : ∀ i : Fin 12,
    checkList 128 ((23 * 12 + i.val) % 48) (blockP128B23 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B23
end HHBundle
