import HHBundleDP128B36

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B36 : ∀ i : Fin 12,
    checkList 128 ((36 * 12 + i.val) % 48) (blockP128B36 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B36
end HHBundle
