import HHBundleDP128B26

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B26 : ∀ i : Fin 12,
    checkList 128 ((26 * 12 + i.val) % 48) (blockP128B26 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B26
end HHBundle
