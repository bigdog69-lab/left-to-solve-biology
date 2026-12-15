import HHBundleDP128B39

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B39 : ∀ i : Fin 12,
    checkList 128 ((39 * 12 + i.val) % 48) (blockP128B39 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B39
end HHBundle
