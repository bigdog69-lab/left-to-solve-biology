import HHBundleDP128B29

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B29 : ∀ i : Fin 12,
    checkList 128 ((29 * 12 + i.val) % 48) (blockP128B29 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B29
end HHBundle
