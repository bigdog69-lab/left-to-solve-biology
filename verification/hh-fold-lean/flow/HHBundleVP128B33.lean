import HHBundleDP128B33

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B33 : ∀ i : Fin 12,
    checkList 128 ((33 * 12 + i.val) % 48) (blockP128B33 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B33
end HHBundle
