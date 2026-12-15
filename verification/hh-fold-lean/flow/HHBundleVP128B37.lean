import HHBundleDP128B37

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B37 : ∀ i : Fin 12,
    checkList 128 ((37 * 12 + i.val) % 48) (blockP128B37 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B37
end HHBundle
