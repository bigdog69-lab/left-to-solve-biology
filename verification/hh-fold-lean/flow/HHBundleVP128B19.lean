import HHBundleDP128B19

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP128B19 : ∀ i : Fin 12,
    checkList 128 ((19 * 12 + i.val) % 48) (blockP128B19 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP128B19
end HHBundle
