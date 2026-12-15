import HHBundleDP192B0

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B0 : ∀ i : Fin 4,
    checkList 192 ((0 * 4 + i.val) % 48) (blockP192B0 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B0
end HHBundle
