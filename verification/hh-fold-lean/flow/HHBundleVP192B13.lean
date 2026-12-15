import HHBundleDP192B13

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B13 : ∀ i : Fin 4,
    checkList 192 ((13 * 4 + i.val) % 48) (blockP192B13 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B13
end HHBundle
