import HHBundleDP192B7

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B7 : ∀ i : Fin 4,
    checkList 192 ((7 * 4 + i.val) % 48) (blockP192B7 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B7
end HHBundle
