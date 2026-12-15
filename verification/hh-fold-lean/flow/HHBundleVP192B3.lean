import HHBundleDP192B3

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B3 : ∀ i : Fin 4,
    checkList 192 ((3 * 4 + i.val) % 48) (blockP192B3 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B3
end HHBundle
