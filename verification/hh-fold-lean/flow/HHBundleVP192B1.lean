import HHBundleDP192B1

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B1 : ∀ i : Fin 4,
    checkList 192 ((1 * 4 + i.val) % 48) (blockP192B1 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B1
end HHBundle
