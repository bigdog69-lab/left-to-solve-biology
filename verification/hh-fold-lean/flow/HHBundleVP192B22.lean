import HHBundleDP192B22

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B22 : ∀ i : Fin 4,
    checkList 192 ((22 * 4 + i.val) % 48) (blockP192B22 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B22
end HHBundle
