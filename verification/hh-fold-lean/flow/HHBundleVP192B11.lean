import HHBundleDP192B11

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B11 : ∀ i : Fin 4,
    checkList 192 ((11 * 4 + i.val) % 48) (blockP192B11 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B11
end HHBundle
