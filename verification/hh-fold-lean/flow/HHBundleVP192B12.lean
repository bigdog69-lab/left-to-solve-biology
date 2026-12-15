import HHBundleDP192B12

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B12 : ∀ i : Fin 4,
    checkList 192 ((12 * 4 + i.val) % 48) (blockP192B12 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B12
end HHBundle
