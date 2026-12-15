import HHBundleDP192B18

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B18 : ∀ i : Fin 4,
    checkList 192 ((18 * 4 + i.val) % 48) (blockP192B18 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B18
end HHBundle
