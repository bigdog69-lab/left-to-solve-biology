import HHBundleDP192B16

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B16 : ∀ i : Fin 4,
    checkList 192 ((16 * 4 + i.val) % 48) (blockP192B16 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B16
end HHBundle
