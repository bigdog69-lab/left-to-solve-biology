import HHBundleDP192B2

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B2 : ∀ i : Fin 4,
    checkList 192 ((2 * 4 + i.val) % 48) (blockP192B2 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B2
end HHBundle
