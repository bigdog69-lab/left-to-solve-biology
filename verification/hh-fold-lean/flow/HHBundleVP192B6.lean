import HHBundleDP192B6

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B6 : ∀ i : Fin 4,
    checkList 192 ((6 * 4 + i.val) % 48) (blockP192B6 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B6
end HHBundle
