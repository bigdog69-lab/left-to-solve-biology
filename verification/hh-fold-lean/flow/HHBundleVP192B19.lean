import HHBundleDP192B19

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B19 : ∀ i : Fin 4,
    checkList 192 ((19 * 4 + i.val) % 48) (blockP192B19 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B19
end HHBundle
