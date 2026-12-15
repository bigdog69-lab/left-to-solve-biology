import HHBundleDP192B14

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B14 : ∀ i : Fin 4,
    checkList 192 ((14 * 4 + i.val) % 48) (blockP192B14 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B14
end HHBundle
