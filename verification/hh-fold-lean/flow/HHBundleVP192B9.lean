import HHBundleDP192B9

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B9 : ∀ i : Fin 4,
    checkList 192 ((9 * 4 + i.val) % 48) (blockP192B9 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B9
end HHBundle
