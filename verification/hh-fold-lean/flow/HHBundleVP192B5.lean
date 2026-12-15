import HHBundleDP192B5

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B5 : ∀ i : Fin 4,
    checkList 192 ((5 * 4 + i.val) % 48) (blockP192B5 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B5
end HHBundle
