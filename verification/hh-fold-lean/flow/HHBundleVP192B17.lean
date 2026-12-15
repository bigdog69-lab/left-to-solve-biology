import HHBundleDP192B17

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B17 : ∀ i : Fin 4,
    checkList 192 ((17 * 4 + i.val) % 48) (blockP192B17 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B17
end HHBundle
