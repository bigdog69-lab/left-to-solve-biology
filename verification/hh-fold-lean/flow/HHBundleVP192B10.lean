import HHBundleDP192B10

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B10 : ∀ i : Fin 4,
    checkList 192 ((10 * 4 + i.val) % 48) (blockP192B10 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B10
end HHBundle
