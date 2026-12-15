import HHBundleDP192B23

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B23 : ∀ i : Fin 4,
    checkList 192 ((23 * 4 + i.val) % 48) (blockP192B23 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B23
end HHBundle
