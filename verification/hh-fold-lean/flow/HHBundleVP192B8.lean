import HHBundleDP192B8

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem passP192B8 : ∀ i : Fin 4,
    checkList 192 ((8 * 4 + i.val) % 48) (blockP192B8 i.val) = true := by
  decide +kernel

#print axioms HHBundle.passP192B8
end HHBundle
