import HHVerifiedBatch
import HHCenterFirst
import HHMixedVerified
import HHTrialFirst

/-!
# Checked base cases and the remaining index range

The center trajectory uses two half steps per mixed step. This module
checks the first half step for the center and the first full step for
the mixed columns. The final theorem is conditional on the remaining
steps. See the generated HHComplete module for the full proof target.
-/
namespace HHBatch
open HHJoint HHVar HHMixed

theorem firstD : DStep 0 0 := by
  intro j hj nz J h
  exact First.verified h hj (fun hj0 => nz ⟨rfl,hj0⟩)

theorem firstC : Center 0 0 := HHMixed.Center.first

def Rest : Prop :=
  ∀ k < 48,
   (∀ n < (pairRows k false).length, ¬ (k = 0 ∧ n = 0) → Center k n) ∧
   (∀ n < (quadRows k 1 (false,false)).length, ¬ (k = 0 ∧ n = 0) → DStep k n)

theorem fold_after_prefix (h : Rest) : HHFold.Target := by
  apply HHBatch.close
  intro k hk
  constructor
  · intro n hn
    by_cases e : k = 0 ∧ n = 0
    · obtain ⟨rfl,rfl⟩ := e; exact firstC
    exact (h k hk).1 n hn e
  · intro n hn
    by_cases e : k = 0 ∧ n = 0
    · obtain ⟨rfl,rfl⟩ := e; exact firstD
    exact (h k hk).2 n hn e

#print axioms HHTrial.physical
#print axioms firstD
#print axioms firstC
#print axioms fold_after_prefix
end HHBatch
