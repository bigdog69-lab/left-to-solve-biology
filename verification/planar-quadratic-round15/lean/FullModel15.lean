import CountModel15

namespace PlanarOrderTwo

def allLimitCycles (rs : List Channel) : Set (Set Point) :=
  {Γ | closedOrbit rs Γ ∧ ∃ U : Set Point, IsOpen U ∧ Γ ⊆ U ∧
     ∀ Δ, closedOrbit rs Δ → (Δ ∩ U).Nonempty → Δ = Γ}

/-- Complete classification. The last clause applies to all realizations,
including those with more reactions than the minimum. -/
def completeClassification : Prop :=
  separatedClassification ∧
  (∀ rs : List Channel, productBound rs 2 → positiveLimitCycles rs = ∅) ∧
  (∀ rs : List Channel, twoSeparated rs →
    allLimitCycles rs = positiveLimitCycles rs ∧ (allLimitCycles rs).encard = 2)

end PlanarOrderTwo
