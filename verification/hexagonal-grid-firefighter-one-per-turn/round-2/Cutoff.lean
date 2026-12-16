import Search
import Bridge

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

theorem early11 : EarlySurplus 11 := fun _ _ s => seed_surplus s

theorem at_least78 {C : Finset V} {d : V → ℕ} (s : Best C d) : 78 ≤ (boundary C).card :=
  early_guards s 11 (seed_surplus s)

/-- Unconditional finite result in the proposed game, with advance placements
and even the ineffective or repeated moves permitted by its definitions. -/
theorem cutoff77 (f : TacticFn) (t : ℕ) (ht : t ≤ 77) :
    ¬ Contained (play f t) := cutoff_of_early 11 early11 f t (by omega)

theorem no_containment_through_77 :
    ¬ ∃ strat : ℕ → Finset V → Finset V → V, ∃ t : ℕ, t ≤ 77 ∧ Contained (play strat t) := by
  rintro ⟨f,t,h,done⟩
  exact cutoff77 f t h done

#print axioms early11
#print axioms at_least78
#print axioms cutoff77
#print axioms no_containment_through_77
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
