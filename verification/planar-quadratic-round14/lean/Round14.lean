import Round14Model
import Extension14
import SharpSix
import SixNests
import TinyFive

/-! # The two sharp reaction counts for separated limit cycles -/
namespace PlanarOrderTwo

open Chemical Chemical.Nests

theorem six_at_five :
    ∃ rs : List Channel, rs.length = 6 ∧ productBound rs 5 ∧ rationalRates rs ∧
      twoSeparated rs ∧ (positiveLimitCycles rs).encard = 2 := by
  refine ⟨Six.exampleList.map lower, ?_, product_lower Six.products,
    rational_lower Six.rational, ofApart Six.exact⟩
  rw [List.length_map, Six.size]

theorem sharp_from_seven (m : ℕ) (hm : 7 ≤ m) :
    sharpMinimum (fun rs => productBound rs m) 5 := by
  refine ⟨fun rs _ => five_necessary rs, TinyFive.exampleList.map lower, ?_,
    product_lower (fun r hr => (TinyFive.products r hr).trans hm),
    rational_lower TinyFive.rational, ofApart TinyFive.exact⟩
  rw [List.length_map, TinyFive.size]

theorem reactionMinima_solved : reactionMinima :=
  ⟨goel72_solved, five_sharp, four_cap_lower, six_at_five, sharp_from_seven⟩

#print PlanarOrderTwo.twoSeparated
#print PlanarOrderTwo.sharpMinimum
#print PlanarOrderTwo.reactionMinima
#print axioms PlanarOrderTwo.reactionMinima_solved
#print axioms PlanarOrderTwo.goel72_solved
#print axioms Chemical.Nests.minimum_seven
#print axioms Chemical.Nests.seven_lower_roots
#print axioms Chemical.Nests.Seven.exact
#print axioms PlanarOrderTwo.five_sharp
#print axioms Chemical.Nests.Five.exact
#print axioms Chemical.Nests.Apart.global_two
#print axioms Chemical.Nests.SixFoci.sharp
end PlanarOrderTwo
