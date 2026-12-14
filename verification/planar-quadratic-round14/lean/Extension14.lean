import Goel72
import FiveNests
import Unbounded14
import FourCap

/-!
# Changing the product restriction

The minimum falls to five without the product bound. Even allowing four
molecules in each product still rules out five reactions.
-/
namespace PlanarOrderTwo
open Chemical Chemical.Nests

theorem five_necessary (rs : List Channel) (h : twoSeparated rs) : 5 ≤ rs.length := by
  simpa using Unbounded.five_lower _ (toSeparated h)

theorem five_sharp : sharpMinimum (fun _ => True) 5 := by
  refine ⟨fun rs _ => five_necessary rs, Five.exampleList.map lower, ?_, trivial,
    rational_lower Five.rational, ofApart Five.exact⟩
  rw [List.length_map, Five.size]

theorem four_cap_lower (rs : List Channel) (hprod : productBound rs 4)
    (hsep : twoSeparated rs) : 6 ≤ rs.length := by
  have hs : ∀ r ∈ rs.map lift, r.dst.1+r.dst.2 ≤ 4 := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact hprod a ha
  simpa using four_cap (rs.map lift) hs (toSeparated hsep)

theorem equal_product_limit {m : ℕ} (hm : ∀ r ∈ Five.exampleList, r.dst.1+r.dst.2 ≤ m) :
    sharpMinimum (fun rs => productBound rs m) 5 := by
  refine ⟨fun rs _ => five_necessary rs, Five.exampleList.map lower, ?_, product_lower hm,
    rational_lower Five.rational, ofApart Five.exact⟩
  rw [List.length_map, Five.size]

theorem finite_witness : sharpMinimum (fun rs => productBound rs 157) 5 :=
  equal_product_limit Five.products

#print axioms PlanarOrderTwo.five_sharp
#print axioms PlanarOrderTwo.four_cap_lower
#print axioms PlanarOrderTwo.finite_witness
end PlanarOrderTwo
