import CountModel15
import LowerSplit
import SearchTwo
import FiveInputs
import FourCap

/-!
# One field attains every sharp reaction count

Lower bounds apply to every list and to all positive real rates.
The upper bounds use three rational realizations with equal fields.
-/
namespace PlanarOrderTwo
open Chemical Chemical.Nests

theorem count_lower (rs : List Channel) (h : twoSeparated rs) :
    5 ≤ inputCount rs ∧ 5 ≤ rs.length := by
  exact ⟨five_inputs rs h, by simpa using Unbounded.five_lower _ (toSeparated h)⟩

theorem cap_lower (d : ℕ) (rs : List Channel) (hs : productBound rs d)
    (h : twoSeparated rs) : 3 ≤ d ∧ threshold d ≤ rs.length := by
  have h3 : 3 ≤ d := by
    by_contra! hd
    exact two_cap_impossible rs (fun r hr => (hs r hr).trans (by omega)) h
  refine ⟨h3,?_⟩
  unfold threshold
  split
  · rename_i he
    subst d
    exact goel72_solved.1 rs hs h
  split
  · rename_i he
    subst d
    have hc : ∀ r ∈ rs.map lift, r.dst.1+r.dst.2 ≤ 4 := by
      intro r hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      exact hs a ha
    simpa using four_cap (rs.map lift) hc (toSeparated h)
  exact (count_lower rs h).2

theorem cap_three : realizes CapFive.system.eval 3 (CapThree.exampleList.map lower) :=
  ⟨(lower_field _).trans CapThree.field_eq, product_lower CapThree.products,
    by rw [List.length_map,CapThree.size]; rfl, by decide +kernel,
    rational_lower CapThree.rational, ofApart CapThree.exact⟩

theorem cap_four : realizes CapFive.system.eval 4 (CapFour.exampleList.map lower) :=
  ⟨(lower_field _).trans CapFour.field_eq, product_lower CapFour.products,
    by rw [List.length_map,CapFour.size]; rfl, by decide +kernel,
    rational_lower CapFour.rational, ofApart CapFour.exact⟩

theorem cap_five (d : ℕ) (hd : 5 ≤ d) :
    realizes CapFive.system.eval d (CapFive.exampleList.map lower) :=
  ⟨(lower_field _).trans CapFive.field_eq,
    product_lower (fun r hr => (CapFive.products r hr).trans hd),
    by rw [List.length_map,CapFive.size]; unfold threshold; split_ifs <;> omega,
    by decide +kernel, rational_lower CapFive.rational, ofApart CapFive.exact⟩

theorem common_field (d : ℕ) (hd : 3 ≤ d) :
    ∃ rs : List Channel, realizes CapFive.system.eval d rs := by
  rcases (show d = 3 ∨ d = 4 ∨ 5 ≤ d by omega) with rfl|rfl|hle
  · exact ⟨_,cap_three⟩
  · exact ⟨_,cap_four⟩
  · exact ⟨_,cap_five d hle⟩

theorem separatedClassification_solved : separatedClassification :=
  ⟨count_lower,cap_lower,CapFive.system.eval,common_field⟩

#print PlanarOrderTwo.separatedClassification
#print axioms PlanarOrderTwo.separatedClassification_solved
end PlanarOrderTwo
