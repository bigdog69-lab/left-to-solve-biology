import GoelModel
import S2Bridge
import ExactApart
import SevenLower

/-! # The least number of reactions in Goel's Question 7.2 is seven -/

namespace PlanarOrderTwo
open Chemical Chemical.Nests

theorem toSeparated {rs : List Channel} (h : twoSeparated rs) :
    Separated (flow (rs.map lift)) := by
  obtain ⟨Γ,hΓ,Δ,hΔ,_,_,hd⟩ := h
  unfold Separated
  rw [of_field (lift_field rs)]
  exact ⟨Γ,hΓ,Δ,hΔ,hd⟩

theorem ofApart {rs : List Reaction} (h : Apart (flow rs)) :
    twoSeparated (rs.map lower) ∧ (positiveLimitCycles (rs.map lower)).encard = 2 := by
  unfold twoSeparated
  rw [← of_field (lower_field rs).symm]
  refine ⟨?_,h.two⟩
  obtain ⟨Γ,hΓ,Δ,hΔ,hne,hd,hi,_⟩ := h
  exact ⟨Γ,hΓ,Δ,hΔ,hne,hd,hi⟩

theorem rational_lower {rs : List Reaction} (h : ∀ r ∈ rs, ∃ q : ℚ, (q : ℝ) = r.rate) :
    rationalRates (rs.map lower) := by
  intro r hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  exact h a ha

theorem product_lower {rs : List Reaction} {n : ℕ}
    (h : ∀ r ∈ rs, r.dst.1+r.dst.2 ≤ n) : productBound (rs.map lower) n := by
  intro r hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  exact h a ha

theorem goel72_solved : goel72 := by
  constructor
  · intro rs hprod hsep
    have hs : ∀ r ∈ rs.map lift, r.dst.1+r.dst.2 ≤ 3 := by
      intro r hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      exact hprod a ha
    simpa using seven_lower (rs.map lift) hs (toSeparated hsep)
  · exact ⟨Seven.exampleList.map lower, by rw [List.length_map, Seven.size],
      product_lower Seven.products, rational_lower Seven.rational, ofApart Seven.exact⟩

#print PlanarOrderTwo.goel72
#print PlanarOrderTwo.sharpMinimum
#print axioms PlanarOrderTwo.goel72_solved
end PlanarOrderTwo
