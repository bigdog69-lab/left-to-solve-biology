import Sparse
import FourCycles.DistributionProof

/-!
# Positivity and compatibility of the cycle definitions

A horizontal line through a point off the positive quadrant cannot meet
a positive cycle when the point has nonpositive ordinate. Combine this
observation with the vertical-line argument from Sparse.
-/

namespace Chemical
open QuadraticODE Set FourCycles

theorem insideY {Γ : Set Point} {a : Point}
    (hΓ : ∀ z ∈ Γ, 0 < z.1 ∧ 0 < z.2) (ha : FourCycles.Surrounds Γ a) :
    0 < a.2 := by
  by_contra hn
  let S : Set Point := (univ : Set ℝ) ×ˢ ({a.2} : Set ℝ)
  have hs : IsPreconnected S := isPreconnected_univ.prod isPreconnected_singleton
  have ht : S ⊆ Γᶜ := by
    intro z hz h
    have he : z.2 = a.2 := hz.2
    exact hn (he ▸ (hΓ z h).2)
  have hm : a ∈ S := ⟨mem_univ _, rfl⟩
  have hb : Bornology.IsBounded S := ha.2.subset (hs.subset_connectedComponentIn hm ht)
  exact not_bddAbove_univ (hb.fst_of_prod (singleton_nonempty _)).bddAbove

/-- Point isolation implies the isolation convention used in Gerko's internal proofs. -/
theorem positive_internal_cycle {F : FourCycles.Field} {Γ : Orbit}
    (hc : Γ ∈ positiveCycles F.eval) : Γ ∈ F.cycles := by
  obtain ⟨⟨ho, U, hu, hs, h⟩, _⟩ := hc
  refine ⟨ho, U, hu, hs, ?_⟩
  intro Γ' hΓ' hsub
  refine h Γ' hΓ' ?_
  obtain ⟨z, _, _, _, rfl⟩ := hΓ'
  exact ⟨z 0, mem_range_self _, hsub (mem_range_self _)⟩

end Chemical
