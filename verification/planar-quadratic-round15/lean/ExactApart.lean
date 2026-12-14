import NestTransport
import GoelA

/-!
# The two displayed cycles exhaust the whole plane

Apply the earlier proof of Goel's distribution theorem to both occupied
positive nests. The two distinct images already account for the total
number of limit cycles, and each of their nests is a singleton.
-/
namespace Chemical.Nests
open QuadraticODE Set

variable {rs : List Reaction}

theorem Apart.pair (h : Apart (flow rs)) :
    ∃ Γ Δ : Set Point, Γ ≠ Δ ∧ cycles (flow rs) = {Γ,Δ} ∧
    positiveCycles (flow rs) = {Γ,Δ} ∧ ∃ a b : Point, a ≠ b ∧
      positiveNest (flow rs) a = {Γ} ∧ positiveNest (flow rs) b = {Δ} := by
  obtain ⟨Γ,hΓ,Δ,hΔ,hne,_,_,a,b,hab,ha,hb,hs,ht⟩ := h
  have hu : Γ ∈ positiveNest (flow rs) a := ⟨hΓ,hΓ.1,ha,hs⟩
  have hv : Δ ∈ positiveNest (flow rs) b := ⟨hΔ,hΔ.1,hb,ht⟩
  obtain ⟨h₁,h₂,h₃⟩ := goelA _ (degree rs) (faces rs) hab ⟨Γ,hu⟩ ⟨Δ,hv⟩
  have hp : ({Γ,Δ} : Set (Set Point)) ⊆ positiveCycles (flow rs) :=
    insert_subset hΓ (singleton_subset_iff.mpr hΔ)
  have hc : positiveCycles (flow rs) ⊆ cycles (flow rs) := fun _ hx => hx.1
  have he : ({Γ,Δ} : Set (Set Point)) = cycles (flow rs) := by
    apply (Set.toFinite {Γ,Δ}).eq_of_subset_of_encard_le (hp.trans hc)
    rw [encard_pair hne,h₃]
  refine ⟨Γ,Δ,hne,he.symm,Subset.antisymm (hc.trans he.ge) hp,a,b,hab,?_,?_⟩
  · symm
    apply (Set.toFinite {Γ}).eq_of_subset_of_encard_le (singleton_subset_iff.mpr hu)
    rw [encard_singleton,h₁]
  · symm
    apply (Set.toFinite {Δ}).eq_of_subset_of_encard_le (singleton_subset_iff.mpr hv)
    rw [encard_singleton,h₂]

theorem Apart.two (h : Apart (flow rs)) : (positiveCycles (flow rs)).encard = 2 := by
  obtain ⟨_,_,hne,_,he,_⟩ := h.pair
  rw [he,encard_pair hne]

theorem Apart.global_two (h : Apart (flow rs)) : (cycles (flow rs)).encard = 2 := by
  obtain ⟨_,_,hne,he,_⟩ := h.pair
  rw [he,encard_pair hne]

#print axioms Chemical.Nests.Apart.two
#print axioms Chemical.Nests.Apart.global_two
end Chemical.Nests
