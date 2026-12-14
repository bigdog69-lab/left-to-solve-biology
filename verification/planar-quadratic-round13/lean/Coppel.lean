import FiniteStrip
import PositiveOrbit

/-!
# Restriction to finite strips

This file isolates the external dynamical implication as a single
proposition on finite strips. The hypothesis has no mass-action terms.
The transfer to the natural strip uses compactness of two candidate orbits.
-/

namespace Chemical.Positive
open Matching Set QuadraticODE

/-- Limit cycles of (3.1) relative to an open finite strip. -/
def finiteCycles (l u : ℝ) (f g : ℝ → ℝ) : Set (Set Point) :=
  {Γ | closedOrbit (lienard f g) Γ ∧ (∀ z ∈ Γ, z.1 ∈ Ioo l u) ∧
    ∃ U : Set Point, IsOpen U ∧ Γ ⊆ U ∧
      ∀ Γ', closedOrbit (lienard f g) Γ' → (∀ z ∈ Γ', z.1 ∈ Ioo l u) →
        (Γ' ∩ U).Nonempty → Γ' = Γ}

/-- External implication from Zegeling, *Nests of limit cycles in quadratic
systems*, Theorems 3.1 and 3.3(iv)(b), specialized to analytic coefficients
and x_g = 1. Only the cardinality conclusion is needed here. -/
def FiniteZegeling : Prop :=
  ∀ (l u : ℝ) (F f g : ℝ → ℝ), Tests l u F f g → (finiteCycles l u f g).encard ≤ 1

private theorem compact_nonempty {Γ : Set Point} {v : Point → Point}
    (ho : closedOrbit v Γ) : IsCompact Γ ∧ Γ.Nonempty := by
  obtain ⟨z, hd, _, ⟨T, hT, hp⟩, rfl⟩ := ho
  refine ⟨?_, range_nonempty _⟩
  have hc : Continuous z := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  rw [← hp.image_Icc hT 0]
  exact isCompact_Icc.image hc

private theorem restrict_cycle {r l u : ℝ} {f g : ℝ → ℝ} {Γ : Set Point}
    (ho : Γ ∈ stripCycles r f g) (hl : r < l) (h : ∀ z ∈ Γ, z.1 ∈ Ioo l u) :
    Γ ∈ finiteCycles l u f g := by
  obtain ⟨hc, _, U, hu, hs, hi⟩ := ho
  exact ⟨hc, h, U, hu, hs, fun Γ' ho' hh' => hi Γ' ho' (fun z hz => hl.trans (hh' z hz).1)⟩

/-- An external bound for each strip with the scalar tests gives the
same bound on the half-infinite strip. -/
theorem fromFinite (h : FiniteZegeling) (r : ℝ) (f g : ℝ → ℝ)
    (hReady : Matching.Ready r f g) : (stripCycles r f g).encard ≤ 1 := by
  obtain ⟨F, strips⟩ := hReady
  refine encard_le_one_iff.mpr ?_
  intro Γ Δ hΓ hΔ
  have a := compact_nonempty hΓ.1
  have b := compact_nonempty hΔ.1
  have hk := a.1.union b.1
  have hn : (Γ ∪ Δ).Nonempty := a.2.mono subset_union_left
  obtain ⟨x, hx, hmin⟩ := hk.exists_isMinOn hn continuous_fst.continuousOn
  obtain ⟨y, _, hmax⟩ := hk.exists_isMaxOn hn continuous_fst.continuousOn
  have hr : r < x.1 := hx.elim (hΓ.2.1 x) (hΔ.2.1 x)
  obtain ⟨L,U, hL, hL', hU, tests⟩ := strips x.1 (max y.1 1 + 1) hr
    (by linarith [le_max_right y.1 (1:ℝ)])
  have hU' : y.1 < U := by linarith [le_max_left y.1 (1:ℝ)]
  have hsub (z : Point) (hz : z ∈ Γ ∪ Δ) : z.1 ∈ Ioo L U :=
    ⟨hL'.trans_le (hmin hz), lt_of_le_of_lt (hmax hz) hU'⟩
  exact encard_le_one_iff.mp (h L U F f g tests) Γ Δ
    (restrict_cycle hΓ hL (fun z hz => hsub z (.inl hz)))
    (restrict_cycle hΔ hL (fun z hz => hsub z (.inr hz)))

#print axioms fromFinite
end Chemical.Positive
