import Third
import Projection
import OutsideRoot
import Result

/-!
# The elimination of two occupied nests for three positive cycles

First work in the normalized saddle chart and exploit a third equilibrium.
The sign of the vertical coordinate chooses which chart to use.
-/
noncomputable section
namespace Chemical
open FourCycles Set FourCycles.Saddle

def CenterExclusion : Prop :=
  ∀ (p : Params), 0 < p.q → p.q < 1 → 1 ≤ p.A → p.θ = 0 → p.α = 0 → p.β = 0 →
    ∀ {m : Plane}, 0 < m.2 → m ∈ p.field.marks → False

theorem chart_extra_pos (cent : CenterExclusion) {p : Params} {m n z : Plane}
    (hq : 0 < p.q) (hk : p.q < 1) (hA : 0 < p.A) (hθ : p.θ ≤ 0)
    (hm : 0 < m.2) (hn : n.2 < 0) (hu : m ∈ p.field.marks) (hl : n ∈ p.field.marks)
    (hz : p.field.eval z = 0) (hzp : 0 < z.2) (hne : z ≠ m) :
    (p.field.nest m).encard = 1 ∧ (p.field.nest n).encard = 1 := by
  have hp := p.saddleRange_of_positive hA hq hk
  have hs : p.θ = 0 → p.α ≠ 0 ∨ p.β ≠ 0 := by
    intro h
    by_contra! he
    rcases le_total 1 p.A with h1 | h1
    · exact cent p hq hk h1 h he.1 he.2 hm hu
    · have hh : 1 ≤ p.flipped.A := (le_div_iff₀ hA).mpr (by linarith)
      apply cent p.flipped hq hk hh h
        (by rw [(p.flipped_residues hA).1,he.2,neg_zero,zero_div])
        (by rw [(p.flipped_residues hA).2,he.1,neg_zero,zero_div])
        (show 0 < (p.flipPoint n).2 from div_pos (neg_pos.mpr hn) hA)
      exact (p.flipConjugacy hA.ne').mark hl
  obtain ⟨b,hb⟩ := represent_pair hq hk hA hθ hs hm hn hu hl
  obtain ⟨f,t,ht,he,hout⟩ := match_outside hp hm hu hz hne
  exact hb.extraRoot_pair_of_outside f ht he hzp (root_data hp hz).2.2 hout hm hn hu hl

theorem chart_extra (cent : CenterExclusion) {p : Params} {m n z : Plane}
    (hq : 0 < p.q) (hk : p.q < 1) (hA : 0 < p.A) (hθ : p.θ ≤ 0)
    (hm : 0 < m.2) (hn : n.2 < 0) (hu : m ∈ p.field.marks) (hl : n ∈ p.field.marks)
    (hz : p.field.eval z = 0) (hz1 : z ≠ m) (hz2 : z ≠ n) :
    (p.field.nest m).encard = 1 ∧ (p.field.nest n).encard = 1 := by
  rcases lt_or_gt_of_ne (root_data (p.saddleRange_of_positive hA hq hk) hz).1 with h|h
  · let e := p.flipConjugacy hA.ne'
    rw [e.nest_count,e.nest_count n]
    exact (chart_extra_pos cent (p := p.flipped) hq hk (one_div_pos.mpr hA) hθ
      (show 0 < (e.map n).2 from div_pos (neg_pos.mpr hn) hA)
      (show (e.map m).2 < 0 from div_neg_of_neg_of_pos (neg_lt_zero.mpr hm) hA)
      (e.mark hl) (e.mark hu) (e.equilibrium hz)
      (show 0 < (e.map z).2 from div_pos (neg_pos.mpr h) hA)
      (e.map.injective.ne hz2)).symm
  · exact chart_extra_pos cent hq hk hA hθ hm hn hu hl hz h hz1

def ChartExistence : Prop :=
  ∀ {F : FourCycles.Field} {a b : Plane}, a ∈ F.marks → b ∈ F.marks → a ≠ b →
    F.positiveDefinite → ∃ (p : Params) (e : FourCycles.Conjugacy F p.field),
      0 < p.q ∧ p.q < 1 ∧ 0 < p.A ∧ p.θ ≤ 0 ∧ (e.map a).2 * (e.map b).2 < 0

/-- Distribution for an arbitrary quadratic field with a third equilibrium.
The third point is allowed to be degenerate and need not be positive. -/
theorem extra_equilibrium (cent : CenterExclusion) (chart : ChartExistence)
    {F : FourCycles.Field} {a b z : Plane} (ha : a ∈ F.marks) (hb : b ∈ F.marks)
    (hab : a ≠ b) (hz : F.eval z = 0) (hza : z ≠ a) (hzb : z ≠ b) :
    (F.nest a).encard = 1 ∧ (F.nest b).encard = 1 := by
  by_cases hd : F.positiveDefinite
  · obtain ⟨p,e,hq,hk,hA,hθ,h⟩ := chart ha hb hab hd
    rw [e.nest_count, e.nest_count b]
    rcases mul_neg_iff.mp h with ⟨hm,hn⟩|⟨hm,hn⟩
    · exact chart_extra cent hq hk hA hθ hm hn (e.mark ha) (e.mark hb)
        (e.equilibrium hz) (e.map.injective.ne hza) (e.map.injective.ne hzb)
    · exact (chart_extra cent hq hk hA hθ hn hm (e.mark hb) (e.mark ha)
        (e.equilibrium hz) (e.map.injective.ne hzb) (e.map.injective.ne hza)).symm
  · exact ⟨(two_nest_distribution F).both hd a ha b hb hab,
      (two_nest_distribution F).both hd b hb a ha hab.symm⟩

/-- The boundary comparison and the additional-equilibrium argument together
give the distribution implication in Goel's Corollary B. -/
theorem from_charts (cent : CenterExclusion) (chart : ChartExistence) : goelB := by
  intro v hv hi hc
  obtain ⟨F,rfl⟩ := (FourCycles.Field.representable_iff _).mpr hv
  by_contra hm
  have hsub : positiveCycles F.eval ⊆ F.cycles := fun _ h => positive_internal_cycle h
  obtain ⟨Γ, hΓ⟩ := encard_pos.mp (lt_of_lt_of_le (by norm_num) hc)
  obtain ⟨a, ha, hinside, _⟩ := disk_marks F Γ (hsub hΓ)
  have hm' : ¬ positiveCycles F.eval ⊆ QuadraticODE.nest F.eval a := fun h => hm ⟨a,h⟩
  obtain ⟨Δ,hΔ,hn⟩ := not_subset.mp hm'
  obtain ⟨b, hb, hj, _⟩ := disk_marks F Δ (hsub hΔ)
  have hab : a ≠ b := by
    rintro rfl
    exact hn ⟨hΔ.1,hb.1,hj⟩
  have hma : a ∈ F.marks := ⟨Γ, hsub hΓ, ha.1, hinside⟩
  have hmb : b ∈ F.marks := ⟨Δ, hsub hΔ, hb.1, hj⟩
  have hpair : F.marks = {a,b} := by
    apply Eq.symm
    have hs : ({a,b} : Set Plane) ⊆ F.marks :=
      insert_subset hma (singleton_subset_iff.mpr hmb)
    apply (Set.toFinite {a,b}).eq_of_subset_of_encard_le hs
    rw [Set.encard_pair hab]
    exact (encard_mono (disk_marks F).subset_good).trans (good_two F)
  have hboth : (F.nest a).encard = 1 ∧ (F.nest b).encard = 1 := by
    by_cases hd : F.positiveDefinite
    · obtain ⟨z,hz,hza,hzb⟩ := third hi hd ha hb hab (insideX hΓ.2 hinside)
        (insideY hΓ.2 hinside) (insideX hΔ.2 hj) (insideY hΔ.2 hj)
      exact extra_equilibrium cent chart hma hmb hab hz hza hzb
    · exact ⟨(two_nest_distribution F).both hd a hma b hmb hab,
        (two_nest_distribution F).both hd b hmb a hma hab.symm⟩
  obtain ⟨h₁,h₂⟩ := hboth
  have h3 := hc.trans (encard_mono hsub)
  rw [(disk_marks F).pair hpair, encard_union_eq ((disk_marks F).disjoint hab), h₁, h₂] at h3
  norm_num at h3
end Chemical
end
