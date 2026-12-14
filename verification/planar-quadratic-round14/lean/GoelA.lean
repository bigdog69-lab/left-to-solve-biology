import Sharp13
import WeakPersistence

/-!
# Goel, Theorem A for weakly inward quadratic fields

Under the two-nest hypotheses the argument in fact gives exactly two
cycles on the entire plane. Only the surrounding equilibria need to be
known to be in the open quadrant, by weak persistence.
-/

namespace Chemical
open FourCycles QuadraticODE Set

def positiveNest (v : Point → Point) (a : Point) : Set (Set Point) :=
  positiveCycles v ∩ nest v a

theorem positiveNest_eq {F : FourCycles.Field} (hi : inward F.eval)
    {a : Plane} (hx : 0 < a.1) (hy : 0 < a.2) : positiveNest F.eval a = F.nest a := by
  apply Set.Subset.antisymm
  · intro Γ h
    exact ⟨positive_internal_cycle h.1, h.2.2⟩
  · intro Γ h
    have hc := weakPersistence hi hx hy h
    exact ⟨hc,hc.1,h.2⟩

theorem goelA (v : Point → Point) (hv : quadratic v) (hi : inward v)
    {a b : Point} (hab : a ≠ b) (ha : (positiveNest v a).Nonempty)
    (hb : (positiveNest v b).Nonempty) :
    (positiveNest v a).encard = 1 ∧ (positiveNest v b).encard = 1 ∧
      (cycles v).encard = 2 := by
  obtain ⟨F,rfl⟩ := (FourCycles.Field.representable_iff _).mpr hv
  obtain ⟨Γ,hΓ,hΓ'⟩ := ha
  obtain ⟨Δ,hΔ,hΔ'⟩ := hb
  have hx := insideX hΓ.2 hΓ'.2.2
  have hy := insideY hΓ.2 hΓ'.2.2
  have hu := insideX hΔ.2 hΔ'.2.2
  have hw := insideY hΔ.2 hΔ'.2.2
  have hma : a ∈ F.marks := ⟨Γ,positive_internal_cycle hΓ,hΓ'.2⟩
  have hmb : b ∈ F.marks := ⟨Δ,positive_internal_cycle hΔ,hΔ'.2⟩
  have hd := disk_marks F
  have ht : (F.nest a).encard = 1 ∧ (F.nest b).encard = 1 := by
    by_cases hp : F.positiveDefinite
    · obtain ⟨z,hz,hza,hzb⟩ := third hi hp (hd.subset_good hma) (hd.subset_good hmb)
        hab hx hy hu hw
      exact third_equilibrium_distribution hma hmb hab hz hza hzb
    · exact ⟨(two_nest_distribution F).both hp a hma b hmb hab,
        (two_nest_distribution F).both hp b hmb a hma hab.symm⟩
  rw [positiveNest_eq hi hx hy, positiveNest_eq hi hu hw]
  refine ⟨ht.1,ht.2,?_⟩
  have hpair : F.marks = {a,b} := by
    symm
    apply (Set.toFinite {a,b}).eq_of_subset_of_encard_le
      (insert_subset hma (singleton_subset_iff.mpr hmb))
    rw [Set.encard_pair hab]
    exact (encard_mono hd.subset_good).trans (good_two F)
  have e : cycles F.eval = F.cycles :=
    Set.ext fun Γ => (F.mem_cycles_iff_pointIsolated Γ).symm
  rw [e, hd.pair hpair, encard_union_eq (hd.disjoint hab), ht.1, ht.2]
  norm_num

theorem upperInward (v : Point → Point) (hv : quadratic v) (hi : inward v) :
    (positiveCycles v).encard ≤ 3 := by
  rcases le_total (positiveCycles v).encard 3 with h|h
  · exact h
  obtain ⟨a,ha⟩ := goelB_unconditional v hv hi h
  exact (encard_mono ha).trans ((Palomar.bound.1 v hv).1 a)

#print axioms Chemical.goelA
#print axioms Chemical.upperInward
end Chemical
