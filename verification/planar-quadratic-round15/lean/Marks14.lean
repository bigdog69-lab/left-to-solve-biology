import Ordered14
import FourCycles.Counting

/-! # Both ordered equilibria are surrounded by isolated cycles -/

namespace Chemical.Nests
open FourCycles Chemical.Three Set

variable {F : FourCycles.Field} {p q : Plane}

private theorem in_marks {a b : Plane} (ha : a ∈ F.marks) (hb : b ∈ F.marks) (hne : a ≠ b)
    (hp : p ∈ F.good) : p ∈ F.marks := by
  have hsub : ({a,b} : Set Plane) ⊆ F.marks :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  have he : ({a,b} : Set Plane) = F.good := by
    apply (Set.toFinite {a,b}).eq_of_subset_of_encard_le (hsub.trans (disk_marks F).subset_good)
    rw [encard_pair hne]
    exact good_two F
  exact hsub (he.symm ▸ hp)

theorem occupy_marks {rs : List Reaction} {a b : Plane}
    (ha : a ∈ (network rs).marks) (hb : b ∈ (network rs).marks)
    (hpa : Pos a) (hpb : Pos b) (hne : a ≠ b) :
    ∃ e : Bool, ∃ p q : Plane, Ordered (network (ordered e rs)) p q ∧
      p ∈ (network (ordered e rs)).marks ∧ q ∈ (network (ordered e rs)).marks := by
  obtain ⟨e,p,q,h⟩ := occupy ((disk_marks _).subset_good ha)
    ((disk_marks _).subset_good hb) hpa hpb hne
  refine ⟨e,p,q,h,?_⟩
  cases e
  · exact ⟨in_marks ha hb hne h.hp, in_marks ha hb hne h.hq⟩
  · simp only [ordered,ite_true,flipped] at h ⊢
    let t := (Horizontal.swapChange (network rs)).toConjugacy
    have ht := t.map.injective.ne hne
    exact ⟨in_marks (t.mark ha) (t.mark hb) ht h.hp, in_marks (t.mark ha) (t.mark hb) ht h.hq⟩

#print axioms Chemical.Nests.occupy_marks
end Chemical.Nests
