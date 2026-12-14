import Goel72
import Unbounded14

/-!
# Distinct substrate complexes for two separated positive limit cycles

There are six possible source complexes. The empty complex, the mixed
complex and 2X are necessary in the chosen ordering. At least two of
the three remaining complexes must occur. Counting distinct substrate
pairs makes the result independent of any repeated or inert channels.
-/

namespace PlanarOrderTwo
open Chemical Chemical.Nests Chemical.Three FourCycles

private theorem used_inputs {rs : List Reaction} {p q : Plane}
    (h : Ordered (network rs) p q) (S : Finset (ℕ × ℕ))
    (incl : ∀ s ∈ rs.map Reaction.src, counts s ∈ S) :
    5 ≤ S.card := by
  have hx : (2,0) ∈ S := by
    apply incl .xx
    by_contra hn
    exact h.first_square.ne' (absent hn).1
  have hm : (1,1) ∈ S := by
    apply incl .xy
    by_contra hn
    exact h.xy.ne (absent hn).1
  have hc : (0,0) ∈ S := by
    apply incl .empty
    by_contra hn
    exact h.c.ne' (absent hn).2
  by_cases hy : Source.yy ∈ rs.map Reaction.src
  · have hyy : (0,2) ∈ S := incl .yy hy
    by_cases hu : Source.x ∈ rs.map Reaction.src
    · have ha : (1,0) ∈ S := incl .x hu
      have hh : ({(2,0),(1,1),(0,0),(0,2),(1,0)} : Finset (ℕ × ℕ)) ⊆ S := by
        simp [Finset.insert_subset_iff,hx,hm,hc,hyy,ha]
      exact le_trans (by decide) (Finset.card_le_card hh)
    have hv : Source.y ∈ rs.map Reaction.src := by
      by_contra hn
      have hb := absent hu
      have hd := absent hn
      exact h.need_linear ⟨hb.1,hd.1,hb.2,hd.2⟩
    have ha : (0,1) ∈ S := incl .y hv
    have hh : ({(2,0),(1,1),(0,0),(0,2),(0,1)} : Finset (ℕ × ℕ)) ⊆ S := by
      simp [Finset.insert_subset_iff,hx,hm,hc,hyy,ha]
    exact le_trans (by decide) (Finset.card_le_card hh)
  have ht := missing_yy h.first_square h.xy h.py h.hp.1 h.mp (absent hy).1
  have ha : (1,0) ∈ S := by
    apply incl .x
    by_contra hn
    exact ht.1.ne (absent hn).1
  have hb : (0,1) ∈ S := by
    apply incl .y
    by_contra hn
    exact ht.2.ne' (absent hn).1
  have hh : ({(2,0),(1,1),(0,0),(1,0),(0,1)} : Finset (ℕ × ℕ)) ⊆ S := by
    simp [Finset.insert_subset_iff,hx,hm,hc,ha,hb]
  exact le_trans (by decide) (Finset.card_le_card hh)

/-- Two positive limit cycles with disjoint interiors require at least
five distinct substrates, for any product sizes and positive real rates. -/
theorem five_inputs (rs : List Channel) (h : twoSeparated rs) :
    5 ≤ (rs.map Channel.substrate).toFinset.card := by
  obtain ⟨_,_,ha,hb,hpa,hpb,hne⟩ := marked_pair _ (toSeparated h)
  obtain ⟨e,p,q,ho,_,_⟩ := occupy_marks ha hb hpa hpb hne
  let f : ℕ × ℕ → ℕ × ℕ := if e then Prod.swap else id
  apply le_trans _ (Finset.card_image_le (s := (rs.map Channel.substrate).toFinset) (f := f))
  apply used_inputs ho
  intro s hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  cases e
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    apply Finset.mem_image.mpr
    exact ⟨b.substrate,List.mem_toFinset.mpr (List.mem_map_of_mem hb),
      (encode_eq b.substrate b.order).symm⟩
  simp only [ordered,ite_true] at ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  apply Finset.mem_image.mpr
  have ht (u : Source) : counts (turn u) = (counts u).swap := by cases u <;> rfl
  refine ⟨b.substrate,List.mem_toFinset.mpr (List.mem_map_of_mem hb),?_⟩
  change b.substrate.swap = counts (turn (encode b.substrate))
  rw [ht,encode_eq b.substrate b.order]

#print axioms PlanarOrderTwo.five_inputs
end PlanarOrderTwo
