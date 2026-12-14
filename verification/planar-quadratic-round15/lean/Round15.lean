import FullModel15
import Round14Model
import Sharp15
import NoCycleTwo
import Universal15

/-!
# Exact counts across all product bounds

The previous target follows by logical implication from this statement.
No access to a particular construction is needed for that implication.
-/
namespace PlanarOrderTwo

theorem completeClassification_solved : completeClassification :=
  ⟨separatedClassification_solved, two_cap_empty,
   fun rs hs => ⟨all_plane_positive rs hs,all_plane_two rs hs⟩⟩

theorem sharp_of_classification (h : separatedClassification) (d : ℕ) (hd : 3 ≤ d) :
    sharpMinimum (fun rs => productBound rs d) (threshold d) := by
  refine ⟨fun rs hp hs => (h.2.1 d rs hp hs).2, ?_⟩
  obtain ⟨v,hv⟩ := h.2.2
  obtain ⟨rs,_,hp,hl,_,hq,hs,hc⟩ := hv d hd
  exact ⟨rs,hl,hp,hq,hs,hc⟩

theorem unrestricted_of_classification (h : separatedClassification) :
    sharpMinimum (fun _ => True) 5 := by
  refine ⟨fun rs _ hs => (h.1 rs hs).2, ?_⟩
  obtain ⟨rs,hl,_,hq,hs,hc⟩ := (sharp_of_classification h 5 (by decide)).2
  exact ⟨rs,hl,trivial,hq,hs,hc⟩

theorem implies_round14 (h : completeClassification) : reactionMinima := by
  have s := h.1
  have c4 := sharp_of_classification s 4 (by decide)
  refine ⟨sharp_of_classification s 3 (by decide),unrestricted_of_classification s,
    c4.1,?_,?_⟩
  · obtain ⟨rs,hl,hp,hq,hs,hc⟩ := c4.2
    exact ⟨rs,hl,fun r hr => (hp r hr).trans (by decide),hq,hs,hc⟩
  · intro m hm
    have ht : threshold m = 5 := by unfold threshold; split_ifs <;> omega
    rw [← ht]
    exact sharp_of_classification s m (by omega)

theorem round14_from_round15 : reactionMinima :=
  implies_round14 completeClassification_solved

#print PlanarOrderTwo.completeClassification
#print axioms PlanarOrderTwo.completeClassification_solved
#print axioms PlanarOrderTwo.implies_round14
#print axioms PlanarOrderTwo.round14_from_round15
end PlanarOrderTwo
