import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed20171 (r : Model) : Yes (asgn r) (seeds 20171) :=
  moveClause r 20171 (sparseMask 0xbc2b642b682b6c2b702b742b782b7c2b802b84) (by decide +kernel) fun h =>
  let h0 := pos h (eq95 r) rfl
  let h1 := pos h (eq5835 r) rfl
  let h2 := pos h (eq5837 r) rfl
  let h3 := pos h (eq5839 r) rfl
  let h4 := pos h (eq5841 r) rfl
  let h5 := pos h (eq5843 r) rfl
  let h6 := pos h (eq5845 r) rfl
  let h7 := pos h (eq5847 r) rfl
  let h8 := pos h (eq5849 r) rfl
  let h9 := pos h (eq5851 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 3 ∨ u = 9
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 3 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 9 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨3, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5834 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5836 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5838 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h4
      have touch : ¬q5840 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5842 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q5844 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h7
      have touch : ¬q5846 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h8
      have touch : ¬q5848 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h9
      have touch : ¬q5850 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

theorem seed20233 (r : Model) : Yes (asgn r) (seeds 20233) :=
  moveClause r 20233 (sparseMask 0xc02b882b8c2b902b942b982b9c2ba02ba42ba8) (by decide +kernel) fun h =>
  let h0 := pos h (eq97 r) rfl
  let h1 := pos h (eq5853 r) rfl
  let h2 := pos h (eq5855 r) rfl
  let h3 := pos h (eq5857 r) rfl
  let h4 := pos h (eq5859 r) rfl
  let h5 := pos h (eq5861 r) rfl
  let h6 := pos h (eq5863 r) rfl
  let h7 := pos h (eq5865 r) rfl
  let h8 := pos h (eq5867 r) rfl
  let h9 := pos h (eq5869 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 3 ∨ u = 10
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 3 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 10 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨3, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5852 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5854 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5856 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h4
      have touch : ¬q5858 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5860 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q5862 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h7
      have touch : ¬q5864 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h8
      have touch : ¬q5866 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h9
      have touch : ¬q5868 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))

theorem seed20284 (r : Model) : Yes (asgn r) (seeds 20284) :=
  moveClause r 20284 (sparseMask 0xe62bac2bb02bb42bb82bbc2bc02bc42bc82bcc) (by decide +kernel) fun h =>
  let h0 := pos h (eq116 r) rfl
  let h1 := pos h (eq5871 r) rfl
  let h2 := pos h (eq5873 r) rfl
  let h3 := pos h (eq5875 r) rfl
  let h4 := pos h (eq5877 r) rfl
  let h5 := pos h (eq5879 r) rfl
  let h6 := pos h (eq5881 r) rfl
  let h7 := pos h (eq5883 r) rfl
  let h8 := pos h (eq5885 r) rfl
  let h9 := pos h (eq5887 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 4 ∨ u = 5
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 4 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 5 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨4, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5870 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5872 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5874 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5876 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · exact nx (Or.inr (rfl))
    · apply h5
      have touch : ¬q5878 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h6
      have touch : ¬q5880 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5882 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5884 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5886 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

end ElevenFiveSAT
