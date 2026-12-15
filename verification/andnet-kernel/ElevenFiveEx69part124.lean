import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed19865 (r : Model) : Yes (asgn r) (seeds 19865) :=
  moveClause r 19865 (sparseMask 0x4602ab02ab42ab82abc2ac02ac42ac82acc2ad0) (by decide +kernel) fun h =>
  let h0 := pos h (eq561 r) rfl
  let h1 := pos h (eq5745 r) rfl
  let h2 := pos h (eq5747 r) rfl
  let h3 := pos h (eq5749 r) rfl
  let h4 := pos h (eq5751 r) rfl
  let h5 := pos h (eq5753 r) rfl
  let h6 := pos h (eq5755 r) rfl
  let h7 := pos h (eq5757 r) rfl
  let h8 := pos h (eq5759 r) rfl
  let h9 := pos h (eq5761 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 3 ∨ u = 4
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 3 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 4 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨3, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5744 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5746 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5748 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · exact nx (Or.inr (rfl))
    · apply h4
      have touch : ¬q5750 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h5
      have touch : ¬q5752 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h6
      have touch : ¬q5754 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5756 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5758 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5760 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩

theorem seed19927 (r : Model) : Yes (asgn r) (seeds 19927) :=
  moveClause r 19927 (sparseMask 0xac2ad42ad82adc2ae02ae42ae82aec2af02af4) (by decide +kernel) fun h =>
  let h0 := pos h (eq87 r) rfl
  let h1 := pos h (eq5763 r) rfl
  let h2 := pos h (eq5765 r) rfl
  let h3 := pos h (eq5767 r) rfl
  let h4 := pos h (eq5769 r) rfl
  let h5 := pos h (eq5771 r) rfl
  let h6 := pos h (eq5773 r) rfl
  let h7 := pos h (eq5775 r) rfl
  let h8 := pos h (eq5777 r) rfl
  let h9 := pos h (eq5779 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 3 ∨ u = 5
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 3 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 5 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨3, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5762 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5764 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5766 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h4
      have touch : ¬q5768 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h5
      have touch : ¬q5770 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h6
      have touch : ¬q5772 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5774 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5776 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5778 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

theorem seed19989 (r : Model) : Yes (asgn r) (seeds 19989) :=
  moveClause r 19989 (sparseMask 0xb02af82afc2b002b042b082b0c2b102b142b18) (by decide +kernel) fun h =>
  let h0 := pos h (eq89 r) rfl
  let h1 := pos h (eq5781 r) rfl
  let h2 := pos h (eq5783 r) rfl
  let h3 := pos h (eq5785 r) rfl
  let h4 := pos h (eq5787 r) rfl
  let h5 := pos h (eq5789 r) rfl
  let h6 := pos h (eq5791 r) rfl
  let h7 := pos h (eq5793 r) rfl
  let h8 := pos h (eq5795 r) rfl
  let h9 := pos h (eq5797 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 3 ∨ u = 6
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 3 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 6 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨3, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5780 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5782 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5784 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h4
      have touch : ¬q5786 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5788 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h6
      have touch : ¬q5790 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5792 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5794 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5796 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

end ElevenFiveSAT
