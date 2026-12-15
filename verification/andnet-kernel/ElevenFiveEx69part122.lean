import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed19566 (r : Model) : Yes (asgn r) (seeds 19566) :=
  moveClause r 19566 (sparseMask 0x7629fc2a002a042a082a0c2a102a142a182a1c) (by decide +kernel) fun h =>
  let h0 := pos h (eq60 r) rfl
  let h1 := pos h (eq5655 r) rfl
  let h2 := pos h (eq5657 r) rfl
  let h3 := pos h (eq5659 r) rfl
  let h4 := pos h (eq5661 r) rfl
  let h5 := pos h (eq5663 r) rfl
  let h6 := pos h (eq5665 r) rfl
  let h7 := pos h (eq5667 r) rfl
  let h8 := pos h (eq5669 r) rfl
  let h9 := pos h (eq5671 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 2 ∨ u = 6
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 2 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 6 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨2, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5654 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5656 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h3
      have touch : ¬q5658 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5660 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5662 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h6
      have touch : ¬q5664 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5666 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5668 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5670 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

theorem seed19624 (r : Model) : Yes (asgn r) (seeds 19624) :=
  moveClause r 19624 (sparseMask 0x7a2a202a242a282a2c2a302a342a382a3c2a40) (by decide +kernel) fun h =>
  let h0 := pos h (eq62 r) rfl
  let h1 := pos h (eq5673 r) rfl
  let h2 := pos h (eq5675 r) rfl
  let h3 := pos h (eq5677 r) rfl
  let h4 := pos h (eq5679 r) rfl
  let h5 := pos h (eq5681 r) rfl
  let h6 := pos h (eq5683 r) rfl
  let h7 := pos h (eq5685 r) rfl
  let h8 := pos h (eq5687 r) rfl
  let h9 := pos h (eq5689 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 2 ∨ u = 7
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 2 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 7 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨2, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5672 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5674 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h3
      have touch : ¬q5676 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5678 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5680 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q5682 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h7
      have touch : ¬q5684 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5686 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5688 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

end ElevenFiveSAT
