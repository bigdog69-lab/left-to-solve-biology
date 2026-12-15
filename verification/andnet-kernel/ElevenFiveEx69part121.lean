import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed19391 (r : Model) : Yes (asgn r) (seeds 19391) :=
  moveClause r 19391 (sparseMask 0x336299029942998299c29a029a429a829ac29b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq412 r) rfl
  let h1 := pos h (eq5601 r) rfl
  let h2 := pos h (eq5603 r) rfl
  let h3 := pos h (eq5605 r) rfl
  let h4 := pos h (eq5607 r) rfl
  let h5 := pos h (eq5609 r) rfl
  let h6 := pos h (eq5611 r) rfl
  let h7 := pos h (eq5613 r) rfl
  let h8 := pos h (eq5615 r) rfl
  let h9 := pos h (eq5617 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 2 ∨ u = 3
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 2 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 3 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨2, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5600 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5602 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · exact nx (Or.inr (rfl))
    · apply h3
      have touch : ¬q5604 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h4
      have touch : ¬q5606 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h5
      have touch : ¬q5608 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h6
      have touch : ¬q5610 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5612 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5614 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5616 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩

theorem seed19449 (r : Model) : Yes (asgn r) (seeds 19449) :=
  moveClause r 19449 (sparseMask 0x35829b429b829bc29c029c429c829cc29d029d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq429 r) rfl
  let h1 := pos h (eq5619 r) rfl
  let h2 := pos h (eq5621 r) rfl
  let h3 := pos h (eq5623 r) rfl
  let h4 := pos h (eq5625 r) rfl
  let h5 := pos h (eq5627 r) rfl
  let h6 := pos h (eq5629 r) rfl
  let h7 := pos h (eq5631 r) rfl
  let h8 := pos h (eq5633 r) rfl
  let h9 := pos h (eq5635 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 2 ∨ u = 4
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 2 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 4 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨2, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5618 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5620 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h3
      have touch : ¬q5622 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h4
      have touch : ¬q5624 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h5
      have touch : ¬q5626 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h6
      have touch : ¬q5628 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5630 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5632 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5634 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩

theorem seed19510 (r : Model) : Yes (asgn r) (seeds 19510) :=
  moveClause r 19510 (sparseMask 0x7229d829dc29e029e429e829ec29f029f429f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq58 r) rfl
  let h1 := pos h (eq5637 r) rfl
  let h2 := pos h (eq5639 r) rfl
  let h3 := pos h (eq5641 r) rfl
  let h4 := pos h (eq5643 r) rfl
  let h5 := pos h (eq5645 r) rfl
  let h6 := pos h (eq5647 r) rfl
  let h7 := pos h (eq5649 r) rfl
  let h8 := pos h (eq5651 r) rfl
  let h9 := pos h (eq5653 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 2 ∨ u = 5
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 2 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 5 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨2, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5636 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5638 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h3
      have touch : ¬q5640 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5642 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h5
      have touch : ¬q5644 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h6
      have touch : ¬q5646 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5648 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5650 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5652 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

end ElevenFiveSAT
