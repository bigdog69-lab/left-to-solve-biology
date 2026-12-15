import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed19681 (r : Model) : Yes (asgn r) (seeds 19681) :=
  moveClause r 19681 (sparseMask 0x7e2a442a482a4c2a502a542a582a5c2a602a64) (by decide +kernel) fun h =>
  let h0 := pos h (eq64 r) rfl
  let h1 := pos h (eq5691 r) rfl
  let h2 := pos h (eq5693 r) rfl
  let h3 := pos h (eq5695 r) rfl
  let h4 := pos h (eq5697 r) rfl
  let h5 := pos h (eq5699 r) rfl
  let h6 := pos h (eq5701 r) rfl
  let h7 := pos h (eq5703 r) rfl
  let h8 := pos h (eq5705 r) rfl
  let h9 := pos h (eq5707 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 2 ∨ u = 8
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 2 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 8 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨2, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5690 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5692 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h3
      have touch : ¬q5694 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5696 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5698 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q5700 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h7
      have touch : ¬q5702 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h8
      have touch : ¬q5704 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5706 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

theorem seed19741 (r : Model) : Yes (asgn r) (seeds 19741) :=
  moveClause r 19741 (sparseMask 0x822a682a6c2a702a742a782a7c2a802a842a88) (by decide +kernel) fun h =>
  let h0 := pos h (eq66 r) rfl
  let h1 := pos h (eq5709 r) rfl
  let h2 := pos h (eq5711 r) rfl
  let h3 := pos h (eq5713 r) rfl
  let h4 := pos h (eq5715 r) rfl
  let h5 := pos h (eq5717 r) rfl
  let h6 := pos h (eq5719 r) rfl
  let h7 := pos h (eq5721 r) rfl
  let h8 := pos h (eq5723 r) rfl
  let h9 := pos h (eq5725 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 2 ∨ u = 9
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 2 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 9 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨2, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5708 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5710 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h3
      have touch : ¬q5712 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5714 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5716 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q5718 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h7
      have touch : ¬q5720 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h8
      have touch : ¬q5722 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h9
      have touch : ¬q5724 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

theorem seed19801 (r : Model) : Yes (asgn r) (seeds 19801) :=
  moveClause r 19801 (sparseMask 0x862a8c2a902a942a982a9c2aa02aa42aa82aac) (by decide +kernel) fun h =>
  let h0 := pos h (eq68 r) rfl
  let h1 := pos h (eq5727 r) rfl
  let h2 := pos h (eq5729 r) rfl
  let h3 := pos h (eq5731 r) rfl
  let h4 := pos h (eq5733 r) rfl
  let h5 := pos h (eq5735 r) rfl
  let h6 := pos h (eq5737 r) rfl
  let h7 := pos h (eq5739 r) rfl
  let h8 := pos h (eq5741 r) rfl
  let h9 := pos h (eq5743 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 2 ∨ u = 10
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 2 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 10 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨2, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5726 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5728 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h3
      have touch : ¬q5730 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5732 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5734 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q5736 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h7
      have touch : ¬q5738 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h8
      have touch : ¬q5740 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h9
      have touch : ¬q5742 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 2 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))

end ElevenFiveSAT
