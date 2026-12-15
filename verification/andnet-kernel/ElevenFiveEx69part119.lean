import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed19094 (r : Model) : Yes (asgn r) (seeds 19094) :=
  moveClause r 19094 (sparseMask 0x1028dc28e028e428e828ec28f028f428f828fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq9 r) rfl
  let h1 := pos h (eq5511 r) rfl
  let h2 := pos h (eq5513 r) rfl
  let h3 := pos h (eq5515 r) rfl
  let h4 := pos h (eq5517 r) rfl
  let h5 := pos h (eq5519 r) rfl
  let h6 := pos h (eq5521 r) rfl
  let h7 := pos h (eq5523 r) rfl
  let h8 := pos h (eq5525 r) rfl
  let h9 := pos h (eq5527 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 1 ∨ u = 6
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 1 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 6 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨1, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5510 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h2
      have touch : ¬q5512 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5514 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5516 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5518 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h6
      have touch : ¬q5520 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5522 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5524 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5526 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

theorem seed19153 (r : Model) : Yes (asgn r) (seeds 19153) :=
  moveClause r 19153 (sparseMask 0x16290029042908290c291029142918291c2920) (by decide +kernel) fun h =>
  let h0 := pos h (eq12 r) rfl
  let h1 := pos h (eq5529 r) rfl
  let h2 := pos h (eq5531 r) rfl
  let h3 := pos h (eq5533 r) rfl
  let h4 := pos h (eq5535 r) rfl
  let h5 := pos h (eq5537 r) rfl
  let h6 := pos h (eq5539 r) rfl
  let h7 := pos h (eq5541 r) rfl
  let h8 := pos h (eq5543 r) rfl
  let h9 := pos h (eq5545 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 1 ∨ u = 7
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 1 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 7 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨1, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5528 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h2
      have touch : ¬q5530 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5532 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5534 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5536 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q5538 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h7
      have touch : ¬q5540 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5542 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5544 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

end ElevenFiveSAT
