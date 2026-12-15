import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed18913 (r : Model) : Yes (asgn r) (seeds 18913) :=
  moveClause r 18913 (sparseMask 0x228287028742878287c288028842888288c2890) (by decide +kernel) fun h =>
  let h0 := pos h (eq277 r) rfl
  let h1 := pos h (eq5457 r) rfl
  let h2 := pos h (eq5459 r) rfl
  let h3 := pos h (eq5461 r) rfl
  let h4 := pos h (eq5463 r) rfl
  let h5 := pos h (eq5465 r) rfl
  let h6 := pos h (eq5467 r) rfl
  let h7 := pos h (eq5469 r) rfl
  let h8 := pos h (eq5471 r) rfl
  let h9 := pos h (eq5473 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 1 ∨ u = 3
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 1 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 3 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨1, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5456 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 3 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h2
      have touch : ¬q5458 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h3
      have touch : ¬q5460 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h4
      have touch : ¬q5462 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h5
      have touch : ¬q5464 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h6
      have touch : ¬q5466 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5468 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5470 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5472 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩

theorem seed18974 (r : Model) : Yes (asgn r) (seeds 18974) :=
  moveClause r 18974 (sparseMask 0x24a28942898289c28a028a428a828ac28b028b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq294 r) rfl
  let h1 := pos h (eq5475 r) rfl
  let h2 := pos h (eq5477 r) rfl
  let h3 := pos h (eq5479 r) rfl
  let h4 := pos h (eq5481 r) rfl
  let h5 := pos h (eq5483 r) rfl
  let h6 := pos h (eq5485 r) rfl
  let h7 := pos h (eq5487 r) rfl
  let h8 := pos h (eq5489 r) rfl
  let h9 := pos h (eq5491 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 1 ∨ u = 4
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 1 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 4 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨1, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5474 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 4 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h2
      have touch : ¬q5476 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h3
      have touch : ¬q5478 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h4
      have touch : ¬q5480 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h5
      have touch : ¬q5482 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h6
      have touch : ¬q5484 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5486 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5488 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5490 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩

theorem seed19034 (r : Model) : Yes (asgn r) (seeds 19034) :=
  moveClause r 19034 (sparseMask 0xa28b828bc28c028c428c828cc28d028d428d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6 r) rfl
  let h1 := pos h (eq5493 r) rfl
  let h2 := pos h (eq5495 r) rfl
  let h3 := pos h (eq5497 r) rfl
  let h4 := pos h (eq5499 r) rfl
  let h5 := pos h (eq5501 r) rfl
  let h6 := pos h (eq5503 r) rfl
  let h7 := pos h (eq5505 r) rfl
  let h8 := pos h (eq5507 r) rfl
  let h9 := pos h (eq5509 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 1 ∨ u = 5
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 1 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 5 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨1, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5492 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h2
      have touch : ¬q5494 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5496 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5498 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h5
      have touch : ¬q5500 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h6
      have touch : ¬q5502 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5504 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5506 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5508 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

end ElevenFiveSAT
