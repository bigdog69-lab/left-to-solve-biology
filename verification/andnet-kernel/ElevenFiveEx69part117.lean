import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed18756 (r : Model) : Yes (asgn r) (seeds 18756) :=
  moveClause r 18756 (sparseMask 0x582806280a280e28122816281a281e28222826) (by decide +kernel) fun h =>
  let h0 := pos h (eq45 r) rfl
  let h1 := pos h (eq5403 r) rfl
  let h2 := pos h (eq5405 r) rfl
  let h3 := pos h (eq5407 r) rfl
  let h4 := pos h (eq5409 r) rfl
  let h5 := pos h (eq5411 r) rfl
  let h6 := pos h (eq5413 r) rfl
  let h7 := pos h (eq5415 r) rfl
  let h8 := pos h (eq5417 r) rfl
  let h9 := pos h (eq5419 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 0 ∨ u = 9
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 0 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 9 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨0, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact nx (Or.inl rfl)
    · apply h1
      have touch : ¬q5402 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5404 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5406 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5408 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5410 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q5412 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h7
      have touch : ¬q5414 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h8
      have touch : ¬q5416 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h9
      have touch : ¬q5418 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 9 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

theorem seed18795 (r : Model) : Yes (asgn r) (seeds 18795) :=
  moveClause r 18795 (sparseMask 0x622828282c283028342838283c284028442848) (by decide +kernel) fun h =>
  let h0 := pos h (eq50 r) rfl
  let h1 := pos h (eq5421 r) rfl
  let h2 := pos h (eq5423 r) rfl
  let h3 := pos h (eq5425 r) rfl
  let h4 := pos h (eq5427 r) rfl
  let h5 := pos h (eq5429 r) rfl
  let h6 := pos h (eq5431 r) rfl
  let h7 := pos h (eq5433 r) rfl
  let h8 := pos h (eq5435 r) rfl
  let h9 := pos h (eq5437 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 0 ∨ u = 10
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 0 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 10 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨0, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact nx (Or.inl rfl)
    · apply h1
      have touch : ¬q5420 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5422 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5424 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5426 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5428 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q5430 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h7
      have touch : ¬q5432 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h8
      have touch : ¬q5434 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h9
      have touch : ¬q5436 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))

theorem seed18856 (r : Model) : Yes (asgn r) (seeds 18856) :=
  moveClause r 18856 (sparseMask 0x206284c285028542858285c286028642868286c) (by decide +kernel) fun h =>
  let h0 := pos h (eq260 r) rfl
  let h1 := pos h (eq5439 r) rfl
  let h2 := pos h (eq5441 r) rfl
  let h3 := pos h (eq5443 r) rfl
  let h4 := pos h (eq5445 r) rfl
  let h5 := pos h (eq5447 r) rfl
  let h6 := pos h (eq5449 r) rfl
  let h7 := pos h (eq5451 r) rfl
  let h8 := pos h (eq5453 r) rfl
  let h9 := pos h (eq5455 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 1 ∨ u = 2
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 1 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 2 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨1, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5438 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 1 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 2 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · exact nx (Or.inr (rfl))
    · apply h2
      have touch : ¬q5440 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h3
      have touch : ¬q5442 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h4
      have touch : ¬q5444 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h5
      have touch : ¬q5446 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h6
      have touch : ¬q5448 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5450 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5452 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5454 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 2 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 1 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩

end ElevenFiveSAT
