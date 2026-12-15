import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed18598 (r : Model) : Yes (asgn r) (seeds 18598) :=
  moveClause r 18598 (sparseMask 0x3a279c27a027a427a827ac27b027b427b827bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq30 r) rfl
  let h1 := pos h (eq5349 r) rfl
  let h2 := pos h (eq5351 r) rfl
  let h3 := pos h (eq5353 r) rfl
  let h4 := pos h (eq5355 r) rfl
  let h5 := pos h (eq5357 r) rfl
  let h6 := pos h (eq5359 r) rfl
  let h7 := pos h (eq5361 r) rfl
  let h8 := pos h (eq5363 r) rfl
  let h9 := pos h (eq5365 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 0 ∨ u = 6
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 0 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 6 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨0, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact nx (Or.inl rfl)
    · apply h1
      have touch : ¬q5348 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5350 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5352 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5354 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5356 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h6
      have touch : ¬q5358 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5360 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5362 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5364 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

theorem seed18652 (r : Model) : Yes (asgn r) (seeds 18652) :=
  moveClause r 18652 (sparseMask 0x4427c027c427c827cc27d027d427d827dc27e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq35 r) rfl
  let h1 := pos h (eq5367 r) rfl
  let h2 := pos h (eq5369 r) rfl
  let h3 := pos h (eq5371 r) rfl
  let h4 := pos h (eq5373 r) rfl
  let h5 := pos h (eq5375 r) rfl
  let h6 := pos h (eq5377 r) rfl
  let h7 := pos h (eq5379 r) rfl
  let h8 := pos h (eq5381 r) rfl
  let h9 := pos h (eq5383 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 0 ∨ u = 7
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 0 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 7 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨0, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact nx (Or.inl rfl)
    · apply h1
      have touch : ¬q5366 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5368 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5370 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5372 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5374 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q5376 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h7
      have touch : ¬q5378 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5380 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5382 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

theorem seed18704 (r : Model) : Yes (asgn r) (seeds 18704) :=
  moveClause r 18704 (sparseMask 0x4e27e427e827ec27f027f427f827fc28002804) (by decide +kernel) fun h =>
  let h0 := pos h (eq40 r) rfl
  let h1 := pos h (eq5385 r) rfl
  let h2 := pos h (eq5387 r) rfl
  let h3 := pos h (eq5389 r) rfl
  let h4 := pos h (eq5391 r) rfl
  let h5 := pos h (eq5393 r) rfl
  let h6 := pos h (eq5395 r) rfl
  let h7 := pos h (eq5397 r) rfl
  let h8 := pos h (eq5399 r) rfl
  let h9 := pos h (eq5401 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 0 ∨ u = 8
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 0 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 8 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨0, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact nx (Or.inl rfl)
    · apply h1
      have touch : ¬q5384 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5386 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5388 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5390 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5392 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q5394 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h7
      have touch : ¬q5396 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h8
      have touch : ¬q5398 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5400 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

end ElevenFiveSAT
