import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed18431 (r : Model) : Yes (asgn r) (seeds 18431) :=
  moveClause r 18431 (sparseMask 0xa8273027342738273c274027442748274c2750) (by decide +kernel) fun h =>
  let h0 := pos h (eq85 r) rfl
  let h1 := pos h (eq5295 r) rfl
  let h2 := pos h (eq5297 r) rfl
  let h3 := pos h (eq5299 r) rfl
  let h4 := pos h (eq5301 r) rfl
  let h5 := pos h (eq5303 r) rfl
  let h6 := pos h (eq5305 r) rfl
  let h7 := pos h (eq5307 r) rfl
  let h8 := pos h (eq5309 r) rfl
  let h9 := pos h (eq5311 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 0 ∨ u = 3
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 0 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 3 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨0, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact nx (Or.inl rfl)
    · apply h1
      have touch : ¬q5294 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h2
      have touch : ¬q5296 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h3
      have touch : ¬q5298 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h4
      have touch : ¬q5300 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h5
      have touch : ¬q5302 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h6
      have touch : ¬q5304 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5306 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5308 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5310 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 3 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

theorem seed18489 (r : Model) : Yes (asgn r) (seeds 18489) :=
  moveClause r 18489 (sparseMask 0xe227542758275c276027642768276c27702774) (by decide +kernel) fun h =>
  let h0 := pos h (eq114 r) rfl
  let h1 := pos h (eq5313 r) rfl
  let h2 := pos h (eq5315 r) rfl
  let h3 := pos h (eq5317 r) rfl
  let h4 := pos h (eq5319 r) rfl
  let h5 := pos h (eq5321 r) rfl
  let h6 := pos h (eq5323 r) rfl
  let h7 := pos h (eq5325 r) rfl
  let h8 := pos h (eq5327 r) rfl
  let h9 := pos h (eq5329 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 0 ∨ u = 4
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 0 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 4 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨0, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact nx (Or.inl rfl)
    · apply h1
      have touch : ¬q5312 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h2
      have touch : ¬q5314 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h3
      have touch : ¬q5316 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 4 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h4
      have touch : ¬q5318 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h5
      have touch : ¬q5320 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h6
      have touch : ¬q5322 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5324 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5326 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5328 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 4 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

theorem seed18546 (r : Model) : Yes (asgn r) (seeds 18546) :=
  moveClause r 18546 (sparseMask 0x302778277c278027842788278c279027942798) (by decide +kernel) fun h =>
  let h0 := pos h (eq25 r) rfl
  let h1 := pos h (eq5331 r) rfl
  let h2 := pos h (eq5333 r) rfl
  let h3 := pos h (eq5335 r) rfl
  let h4 := pos h (eq5337 r) rfl
  let h5 := pos h (eq5339 r) rfl
  let h6 := pos h (eq5341 r) rfl
  let h7 := pos h (eq5343 r) rfl
  let h8 := pos h (eq5345 r) rfl
  let h9 := pos h (eq5347 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 0 ∨ u = 5
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 0 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 5 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨0, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact nx (Or.inl rfl)
    · apply h1
      have touch : ¬q5330 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5332 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5334 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5336 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h5
      have touch : ¬q5338 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h6
      have touch : ¬q5340 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5342 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5344 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5346 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 0 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

end ElevenFiveSAT
