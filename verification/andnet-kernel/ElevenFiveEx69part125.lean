import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed20049 (r : Model) : Yes (asgn r) (seeds 20049) :=
  moveClause r 20049 (sparseMask 0xb42b1c2b202b242b282b2c2b302b342b382b3c) (by decide +kernel) fun h =>
  let h0 := pos h (eq91 r) rfl
  let h1 := pos h (eq5799 r) rfl
  let h2 := pos h (eq5801 r) rfl
  let h3 := pos h (eq5803 r) rfl
  let h4 := pos h (eq5805 r) rfl
  let h5 := pos h (eq5807 r) rfl
  let h6 := pos h (eq5809 r) rfl
  let h7 := pos h (eq5811 r) rfl
  let h8 := pos h (eq5813 r) rfl
  let h9 := pos h (eq5815 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 3 ∨ u = 7
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 3 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 7 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨3, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5798 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5800 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5802 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h4
      have touch : ¬q5804 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5806 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q5808 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h7
      have touch : ¬q5810 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5812 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5814 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

theorem seed20109 (r : Model) : Yes (asgn r) (seeds 20109) :=
  moveClause r 20109 (sparseMask 0xb82b402b442b482b4c2b502b542b582b5c2b60) (by decide +kernel) fun h =>
  let h0 := pos h (eq93 r) rfl
  let h1 := pos h (eq5817 r) rfl
  let h2 := pos h (eq5819 r) rfl
  let h3 := pos h (eq5821 r) rfl
  let h4 := pos h (eq5823 r) rfl
  let h5 := pos h (eq5825 r) rfl
  let h6 := pos h (eq5827 r) rfl
  let h7 := pos h (eq5829 r) rfl
  let h8 := pos h (eq5831 r) rfl
  let h9 := pos h (eq5833 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 3 ∨ u = 8
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 3 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 8 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨3, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5816 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5818 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5820 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 ey
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h4
      have touch : ¬q5822 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).1 (swap r _ _ ey)
        · exact (miss).2 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5824 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q5826 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h7
      have touch : ¬q5828 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h8
      have touch : ¬q5830 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5832 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 3 (Or.inl rfl) ⟨hb.2,hb.1⟩),(fun hb => ch 8 (Or.inr (rfl)) ⟨hb.2,hb.1⟩)⟩

end ElevenFiveSAT
