import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed20653 (r : Model) : Yes (asgn r) (seeds 20653) :=
  moveClause r 20653 (sparseMask 0x11c2c842c882c8c2c902c942c982c9c2ca02ca4) (by decide +kernel) fun h =>
  let h0 := pos h (eq143 r) rfl
  let h1 := pos h (eq5979 r) rfl
  let h2 := pos h (eq5981 r) rfl
  let h3 := pos h (eq5983 r) rfl
  let h4 := pos h (eq5985 r) rfl
  let h5 := pos h (eq5987 r) rfl
  let h6 := pos h (eq5989 r) rfl
  let h7 := pos h (eq5991 r) rfl
  let h8 := pos h (eq5993 r) rfl
  let h9 := pos h (eq5995 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 5 ∨ u = 6
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 5 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 6 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨5, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5978 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5980 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q5982 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q5984 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q5986 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 6 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · exact nx (Or.inr (rfl))
    · apply h6
      have touch : ¬q5988 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q5990 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q5992 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q5994 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 6 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩

theorem seed20701 (r : Model) : Yes (asgn r) (seeds 20701) :=
  moveClause r 20701 (sparseMask 0x1202ca82cac2cb02cb42cb82cbc2cc02cc42cc8) (by decide +kernel) fun h =>
  let h0 := pos h (eq145 r) rfl
  let h1 := pos h (eq5997 r) rfl
  let h2 := pos h (eq5999 r) rfl
  let h3 := pos h (eq6001 r) rfl
  let h4 := pos h (eq6003 r) rfl
  let h5 := pos h (eq6005 r) rfl
  let h6 := pos h (eq6007 r) rfl
  let h7 := pos h (eq6009 r) rfl
  let h8 := pos h (eq6011 r) rfl
  let h9 := pos h (eq6013 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 5 ∨ u = 7
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 5 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 7 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨5, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q5996 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q5998 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q6000 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q6002 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q6004 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h6
      have touch : ¬q6006 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 7 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h7
      have touch : ¬q6008 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q6010 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q6012 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 7 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩

theorem seed20745 (r : Model) : Yes (asgn r) (seeds 20745) :=
  moveClause r 20745 (sparseMask 0x1242ccc2cd02cd42cd82cdc2ce02ce42ce82cec) (by decide +kernel) fun h =>
  let h0 := pos h (eq147 r) rfl
  let h1 := pos h (eq6015 r) rfl
  let h2 := pos h (eq6017 r) rfl
  let h3 := pos h (eq6019 r) rfl
  let h4 := pos h (eq6021 r) rfl
  let h5 := pos h (eq6023 r) rfl
  let h6 := pos h (eq6025 r) rfl
  let h7 := pos h (eq6027 r) rfl
  let h8 := pos h (eq6029 r) rfl
  let h9 := pos h (eq6031 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 5 ∨ u = 8
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 5 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 8 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨5, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q6014 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q6016 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q6018 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q6020 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q6022 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h6
      have touch : ¬q6024 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q6026 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h8
      have touch : ¬q6028 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q6030 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩

theorem seed20790 (r : Model) : Yes (asgn r) (seeds 20790) :=
  moveClause r 20790 (sparseMask 0x1282cf02cf42cf82cfc2d002d042d082d0c2d10) (by decide +kernel) fun h =>
  let h0 := pos h (eq149 r) rfl
  let h1 := pos h (eq6033 r) rfl
  let h2 := pos h (eq6035 r) rfl
  let h3 := pos h (eq6037 r) rfl
  let h4 := pos h (eq6039 r) rfl
  let h5 := pos h (eq6041 r) rfl
  let h6 := pos h (eq6043 r) rfl
  let h7 := pos h (eq6045 r) rfl
  let h8 := pos h (eq6047 r) rfl
  let h9 := pos h (eq6049 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 5 ∨ u = 9
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 5 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 9 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨5, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q6032 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q6034 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q6036 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q6038 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q6040 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h6
      have touch : ¬q6042 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h7
      have touch : ¬q6044 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q6046 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h9
      have touch : ¬q6048 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 5 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩

end ElevenFiveSAT
