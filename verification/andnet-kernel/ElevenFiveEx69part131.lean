import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed20978 (r : Model) : Yes (asgn r) (seeds 20978) :=
  moveClause r 20978 (sparseMask 0x1542d802d842d882d8c2d902d942d982d9c2da0) (by decide +kernel) fun h =>
  let h0 := pos h (eq171 r) rfl
  let h1 := pos h (eq6105 r) rfl
  let h2 := pos h (eq6107 r) rfl
  let h3 := pos h (eq6109 r) rfl
  let h4 := pos h (eq6111 r) rfl
  let h5 := pos h (eq6113 r) rfl
  let h6 := pos h (eq6115 r) rfl
  let h7 := pos h (eq6117 r) rfl
  let h8 := pos h (eq6119 r) rfl
  let h9 := pos h (eq6121 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 6 ∨ u = 9
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 6 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 9 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨6, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q6104 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q6106 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q6108 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q6110 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q6112 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q6114 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h7
      have touch : ¬q6116 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q6118 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · exact nx (Or.inr (rfl))
    · apply h9
      have touch : ¬q6120 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 9 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩

theorem seed21027 (r : Model) : Yes (asgn r) (seeds 21027) :=
  moveClause r 21027 (sparseMask 0x1582da42da82dac2db02db42db82dbc2dc02dc4) (by decide +kernel) fun h =>
  let h0 := pos h (eq173 r) rfl
  let h1 := pos h (eq6123 r) rfl
  let h2 := pos h (eq6125 r) rfl
  let h3 := pos h (eq6127 r) rfl
  let h4 := pos h (eq6129 r) rfl
  let h5 := pos h (eq6131 r) rfl
  let h6 := pos h (eq6133 r) rfl
  let h7 := pos h (eq6135 r) rfl
  let h8 := pos h (eq6137 r) rfl
  let h9 := pos h (eq6139 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 6 ∨ u = 10
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 6 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 10 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨6, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q6122 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q6124 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q6126 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q6128 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q6130 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q6132 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · apply h7
      have touch : ¬q6134 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h8
      have touch : ¬q6136 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q6138 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 10 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 6 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · exact nx (Or.inr (rfl))

theorem seed21091 (r : Model) : Yes (asgn r) (seeds 21091) :=
  moveClause r 21091 (sparseMask 0x1762dc82dcc2dd02dd42dd82ddc2de02de42de8) (by decide +kernel) fun h =>
  let h0 := pos h (eq188 r) rfl
  let h1 := pos h (eq6141 r) rfl
  let h2 := pos h (eq6143 r) rfl
  let h3 := pos h (eq6145 r) rfl
  let h4 := pos h (eq6147 r) rfl
  let h5 := pos h (eq6149 r) rfl
  let h6 := pos h (eq6151 r) rfl
  let h7 := pos h (eq6153 r) rfl
  let h8 := pos h (eq6155 r) rfl
  let h9 := pos h (eq6157 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 7 ∨ u = 8
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl|rfl
      · rcases hv with rfl|rfl
        · exact r.q.gir 7 e
        · exact h0 e
      · rcases hv with rfl|rfl
        · exact h0 (swap r _ _ e)
        · exact r.q.gir 8 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨7, Or.inl rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h1
      have touch : ¬q6140 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h2
      have touch : ¬q6142 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h3
      have touch : ¬q6144 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h4
      have touch : ¬q6146 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h5
      have touch : ¬q6148 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h6
      have touch : ¬q6150 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · apply h7
      have touch : ¬q6152 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 ey
        · exact (miss).1 ey
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨(swap r _ _ hb.2),hb.1⟩),(fun hb => ch 7 (Or.inl rfl) ⟨(swap r _ _ hb.2),hb.1⟩)⟩
    · exact nx (Or.inl rfl)
    · exact nx (Or.inr (rfl))
    · apply h8
      have touch : ¬q6154 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩
    · apply h9
      have touch : ¬q6156 r := by
        intro miss
        rcases ty with rfl|rfl
        · exact (miss).2 (swap r _ _ ey)
        · exact (miss).1 (swap r _ _ ey)
      exact ⟨touch,(fun hb => ch 8 (Or.inr (rfl)) ⟨hb.2,hb.1⟩),(fun hb => ch 7 (Or.inl rfl) ⟨hb.2,hb.1⟩)⟩

end ElevenFiveSAT
