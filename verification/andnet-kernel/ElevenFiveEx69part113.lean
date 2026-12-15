import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed18130 (r : Model) : Yes (asgn r) (seeds 18130) :=
  moveClause r 18130 (sparseMask 0x2652265426562658265a265c265e266026622664) (by decide +kernel) fun h =>
  let h0 := pos h (eq5148 r) rfl
  let h1 := pos h (eq5149 r) rfl
  let h2 := pos h (eq5150 r) rfl
  let h3 := pos h (eq5151 r) rfl
  let h4 := pos h (eq5152 r) rfl
  let h5 := pos h (eq5153 r) rfl
  let h6 := pos h (eq5154 r) rfl
  let h7 := pos h (eq5155 r) rfl
  let h8 := pos h (eq5156 r) rfl
  let h9 := pos h (eq5157 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 0
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl
      · rcases hv with rfl
        · exact r.q.gir 0 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨0, rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact nx (rfl)
    · apply h0
      rcases ty with rfl
      exact ⟨(fun hb => ch 0 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h1
      rcases ty with rfl
      exact ⟨(fun hb => ch 0 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h2
      rcases ty with rfl
      exact ⟨(fun hb => ch 0 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h3
      rcases ty with rfl
      exact ⟨(fun hb => ch 0 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h4
      rcases ty with rfl
      exact ⟨(fun hb => ch 0 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h5
      rcases ty with rfl
      exact ⟨(fun hb => ch 0 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h6
      rcases ty with rfl
      exact ⟨(fun hb => ch 0 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h7
      rcases ty with rfl
      exact ⟨(fun hb => ch 0 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h8
      rcases ty with rfl
      exact ⟨(fun hb => ch 0 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h9
      rcases ty with rfl
      exact ⟨(fun hb => ch 0 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩

theorem seed18148 (r : Model) : Yes (asgn r) (seeds 18148) :=
  moveClause r 18148 (sparseMask 0x26662668266a266c266e26702672267426762678) (by decide +kernel) fun h =>
  let h0 := pos h (eq5158 r) rfl
  let h1 := pos h (eq5159 r) rfl
  let h2 := pos h (eq5160 r) rfl
  let h3 := pos h (eq5161 r) rfl
  let h4 := pos h (eq5162 r) rfl
  let h5 := pos h (eq5163 r) rfl
  let h6 := pos h (eq5164 r) rfl
  let h7 := pos h (eq5165 r) rfl
  let h8 := pos h (eq5166 r) rfl
  let h9 := pos h (eq5167 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 1
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl
      · rcases hv with rfl
        · exact r.q.gir 1 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨1, rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h0
      rcases ty with rfl
      exact ⟨(fun hb => ch 1 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · exact nx (rfl)
    · apply h1
      rcases ty with rfl
      exact ⟨(fun hb => ch 1 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h2
      rcases ty with rfl
      exact ⟨(fun hb => ch 1 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h3
      rcases ty with rfl
      exact ⟨(fun hb => ch 1 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h4
      rcases ty with rfl
      exact ⟨(fun hb => ch 1 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h5
      rcases ty with rfl
      exact ⟨(fun hb => ch 1 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h6
      rcases ty with rfl
      exact ⟨(fun hb => ch 1 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h7
      rcases ty with rfl
      exact ⟨(fun hb => ch 1 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h8
      rcases ty with rfl
      exact ⟨(fun hb => ch 1 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h9
      rcases ty with rfl
      exact ⟨(fun hb => ch 1 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩

theorem seed18166 (r : Model) : Yes (asgn r) (seeds 18166) :=
  moveClause r 18166 (sparseMask 0x267a267c267e26802682268426862688268a268c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5168 r) rfl
  let h1 := pos h (eq5169 r) rfl
  let h2 := pos h (eq5170 r) rfl
  let h3 := pos h (eq5171 r) rfl
  let h4 := pos h (eq5172 r) rfl
  let h5 := pos h (eq5173 r) rfl
  let h6 := pos h (eq5174 r) rfl
  let h7 := pos h (eq5175 r) rfl
  let h8 := pos h (eq5176 r) rfl
  let h9 := pos h (eq5177 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 2
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl
      · rcases hv with rfl
        · exact r.q.gir 2 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨2, rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h0
      rcases ty with rfl
      exact ⟨(fun hb => ch 2 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h1
      rcases ty with rfl
      exact ⟨(fun hb => ch 2 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · exact nx (rfl)
    · apply h2
      rcases ty with rfl
      exact ⟨(fun hb => ch 2 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h3
      rcases ty with rfl
      exact ⟨(fun hb => ch 2 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h4
      rcases ty with rfl
      exact ⟨(fun hb => ch 2 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h5
      rcases ty with rfl
      exact ⟨(fun hb => ch 2 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h6
      rcases ty with rfl
      exact ⟨(fun hb => ch 2 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h7
      rcases ty with rfl
      exact ⟨(fun hb => ch 2 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h8
      rcases ty with rfl
      exact ⟨(fun hb => ch 2 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h9
      rcases ty with rfl
      exact ⟨(fun hb => ch 2 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩

theorem seed18187 (r : Model) : Yes (asgn r) (seeds 18187) :=
  moveClause r 18187 (sparseMask 0x268e26902692269426962698269a269c269e26a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5178 r) rfl
  let h1 := pos h (eq5179 r) rfl
  let h2 := pos h (eq5180 r) rfl
  let h3 := pos h (eq5181 r) rfl
  let h4 := pos h (eq5182 r) rfl
  let h5 := pos h (eq5183 r) rfl
  let h6 := pos h (eq5184 r) rfl
  let h7 := pos h (eq5185 r) rfl
  let h8 := pos h (eq5186 r) rfl
  let h9 := pos h (eq5187 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 3
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl
      · rcases hv with rfl
        · exact r.q.gir 3 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨3, rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h0
      rcases ty with rfl
      exact ⟨(fun hb => ch 3 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h1
      rcases ty with rfl
      exact ⟨(fun hb => ch 3 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h2
      rcases ty with rfl
      exact ⟨(fun hb => ch 3 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · exact nx (rfl)
    · apply h3
      rcases ty with rfl
      exact ⟨(fun hb => ch 3 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h4
      rcases ty with rfl
      exact ⟨(fun hb => ch 3 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h5
      rcases ty with rfl
      exact ⟨(fun hb => ch 3 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h6
      rcases ty with rfl
      exact ⟨(fun hb => ch 3 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h7
      rcases ty with rfl
      exact ⟨(fun hb => ch 3 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h8
      rcases ty with rfl
      exact ⟨(fun hb => ch 3 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h9
      rcases ty with rfl
      exact ⟨(fun hb => ch 3 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩

theorem seed18208 (r : Model) : Yes (asgn r) (seeds 18208) :=
  moveClause r 18208 (sparseMask 0x26a226a426a626a826aa26ac26ae26b026b226b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5188 r) rfl
  let h1 := pos h (eq5189 r) rfl
  let h2 := pos h (eq5190 r) rfl
  let h3 := pos h (eq5191 r) rfl
  let h4 := pos h (eq5192 r) rfl
  let h5 := pos h (eq5193 r) rfl
  let h6 := pos h (eq5194 r) rfl
  let h7 := pos h (eq5195 r) rfl
  let h8 := pos h (eq5196 r) rfl
  let h9 := pos h (eq5197 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 4
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl
      · rcases hv with rfl
        · exact r.q.gir 4 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨4, rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h0
      rcases ty with rfl
      exact ⟨(fun hb => ch 4 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h1
      rcases ty with rfl
      exact ⟨(fun hb => ch 4 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h2
      rcases ty with rfl
      exact ⟨(fun hb => ch 4 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h3
      rcases ty with rfl
      exact ⟨(fun hb => ch 4 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · exact nx (rfl)
    · apply h4
      rcases ty with rfl
      exact ⟨(fun hb => ch 4 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h5
      rcases ty with rfl
      exact ⟨(fun hb => ch 4 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h6
      rcases ty with rfl
      exact ⟨(fun hb => ch 4 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h7
      rcases ty with rfl
      exact ⟨(fun hb => ch 4 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h8
      rcases ty with rfl
      exact ⟨(fun hb => ch 4 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h9
      rcases ty with rfl
      exact ⟨(fun hb => ch 4 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩

theorem seed18237 (r : Model) : Yes (asgn r) (seeds 18237) :=
  moveClause r 18237 (sparseMask 0x26b626b826ba26bc26be26c026c226c426c626c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5198 r) rfl
  let h1 := pos h (eq5199 r) rfl
  let h2 := pos h (eq5200 r) rfl
  let h3 := pos h (eq5201 r) rfl
  let h4 := pos h (eq5202 r) rfl
  let h5 := pos h (eq5203 r) rfl
  let h6 := pos h (eq5204 r) rfl
  let h7 := pos h (eq5205 r) rfl
  let h8 := pos h (eq5206 r) rfl
  let h9 := pos h (eq5207 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 5
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl
      · rcases hv with rfl
        · exact r.q.gir 5 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨5, rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h0
      rcases ty with rfl
      exact ⟨(fun hb => ch 5 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h1
      rcases ty with rfl
      exact ⟨(fun hb => ch 5 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h2
      rcases ty with rfl
      exact ⟨(fun hb => ch 5 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h3
      rcases ty with rfl
      exact ⟨(fun hb => ch 5 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h4
      rcases ty with rfl
      exact ⟨(fun hb => ch 5 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · exact nx (rfl)
    · apply h5
      rcases ty with rfl
      exact ⟨(fun hb => ch 5 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h6
      rcases ty with rfl
      exact ⟨(fun hb => ch 5 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h7
      rcases ty with rfl
      exact ⟨(fun hb => ch 5 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h8
      rcases ty with rfl
      exact ⟨(fun hb => ch 5 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h9
      rcases ty with rfl
      exact ⟨(fun hb => ch 5 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩

end ElevenFiveSAT
