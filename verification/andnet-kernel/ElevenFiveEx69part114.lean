import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed18267 (r : Model) : Yes (asgn r) (seeds 18267) :=
  moveClause r 18267 (sparseMask 0x26ca26cc26ce26d026d226d426d626d826da26dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5208 r) rfl
  let h1 := pos h (eq5209 r) rfl
  let h2 := pos h (eq5210 r) rfl
  let h3 := pos h (eq5211 r) rfl
  let h4 := pos h (eq5212 r) rfl
  let h5 := pos h (eq5213 r) rfl
  let h6 := pos h (eq5214 r) rfl
  let h7 := pos h (eq5215 r) rfl
  let h8 := pos h (eq5216 r) rfl
  let h9 := pos h (eq5217 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 6
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl
      · rcases hv with rfl
        · exact r.q.gir 6 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨6, rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h0
      rcases ty with rfl
      exact ⟨(fun hb => ch 6 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h1
      rcases ty with rfl
      exact ⟨(fun hb => ch 6 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h2
      rcases ty with rfl
      exact ⟨(fun hb => ch 6 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h3
      rcases ty with rfl
      exact ⟨(fun hb => ch 6 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h4
      rcases ty with rfl
      exact ⟨(fun hb => ch 6 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h5
      rcases ty with rfl
      exact ⟨(fun hb => ch 6 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · exact nx (rfl)
    · apply h6
      rcases ty with rfl
      exact ⟨(fun hb => ch 6 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h7
      rcases ty with rfl
      exact ⟨(fun hb => ch 6 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h8
      rcases ty with rfl
      exact ⟨(fun hb => ch 6 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h9
      rcases ty with rfl
      exact ⟨(fun hb => ch 6 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩

theorem seed18293 (r : Model) : Yes (asgn r) (seeds 18293) :=
  moveClause r 18293 (sparseMask 0x26de26e026e226e426e626e826ea26ec26ee26f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5218 r) rfl
  let h1 := pos h (eq5219 r) rfl
  let h2 := pos h (eq5220 r) rfl
  let h3 := pos h (eq5221 r) rfl
  let h4 := pos h (eq5222 r) rfl
  let h5 := pos h (eq5223 r) rfl
  let h6 := pos h (eq5224 r) rfl
  let h7 := pos h (eq5225 r) rfl
  let h8 := pos h (eq5226 r) rfl
  let h9 := pos h (eq5227 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 7
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl
      · rcases hv with rfl
        · exact r.q.gir 7 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨7, rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h0
      rcases ty with rfl
      exact ⟨(fun hb => ch 7 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h1
      rcases ty with rfl
      exact ⟨(fun hb => ch 7 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h2
      rcases ty with rfl
      exact ⟨(fun hb => ch 7 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h3
      rcases ty with rfl
      exact ⟨(fun hb => ch 7 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h4
      rcases ty with rfl
      exact ⟨(fun hb => ch 7 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h5
      rcases ty with rfl
      exact ⟨(fun hb => ch 7 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h6
      rcases ty with rfl
      exact ⟨(fun hb => ch 7 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · exact nx (rfl)
    · apply h7
      rcases ty with rfl
      exact ⟨(fun hb => ch 7 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h8
      rcases ty with rfl
      exact ⟨(fun hb => ch 7 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h9
      rcases ty with rfl
      exact ⟨(fun hb => ch 7 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩

theorem seed18324 (r : Model) : Yes (asgn r) (seeds 18324) :=
  moveClause r 18324 (sparseMask 0x26f226f426f626f826fa26fc26fe270027022704) (by decide +kernel) fun h =>
  let h0 := pos h (eq5228 r) rfl
  let h1 := pos h (eq5229 r) rfl
  let h2 := pos h (eq5230 r) rfl
  let h3 := pos h (eq5231 r) rfl
  let h4 := pos h (eq5232 r) rfl
  let h5 := pos h (eq5233 r) rfl
  let h6 := pos h (eq5234 r) rfl
  let h7 := pos h (eq5235 r) rfl
  let h8 := pos h (eq5236 r) rfl
  let h9 := pos h (eq5237 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 8
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl
      · rcases hv with rfl
        · exact r.q.gir 8 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨8, rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h0
      rcases ty with rfl
      exact ⟨(fun hb => ch 8 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h1
      rcases ty with rfl
      exact ⟨(fun hb => ch 8 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h2
      rcases ty with rfl
      exact ⟨(fun hb => ch 8 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h3
      rcases ty with rfl
      exact ⟨(fun hb => ch 8 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h4
      rcases ty with rfl
      exact ⟨(fun hb => ch 8 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h5
      rcases ty with rfl
      exact ⟨(fun hb => ch 8 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h6
      rcases ty with rfl
      exact ⟨(fun hb => ch 8 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h7
      rcases ty with rfl
      exact ⟨(fun hb => ch 8 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · exact nx (rfl)
    · apply h8
      rcases ty with rfl
      exact ⟨(fun hb => ch 8 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩
    · apply h9
      rcases ty with rfl
      exact ⟨(fun hb => ch 8 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩

theorem seed18349 (r : Model) : Yes (asgn r) (seeds 18349) :=
  moveClause r 18349 (sparseMask 0x27062708270a270c270e27102712271427162718) (by decide +kernel) fun h =>
  let h0 := pos h (eq5238 r) rfl
  let h1 := pos h (eq5239 r) rfl
  let h2 := pos h (eq5240 r) rfl
  let h3 := pos h (eq5241 r) rfl
  let h4 := pos h (eq5242 r) rfl
  let h5 := pos h (eq5243 r) rfl
  let h6 := pos h (eq5244 r) rfl
  let h7 := pos h (eq5245 r) rfl
  let h8 := pos h (eq5246 r) rfl
  let h9 := pos h (eq5247 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 9
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl
      · rcases hv with rfl
        · exact r.q.gir 9 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨9, rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h0
      rcases ty with rfl
      exact ⟨(fun hb => ch 9 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h1
      rcases ty with rfl
      exact ⟨(fun hb => ch 9 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h2
      rcases ty with rfl
      exact ⟨(fun hb => ch 9 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h3
      rcases ty with rfl
      exact ⟨(fun hb => ch 9 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h4
      rcases ty with rfl
      exact ⟨(fun hb => ch 9 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h5
      rcases ty with rfl
      exact ⟨(fun hb => ch 9 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h6
      rcases ty with rfl
      exact ⟨(fun hb => ch 9 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h7
      rcases ty with rfl
      exact ⟨(fun hb => ch 9 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h8
      rcases ty with rfl
      exact ⟨(fun hb => ch 9 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · exact nx (rfl)
    · apply h9
      rcases ty with rfl
      exact ⟨(fun hb => ch 9 (rfl) ⟨hb.2,hb.1⟩),(swap r _ _ ey)⟩

theorem seed18373 (r : Model) : Yes (asgn r) (seeds 18373) :=
  moveClause r 18373 (sparseMask 0x271a271c271e27202722272427262728272a272c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5248 r) rfl
  let h1 := pos h (eq5249 r) rfl
  let h2 := pos h (eq5250 r) rfl
  let h3 := pos h (eq5251 r) rfl
  let h4 := pos h (eq5252 r) rfl
  let h5 := pos h (eq5253 r) rfl
  let h6 := pos h (eq5254 r) rfl
  let h7 := pos h (eq5255 r) rfl
  let h8 := pos h (eq5256 r) rfl
  let h9 := pos h (eq5257 r) rfl
  by
    let ss : Fin 11 → Prop := fun u => u = 10
    have ind : Ind r.g ss := by
      intro u v hu hv e
      rcases hu with rfl
      · rcases hv with rfl
        · exact r.q.gir 10 e
    obtain ⟨xx,nx,⟨yy,ty,ey⟩,ch⟩ := out r ss ⟨10, rfl⟩ ind
    rcases nine xx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h0
      rcases ty with rfl
      exact ⟨(fun hb => ch 10 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h1
      rcases ty with rfl
      exact ⟨(fun hb => ch 10 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h2
      rcases ty with rfl
      exact ⟨(fun hb => ch 10 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h3
      rcases ty with rfl
      exact ⟨(fun hb => ch 10 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h4
      rcases ty with rfl
      exact ⟨(fun hb => ch 10 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h5
      rcases ty with rfl
      exact ⟨(fun hb => ch 10 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h6
      rcases ty with rfl
      exact ⟨(fun hb => ch 10 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h7
      rcases ty with rfl
      exact ⟨(fun hb => ch 10 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h8
      rcases ty with rfl
      exact ⟨(fun hb => ch 10 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · apply h9
      rcases ty with rfl
      exact ⟨(fun hb => ch 10 (rfl) ⟨(swap r _ _ hb.2),hb.1⟩),ey⟩
    · exact nx (rfl)

end ElevenFiveSAT
