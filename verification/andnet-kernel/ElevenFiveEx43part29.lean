import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed4657 (r : Model) : Yes (asgn r) (seeds 4657) :=
  moveClause r 4657 (sparseMask 0x4709ff0a2f0b230b630b65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1427 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1305 r) rfl
  let h4 := neg h (eq1281 r) rfl
  let h5 := neg h (eq1460 r) rfl
  by
    refine r.q.collision 0 4 7 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact ((h4).2).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).1).2.2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h5).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h5).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 7 eb.1
      · exact ((h5).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact ((h5).1).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact ((h3).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h3).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 7 eb.1
      · exact ((h3).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact ((h3).1).2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩

theorem seed4673 (r : Model) : Yes (asgn r) (seeds 4673) :=
  moveClause r 4673 (sparseMask 0x5109ff0a3b0b230b6b0b6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1427 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1311 r) rfl
  let h4 := neg h (eq1281 r) rfl
  let h5 := neg h (eq1464 r) rfl
  by
    refine r.q.collision 0 4 8 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact ((h4).2).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).1).2.2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h5).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h5).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h5).2).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 8 eb.1
      · exact ((h5).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 8 (by decide) hz
      · exact nos r 1 8 (by decide) hz
      · exact nos r 2 8 (by decide) hz
      · exact nos r 3 8 (by decide) hz
      · exact nos r 4 8 (by decide) hz
      · exact nos r 5 8 (by decide) hz
      · exact nos r 6 8 (by decide) hz
      · exact nos r 7 8 (by decide) hz
      · exact nos r 8 8 (by decide) hz
      · exact ((h5).1).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact ((h3).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h3).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h3).2).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 8 eb.1
      · exact ((h3).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 8 (by decide) hz
      · exact nos r 1 8 (by decide) hz
      · exact nos r 2 8 (by decide) hz
      · exact nos r 3 8 (by decide) hz
      · exact nos r 4 8 (by decide) hz
      · exact nos r 5 8 (by decide) hz
      · exact nos r 6 8 (by decide) hz
      · exact nos r 7 8 (by decide) hz
      · exact nos r 8 8 (by decide) hz
      · exact ((h3).1).2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩

theorem seed4685 (r : Model) : Yes (asgn r) (seeds 4685) :=
  moveClause r 4685 (sparseMask 0x5b09ff0a450b230b710b73) (by decide +kernel) fun h =>
  let h0 := neg h (eq1427 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1316 r) rfl
  let h4 := neg h (eq1281 r) rfl
  let h5 := neg h (eq1467 r) rfl
  by
    refine r.q.collision 0 4 9 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact ((h4).2).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).1).2.2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h5).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h5).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h5).2).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h5).2).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 9 eb.1
      · exact ((h5).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 9 (by decide) hz
      · exact nos r 1 9 (by decide) hz
      · exact nos r 2 9 (by decide) hz
      · exact nos r 3 9 (by decide) hz
      · exact nos r 4 9 (by decide) hz
      · exact nos r 5 9 (by decide) hz
      · exact nos r 6 9 (by decide) hz
      · exact nos r 7 9 (by decide) hz
      · exact nos r 8 9 (by decide) hz
      · exact nos r 9 9 (by decide) hz
      · exact (h5).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact ((h3).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h3).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h3).2).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h3).2).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 9 eb.1
      · exact ((h3).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 9 (by decide) hz
      · exact nos r 1 9 (by decide) hz
      · exact nos r 2 9 (by decide) hz
      · exact nos r 3 9 (by decide) hz
      · exact nos r 4 9 (by decide) hz
      · exact nos r 5 9 (by decide) hz
      · exact nos r 6 9 (by decide) hz
      · exact nos r 7 9 (by decide) hz
      · exact nos r 8 9 (by decide) hz
      · exact nos r 9 9 (by decide) hz
      · exact (h3).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩

theorem seed4692 (r : Model) : Yes (asgn r) (seeds 4692) :=
  moveClause r 4692 (sparseMask 0x65098509b509ff0b230b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq1427 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1220 r) rfl
  let h4 := neg h (eq1281 r) rfl
  let h5 := neg h (eq1244 r) rfl
  by
    refine r.q.collision 0 4 10 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact ((h4).2).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).1).2.2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact (h5).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact (h5).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact (h5).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact (h5).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact (h5).1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 10 eb.1
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 10 (by decide) hz
      · exact nos r 1 10 (by decide) hz
      · exact nos r 2 10 (by decide) hz
      · exact nos r 3 10 (by decide) hz
      · exact nos r 4 10 (by decide) hz
      · exact nos r 5 10 (by decide) hz
      · exact nos r 6 10 (by decide) hz
      · exact nos r 7 10 (by decide) hz
      · exact nos r 8 10 (by decide) hz
      · exact nos r 9 10 (by decide) hz
      · exact nos r 10 10 (by decide) hz
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact (h3).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact (h3).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact (h3).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact (h3).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact (h3).1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 10 eb.1
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 10 (by decide) hz
      · exact nos r 1 10 (by decide) hz
      · exact nos r 2 10 (by decide) hz
      · exact nos r 3 10 (by decide) hz
      · exact nos r 4 10 (by decide) hz
      · exact nos r 5 10 (by decide) hz
      · exact nos r 6 10 (by decide) hz
      · exact nos r 7 10 (by decide) hz
      · exact nos r 8 10 (by decide) hz
      · exact nos r 9 10 (by decide) hz
      · exact nos r 10 10 (by decide) hz

theorem seed4712 (r : Model) : Yes (asgn r) (seeds 4712) :=
  moveClause r 4712 (sparseMask 0x1df09e50a110a1f0a4f0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1474 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1268 r) rfl
  let h4 := neg h (eq1290 r) rfl
  let h5 := neg h (eq1297 r) rfl
  by
    refine r.q.collision 0 5 1 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact r.q.gir 5 eb.1
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h4).1).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h5).1).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
      · exact r.q.gir 5 eb.1
      · exact ((h5).2).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact ((h3).2).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
      · exact ((h3).1).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩

theorem seed4726 (r : Model) : Yes (asgn r) (seeds 4726) :=
  moveClause r 4726 (sparseMask 0x2f309d109d30a110a8d0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1474 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1259 r) rfl
  let h4 := neg h (eq1290 r) rfl
  let h5 := neg h (eq1352 r) rfl
  by
    refine r.q.collision 0 5 2 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact r.q.gir 5 eb.1
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h4).1).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h5).1).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact r.q.gir 5 eb.1
      · exact ((h5).2).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact ((h3).2).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact ((h3).1).2.2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩

theorem seed4738 (r : Model) : Yes (asgn r) (seeds 4738) :=
  moveClause r 4738 (sparseMask 0x40109e909eb0a110aef0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1474 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1271 r) rfl
  let h4 := neg h (eq1290 r) rfl
  let h5 := neg h (eq1401 r) rfl
  by
    refine r.q.collision 0 5 3 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact r.q.gir 5 eb.1
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h4).1).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h5).1).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact r.q.gir 5 eb.1
      · exact ((h5).2).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact ((h3).2).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact ((h3).1).2.2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩

theorem seed4746 (r : Model) : Yes (asgn r) (seeds 4746) :=
  moveClause r 4746 (sparseMask 0x50909fd09ff0a110b4f0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1474 r) rfl
  let h1 := neg h (eq646 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1281 r) rfl
  let h4 := neg h (eq1290 r) rfl
  let h5 := neg h (eq1449 r) rfl
  by
    refine r.q.collision 0 5 4 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact r.q.gir 5 eb.1
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h4).1).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h5).1).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact r.q.gir 5 eb.1
      · exact ((h5).2).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact ((h3).2).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h3).1).2.2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩

theorem seed4765 (r : Model) : Yes (asgn r) (seeds 4765) :=
  moveClause r 4765 (sparseMask 0x3d06e70a110a210b810ba9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1474 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1298 r) rfl
  let h4 := neg h (eq1290 r) rfl
  let h5 := neg h (eq1494 r) rfl
  by
    refine r.q.collision 0 5 6 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact r.q.gir 5 eb.1
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h4).1).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact r.q.gir 6 eb.1
      · exact ((h5).2).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h5).1).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact ((h3).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 6 eb.1
      · exact ((h3).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h3).1).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩

theorem seed4776 (r : Model) : Yes (asgn r) (seeds 4776) :=
  moveClause r 4776 (sparseMask 0x4707b10a110a2f0b810bb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1474 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1305 r) rfl
  let h4 := neg h (eq1290 r) rfl
  let h5 := neg h (eq1498 r) rfl
  by
    refine r.q.collision 0 5 7 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact r.q.gir 5 eb.1
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h4).1).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h5).2).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 7 eb.1
      · exact ((h5).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact ((h5).1).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact ((h3).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h3).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 7 eb.1
      · exact ((h3).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact ((h3).1).2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩

theorem seed4789 (r : Model) : Yes (asgn r) (seeds 4789) :=
  moveClause r 4789 (sparseMask 0x5108650a110a3b0b810bb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1474 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1311 r) rfl
  let h4 := neg h (eq1290 r) rfl
  let h5 := neg h (eq1501 r) rfl
  by
    refine r.q.collision 0 5 8 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact r.q.gir 5 eb.1
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h4).1).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h5).2).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h5).2).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 8 eb.1
      · exact ((h5).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 8 (by decide) hz
      · exact nos r 1 8 (by decide) hz
      · exact nos r 2 8 (by decide) hz
      · exact nos r 3 8 (by decide) hz
      · exact nos r 4 8 (by decide) hz
      · exact nos r 5 8 (by decide) hz
      · exact nos r 6 8 (by decide) hz
      · exact nos r 7 8 (by decide) hz
      · exact nos r 8 8 (by decide) hz
      · exact ((h5).1).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact ((h3).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h3).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h3).2).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 8 eb.1
      · exact ((h3).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 8 (by decide) hz
      · exact nos r 1 8 (by decide) hz
      · exact nos r 2 8 (by decide) hz
      · exact nos r 3 8 (by decide) hz
      · exact nos r 4 8 (by decide) hz
      · exact nos r 5 8 (by decide) hz
      · exact nos r 6 8 (by decide) hz
      · exact nos r 7 8 (by decide) hz
      · exact nos r 8 8 (by decide) hz
      · exact ((h3).1).2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩

theorem seed4797 (r : Model) : Yes (asgn r) (seeds 4797) :=
  moveClause r 4797 (sparseMask 0x5b08fd0a110a450b810bbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1474 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1316 r) rfl
  let h4 := neg h (eq1290 r) rfl
  let h5 := neg h (eq1503 r) rfl
  by
    refine r.q.collision 0 5 9 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact r.q.gir 5 eb.1
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h4).1).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h5).2).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h5).2).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h5).2).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 9 eb.1
      · exact ((h5).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 9 (by decide) hz
      · exact nos r 1 9 (by decide) hz
      · exact nos r 2 9 (by decide) hz
      · exact nos r 3 9 (by decide) hz
      · exact nos r 4 9 (by decide) hz
      · exact nos r 5 9 (by decide) hz
      · exact nos r 6 9 (by decide) hz
      · exact nos r 7 9 (by decide) hz
      · exact nos r 8 9 (by decide) hz
      · exact nos r 9 9 (by decide) hz
      · exact (h5).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact ((h3).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h3).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h3).2).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h3).2).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 9 eb.1
      · exact ((h3).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 9 (by decide) hz
      · exact nos r 1 9 (by decide) hz
      · exact nos r 2 9 (by decide) hz
      · exact nos r 3 9 (by decide) hz
      · exact nos r 4 9 (by decide) hz
      · exact nos r 5 9 (by decide) hz
      · exact nos r 6 9 (by decide) hz
      · exact nos r 7 9 (by decide) hz
      · exact nos r 8 9 (by decide) hz
      · exact nos r 9 9 (by decide) hz
      · exact (h3).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩

end ElevenFiveSAT
