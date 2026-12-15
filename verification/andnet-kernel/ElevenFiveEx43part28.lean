import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed4483 (r : Model) : Yes (asgn r) (seeds 4483) :=
  moveClause r 4483 (sparseMask 0x4709eb0a2f0ac10b030b05) (by decide +kernel) fun h =>
  let h0 := neg h (eq1378 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1305 r) rfl
  let h4 := neg h (eq1271 r) rfl
  let h5 := neg h (eq1412 r) rfl
  by
    refine r.q.collision 0 3 7 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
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
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact ((h4).1).2.2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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

theorem seed4499 (r : Model) : Yes (asgn r) (seeds 4499) :=
  moveClause r 4499 (sparseMask 0x5109eb0a3b0ac10b0b0b0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1378 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1311 r) rfl
  let h4 := neg h (eq1271 r) rfl
  let h5 := neg h (eq1416 r) rfl
  by
    refine r.q.collision 0 3 8 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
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
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact ((h4).1).2.2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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

theorem seed4512 (r : Model) : Yes (asgn r) (seeds 4512) :=
  moveClause r 4512 (sparseMask 0x5b09eb0a450ac10b110b13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1378 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1316 r) rfl
  let h4 := neg h (eq1271 r) rfl
  let h5 := neg h (eq1419 r) rfl
  by
    refine r.q.collision 0 3 9 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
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
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact ((h4).1).2.2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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

theorem seed4519 (r : Model) : Yes (asgn r) (seeds 4519) :=
  moveClause r 4519 (sparseMask 0x65098509a909eb0ac10b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1378 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1220 r) rfl
  let h4 := neg h (eq1271 r) rfl
  let h5 := neg h (eq1238 r) rfl
  by
    refine r.q.collision 0 3 10 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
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
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact ((h4).1).2.2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h4).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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

theorem seed4545 (r : Model) : Yes (asgn r) (seeds 4545) :=
  moveClause r 4545 (sparseMask 0x9e509ff0a0f0a4f0b230b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq1427 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1268 r) rfl
  let h4 := neg h (eq1281 r) rfl
  let h5 := neg h (eq1289 r) rfl
  by
    refine r.q.collision 0 4 1 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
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
      · exact ((h5).1).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact ((h5).2).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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

theorem seed4569 (r : Model) : Yes (asgn r) (seeds 4569) :=
  moveClause r 4569 (sparseMask 0x9d109d309ff0a7f0b230b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1427 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1259 r) rfl
  let h4 := neg h (eq1281 r) rfl
  let h5 := neg h (eq1345 r) rfl
  by
    refine r.q.collision 0 4 2 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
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
      · exact ((h5).1).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact ((h5).2).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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

theorem seed4593 (r : Model) : Yes (asgn r) (seeds 4593) :=
  moveClause r 4593 (sparseMask 0x9e909eb09ff0ae10b230b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq1427 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1271 r) rfl
  let h4 := neg h (eq1281 r) rfl
  let h5 := neg h (eq1394 r) rfl
  by
    refine r.q.collision 0 4 3 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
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
      · exact ((h5).1).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).1).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact ((h5).2).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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

theorem seed4615 (r : Model) : Yes (asgn r) (seeds 4615) :=
  moveClause r 4615 (sparseMask 0x3309ff0a110b230b4d0b4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1427 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1290 r) rfl
  let h4 := neg h (eq1281 r) rfl
  let h5 := neg h (eq1449 r) rfl
  by
    refine r.q.collision 0 4 5 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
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
      · exact r.q.gir 5 eb.1
      · exact ((h5).2).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact r.q.gir 5 eb.1
      · exact ((h3).2).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact ((h3).1).2.2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩
      · exact ((h3).1).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩

theorem seed4638 (r : Model) : Yes (asgn r) (seeds 4638) :=
  moveClause r 4638 (sparseMask 0x3d09ff0a210b230b590b5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1427 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1298 r) rfl
  let h4 := neg h (eq1281 r) rfl
  let h5 := neg h (eq1455 r) rfl
  by
    refine r.q.collision 0 4 6 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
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
      · exact r.q.gir 6 eb.1
      · exact ((h5).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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

end ElevenFiveSAT
