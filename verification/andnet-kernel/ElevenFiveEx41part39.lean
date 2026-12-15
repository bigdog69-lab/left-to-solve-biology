import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed6247 (r : Model) : Yes (asgn r) (seeds 6247) :=
  moveClause r 6247 (sparseMask 0x1fb04eb09fb0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1279 r) rfl
  by
    refine chainBan r 1 10 3 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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
      · exact ((h3).1).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩

theorem seed6261 (r : Model) : Yes (asgn r) (seeds 6261) :=
  moveClause r 6261 (sparseMask 0x1fb05ed0a0f0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1289 r) rfl
  by
    refine chainBan r 1 10 4 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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
      · exact ((h3).1).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩

theorem seed6277 (r : Model) : Yes (asgn r) (seeds 6277) :=
  moveClause r 6277 (sparseMask 0x1df01fb06d10a1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1297 r) rfl
  by
    refine chainBan r 1 10 5 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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
      · exact ((h3).1).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩

theorem seed6287 (r : Model) : Yes (asgn r) (seeds 6287) :=
  moveClause r 6287 (sparseMask 0x1e501fb079f0a2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1304 r) rfl
  by
    refine chainBan r 1 10 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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
      · exact ((h3).1).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩

theorem seed6297 (r : Model) : Yes (asgn r) (seeds 6297) :=
  moveClause r 6297 (sparseMask 0x1eb01fb08570a39) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1310 r) rfl
  by
    refine chainBan r 1 10 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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
      · exact ((h3).1).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩

theorem seed6305 (r : Model) : Yes (asgn r) (seeds 6305) :=
  moveClause r 6305 (sparseMask 0x1f101fb08f70a43) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1315 r) rfl
  by
    refine chainBan r 1 10 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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
      · exact ((h3).1).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩

theorem seed6311 (r : Model) : Yes (asgn r) (seeds 6311) :=
  moveClause r 6311 (sparseMask 0x1f701fb096f0a4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1319 r) rfl
  by
    refine chainBan r 1 10 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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
      · exact (h3).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩

theorem seed6313 (r : Model) : Yes (asgn r) (seeds 6313) :=
  moveClause r 6313 (sparseMask 0x1006f09e309e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq57 r) rfl
  let h1 := neg h (eq2 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1269 r) rfl
  by
    refine chainBan r 2 0 1 h0 h1 ⟨h2.2,h2.1⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact ((h3).1).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
      · exact ((h3).2).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩

theorem seed6333 (r : Model) : Yes (asgn r) (seeds 6333) :=
  moveClause r 6333 (sparseMask 0x6f00a50a6f0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq57 r) rfl
  let h1 := neg h (eq84 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1337 r) rfl
  by
    refine chainBan r 2 0 3 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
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
      · exact ((h3).1).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩

theorem seed6353 (r : Model) : Yes (asgn r) (seeds 6353) :=
  moveClause r 6353 (sparseMask 0x6f00df0a7f0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq57 r) rfl
  let h1 := neg h (eq113 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1345 r) rfl
  by
    refine chainBan r 2 0 4 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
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
      · exact ((h3).1).2.2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩

theorem seed6374 (r : Model) : Yes (asgn r) (seeds 6374) :=
  moveClause r 6374 (sparseMask 0x31006f02f30a8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq57 r) rfl
  let h1 := neg h (eq26 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1352 r) rfl
  by
    refine chainBan r 2 0 5 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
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
      · exact ((h3).1).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩

theorem seed6390 (r : Model) : Yes (asgn r) (seeds 6390) :=
  moveClause r 6390 (sparseMask 0x3b006f02f90a99) (by decide +kernel) fun h =>
  let h0 := neg h (eq57 r) rfl
  let h1 := neg h (eq31 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1358 r) rfl
  by
    refine chainBan r 2 0 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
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
      · exact ((h3).1).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h3).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩

end ElevenFiveSAT
