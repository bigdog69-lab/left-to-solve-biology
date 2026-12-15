import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed10428 (r : Model) : Yes (asgn r) (seeds 10428) :=
  moveClause r 10428 (sparseMask 0x6ed07bb08690bf50bfb0c3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1078 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1532 r) rfl
  let h4 := neg h (eq1535 r) rfl
  let h5 := neg h (eq1568 r) rfl
  by
    refine r.q.collision 6 8 7 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h4).2).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 8 eb.1
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact ((h4).1).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact r.q.gir 8 eb.1
      · exact ((h5).2).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact r.q.gir 7 eb.1
      · exact ((h3).2).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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

theorem seed10434 (r : Model) : Yes (asgn r) (seeds 10434) :=
  moveClause r 10434 (sparseMask 0x6f9086909090bfb0bff0c81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1078 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1537 r) rfl
  let h4 := neg h (eq1535 r) rfl
  let h5 := neg h (eq1602 r) rfl
  by
    refine r.q.collision 6 8 9 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h4).2).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 8 eb.1
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact ((h4).1).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact r.q.gir 9 eb.1
      · exact (h5).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact (h5).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h3).2).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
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

theorem seed10438 (r : Model) : Yes (asgn r) (seeds 10438) :=
  moveClause r 10438 (sparseMask 0x6ff0869097d09c709d00bfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1078 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1253 r) rfl
  let h4 := neg h (eq1535 r) rfl
  let h5 := pos h (eq1257 r) rfl
  by
    refine r.q.collision 6 8 10 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h4).2).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 8 eb.1
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact ((h4).1).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact h5 ⟨hz,⟨eb.2,eb.1⟩⟩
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
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h3).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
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

theorem seed10483 (r : Model) : Yes (asgn r) (seeds 10483) :=
  moveClause r 10483 (sparseMask 0x6ed07c109010bf50bff0c41) (by decide +kernel) fun h =>
  let h0 := neg h (eq1154 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1532 r) rfl
  let h4 := neg h (eq1537 r) rfl
  let h5 := neg h (eq1570 r) rfl
  by
    refine r.q.collision 6 9 7 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h4).2).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 9 eb.1
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact (h4).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact ((h5).2).2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 9 eb.1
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
      · exact r.q.gir 7 eb.1
      · exact ((h3).2).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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

theorem seed10486 (r : Model) : Yes (asgn r) (seeds 10486) :=
  moveClause r 10486 (sparseMask 0x6f3087309010bfb0bff0c81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1154 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1535 r) rfl
  let h4 := neg h (eq1537 r) rfl
  let h5 := neg h (eq1602 r) rfl
  by
    refine r.q.collision 6 9 8 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h4).2).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 9 eb.1
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact (h4).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact (h5).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact r.q.gir 9 eb.1
      · exact (h5).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h3).2).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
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

theorem seed10489 (r : Model) : Yes (asgn r) (seeds 10489) :=
  moveClause r 10489 (sparseMask 0x6ff0901098109c70bff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1154 r) rfl
  let h1 := neg h (eq1218 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1253 r) rfl
  let h4 := neg h (eq1537 r) rfl
  by
    refine r.q.collision 6 9 10 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h4).2).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 9 eb.1
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact (h4).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h3).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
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

theorem seed10529 (r : Model) : Yes (asgn r) (seeds 10529) :=
  moveClause r 10529 (sparseMask 0x6ed07c7097509c709cd0bf5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1212 r) rfl
  let h1 := neg h (eq997 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1532 r) rfl
  let h4 := neg h (eq1253 r) rfl
  let h5 := neg h (eq1256 r) rfl
  by
    refine r.q.collision 6 10 7 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h4).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact (h4).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact (h4).1 ⟨hz,⟨eb.2,eb.1⟩⟩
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
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h5).2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact (h5).1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 10 eb.1
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact r.q.gir 7 eb.1
      · exact ((h3).2).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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

theorem seed10534 (r : Model) : Yes (asgn r) (seeds 10534) :=
  moveClause r 10534 (sparseMask 0x6f30879097509c709d00bfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1212 r) rfl
  let h1 := neg h (eq1086 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1535 r) rfl
  let h4 := neg h (eq1253 r) rfl
  let h5 := pos h (eq1257 r) rfl
  by
    refine r.q.collision 6 10 8 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h4).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact (h4).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact (h4).1 ⟨hz,⟨eb.2,eb.1⟩⟩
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
      · exact nos r 0 8 (by decide) hz
      · exact nos r 1 8 (by decide) hz
      · exact nos r 2 8 (by decide) hz
      · exact nos r 3 8 (by decide) hz
      · exact nos r 4 8 (by decide) hz
      · exact nos r 5 8 (by decide) hz
      · exact nos r 6 8 (by decide) hz
      · exact nos r 7 8 (by decide) hz
      · exact nos r 8 8 (by decide) hz
      · exact h5 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 10 eb.1
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h3).2).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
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

theorem seed10538 (r : Model) : Yes (asgn r) (seeds 10538) :=
  moveClause r 10538 (sparseMask 0x6f9090f097509c70bff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1212 r) rfl
  let h1 := neg h (eq1161 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1537 r) rfl
  let h4 := neg h (eq1253 r) rfl
  by
    refine r.q.collision 6 10 9 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h4).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact (h4).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact (h4).1 ⟨hz,⟨eb.2,eb.1⟩⟩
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
      · exact r.q.gir 10 eb.1
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h3).2).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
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

end ElevenFiveSAT
