import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed8665 (r : Model) : Yes (asgn r) (seeds 8665) :=
  moveClause r 8665 (sparseMask 0x51507b50b590b5b0b650bf5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1454 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1460 r) rfl
  let h4 := neg h (eq1455 r) rfl
  let h5 := neg h (eq1532 r) rfl
  by
    refine r.q.collision 4 6 7 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 6 eb.1
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h4).1).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact ((h5).2).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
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

theorem seed8673 (r : Model) : Yes (asgn r) (seeds 8673) :=
  moveClause r 8673 (sparseMask 0x51b08690b590b5b0b6d0bfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1454 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1464 r) rfl
  let h4 := neg h (eq1455 r) rfl
  let h5 := neg h (eq1535 r) rfl
  by
    refine r.q.collision 4 6 8 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 6 eb.1
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h4).1).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h5).2).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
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
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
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

theorem seed8679 (r : Model) : Yes (asgn r) (seeds 8679) :=
  moveClause r 8679 (sparseMask 0x52109010b590b5b0b730bff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1454 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1467 r) rfl
  let h4 := neg h (eq1455 r) rfl
  let h5 := neg h (eq1537 r) rfl
  by
    refine r.q.collision 4 6 9 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 6 eb.1
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h4).1).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h5).2).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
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
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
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

theorem seed8683 (r : Model) : Yes (asgn r) (seeds 8683) :=
  moveClause r 8683 (sparseMask 0x527097509b509c70b590b5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1454 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1244 r) rfl
  let h4 := neg h (eq1455 r) rfl
  let h5 := neg h (eq1253 r) rfl
  by
    refine r.q.collision 4 6 10 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 6 eb.1
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h4).1).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h5).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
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
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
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

theorem seed8704 (r : Model) : Yes (asgn r) (seeds 8704) :=
  moveClause r 8704 (sparseMask 0x509060f0b4f0b630b650bb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1459 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1449 r) rfl
  let h4 := neg h (eq1460 r) rfl
  let h5 := neg h (eq1498 r) rfl
  by
    refine r.q.collision 4 7 5 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 7 eb.1
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact ((h4).1).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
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

theorem seed8714 (r : Model) : Yes (asgn r) (seeds 8714) :=
  moveClause r 8714 (sparseMask 0x50f06ed0b5b0b630b650bf5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1459 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1455 r) rfl
  let h4 := neg h (eq1460 r) rfl
  let h5 := neg h (eq1532 r) rfl
  by
    refine r.q.collision 4 7 6 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 7 eb.1
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact ((h4).1).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact r.q.gir 7 eb.1
      · exact ((h5).2).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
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

theorem seed8720 (r : Model) : Yes (asgn r) (seeds 8720) :=
  moveClause r 8720 (sparseMask 0x51b086d0b630b650b6d0c3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1459 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1464 r) rfl
  let h4 := neg h (eq1460 r) rfl
  let h5 := neg h (eq1568 r) rfl
  by
    refine r.q.collision 4 7 8 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 7 eb.1
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact ((h4).1).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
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

theorem seed8725 (r : Model) : Yes (asgn r) (seeds 8725) :=
  moveClause r 8725 (sparseMask 0x52109050b630b650b730c41) (by decide +kernel) fun h =>
  let h0 := neg h (eq1459 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1467 r) rfl
  let h4 := neg h (eq1460 r) rfl
  let h5 := neg h (eq1570 r) rfl
  by
    refine r.q.collision 4 7 9 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 7 eb.1
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact ((h4).1).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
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

theorem seed8729 (r : Model) : Yes (asgn r) (seeds 8729) :=
  moveClause r 8729 (sparseMask 0x527097909b509cd0b630b65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1459 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1244 r) rfl
  let h4 := neg h (eq1460 r) rfl
  let h5 := neg h (eq1256 r) rfl
  by
    refine r.q.collision 4 7 10 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 7 eb.1
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact ((h4).1).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h4).1).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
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
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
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

theorem seed8765 (r : Model) : Yes (asgn r) (seeds 8765) :=
  moveClause r 8765 (sparseMask 0x50f06f30b5b0b6b0b6d0bfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1463 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1455 r) rfl
  let h4 := neg h (eq1464 r) rfl
  let h5 := neg h (eq1535 r) rfl
  by
    refine r.q.collision 4 8 6 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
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
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact ((h5).2).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact r.q.gir 8 eb.1
      · exact ((h5).2).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
      · exact ((h5).2).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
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

theorem seed8775 (r : Model) : Yes (asgn r) (seeds 8775) :=
  moveClause r 8775 (sparseMask 0x51507bb0b650b6b0b6d0c3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1463 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1460 r) rfl
  let h4 := neg h (eq1464 r) rfl
  let h5 := neg h (eq1568 r) rfl
  by
    refine r.q.collision 4 8 7 ⟨h0.2,h0.1⟩ ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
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
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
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

theorem seed8781 (r : Model) : Yes (asgn r) (seeds 8781) :=
  moveClause r 8781 (sparseMask 0x52109090b6b0b6d0b730c81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1463 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1467 r) rfl
  let h4 := neg h (eq1464 r) rfl
  let h5 := neg h (eq1602 r) rfl
  by
    refine r.q.collision 4 8 9 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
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
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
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

theorem seed8785 (r : Model) : Yes (asgn r) (seeds 8785) :=
  moveClause r 8785 (sparseMask 0x527097d09b509d00b6b0b6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1463 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1244 r) rfl
  let h4 := neg h (eq1464 r) rfl
  let h5 := pos h (eq1257 r) rfl
  by
    refine r.q.collision 4 8 10 ⟨h0.2,h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨z,hz,eb⟩
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact ((h4).2).2.2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
      · exact ((h4).2).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩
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
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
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

end ElevenFiveSAT
