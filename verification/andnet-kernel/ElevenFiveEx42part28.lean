import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed4492 (r : Model) : Yes (asgn r) (seeds 4492) :=
  moveClause r 4492 (sparseMask 0x4d005000a501a104110b080b0a) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := neg h (eq522 r) rfl
  let h2 := neg h (eq40 r) rfl
  let h3 := pos h (eq41 r) rfl
  let h4 := neg h (eq210 r) rfl
  let h5 := pos h (eq1413 r) rfl
  let h6 := pos h (eq1414 r) rfl
  by
    refine h3 (r.q.shortcut 0 3 8 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.2.1 ⟨hz,eb⟩
      · exact (h4).2.2.1 ⟨hz,eb⟩
      · exact r.q.gir 8 eb
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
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
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed4505 (r : Model) : Yes (asgn r) (seeds 4505) :=
  moveClause r 4505 (sparseMask 0x57005a00a501bb04170b10) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := neg h (eq525 r) rfl
  let h2 := neg h (eq45 r) rfl
  let h3 := pos h (eq46 r) rfl
  let h4 := neg h (eq223 r) rfl
  let h5 := pos h (eq1417 r) rfl
  by
    refine h3 (r.q.shortcut 0 3 9 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.2.1 ⟨hz,eb⟩
      · exact (h4).2.2.1 ⟨hz,eb⟩
      · exact (h4).2.1 ⟨hz,eb⟩
      · exact r.q.gir 9 eb
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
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
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed4515 (r : Model) : Yes (asgn r) (seeds 4515) :=
  moveClause r 4515 (sparseMask 0x61006400a501cd041d) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := neg h (eq528 r) rfl
  let h2 := neg h (eq50 r) rfl
  let h3 := pos h (eq51 r) rfl
  let h4 := neg h (eq232 r) rfl
  by
    refine h3 (r.q.shortcut 0 3 10 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.2.1 ⟨hz,eb⟩
      · exact (h4).2.2.1 ⟨hz,eb⟩
      · exact (h4).2.1 ⟨hz,eb⟩
      · exact (h4).1 ⟨hz,eb⟩
      · exact r.q.gir 10 eb
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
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

theorem seed4538 (r : Model) : Yes (asgn r) (seeds 4538) :=
  moveClause r 4538 (sparseMask 0x20003002b00df024b0b180b1a0b1c0b1e0b200b22) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := neg h (eq295 r) rfl
  let h2 := neg h (eq3 r) rfl
  let h3 := pos h (eq2 r) rfl
  let h4 := neg h (eq23 r) rfl
  let h5 := pos h (eq1421 r) rfl
  let h6 := pos h (eq1422 r) rfl
  let h7 := pos h (eq1423 r) rfl
  let h8 := pos h (eq1424 r) rfl
  let h9 := pos h (eq1425 r) rfl
  let h10 := pos h (eq1426 r) rfl
  by
    refine h3 (r.q.shortcut 0 4 1 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h10 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed4565 (r : Model) : Yes (asgn r) (seeds 4565) :=
  moveClause r 4565 (sparseMask 0x6c006d008900df03590b280b2a0b2c0b2e0b300b32) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := neg h (eq430 r) rfl
  let h2 := neg h (eq56 r) rfl
  let h3 := pos h (eq55 r) rfl
  let h4 := neg h (eq70 r) rfl
  let h5 := pos h (eq1429 r) rfl
  let h6 := pos h (eq1430 r) rfl
  let h7 := pos h (eq1431 r) rfl
  let h8 := pos h (eq1432 r) rfl
  let h9 := pos h (eq1433 r) rfl
  let h10 := pos h (eq1434 r) rfl
  by
    refine h3 (r.q.shortcut 0 4 2 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h8 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h9 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h10 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed4589 (r : Model) : Yes (asgn r) (seeds 4589) :=
  moveClause r 4589 (sparseMask 0xa600a700c300df04610b360b380b3a0b3c0b3e0b40) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := neg h (eq562 r) rfl
  let h2 := neg h (eq85 r) rfl
  let h3 := pos h (eq84 r) rfl
  let h4 := neg h (eq99 r) rfl
  let h5 := pos h (eq1436 r) rfl
  let h6 := pos h (eq1437 r) rfl
  let h7 := pos h (eq1438 r) rfl
  let h8 := pos h (eq1439 r) rfl
  let h9 := pos h (eq1440 r) rfl
  let h10 := pos h (eq1441 r) rfl
  by
    refine h3 (r.q.shortcut 0 4 3 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h8 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h9 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h10 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed4609 (r : Model) : Yes (asgn r) (seeds 4609) :=
  moveClause r 4609 (sparseMask 0x2f003200df012f05070b440b460b480b4a0b4c) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := neg h (eq645 r) rfl
  let h2 := neg h (eq25 r) rfl
  let h3 := pos h (eq26 r) rfl
  let h4 := neg h (eq153 r) rfl
  let h5 := pos h (eq1443 r) rfl
  let h6 := pos h (eq1444 r) rfl
  let h7 := pos h (eq1445 r) rfl
  let h8 := pos h (eq1446 r) rfl
  let h9 := pos h (eq1447 r) rfl
  by
    refine h3 (r.q.shortcut 0 4 5 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact r.q.gir 5 eb
      · exact (h4).2.2.2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h8 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h9 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed4631 (r : Model) : Yes (asgn r) (seeds 4631) :=
  moveClause r 4631 (sparseMask 0x39003c00df015b050d0b520b540b560b58) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := neg h (eq648 r) rfl
  let h2 := neg h (eq30 r) rfl
  let h3 := pos h (eq31 r) rfl
  let h4 := neg h (eq175 r) rfl
  let h5 := pos h (eq1450 r) rfl
  let h6 := pos h (eq1451 r) rfl
  let h7 := pos h (eq1452 r) rfl
  let h8 := pos h (eq1453 r) rfl
  by
    refine h3 (r.q.shortcut 0 4 6 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact r.q.gir 6 eb
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h8 ⟨(fun gg => neg gg),eb,hz⟩

end ElevenFiveSAT
