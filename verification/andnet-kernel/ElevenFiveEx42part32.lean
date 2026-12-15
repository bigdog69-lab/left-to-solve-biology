import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed5120 (r : Model) : Yes (asgn r) (seeds 5120) :=
  moveClause r 5120 (sparseMask 0x20003002b005901d802c50c840c860c880c8a0c8c) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq3 r) rfl
  let h3 := pos h (eq2 r) rfl
  let h4 := neg h (eq23 r) rfl
  let h5 := pos h (eq1603 r) rfl
  let h6 := pos h (eq1604 r) rfl
  let h7 := pos h (eq1605 r) rfl
  let h8 := pos h (eq1606 r) rfl
  let h9 := pos h (eq237 r) rfl
  let h10 := pos h (eq1607 r) rfl
  by
    refine h3 (r.q.shortcut 0 9 1 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩
      · exact h10 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed5138 (r : Model) : Yes (asgn r) (seeds 5138) :=
  moveClause r 5138 (sparseMask 0x59006c006d008902ec03d30c900c920c940c960c98) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq56 r) rfl
  let h3 := pos h (eq55 r) rfl
  let h4 := neg h (eq70 r) rfl
  let h5 := pos h (eq1609 r) rfl
  let h6 := pos h (eq1610 r) rfl
  let h7 := pos h (eq1611 r) rfl
  let h8 := pos h (eq1612 r) rfl
  let h9 := pos h (eq375 r) rfl
  let h10 := pos h (eq1613 r) rfl
  by
    refine h3 (r.q.shortcut 0 9 2 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h9 ⟨eb,hz⟩
      · exact h10 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed5151 (r : Model) : Yes (asgn r) (seeds 5151) :=
  moveClause r 5151 (sparseMask 0x5900a600a700c303fa04db0c9a0c9c0c9e0ca00ca2) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq85 r) rfl
  let h3 := pos h (eq84 r) rfl
  let h4 := neg h (eq99 r) rfl
  let h5 := pos h (eq1614 r) rfl
  let h6 := pos h (eq1615 r) rfl
  let h7 := pos h (eq1616 r) rfl
  let h8 := pos h (eq1617 r) rfl
  let h9 := pos h (eq510 r) rfl
  let h10 := pos h (eq1618 r) rfl
  by
    refine h3 (r.q.shortcut 0 9 3 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h9 ⟨eb,hz⟩
      · exact h10 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed5170 (r : Model) : Yes (asgn r) (seeds 5170) :=
  moveClause r 5170 (sparseMask 0x5900e000e100fd050205dd0ca40ca60ca80caa0cac) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq114 r) rfl
  let h3 := pos h (eq113 r) rfl
  let h4 := neg h (eq128 r) rfl
  let h5 := pos h (eq1619 r) rfl
  let h6 := pos h (eq1620 r) rfl
  let h7 := pos h (eq1621 r) rfl
  let h8 := pos h (eq1622 r) rfl
  let h9 := pos h (eq642 r) rfl
  let h10 := pos h (eq1623 r) rfl
  by
    refine h3 (r.q.shortcut 0 9 4 h0 h1 h2 ?_ ?_)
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
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h9 ⟨eb,hz⟩
      · exact h10 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed5179 (r : Model) : Yes (asgn r) (seeds 5179) :=
  moveClause r 5179 (sparseMask 0x2f00320059012f060206c30cae0cb00cb20cb4) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq867 r) rfl
  let h2 := neg h (eq25 r) rfl
  let h3 := pos h (eq26 r) rfl
  let h4 := neg h (eq153 r) rfl
  let h5 := pos h (eq1624 r) rfl
  let h6 := pos h (eq1625 r) rfl
  let h7 := pos h (eq1626 r) rfl
  let h8 := pos h (eq770 r) rfl
  let h9 := pos h (eq1627 r) rfl
  by
    refine h3 (r.q.shortcut 0 9 5 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨eb,hz⟩
      · exact h9 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed5190 (r : Model) : Yes (asgn r) (seeds 5190) :=
  moveClause r 5190 (sparseMask 0x39003c0059015b06e207930cb60cb80cba) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq30 r) rfl
  let h3 := pos h (eq31 r) rfl
  let h4 := neg h (eq175 r) rfl
  let h5 := pos h (eq1628 r) rfl
  let h6 := pos h (eq1629 r) rfl
  let h7 := pos h (eq882 r) rfl
  let h8 := pos h (eq1630 r) rfl
  by
    refine h3 (r.q.shortcut 0 9 6 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨eb,hz⟩
      · exact h8 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed5198 (r : Model) : Yes (asgn r) (seeds 5198) :=
  moveClause r 5198 (sparseMask 0x4300460059018107ac084d0cbc0cbe) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq1064 r) rfl
  let h2 := neg h (eq35 r) rfl
  let h3 := pos h (eq36 r) rfl
  let h4 := neg h (eq194 r) rfl
  let h5 := pos h (eq1631 r) rfl
  let h6 := pos h (eq983 r) rfl
  let h7 := pos h (eq1632 r) rfl
  by
    refine h3 (r.q.shortcut 0 9 7 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.2.1 ⟨hz,eb⟩
      · exact r.q.gir 7 eb
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed5205 (r : Model) : Yes (asgn r) (seeds 5205) :=
  moveClause r 5205 (sparseMask 0x4d0050005901a1086008f10cc0) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq40 r) rfl
  let h3 := pos h (eq41 r) rfl
  let h4 := neg h (eq210 r) rfl
  let h5 := pos h (eq1073 r) rfl
  let h6 := pos h (eq1633 r) rfl
  by
    refine h3 (r.q.shortcut 0 9 8 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed5209 (r : Model) : Yes (asgn r) (seeds 5209) :=
  moveClause r 5209 (sparseMask 0x590061006401cd090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq50 r) rfl
  let h3 := pos h (eq51 r) rfl
  let h4 := neg h (eq232 r) rfl
  by
    refine h3 (r.q.shortcut 0 9 10 h0 h1 h2 ?_ ?_)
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

theorem seed5217 (r : Model) : Yes (asgn r) (seeds 5217) :=
  moveClause r 5217 (sparseMask 0x20003002b006301da02d50cc20cc40cc60cc80cca) (by decide +kernel) fun h =>
  let h0 := neg h (eq51 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq3 r) rfl
  let h3 := pos h (eq2 r) rfl
  let h4 := neg h (eq23 r) rfl
  let h5 := pos h (eq1634 r) rfl
  let h6 := pos h (eq1635 r) rfl
  let h7 := pos h (eq1636 r) rfl
  let h8 := pos h (eq1637 r) rfl
  let h9 := pos h (eq1638 r) rfl
  let h10 := pos h (eq238 r) rfl
  by
    refine h3 (r.q.shortcut 0 10 1 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h10 ⟨hz,eb⟩

theorem seed5234 (r : Model) : Yes (asgn r) (seeds 5234) :=
  moveClause r 5234 (sparseMask 0x63006c006d008902ee03e30cce0cd00cd20cd40cd6) (by decide +kernel) fun h =>
  let h0 := neg h (eq51 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq56 r) rfl
  let h3 := pos h (eq55 r) rfl
  let h4 := neg h (eq70 r) rfl
  let h5 := pos h (eq1640 r) rfl
  let h6 := pos h (eq1641 r) rfl
  let h7 := pos h (eq1642 r) rfl
  let h8 := pos h (eq1643 r) rfl
  let h9 := pos h (eq1644 r) rfl
  let h10 := pos h (eq376 r) rfl
  by
    refine h3 (r.q.shortcut 0 10 2 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h9 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h10 ⟨eb,hz⟩

theorem seed5249 (r : Model) : Yes (asgn r) (seeds 5249) :=
  moveClause r 5249 (sparseMask 0x6300a600a700c303fc04eb0cd80cda0cdc0cde0ce0) (by decide +kernel) fun h =>
  let h0 := neg h (eq51 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq85 r) rfl
  let h3 := pos h (eq84 r) rfl
  let h4 := neg h (eq99 r) rfl
  let h5 := pos h (eq1645 r) rfl
  let h6 := pos h (eq1646 r) rfl
  let h7 := pos h (eq1647 r) rfl
  let h8 := pos h (eq1648 r) rfl
  let h9 := pos h (eq1649 r) rfl
  let h10 := pos h (eq511 r) rfl
  by
    refine h3 (r.q.shortcut 0 10 3 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h9 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h10 ⟨eb,hz⟩

theorem seed5268 (r : Model) : Yes (asgn r) (seeds 5268) :=
  moveClause r 5268 (sparseMask 0x6300e000e100fd050405ed0ce20ce40ce60ce80cea) (by decide +kernel) fun h =>
  let h0 := neg h (eq51 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq114 r) rfl
  let h3 := pos h (eq113 r) rfl
  let h4 := neg h (eq128 r) rfl
  let h5 := pos h (eq1650 r) rfl
  let h6 := pos h (eq1651 r) rfl
  let h7 := pos h (eq1652 r) rfl
  let h8 := pos h (eq1653 r) rfl
  let h9 := pos h (eq1654 r) rfl
  let h10 := pos h (eq643 r) rfl
  by
    refine h3 (r.q.shortcut 0 10 4 h0 h1 h2 ?_ ?_)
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
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h9 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h10 ⟨eb,hz⟩

theorem seed5278 (r : Model) : Yes (asgn r) (seeds 5278) :=
  moveClause r 5278 (sparseMask 0x2f00320063012f060406d10cec0cee0cf00cf2) (by decide +kernel) fun h =>
  let h0 := neg h (eq51 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq25 r) rfl
  let h3 := pos h (eq26 r) rfl
  let h4 := neg h (eq153 r) rfl
  let h5 := pos h (eq1655 r) rfl
  let h6 := pos h (eq1656 r) rfl
  let h7 := pos h (eq1657 r) rfl
  let h8 := pos h (eq1658 r) rfl
  let h9 := pos h (eq771 r) rfl
  by
    refine h3 (r.q.shortcut 0 10 5 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h9 ⟨eb,hz⟩

end ElevenFiveSAT
