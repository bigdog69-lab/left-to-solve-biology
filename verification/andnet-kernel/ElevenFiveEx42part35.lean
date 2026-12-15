import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed5601 (r : Model) : Yes (asgn r) (seeds 5601) :=
  moveClause r 5601 (sparseMask 0x20402050215022503370d900d920d940d960d980d9a) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq413 r) rfl
  let h2 := neg h (eq260 r) rfl
  let h3 := pos h (eq259 r) rfl
  let h4 := neg h (eq268 r) rfl
  let h5 := pos h (eq1737 r) rfl
  let h6 := pos h (eq1738 r) rfl
  let h7 := pos h (eq1739 r) rfl
  let h8 := pos h (eq1740 r) rfl
  let h9 := pos h (eq1741 r) rfl
  let h10 := pos h (eq1742 r) rfl
  by
    refine h3 (r.q.shortcut 1 3 2 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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

theorem seed5622 (r : Model) : Yes (asgn r) (seeds 5622) :=
  moveClause r 5622 (sparseMask 0x225024802490259045d0d9c0d9e0da00da20da40da6) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq560 r) rfl
  let h2 := neg h (eq294 r) rfl
  let h3 := pos h (eq293 r) rfl
  let h4 := neg h (eq302 r) rfl
  let h5 := pos h (eq1743 r) rfl
  let h6 := pos h (eq1744 r) rfl
  let h7 := pos h (eq1745 r) rfl
  let h8 := pos h (eq1746 r) rfl
  let h9 := pos h (eq1747 r) rfl
  let h10 := pos h (eq1748 r) rfl
  by
    refine h3 (r.q.shortcut 1 3 4 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h8 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h9 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h10 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed5641 (r : Model) : Yes (asgn r) (seeds 5641) :=
  moveClause r 5641 (sparseMask 0x901de0225027503ff0da80daa0dac0dae0db0) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq513 r) rfl
  let h2 := neg h (eq6 r) rfl
  let h3 := pos h (eq240 r) rfl
  let h4 := neg h (eq316 r) rfl
  let h5 := pos h (eq1749 r) rfl
  let h6 := pos h (eq1750 r) rfl
  let h7 := pos h (eq1751 r) rfl
  let h8 := pos h (eq1752 r) rfl
  let h9 := pos h (eq1753 r) rfl
  by
    refine h3 (r.q.shortcut 1 3 5 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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

theorem seed5657 (r : Model) : Yes (asgn r) (seeds 5657) :=
  moveClause r 5657 (sparseMask 0xf01e40225028f04050db20db40db60db8) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq516 r) rfl
  let h2 := neg h (eq9 r) rfl
  let h3 := pos h (eq243 r) rfl
  let h4 := neg h (eq329 r) rfl
  let h5 := pos h (eq1754 r) rfl
  let h6 := pos h (eq1755 r) rfl
  let h7 := pos h (eq1756 r) rfl
  let h8 := pos h (eq1757 r) rfl
  by
    refine h3 (r.q.shortcut 1 3 6 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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

theorem seed5669 (r : Model) : Yes (asgn r) (seeds 5669) :=
  moveClause r 5669 (sparseMask 0x1501ea022502a7040b0dba0dbc0dbe) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq519 r) rfl
  let h2 := neg h (eq12 r) rfl
  let h3 := pos h (eq246 r) rfl
  let h4 := neg h (eq341 r) rfl
  let h5 := pos h (eq1758 r) rfl
  let h6 := pos h (eq1759 r) rfl
  let h7 := pos h (eq1760 r) rfl
  by
    refine h3 (r.q.shortcut 1 3 7 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed5679 (r : Model) : Yes (asgn r) (seeds 5679) :=
  moveClause r 5679 (sparseMask 0x1b01f0022502bd04110dc00dc2) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq522 r) rfl
  let h2 := neg h (eq15 r) rfl
  let h3 := pos h (eq249 r) rfl
  let h4 := neg h (eq352 r) rfl
  let h5 := pos h (eq1761 r) rfl
  let h6 := pos h (eq1762 r) rfl
  by
    refine h3 (r.q.shortcut 1 3 8 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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

theorem seed5686 (r : Model) : Yes (asgn r) (seeds 5686) :=
  moveClause r 5686 (sparseMask 0x2101f6022502d104170dc4) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq525 r) rfl
  let h2 := neg h (eq18 r) rfl
  let h3 := pos h (eq252 r) rfl
  let h4 := neg h (eq362 r) rfl
  let h5 := pos h (eq1763 r) rfl
  by
    refine h3 (r.q.shortcut 1 3 9 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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

theorem seed5690 (r : Model) : Yes (asgn r) (seeds 5690) :=
  moveClause r 5690 (sparseMask 0x2701fc022502e1041d) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq528 r) rfl
  let h2 := neg h (eq21 r) rfl
  let h3 := pos h (eq255 r) rfl
  let h4 := neg h (eq370 r) rfl
  by
    refine h3 (r.q.shortcut 1 3 10 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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

theorem seed5704 (r : Model) : Yes (asgn r) (seeds 5704) :=
  moveClause r 5704 (sparseMask 0x3000600e301db02470dc60dc80dca0dcc0dce0dd0) (by decide +kernel) fun h =>
  let h0 := neg h (eq293 r) rfl
  let h1 := neg h (eq115 r) rfl
  let h2 := neg h (eq3 r) rfl
  let h3 := pos h (eq4 r) rfl
  let h4 := neg h (eq239 r) rfl
  let h5 := pos h (eq1764 r) rfl
  let h6 := pos h (eq1765 r) rfl
  let h7 := pos h (eq1766 r) rfl
  let h8 := pos h (eq1767 r) rfl
  let h9 := pos h (eq1768 r) rfl
  let h10 := pos h (eq1769 r) rfl
  by
    refine h3 (r.q.shortcut 1 4 0 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h10 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed5725 (r : Model) : Yes (asgn r) (seeds 5725) :=
  moveClause r 5725 (sparseMask 0x20402050215024703590dd20dd40dd60dd80dda0ddc) (by decide +kernel) fun h =>
  let h0 := neg h (eq293 r) rfl
  let h1 := neg h (eq430 r) rfl
  let h2 := neg h (eq260 r) rfl
  let h3 := pos h (eq259 r) rfl
  let h4 := neg h (eq268 r) rfl
  let h5 := pos h (eq1770 r) rfl
  let h6 := pos h (eq1771 r) rfl
  let h7 := pos h (eq1772 r) rfl
  let h8 := pos h (eq1773 r) rfl
  let h9 := pos h (eq1774 r) rfl
  let h10 := pos h (eq1775 r) rfl
  by
    refine h3 (r.q.shortcut 1 4 2 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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

theorem seed5746 (r : Model) : Yes (asgn r) (seeds 5746) :=
  moveClause r 5746 (sparseMask 0x22602270237024704610dde0de00de20de40de60de8) (by decide +kernel) fun h =>
  let h0 := neg h (eq293 r) rfl
  let h1 := neg h (eq562 r) rfl
  let h2 := neg h (eq277 r) rfl
  let h3 := pos h (eq276 r) rfl
  let h4 := neg h (eq285 r) rfl
  let h5 := pos h (eq1776 r) rfl
  let h6 := pos h (eq1777 r) rfl
  let h7 := pos h (eq1778 r) rfl
  let h8 := pos h (eq1779 r) rfl
  let h9 := pos h (eq1780 r) rfl
  let h10 := pos h (eq1781 r) rfl
  by
    refine h3 (r.q.shortcut 1 4 3 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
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

end ElevenFiveSAT
