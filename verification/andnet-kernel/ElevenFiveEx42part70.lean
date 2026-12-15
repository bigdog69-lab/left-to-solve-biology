import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed11204 (r : Model) : Yes (asgn r) (seeds 11204) :=
  moveClause r 11204 (sparseMask 0xed059b05b405b80771080f1b5a1b5c1b5e1b60) (by decide +kernel) fun h =>
  let h0 := neg h (eq954 r) rfl
  let h1 := neg h (eq719 r) rfl
  let h2 := neg h (eq120 r) rfl
  let h3 := pos h (eq731 r) rfl
  let h4 := neg h (eq1033 r) rfl
  let h5 := pos h (eq3665 r) rfl
  let h6 := pos h (eq733 r) rfl
  let h7 := pos h (eq3666 r) rfl
  let h8 := pos h (eq3667 r) rfl
  let h9 := pos h (eq3668 r) rfl
  by
    refine h3 (r.q.shortcut 7 6 4 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact r.q.gir 7 eb
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11215 (r : Model) : Yes (asgn r) (seeds 11215) :=
  moveClause r 11215 (sparseMask 0x11f0687069e06a0077108231b621b641b66) (by decide +kernel) fun h =>
  let h0 := neg h (eq954 r) rfl
  let h1 := neg h (eq837 r) rfl
  let h2 := neg h (eq145 r) rfl
  let h3 := pos h (eq848 r) rfl
  let h4 := neg h (eq1043 r) rfl
  let h5 := pos h (eq849 r) rfl
  let h6 := pos h (eq3669 r) rfl
  let h7 := pos h (eq3670 r) rfl
  let h8 := pos h (eq3671 r) rfl
  by
    refine h3 (r.q.shortcut 7 6 5 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨hz,(swap r _ _ eb)⟩
      · exact r.q.gir 7 eb
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11223 (r : Model) : Yes (asgn r) (seeds 11223) :=
  moveClause r 11223 (sparseMask 0x17506f1077107ba08451b681b6a) (by decide +kernel) fun h =>
  let h0 := neg h (eq954 r) rfl
  let h1 := neg h (eq890 r) rfl
  let h2 := neg h (eq188 r) rfl
  let h3 := pos h (eq990 r) rfl
  let h4 := neg h (eq1060 r) rfl
  let h5 := pos h (eq3672 r) rfl
  let h6 := pos h (eq3673 r) rfl
  by
    refine h3 (r.q.shortcut 7 6 8 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact r.q.gir 8 eb
      · exact (h4).2 ⟨hz,(swap r _ _ eb)⟩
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

theorem seed11228 (r : Model) : Yes (asgn r) (seeds 11228) :=
  moveClause r 11228 (sparseMask 0x17906f7077107c008531b6c) (by decide +kernel) fun h =>
  let h0 := neg h (eq954 r) rfl
  let h1 := neg h (eq893 r) rfl
  let h2 := neg h (eq190 r) rfl
  let h3 := pos h (eq993 r) rfl
  let h4 := neg h (eq1067 r) rfl
  let h5 := pos h (eq3674 r) rfl
  by
    refine h3 (r.q.shortcut 7 6 9 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2 ⟨hz,eb⟩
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

theorem seed11240 (r : Model) : Yes (asgn r) (seeds 11240) :=
  moveClause r 11240 (sparseMask 0x4301700178019107af07b91b6e1b701b721b74) (by decide +kernel) fun h =>
  let h0 := neg h (eq990 r) rfl
  let h1 := neg h (eq202 r) rfl
  let h2 := neg h (eq35 r) rfl
  let h3 := pos h (eq185 r) rfl
  let h4 := neg h (eq985 r) rfl
  let h5 := pos h (eq3675 r) rfl
  let h6 := pos h (eq3676 r) rfl
  let h7 := pos h (eq189 r) rfl
  let h8 := pos h (eq3677 r) rfl
  let h9 := pos h (eq3678 r) rfl
  by
    refine h3 (r.q.shortcut 7 8 0 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 7 eb
      · exact h7 ⟨hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11248 (r : Model) : Yes (asgn r) (seeds 11248) :=
  moveClause r 11248 (sparseMask 0x15029c02a202b107b907d31b761b781b7a1b7c) (by decide +kernel) fun h =>
  let h0 := neg h (eq990 r) rfl
  let h1 := neg h (eq346 r) rfl
  let h2 := neg h (eq12 r) rfl
  let h3 := pos h (eq335 r) rfl
  let h4 := neg h (eq1003 r) rfl
  let h5 := pos h (eq3679 r) rfl
  let h6 := pos h (eq3680 r) rfl
  let h7 := pos h (eq338 r) rfl
  let h8 := pos h (eq3681 r) rfl
  let h9 := pos h (eq3682 r) rfl
  by
    refine h3 (r.q.shortcut 7 8 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 7 eb
      · exact h7 ⟨hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11255 (r : Model) : Yes (asgn r) (seeds 11255) :=
  moveClause r 11255 (sparseMask 0xb304b204b804c707b907fb1b7e1b801b821b84) (by decide +kernel) fun h =>
  let h0 := neg h (eq990 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq91 r) rfl
  let h3 := pos h (eq602 r) rfl
  let h4 := neg h (eq1023 r) rfl
  let h5 := pos h (eq3687 r) rfl
  let h6 := pos h (eq3688 r) rfl
  let h7 := pos h (eq605 r) rfl
  let h8 := pos h (eq3689 r) rfl
  let h9 := pos h (eq3690 r) rfl
  by
    refine h3 (r.q.shortcut 7 8 3 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 7 eb
      · exact h7 ⟨hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11264 (r : Model) : Yes (asgn r) (seeds 11264) :=
  moveClause r 11264 (sparseMask 0xed05b405ba05c907b9080f1b861b881b8a1b8c) (by decide +kernel) fun h =>
  let h0 := neg h (eq990 r) rfl
  let h1 := neg h (eq742 r) rfl
  let h2 := neg h (eq120 r) rfl
  let h3 := pos h (eq731 r) rfl
  let h4 := neg h (eq1033 r) rfl
  let h5 := pos h (eq3691 r) rfl
  let h6 := pos h (eq3692 r) rfl
  let h7 := pos h (eq734 r) rfl
  let h8 := pos h (eq3693 r) rfl
  let h9 := pos h (eq3694 r) rfl
  by
    refine h3 (r.q.shortcut 7 8 4 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 7 eb
      · exact h7 ⟨hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11269 (r : Model) : Yes (asgn r) (seeds 11269) :=
  moveClause r 11269 (sparseMask 0x11f069e06a206b107b908231b8e1b901b92) (by decide +kernel) fun h =>
  let h0 := neg h (eq990 r) rfl
  let h1 := neg h (eq858 r) rfl
  let h2 := neg h (eq145 r) rfl
  let h3 := pos h (eq848 r) rfl
  let h4 := neg h (eq1043 r) rfl
  let h5 := pos h (eq3695 r) rfl
  let h6 := pos h (eq850 r) rfl
  let h7 := pos h (eq3696 r) rfl
  let h8 := pos h (eq3697 r) rfl
  by
    refine h3 (r.q.shortcut 7 8 5 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 7 eb
      · exact h6 ⟨hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11275 (r : Model) : Yes (asgn r) (seeds 11275) :=
  moveClause r 11275 (sparseMask 0x14b07720774078307b908351b941b96) (by decide +kernel) fun h =>
  let h0 := neg h (eq990 r) rfl
  let h1 := neg h (eq963 r) rfl
  let h2 := neg h (eq167 r) rfl
  let h3 := pos h (eq954 r) rfl
  let h4 := neg h (eq1052 r) rfl
  let h5 := pos h (eq955 r) rfl
  let h6 := pos h (eq3698 r) rfl
  let h7 := pos h (eq3699 r) rfl
  by
    refine h3 (r.q.shortcut 7 8 6 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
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
      · exact r.q.gir 7 eb
      · exact h5 ⟨hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11280 (r : Model) : Yes (asgn r) (seeds 11280) :=
  moveClause r 11280 (sparseMask 0x17907b907c0085308711b98) (by decide +kernel) fun h =>
  let h0 := neg h (eq990 r) rfl
  let h1 := neg h (eq1082 r) rfl
  let h2 := neg h (eq190 r) rfl
  let h3 := pos h (eq993 r) rfl
  let h4 := neg h (eq1067 r) rfl
  let h5 := pos h (eq3700 r) rfl
  by
    refine h3 (r.q.shortcut 7 8 9 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2 ⟨hz,eb⟩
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

theorem seed11283 (r : Model) : Yes (asgn r) (seeds 11283) :=
  moveClause r 11283 (sparseMask 0x17d07b907c6085d0877) (by decide +kernel) fun h =>
  let h0 := neg h (eq990 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq192 r) rfl
  let h3 := pos h (eq996 r) rfl
  let h4 := neg h (eq1072 r) rfl
  by
    refine h3 (r.q.shortcut 7 8 10 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2 ⟨hz,eb⟩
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

theorem seed11293 (r : Model) : Yes (asgn r) (seeds 11293) :=
  moveClause r 11293 (sparseMask 0x430170017c01ad07af07bf1b9a1b9c1b9e1ba0) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := neg h (eq216 r) rfl
  let h2 := neg h (eq35 r) rfl
  let h3 := pos h (eq185 r) rfl
  let h4 := neg h (eq985 r) rfl
  let h5 := pos h (eq3701 r) rfl
  let h6 := pos h (eq3702 r) rfl
  let h7 := pos h (eq3703 r) rfl
  let h8 := pos h (eq191 r) rfl
  let h9 := pos h (eq3704 r) rfl
  by
    refine h3 (r.q.shortcut 7 9 0 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 7 eb
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11299 (r : Model) : Yes (asgn r) (seeds 11299) :=
  moveClause r 11299 (sparseMask 0x15029c02a402c507bf07d31ba21ba41ba61ba8) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq12 r) rfl
  let h3 := pos h (eq335 r) rfl
  let h4 := neg h (eq1003 r) rfl
  let h5 := pos h (eq3705 r) rfl
  let h6 := pos h (eq3706 r) rfl
  let h7 := pos h (eq3707 r) rfl
  let h8 := pos h (eq339 r) rfl
  let h9 := pos h (eq3708 r) rfl
  by
    refine h3 (r.q.shortcut 7 9 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 7 eb
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11307 (r : Model) : Yes (asgn r) (seeds 11307) :=
  moveClause r 11307 (sparseMask 0x7903aa03b203d307bf07e71baa1bac1bae1bb0) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq62 r) rfl
  let h3 := pos h (eq470 r) rfl
  let h4 := neg h (eq1013 r) rfl
  let h5 := pos h (eq3709 r) rfl
  let h6 := pos h (eq3710 r) rfl
  let h7 := pos h (eq3711 r) rfl
  let h8 := pos h (eq474 r) rfl
  let h9 := pos h (eq3712 r) rfl
  by
    refine h3 (r.q.shortcut 7 9 2 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 7 eb
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11318 (r : Model) : Yes (asgn r) (seeds 11318) :=
  moveClause r 11318 (sparseMask 0xb304b204ba04db07bf07fb1bb21bb41bb61bb8) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq91 r) rfl
  let h3 := pos h (eq602 r) rfl
  let h4 := neg h (eq1023 r) rfl
  let h5 := pos h (eq3713 r) rfl
  let h6 := pos h (eq3714 r) rfl
  let h7 := pos h (eq3715 r) rfl
  let h8 := pos h (eq606 r) rfl
  let h9 := pos h (eq3716 r) rfl
  by
    refine h3 (r.q.shortcut 7 9 3 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 7 eb
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11330 (r : Model) : Yes (asgn r) (seeds 11330) :=
  moveClause r 11330 (sparseMask 0xed05b405bc05dd07bf080f1bba1bbc1bbe1bc0) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq120 r) rfl
  let h3 := pos h (eq731 r) rfl
  let h4 := neg h (eq1033 r) rfl
  let h5 := pos h (eq3717 r) rfl
  let h6 := pos h (eq3718 r) rfl
  let h7 := pos h (eq3719 r) rfl
  let h8 := pos h (eq735 r) rfl
  let h9 := pos h (eq3720 r) rfl
  by
    refine h3 (r.q.shortcut 7 9 4 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 7 eb
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11336 (r : Model) : Yes (asgn r) (seeds 11336) :=
  moveClause r 11336 (sparseMask 0x14b07720776079307bf08351bc21bc4) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq167 r) rfl
  let h3 := pos h (eq954 r) rfl
  let h4 := neg h (eq1052 r) rfl
  let h5 := pos h (eq3724 r) rfl
  let h6 := pos h (eq956 r) rfl
  let h7 := pos h (eq3725 r) rfl
  by
    refine h3 (r.q.shortcut 7 9 6 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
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
      · exact r.q.gir 7 eb
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11340 (r : Model) : Yes (asgn r) (seeds 11340) :=
  moveClause r 11340 (sparseMask 0x17507ba07bf084508e608f11bc6) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq188 r) rfl
  let h3 := pos h (eq990 r) rfl
  let h4 := neg h (eq1060 r) rfl
  let h5 := pos h (eq1140 r) rfl
  let h6 := pos h (eq3726 r) rfl
  by
    refine h3 (r.q.shortcut 7 9 8 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact r.q.gir 8 eb
      · exact (h4).2 ⟨hz,(swap r _ _ eb)⟩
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

theorem seed11343 (r : Model) : Yes (asgn r) (seeds 11343) :=
  moveClause r 11343 (sparseMask 0x17d07bf07c6085d090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq192 r) rfl
  let h3 := pos h (eq996 r) rfl
  let h4 := neg h (eq1072 r) rfl
  by
    refine h3 (r.q.shortcut 7 9 10 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2 ⟨hz,eb⟩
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

theorem seed11349 (r : Model) : Yes (asgn r) (seeds 11349) :=
  moveClause r 11349 (sparseMask 0x430170018001c107af07c51bc81bca1bcc1bce) (by decide +kernel) fun h =>
  let h0 := neg h (eq996 r) rfl
  let h1 := neg h (eq226 r) rfl
  let h2 := neg h (eq35 r) rfl
  let h3 := pos h (eq185 r) rfl
  let h4 := neg h (eq985 r) rfl
  let h5 := pos h (eq3727 r) rfl
  let h6 := pos h (eq3728 r) rfl
  let h7 := pos h (eq3729 r) rfl
  let h8 := pos h (eq3730 r) rfl
  let h9 := pos h (eq193 r) rfl
  by
    refine h3 (r.q.shortcut 7 10 0 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 7 eb
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩

theorem seed11355 (r : Model) : Yes (asgn r) (seeds 11355) :=
  moveClause r 11355 (sparseMask 0x15029c02a602d507c507d31bd01bd21bd41bd6) (by decide +kernel) fun h =>
  let h0 := neg h (eq996 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq12 r) rfl
  let h3 := pos h (eq335 r) rfl
  let h4 := neg h (eq1003 r) rfl
  let h5 := pos h (eq3731 r) rfl
  let h6 := pos h (eq3732 r) rfl
  let h7 := pos h (eq3733 r) rfl
  let h8 := pos h (eq3734 r) rfl
  let h9 := pos h (eq340 r) rfl
  by
    refine h3 (r.q.shortcut 7 10 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 7 eb
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩

end ElevenFiveSAT
