import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed11686 (r : Model) : Yes (asgn r) (seeds 11686) :=
  moveClause r 11686 (sparseMask 0x14f02f703bf078408db1ca41ca61ca8) (by decide +kernel) fun h =>
  let h0 := neg h (eq481 r) rfl
  let h1 := neg h (eq381 r) rfl
  let h2 := neg h (eq169 r) rfl
  let h3 := pos h (eq963 r) rfl
  let h4 := neg h (eq1135 r) rfl
  let h5 := pos h (eq3837 r) rfl
  let h6 := pos h (eq3838 r) rfl
  let h7 := pos h (eq3839 r) rfl
  by
    refine h3 (r.q.shortcut 8 2 6 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact (h4).2 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11692 (r : Model) : Yes (asgn r) (seeds 11692) :=
  moveClause r 11692 (sparseMask 0x17502fd03bf084008e91caa1cac) (by decide +kernel) fun h =>
  let h0 := neg h (eq481 r) rfl
  let h1 := neg h (eq384 r) rfl
  let h2 := neg h (eq188 r) rfl
  let h3 := pos h (eq1057 r) rfl
  let h4 := neg h (eq1142 r) rfl
  let h5 := pos h (eq3840 r) rfl
  let h6 := pos h (eq3841 r) rfl
  by
    refine h3 (r.q.shortcut 8 2 7 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact (h4).2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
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
      · exact r.q.gir 8 eb
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11699 (r : Model) : Yes (asgn r) (seeds 11699) :=
  moveClause r 11699 (sparseMask 0x199030903bf087208f41cae) (by decide +kernel) fun h =>
  let h0 := neg h (eq481 r) rfl
  let h1 := neg h (eq390 r) rfl
  let h2 := neg h (eq206 r) rfl
  let h3 := pos h (eq1082 r) rfl
  let h4 := pos h (eq1147 r) rfl
  let h5 := pos h (eq3842 r) rfl
  by
    refine h3 (r.q.shortcut 8 2 9 h0 h1 h2 ?_ ?_)
    · intro z hz eb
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
      · exact r.q.gir 9 eb
      · exact h4 ⟨hz,(swap r _ _ eb)⟩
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

theorem seed11703 (r : Model) : Yes (asgn r) (seeds 11703) :=
  moveClause r 11703 (sparseMask 0x19d030f03bf087808fa) (by decide +kernel) fun h =>
  let h0 := neg h (eq481 r) rfl
  let h1 := neg h (eq393 r) rfl
  let h2 := neg h (eq208 r) rfl
  let h3 := pos h (eq1085 r) rfl
  let h4 := pos h (eq1150 r) rfl
  by
    refine h3 (r.q.shortcut 8 2 10 h0 h1 h2 ?_ ?_)
    · intro z hz eb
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
      · exact h4 ⟨hz,eb⟩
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

theorem seed11716 (r : Model) : Yes (asgn r) (seeds 11716) :=
  moveClause r 11716 (sparseMask 0x4d00a9019204c708631cb01cb21cb41cb61cb8) (by decide +kernel) fun h =>
  let h0 := neg h (eq613 r) rfl
  let h1 := neg h (eq86 r) rfl
  let h2 := neg h (eq40 r) rfl
  let h3 := pos h (eq202 r) rfl
  let h4 := neg h (eq1075 r) rfl
  let h5 := pos h (eq3843 r) rfl
  let h6 := pos h (eq3844 r) rfl
  let h7 := pos h (eq3845 r) rfl
  let h8 := pos h (eq3846 r) rfl
  let h9 := pos h (eq3847 r) rfl
  by
    refine h3 (r.q.shortcut 8 3 0 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact (h4).2 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11733 (r : Model) : Yes (asgn r) (seeds 11733) :=
  moveClause r 11733 (sparseMask 0x1b022902b204c708831cba1cbc1cbe1cc01cc2) (by decide +kernel) fun h =>
  let h0 := neg h (eq613 r) rfl
  let h1 := neg h (eq278 r) rfl
  let h2 := neg h (eq15 r) rfl
  let h3 := pos h (eq346 r) rfl
  let h4 := neg h (eq1091 r) rfl
  let h5 := pos h (eq3848 r) rfl
  let h6 := pos h (eq3849 r) rfl
  let h7 := pos h (eq3850 r) rfl
  let h8 := pos h (eq3851 r) rfl
  let h9 := pos h (eq3852 r) rfl
  by
    refine h3 (r.q.shortcut 8 3 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact (h4).2 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11750 (r : Model) : Yes (asgn r) (seeds 11750) :=
  moveClause r 11750 (sparseMask 0x7d033703c004c708951cc41cc61cc81cca1ccc) (by decide +kernel) fun h =>
  let h0 := neg h (eq613 r) rfl
  let h1 := neg h (eq413 r) rfl
  let h2 := neg h (eq64 r) rfl
  let h3 := pos h (eq481 r) rfl
  let h4 := neg h (eq1100 r) rfl
  let h5 := pos h (eq3853 r) rfl
  let h6 := pos h (eq3854 r) rfl
  let h7 := pos h (eq3855 r) rfl
  let h8 := pos h (eq3856 r) rfl
  let h9 := pos h (eq3857 r) rfl
  by
    refine h3 (r.q.shortcut 8 3 2 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact (h4).2 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11768 (r : Model) : Yes (asgn r) (seeds 11768) :=
  moveClause r 11768 (sparseMask 0xf1045d04c705ca08b91cce1cd01cd21cd41cd6) (by decide +kernel) fun h =>
  let h0 := neg h (eq613 r) rfl
  let h1 := neg h (eq560 r) rfl
  let h2 := neg h (eq122 r) rfl
  let h3 := pos h (eq742 r) rfl
  let h4 := neg h (eq1118 r) rfl
  let h5 := pos h (eq3858 r) rfl
  let h6 := pos h (eq3859 r) rfl
  let h7 := pos h (eq3860 r) rfl
  let h8 := pos h (eq3861 r) rfl
  let h9 := pos h (eq3862 r) rfl
  by
    refine h3 (r.q.shortcut 8 3 4 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact (h4).2 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11783 (r : Model) : Yes (asgn r) (seeds 11783) :=
  moveClause r 11783 (sparseMask 0x12303ff04c706b208cb1cd81cda1cdc1cde) (by decide +kernel) fun h =>
  let h0 := neg h (eq613 r) rfl
  let h1 := neg h (eq513 r) rfl
  let h2 := neg h (eq147 r) rfl
  let h3 := pos h (eq858 r) rfl
  let h4 := neg h (eq1127 r) rfl
  let h5 := pos h (eq3863 r) rfl
  let h6 := pos h (eq3864 r) rfl
  let h7 := pos h (eq3865 r) rfl
  let h8 := pos h (eq3866 r) rfl
  by
    refine h3 (r.q.shortcut 8 3 5 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact (h4).2 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11794 (r : Model) : Yes (asgn r) (seeds 11794) :=
  moveClause r 11794 (sparseMask 0x14f040504c7078408db1ce01ce21ce4) (by decide +kernel) fun h =>
  let h0 := neg h (eq613 r) rfl
  let h1 := neg h (eq516 r) rfl
  let h2 := neg h (eq169 r) rfl
  let h3 := pos h (eq963 r) rfl
  let h4 := neg h (eq1135 r) rfl
  let h5 := pos h (eq3867 r) rfl
  let h6 := pos h (eq3868 r) rfl
  let h7 := pos h (eq3869 r) rfl
  by
    refine h3 (r.q.shortcut 8 3 6 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact (h4).2 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11804 (r : Model) : Yes (asgn r) (seeds 11804) :=
  moveClause r 11804 (sparseMask 0x175040b04c7084008e91ce61ce8) (by decide +kernel) fun h =>
  let h0 := neg h (eq613 r) rfl
  let h1 := neg h (eq519 r) rfl
  let h2 := neg h (eq188 r) rfl
  let h3 := pos h (eq1057 r) rfl
  let h4 := neg h (eq1142 r) rfl
  let h5 := pos h (eq3870 r) rfl
  let h6 := pos h (eq3871 r) rfl
  by
    refine h3 (r.q.shortcut 8 3 7 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact (h4).2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).1 ⟨(swap r _ _ eb),hz⟩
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
      · exact r.q.gir 8 eb
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11812 (r : Model) : Yes (asgn r) (seeds 11812) :=
  moveClause r 11812 (sparseMask 0x199041704c7087208f41cea) (by decide +kernel) fun h =>
  let h0 := neg h (eq613 r) rfl
  let h1 := neg h (eq525 r) rfl
  let h2 := neg h (eq206 r) rfl
  let h3 := pos h (eq1082 r) rfl
  let h4 := pos h (eq1147 r) rfl
  let h5 := pos h (eq3872 r) rfl
  by
    refine h3 (r.q.shortcut 8 3 9 h0 h1 h2 ?_ ?_)
    · intro z hz eb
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
      · exact r.q.gir 9 eb
      · exact h4 ⟨hz,(swap r _ _ eb)⟩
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

theorem seed11817 (r : Model) : Yes (asgn r) (seeds 11817) :=
  moveClause r 11817 (sparseMask 0x19d041d04c7087808fa) (by decide +kernel) fun h =>
  let h0 := neg h (eq613 r) rfl
  let h1 := neg h (eq528 r) rfl
  let h2 := neg h (eq208 r) rfl
  let h3 := pos h (eq1085 r) rfl
  let h4 := pos h (eq1150 r) rfl
  by
    refine h3 (r.q.shortcut 8 3 10 h0 h1 h2 ?_ ?_)
    · intro z hz eb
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
      · exact h4 ⟨hz,eb⟩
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

theorem seed11830 (r : Model) : Yes (asgn r) (seeds 11830) :=
  moveClause r 11830 (sparseMask 0x4d00e3019205c908631cec1cee1cf01cf21cf4) (by decide +kernel) fun h =>
  let h0 := neg h (eq742 r) rfl
  let h1 := neg h (eq115 r) rfl
  let h2 := neg h (eq40 r) rfl
  let h3 := pos h (eq202 r) rfl
  let h4 := neg h (eq1075 r) rfl
  let h5 := pos h (eq3873 r) rfl
  let h6 := pos h (eq3874 r) rfl
  let h7 := pos h (eq3875 r) rfl
  let h8 := pos h (eq3876 r) rfl
  let h9 := pos h (eq3877 r) rfl
  by
    refine h3 (r.q.shortcut 8 4 0 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact (h4).2 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

end ElevenFiveSAT
