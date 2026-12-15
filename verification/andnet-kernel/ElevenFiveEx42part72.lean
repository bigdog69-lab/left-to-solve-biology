import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed11524 (r : Model) : Yes (asgn r) (seeds 11524) :=
  moveClause r 11524 (sparseMask 0x7d020302b103c008951c421c441c461c481c4a) (by decide +kernel) fun h =>
  let h0 := neg h (eq346 r) rfl
  let h1 := neg h (eq259 r) rfl
  let h2 := neg h (eq64 r) rfl
  let h3 := pos h (eq481 r) rfl
  let h4 := neg h (eq1100 r) rfl
  let h5 := pos h (eq3788 r) rfl
  let h6 := pos h (eq3789 r) rfl
  let h7 := pos h (eq3790 r) rfl
  let h8 := pos h (eq3791 r) rfl
  let h9 := pos h (eq3792 r) rfl
  by
    refine h3 (r.q.shortcut 8 1 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed11542 (r : Model) : Yes (asgn r) (seeds 11542) :=
  moveClause r 11542 (sparseMask 0xb7022502b104c808a71c4c1c4e1c501c521c54) (by decide +kernel) fun h =>
  let h0 := neg h (eq346 r) rfl
  let h1 := neg h (eq276 r) rfl
  let h2 := neg h (eq93 r) rfl
  let h3 := pos h (eq613 r) rfl
  let h4 := neg h (eq1109 r) rfl
  let h5 := pos h (eq3793 r) rfl
  let h6 := pos h (eq3794 r) rfl
  let h7 := pos h (eq3795 r) rfl
  let h8 := pos h (eq3796 r) rfl
  let h9 := pos h (eq3797 r) rfl
  by
    refine h3 (r.q.shortcut 8 1 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11559 (r : Model) : Yes (asgn r) (seeds 11559) :=
  moveClause r 11559 (sparseMask 0xf1024702b105ca08b91c561c581c5a1c5c1c5e) (by decide +kernel) fun h =>
  let h0 := neg h (eq346 r) rfl
  let h1 := neg h (eq293 r) rfl
  let h2 := neg h (eq122 r) rfl
  let h3 := pos h (eq742 r) rfl
  let h4 := neg h (eq1118 r) rfl
  let h5 := pos h (eq3798 r) rfl
  let h6 := pos h (eq3799 r) rfl
  let h7 := pos h (eq3800 r) rfl
  let h8 := pos h (eq3801 r) rfl
  let h9 := pos h (eq3802 r) rfl
  by
    refine h3 (r.q.shortcut 8 1 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed11574 (r : Model) : Yes (asgn r) (seeds 11574) :=
  moveClause r 11574 (sparseMask 0x12301dd02b106b208cb1c601c621c641c66) (by decide +kernel) fun h =>
  let h0 := neg h (eq346 r) rfl
  let h1 := neg h (eq240 r) rfl
  let h2 := neg h (eq147 r) rfl
  let h3 := pos h (eq858 r) rfl
  let h4 := neg h (eq1127 r) rfl
  let h5 := pos h (eq3803 r) rfl
  let h6 := pos h (eq3804 r) rfl
  let h7 := pos h (eq3805 r) rfl
  let h8 := pos h (eq3806 r) rfl
  by
    refine h3 (r.q.shortcut 8 1 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed11586 (r : Model) : Yes (asgn r) (seeds 11586) :=
  moveClause r 11586 (sparseMask 0x14f01e302b1078408db1c681c6a1c6c) (by decide +kernel) fun h =>
  let h0 := neg h (eq346 r) rfl
  let h1 := neg h (eq243 r) rfl
  let h2 := neg h (eq169 r) rfl
  let h3 := pos h (eq963 r) rfl
  let h4 := neg h (eq1135 r) rfl
  let h5 := pos h (eq3807 r) rfl
  let h6 := pos h (eq3808 r) rfl
  let h7 := pos h (eq3809 r) rfl
  by
    refine h3 (r.q.shortcut 8 1 6 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed11594 (r : Model) : Yes (asgn r) (seeds 11594) :=
  moveClause r 11594 (sparseMask 0x17501e902b1084008e91c6e1c70) (by decide +kernel) fun h =>
  let h0 := neg h (eq346 r) rfl
  let h1 := neg h (eq246 r) rfl
  let h2 := neg h (eq188 r) rfl
  let h3 := pos h (eq1057 r) rfl
  let h4 := neg h (eq1142 r) rfl
  let h5 := pos h (eq3810 r) rfl
  let h6 := pos h (eq3811 r) rfl
  by
    refine h3 (r.q.shortcut 8 1 7 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed11601 (r : Model) : Yes (asgn r) (seeds 11601) :=
  moveClause r 11601 (sparseMask 0x19901f502b1087208f41c72) (by decide +kernel) fun h =>
  let h0 := neg h (eq346 r) rfl
  let h1 := neg h (eq252 r) rfl
  let h2 := neg h (eq206 r) rfl
  let h3 := pos h (eq1082 r) rfl
  let h4 := pos h (eq1147 r) rfl
  let h5 := pos h (eq3812 r) rfl
  by
    refine h3 (r.q.shortcut 8 1 9 h0 h1 h2 ?_ ?_)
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

theorem seed11605 (r : Model) : Yes (asgn r) (seeds 11605) :=
  moveClause r 11605 (sparseMask 0x19d01fb02b1087808fa) (by decide +kernel) fun h =>
  let h0 := neg h (eq346 r) rfl
  let h1 := neg h (eq255 r) rfl
  let h2 := neg h (eq208 r) rfl
  let h3 := pos h (eq1085 r) rfl
  let h4 := pos h (eq1150 r) rfl
  by
    refine h3 (r.q.shortcut 8 1 10 h0 h1 h2 ?_ ?_)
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

theorem seed11618 (r : Model) : Yes (asgn r) (seeds 11618) :=
  moveClause r 11618 (sparseMask 0x4d006f019203bf08631c741c761c781c7a1c7c) (by decide +kernel) fun h =>
  let h0 := neg h (eq481 r) rfl
  let h1 := neg h (eq57 r) rfl
  let h2 := neg h (eq40 r) rfl
  let h3 := pos h (eq202 r) rfl
  let h4 := neg h (eq1075 r) rfl
  let h5 := pos h (eq3813 r) rfl
  let h6 := pos h (eq3814 r) rfl
  let h7 := pos h (eq3815 r) rfl
  let h8 := pos h (eq3816 r) rfl
  let h9 := pos h (eq3817 r) rfl
  by
    refine h3 (r.q.shortcut 8 2 0 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed11627 (r : Model) : Yes (asgn r) (seeds 11627) :=
  moveClause r 11627 (sparseMask 0x1b020702b203bf08831c7e1c801c821c841c86) (by decide +kernel) fun h =>
  let h0 := neg h (eq481 r) rfl
  let h1 := neg h (eq261 r) rfl
  let h2 := neg h (eq15 r) rfl
  let h3 := pos h (eq346 r) rfl
  let h4 := neg h (eq1091 r) rfl
  let h5 := pos h (eq3818 r) rfl
  let h6 := pos h (eq3819 r) rfl
  let h7 := pos h (eq3820 r) rfl
  let h8 := pos h (eq3821 r) rfl
  let h9 := pos h (eq3822 r) rfl
  by
    refine h3 (r.q.shortcut 8 2 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed11646 (r : Model) : Yes (asgn r) (seeds 11646) :=
  moveClause r 11646 (sparseMask 0xb7033303bf04c808a71c881c8a1c8c1c8e1c90) (by decide +kernel) fun h =>
  let h0 := neg h (eq481 r) rfl
  let h1 := neg h (eq411 r) rfl
  let h2 := neg h (eq93 r) rfl
  let h3 := pos h (eq613 r) rfl
  let h4 := neg h (eq1109 r) rfl
  let h5 := pos h (eq3823 r) rfl
  let h6 := pos h (eq3824 r) rfl
  let h7 := pos h (eq3825 r) rfl
  let h8 := pos h (eq3826 r) rfl
  let h9 := pos h (eq3827 r) rfl
  by
    refine h3 (r.q.shortcut 8 2 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed11662 (r : Model) : Yes (asgn r) (seeds 11662) :=
  moveClause r 11662 (sparseMask 0xf1035503bf05ca08b91c921c941c961c981c9a) (by decide +kernel) fun h =>
  let h0 := neg h (eq481 r) rfl
  let h1 := neg h (eq428 r) rfl
  let h2 := neg h (eq122 r) rfl
  let h3 := pos h (eq742 r) rfl
  let h4 := neg h (eq1118 r) rfl
  let h5 := pos h (eq3828 r) rfl
  let h6 := pos h (eq3829 r) rfl
  let h7 := pos h (eq3830 r) rfl
  let h8 := pos h (eq3831 r) rfl
  let h9 := pos h (eq3832 r) rfl
  by
    refine h3 (r.q.shortcut 8 2 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed11677 (r : Model) : Yes (asgn r) (seeds 11677) :=
  moveClause r 11677 (sparseMask 0x12302f103bf06b208cb1c9c1c9e1ca01ca2) (by decide +kernel) fun h =>
  let h0 := neg h (eq481 r) rfl
  let h1 := neg h (eq378 r) rfl
  let h2 := neg h (eq147 r) rfl
  let h3 := pos h (eq858 r) rfl
  let h4 := neg h (eq1127 r) rfl
  let h5 := pos h (eq3833 r) rfl
  let h6 := pos h (eq3834 r) rfl
  let h7 := pos h (eq3835 r) rfl
  let h8 := pos h (eq3836 r) rfl
  by
    refine h3 (r.q.shortcut 8 2 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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

end ElevenFiveSAT
