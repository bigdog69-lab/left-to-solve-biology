import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed12160 (r : Model) : Yes (asgn r) (seeds 12160) :=
  moveClause r 12160 (sparseMask 0x19d07c5083f087808fa) (by decide +kernel) fun h =>
  let h0 := neg h (eq1057 r) rfl
  let h1 := neg h (eq996 r) rfl
  let h2 := neg h (eq208 r) rfl
  let h3 := pos h (eq1085 r) rfl
  let h4 := pos h (eq1150 r) rfl
  by
    refine h3 (r.q.shortcut 8 7 10 h0 h1 h2 ?_ ?_)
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

theorem seed12167 (r : Model) : Yes (asgn r) (seeds 12167) :=
  moveClause r 12167 (sparseMask 0x4d0192019c01ad086308711dbc1dbe1dc01dc2) (by decide +kernel) fun h =>
  let h0 := neg h (eq1082 r) rfl
  let h1 := neg h (eq216 r) rfl
  let h2 := neg h (eq40 r) rfl
  let h3 := pos h (eq202 r) rfl
  let h4 := neg h (eq1075 r) rfl
  let h5 := pos h (eq3981 r) rfl
  let h6 := pos h (eq3982 r) rfl
  let h7 := pos h (eq3983 r) rfl
  let h8 := pos h (eq207 r) rfl
  let h9 := pos h (eq3984 r) rfl
  by
    refine h3 (r.q.shortcut 8 9 0 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12175 (r : Model) : Yes (asgn r) (seeds 12175) :=
  moveClause r 12175 (sparseMask 0x7d03c003c803d3087108951dc41dc61dc81dca) (by decide +kernel) fun h =>
  let h0 := neg h (eq1082 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq64 r) rfl
  let h3 := pos h (eq481 r) rfl
  let h4 := neg h (eq1100 r) rfl
  let h5 := pos h (eq3989 r) rfl
  let h6 := pos h (eq3990 r) rfl
  let h7 := pos h (eq3991 r) rfl
  let h8 := pos h (eq485 r) rfl
  let h9 := pos h (eq3992 r) rfl
  by
    refine h3 (r.q.shortcut 8 9 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12186 (r : Model) : Yes (asgn r) (seeds 12186) :=
  moveClause r 12186 (sparseMask 0xb704c804d004db087108a71dcc1dce1dd01dd2) (by decide +kernel) fun h =>
  let h0 := neg h (eq1082 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq93 r) rfl
  let h3 := pos h (eq613 r) rfl
  let h4 := neg h (eq1109 r) rfl
  let h5 := pos h (eq3993 r) rfl
  let h6 := pos h (eq3994 r) rfl
  let h7 := pos h (eq3995 r) rfl
  let h8 := pos h (eq617 r) rfl
  let h9 := pos h (eq3996 r) rfl
  by
    refine h3 (r.q.shortcut 8 9 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12197 (r : Model) : Yes (asgn r) (seeds 12197) :=
  moveClause r 12197 (sparseMask 0xf105ca05d205dd087108b91dd41dd61dd81dda) (by decide +kernel) fun h =>
  let h0 := neg h (eq1082 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq122 r) rfl
  let h3 := pos h (eq742 r) rfl
  let h4 := neg h (eq1118 r) rfl
  let h5 := pos h (eq3997 r) rfl
  let h6 := pos h (eq3998 r) rfl
  let h7 := pos h (eq3999 r) rfl
  let h8 := pos h (eq746 r) rfl
  let h9 := pos h (eq4000 r) rfl
  by
    refine h3 (r.q.shortcut 8 9 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12203 (r : Model) : Yes (asgn r) (seeds 12203) :=
  moveClause r 12203 (sparseMask 0x14f078407880793087108db1ddc1dde) (by decide +kernel) fun h =>
  let h0 := neg h (eq1082 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq169 r) rfl
  let h3 := pos h (eq963 r) rfl
  let h4 := neg h (eq1135 r) rfl
  let h5 := pos h (eq4004 r) rfl
  let h6 := pos h (eq965 r) rfl
  let h7 := pos h (eq4005 r) rfl
  by
    refine h3 (r.q.shortcut 8 9 6 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h6 ⟨hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12206 (r : Model) : Yes (asgn r) (seeds 12206) :=
  moveClause r 12206 (sparseMask 0x17508400842084d087108e91de0) (by decide +kernel) fun h =>
  let h0 := neg h (eq1082 r) rfl
  let h1 := neg h (eq1064 r) rfl
  let h2 := neg h (eq188 r) rfl
  let h3 := pos h (eq1057 r) rfl
  let h4 := neg h (eq1142 r) rfl
  let h5 := pos h (eq1058 r) rfl
  let h6 := pos h (eq4006 r) rfl
  by
    refine h3 (r.q.shortcut 8 9 7 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12209 (r : Model) : Yes (asgn r) (seeds 12209) :=
  moveClause r 12209 (sparseMask 0x19d0871087808fa090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1082 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq208 r) rfl
  let h3 := pos h (eq1085 r) rfl
  let h4 := pos h (eq1150 r) rfl
  by
    refine h3 (r.q.shortcut 8 9 10 h0 h1 h2 ?_ ?_)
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

theorem seed12217 (r : Model) : Yes (asgn r) (seeds 12217) :=
  moveClause r 12217 (sparseMask 0x1b02b202bc02d5087708831de21de41de61de8) (by decide +kernel) fun h =>
  let h0 := neg h (eq1085 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq15 r) rfl
  let h3 := pos h (eq346 r) rfl
  let h4 := neg h (eq1091 r) rfl
  let h5 := pos h (eq4011 r) rfl
  let h6 := pos h (eq4012 r) rfl
  let h7 := pos h (eq4013 r) rfl
  let h8 := pos h (eq4014 r) rfl
  let h9 := pos h (eq351 r) rfl
  by
    refine h3 (r.q.shortcut 8 10 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩

theorem seed12226 (r : Model) : Yes (asgn r) (seeds 12226) :=
  moveClause r 12226 (sparseMask 0x7d03c003ca03e3087708951dea1dec1dee1df0) (by decide +kernel) fun h =>
  let h0 := neg h (eq1085 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq64 r) rfl
  let h3 := pos h (eq481 r) rfl
  let h4 := neg h (eq1100 r) rfl
  let h5 := pos h (eq4015 r) rfl
  let h6 := pos h (eq4016 r) rfl
  let h7 := pos h (eq4017 r) rfl
  let h8 := pos h (eq4018 r) rfl
  let h9 := pos h (eq486 r) rfl
  by
    refine h3 (r.q.shortcut 8 10 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩

theorem seed12234 (r : Model) : Yes (asgn r) (seeds 12234) :=
  moveClause r 12234 (sparseMask 0xb704c804d204eb087708a71df21df41df61df8) (by decide +kernel) fun h =>
  let h0 := neg h (eq1085 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq93 r) rfl
  let h3 := pos h (eq613 r) rfl
  let h4 := neg h (eq1109 r) rfl
  let h5 := pos h (eq4019 r) rfl
  let h6 := pos h (eq4020 r) rfl
  let h7 := pos h (eq4021 r) rfl
  let h8 := pos h (eq4022 r) rfl
  let h9 := pos h (eq618 r) rfl
  by
    refine h3 (r.q.shortcut 8 10 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩

theorem seed12246 (r : Model) : Yes (asgn r) (seeds 12246) :=
  moveClause r 12246 (sparseMask 0xf105ca05d405ed087708b91dfa1dfc1dfe1e00) (by decide +kernel) fun h =>
  let h0 := neg h (eq1085 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq122 r) rfl
  let h3 := pos h (eq742 r) rfl
  let h4 := neg h (eq1118 r) rfl
  let h5 := pos h (eq4023 r) rfl
  let h6 := pos h (eq4024 r) rfl
  let h7 := pos h (eq4025 r) rfl
  let h8 := pos h (eq4026 r) rfl
  let h9 := pos h (eq747 r) rfl
  by
    refine h3 (r.q.shortcut 8 10 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩

theorem seed12252 (r : Model) : Yes (asgn r) (seeds 12252) :=
  moveClause r 12252 (sparseMask 0x12306b206ba06d1087708cb1e021e041e06) (by decide +kernel) fun h =>
  let h0 := neg h (eq1085 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq147 r) rfl
  let h3 := pos h (eq858 r) rfl
  let h4 := neg h (eq1127 r) rfl
  let h5 := pos h (eq4027 r) rfl
  let h6 := pos h (eq4028 r) rfl
  let h7 := pos h (eq4029 r) rfl
  let h8 := pos h (eq862 r) rfl
  by
    refine h3 (r.q.shortcut 8 10 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨hz,eb⟩

theorem seed12257 (r : Model) : Yes (asgn r) (seeds 12257) :=
  moveClause r 12257 (sparseMask 0x14f0784078a079f087708db1e081e0a) (by decide +kernel) fun h =>
  let h0 := neg h (eq1085 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq169 r) rfl
  let h3 := pos h (eq963 r) rfl
  let h4 := neg h (eq1135 r) rfl
  let h5 := pos h (eq4030 r) rfl
  let h6 := pos h (eq4031 r) rfl
  let h7 := pos h (eq966 r) rfl
  by
    refine h3 (r.q.shortcut 8 10 6 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨hz,eb⟩

theorem seed12261 (r : Model) : Yes (asgn r) (seeds 12261) :=
  moveClause r 12261 (sparseMask 0x175084008440857087708e91e0c) (by decide +kernel) fun h =>
  let h0 := neg h (eq1085 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq188 r) rfl
  let h3 := pos h (eq1057 r) rfl
  let h4 := neg h (eq1142 r) rfl
  let h5 := pos h (eq4032 r) rfl
  let h6 := pos h (eq1059 r) rfl
  by
    refine h3 (r.q.shortcut 8 10 7 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨hz,eb⟩

theorem seed12264 (r : Model) : Yes (asgn r) (seeds 12264) :=
  moveClause r 12264 (sparseMask 0x1990872087708f4096c096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1085 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq206 r) rfl
  let h3 := pos h (eq1082 r) rfl
  let h4 := pos h (eq1147 r) rfl
  let h5 := pos h (eq1207 r) rfl
  by
    refine h3 (r.q.shortcut 8 10 9 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨eb,hz⟩

theorem seed12281 (r : Model) : Yes (asgn r) (seeds 12281) :=
  moveClause r 12281 (sparseMask 0x6b008101ad03d409241e0e1e101e121e141e16) (by decide +kernel) fun h =>
  let h0 := neg h (eq216 r) rfl
  let h1 := neg h (eq55 r) rfl
  let h2 := neg h (eq66 r) rfl
  let h3 := pos h (eq491 r) rfl
  let h4 := pos h (eq1171 r) rfl
  let h5 := pos h (eq4038 r) rfl
  let h6 := pos h (eq4039 r) rfl
  let h7 := pos h (eq4040 r) rfl
  let h8 := pos h (eq4041 r) rfl
  let h9 := pos h (eq4042 r) rfl
  by
    refine h3 (r.q.shortcut 9 0 2 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact h4 ⟨(swap r _ _ eb),hz⟩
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
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12297 (r : Model) : Yes (asgn r) (seeds 12297) :=
  moveClause r 12297 (sparseMask 0xa500bb01ad04dc09321e181e1a1e1c1e1e1e20) (by decide +kernel) fun h =>
  let h0 := neg h (eq216 r) rfl
  let h1 := neg h (eq84 r) rfl
  let h2 := neg h (eq95 r) rfl
  let h3 := pos h (eq623 r) rfl
  let h4 := pos h (eq1178 r) rfl
  let h5 := pos h (eq4043 r) rfl
  let h6 := pos h (eq4044 r) rfl
  let h7 := pos h (eq4045 r) rfl
  let h8 := pos h (eq4046 r) rfl
  let h9 := pos h (eq4047 r) rfl
  by
    refine h3 (r.q.shortcut 9 0 3 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact h4 ⟨(swap r _ _ eb),hz⟩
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
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12314 (r : Model) : Yes (asgn r) (seeds 12314) :=
  moveClause r 12314 (sparseMask 0xdf00f501ad05de09401e221e241e261e281e2a) (by decide +kernel) fun h =>
  let h0 := neg h (eq216 r) rfl
  let h1 := neg h (eq113 r) rfl
  let h2 := neg h (eq124 r) rfl
  let h3 := pos h (eq752 r) rfl
  let h4 := pos h (eq1185 r) rfl
  let h5 := pos h (eq4048 r) rfl
  let h6 := pos h (eq4049 r) rfl
  let h7 := pos h (eq4050 r) rfl
  let h8 := pos h (eq4051 r) rfl
  let h9 := pos h (eq4052 r) rfl
  by
    refine h3 (r.q.shortcut 9 0 4 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact h4 ⟨(swap r _ _ eb),hz⟩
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
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

end ElevenFiveSAT
