import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed12004 (r : Model) : Yes (asgn r) (seeds 12004) :=
  moveClause r 12004 (sparseMask 0x199061906b1087208f41d5a) (by decide +kernel) fun h =>
  let h0 := neg h (eq858 r) rfl
  let h1 := neg h (eq782 r) rfl
  let h2 := neg h (eq206 r) rfl
  let h3 := pos h (eq1082 r) rfl
  let h4 := pos h (eq1147 r) rfl
  let h5 := pos h (eq3928 r) rfl
  by
    refine h3 (r.q.shortcut 8 5 9 h0 h1 h2 ?_ ?_)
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

theorem seed12008 (r : Model) : Yes (asgn r) (seeds 12008) :=
  moveClause r 12008 (sparseMask 0x19d061f06b1087808fa) (by decide +kernel) fun h =>
  let h0 := neg h (eq858 r) rfl
  let h1 := neg h (eq785 r) rfl
  let h2 := neg h (eq208 r) rfl
  let h3 := pos h (eq1085 r) rfl
  let h4 := pos h (eq1150 r) rfl
  by
    refine h3 (r.q.shortcut 8 5 10 h0 h1 h2 ?_ ?_)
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

theorem seed12018 (r : Model) : Yes (asgn r) (seeds 12018) :=
  moveClause r 12018 (sparseMask 0x4d014701920196078308631d5c1d5e1d601d62) (by decide +kernel) fun h =>
  let h0 := neg h (eq963 r) rfl
  let h1 := neg h (eq165 r) rfl
  let h2 := neg h (eq40 r) rfl
  let h3 := pos h (eq202 r) rfl
  let h4 := neg h (eq1075 r) rfl
  let h5 := pos h (eq3929 r) rfl
  let h6 := pos h (eq204 r) rfl
  let h7 := pos h (eq3930 r) rfl
  let h8 := pos h (eq3931 r) rfl
  let h9 := pos h (eq3932 r) rfl
  by
    refine h3 (r.q.shortcut 8 6 0 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12027 (r : Model) : Yes (asgn r) (seeds 12027) :=
  moveClause r 12027 (sparseMask 0x1b028302b202b6078308831d641d661d681d6a) (by decide +kernel) fun h =>
  let h0 := neg h (eq963 r) rfl
  let h1 := neg h (eq323 r) rfl
  let h2 := neg h (eq15 r) rfl
  let h3 := pos h (eq346 r) rfl
  let h4 := neg h (eq1091 r) rfl
  let h5 := pos h (eq3933 r) rfl
  let h6 := pos h (eq348 r) rfl
  let h7 := pos h (eq3934 r) rfl
  let h8 := pos h (eq3935 r) rfl
  let h9 := pos h (eq3936 r) rfl
  by
    refine h3 (r.q.shortcut 8 6 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12039 (r : Model) : Yes (asgn r) (seeds 12039) :=
  moveClause r 12039 (sparseMask 0x7d039103c003c4078308951d6c1d6e1d701d72) (by decide +kernel) fun h =>
  let h0 := neg h (eq963 r) rfl
  let h1 := neg h (eq458 r) rfl
  let h2 := neg h (eq64 r) rfl
  let h3 := pos h (eq481 r) rfl
  let h4 := neg h (eq1100 r) rfl
  let h5 := pos h (eq3937 r) rfl
  let h6 := pos h (eq483 r) rfl
  let h7 := pos h (eq3938 r) rfl
  let h8 := pos h (eq3939 r) rfl
  let h9 := pos h (eq3940 r) rfl
  by
    refine h3 (r.q.shortcut 8 6 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12048 (r : Model) : Yes (asgn r) (seeds 12048) :=
  moveClause r 12048 (sparseMask 0xb7049904c804cc078308a71d741d761d781d7a) (by decide +kernel) fun h =>
  let h0 := neg h (eq963 r) rfl
  let h1 := neg h (eq590 r) rfl
  let h2 := neg h (eq93 r) rfl
  let h3 := pos h (eq613 r) rfl
  let h4 := neg h (eq1109 r) rfl
  let h5 := pos h (eq3941 r) rfl
  let h6 := pos h (eq615 r) rfl
  let h7 := pos h (eq3942 r) rfl
  let h8 := pos h (eq3943 r) rfl
  let h9 := pos h (eq3944 r) rfl
  by
    refine h3 (r.q.shortcut 8 6 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12062 (r : Model) : Yes (asgn r) (seeds 12062) :=
  moveClause r 12062 (sparseMask 0xf1059b05ca05ce078308b91d7c1d7e1d801d82) (by decide +kernel) fun h =>
  let h0 := neg h (eq963 r) rfl
  let h1 := neg h (eq719 r) rfl
  let h2 := neg h (eq122 r) rfl
  let h3 := pos h (eq742 r) rfl
  let h4 := neg h (eq1118 r) rfl
  let h5 := pos h (eq3945 r) rfl
  let h6 := pos h (eq744 r) rfl
  let h7 := pos h (eq3946 r) rfl
  let h8 := pos h (eq3947 r) rfl
  let h9 := pos h (eq3948 r) rfl
  by
    refine h3 (r.q.shortcut 8 6 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12072 (r : Model) : Yes (asgn r) (seeds 12072) :=
  moveClause r 12072 (sparseMask 0x123068706b206b4078308cb1d841d861d88) (by decide +kernel) fun h =>
  let h0 := neg h (eq963 r) rfl
  let h1 := neg h (eq837 r) rfl
  let h2 := neg h (eq147 r) rfl
  let h3 := pos h (eq858 r) rfl
  let h4 := neg h (eq1127 r) rfl
  let h5 := pos h (eq859 r) rfl
  let h6 := pos h (eq3949 r) rfl
  let h7 := pos h (eq3950 r) rfl
  let h8 := pos h (eq3951 r) rfl
  by
    refine h3 (r.q.shortcut 8 6 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12078 (r : Model) : Yes (asgn r) (seeds 12078) :=
  moveClause r 12078 (sparseMask 0x17506eb0783084008e91d8a1d8c) (by decide +kernel) fun h =>
  let h0 := neg h (eq963 r) rfl
  let h1 := neg h (eq887 r) rfl
  let h2 := neg h (eq188 r) rfl
  let h3 := pos h (eq1057 r) rfl
  let h4 := neg h (eq1142 r) rfl
  let h5 := pos h (eq3952 r) rfl
  let h6 := pos h (eq3953 r) rfl
  by
    refine h3 (r.q.shortcut 8 6 7 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12084 (r : Model) : Yes (asgn r) (seeds 12084) :=
  moveClause r 12084 (sparseMask 0x19906f70783087208f41d8e) (by decide +kernel) fun h =>
  let h0 := neg h (eq963 r) rfl
  let h1 := neg h (eq893 r) rfl
  let h2 := neg h (eq206 r) rfl
  let h3 := pos h (eq1082 r) rfl
  let h4 := pos h (eq1147 r) rfl
  let h5 := pos h (eq3954 r) rfl
  by
    refine h3 (r.q.shortcut 8 6 9 h0 h1 h2 ?_ ?_)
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

theorem seed12088 (r : Model) : Yes (asgn r) (seeds 12088) :=
  moveClause r 12088 (sparseMask 0x19d06fd0783087808fa) (by decide +kernel) fun h =>
  let h0 := neg h (eq963 r) rfl
  let h1 := neg h (eq896 r) rfl
  let h2 := neg h (eq208 r) rfl
  let h3 := pos h (eq1085 r) rfl
  let h4 := pos h (eq1150 r) rfl
  by
    refine h3 (r.q.shortcut 8 6 10 h0 h1 h2 ?_ ?_)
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

theorem seed12096 (r : Model) : Yes (asgn r) (seeds 12096) :=
  moveClause r 12096 (sparseMask 0x4d016f01920198083f08631d901d921d941d96) (by decide +kernel) fun h =>
  let h0 := neg h (eq1057 r) rfl
  let h1 := neg h (eq185 r) rfl
  let h2 := neg h (eq40 r) rfl
  let h3 := pos h (eq202 r) rfl
  let h4 := neg h (eq1075 r) rfl
  let h5 := pos h (eq3955 r) rfl
  let h6 := pos h (eq3956 r) rfl
  let h7 := pos h (eq205 r) rfl
  let h8 := pos h (eq3957 r) rfl
  let h9 := pos h (eq3958 r) rfl
  by
    refine h3 (r.q.shortcut 8 7 0 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h7 ⟨hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12107 (r : Model) : Yes (asgn r) (seeds 12107) :=
  moveClause r 12107 (sparseMask 0x1b029b02b202b8083f08831d981d9a1d9c1d9e) (by decide +kernel) fun h =>
  let h0 := neg h (eq1057 r) rfl
  let h1 := neg h (eq335 r) rfl
  let h2 := neg h (eq15 r) rfl
  let h3 := pos h (eq346 r) rfl
  let h4 := neg h (eq1091 r) rfl
  let h5 := pos h (eq3959 r) rfl
  let h6 := pos h (eq3960 r) rfl
  let h7 := pos h (eq349 r) rfl
  let h8 := pos h (eq3961 r) rfl
  let h9 := pos h (eq3962 r) rfl
  by
    refine h3 (r.q.shortcut 8 7 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h7 ⟨hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12123 (r : Model) : Yes (asgn r) (seeds 12123) :=
  moveClause r 12123 (sparseMask 0xb704b104c804ce083f08a71da01da21da41da6) (by decide +kernel) fun h =>
  let h0 := neg h (eq1057 r) rfl
  let h1 := neg h (eq602 r) rfl
  let h2 := neg h (eq93 r) rfl
  let h3 := pos h (eq613 r) rfl
  let h4 := neg h (eq1109 r) rfl
  let h5 := pos h (eq3967 r) rfl
  let h6 := pos h (eq3968 r) rfl
  let h7 := pos h (eq616 r) rfl
  let h8 := pos h (eq3969 r) rfl
  let h9 := pos h (eq3970 r) rfl
  by
    refine h3 (r.q.shortcut 8 7 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h7 ⟨hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12133 (r : Model) : Yes (asgn r) (seeds 12133) :=
  moveClause r 12133 (sparseMask 0xf105b305ca05d0083f08b91da81daa1dac1dae) (by decide +kernel) fun h =>
  let h0 := neg h (eq1057 r) rfl
  let h1 := neg h (eq731 r) rfl
  let h2 := neg h (eq122 r) rfl
  let h3 := pos h (eq742 r) rfl
  let h4 := neg h (eq1118 r) rfl
  let h5 := pos h (eq3971 r) rfl
  let h6 := pos h (eq3972 r) rfl
  let h7 := pos h (eq745 r) rfl
  let h8 := pos h (eq3973 r) rfl
  let h9 := pos h (eq3974 r) rfl
  by
    refine h3 (r.q.shortcut 8 7 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h7 ⟨hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12141 (r : Model) : Yes (asgn r) (seeds 12141) :=
  moveClause r 12141 (sparseMask 0x123069d06b206b6083f08cb1db01db21db4) (by decide +kernel) fun h =>
  let h0 := neg h (eq1057 r) rfl
  let h1 := neg h (eq848 r) rfl
  let h2 := neg h (eq147 r) rfl
  let h3 := pos h (eq858 r) rfl
  let h4 := neg h (eq1127 r) rfl
  let h5 := pos h (eq3975 r) rfl
  let h6 := pos h (eq860 r) rfl
  let h7 := pos h (eq3976 r) rfl
  let h8 := pos h (eq3977 r) rfl
  by
    refine h3 (r.q.shortcut 8 7 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12151 (r : Model) : Yes (asgn r) (seeds 12151) :=
  moveClause r 12151 (sparseMask 0x14f077107840786083f08db1db61db8) (by decide +kernel) fun h =>
  let h0 := neg h (eq1057 r) rfl
  let h1 := neg h (eq954 r) rfl
  let h2 := neg h (eq169 r) rfl
  let h3 := pos h (eq963 r) rfl
  let h4 := neg h (eq1135 r) rfl
  let h5 := pos h (eq964 r) rfl
  let h6 := pos h (eq3978 r) rfl
  let h7 := pos h (eq3979 r) rfl
  by
    refine h3 (r.q.shortcut 8 7 6 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨hz,(swap r _ _ eb)⟩
      · exact r.q.gir 8 eb
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12156 (r : Model) : Yes (asgn r) (seeds 12156) :=
  moveClause r 12156 (sparseMask 0x19907bf083f087208f41dba) (by decide +kernel) fun h =>
  let h0 := neg h (eq1057 r) rfl
  let h1 := neg h (eq993 r) rfl
  let h2 := neg h (eq206 r) rfl
  let h3 := pos h (eq1082 r) rfl
  let h4 := pos h (eq1147 r) rfl
  let h5 := pos h (eq3980 r) rfl
  by
    refine h3 (r.q.shortcut 8 7 9 h0 h1 h2 ?_ ?_)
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

end ElevenFiveSAT
