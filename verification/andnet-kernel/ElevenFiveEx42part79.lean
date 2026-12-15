import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed12644 (r : Model) : Yes (asgn r) (seeds 12644) :=
  moveClause r 12644 (sparseMask 0x12703ff04db06c4094e1ee01ee21ee41ee6) (by decide +kernel) fun h =>
  let h0 := neg h (eq623 r) rfl
  let h1 := neg h (eq513 r) rfl
  let h2 := neg h (eq149 r) rfl
  let h3 := pos h (eq867 r) rfl
  let h4 := pos h (eq1192 r) rfl
  let h5 := pos h (eq4143 r) rfl
  let h6 := pos h (eq4144 r) rfl
  let h7 := pos h (eq4145 r) rfl
  let h8 := pos h (eq4146 r) rfl
  by
    refine h3 (r.q.shortcut 9 3 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12656 (r : Model) : Yes (asgn r) (seeds 12656) :=
  moveClause r 12656 (sparseMask 0x153040504db0794095a1ee81eea1eec) (by decide +kernel) fun h =>
  let h0 := neg h (eq623 r) rfl
  let h1 := neg h (eq516 r) rfl
  let h2 := neg h (eq171 r) rfl
  let h3 := pos h (eq971 r) rfl
  let h4 := pos h (eq1198 r) rfl
  let h5 := pos h (eq4147 r) rfl
  let h6 := pos h (eq4148 r) rfl
  let h7 := pos h (eq4149 r) rfl
  by
    refine h3 (r.q.shortcut 9 3 6 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12666 (r : Model) : Yes (asgn r) (seeds 12666) :=
  moveClause r 12666 (sparseMask 0x179040b04db084e09641eee1ef0) (by decide +kernel) fun h =>
  let h0 := neg h (eq623 r) rfl
  let h1 := neg h (eq519 r) rfl
  let h2 := neg h (eq190 r) rfl
  let h3 := pos h (eq1064 r) rfl
  let h4 := pos h (eq1203 r) rfl
  let h5 := pos h (eq4150 r) rfl
  let h6 := pos h (eq4151 r) rfl
  by
    refine h3 (r.q.shortcut 9 3 7 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12673 (r : Model) : Yes (asgn r) (seeds 12673) :=
  moveClause r 12673 (sparseMask 0x199041104db08f2096c1ef2) (by decide +kernel) fun h =>
  let h0 := neg h (eq623 r) rfl
  let h1 := neg h (eq522 r) rfl
  let h2 := neg h (eq206 r) rfl
  let h3 := pos h (eq1146 r) rfl
  let h4 := pos h (eq1207 r) rfl
  let h5 := pos h (eq4152 r) rfl
  by
    refine h3 (r.q.shortcut 9 3 8 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12678 (r : Model) : Yes (asgn r) (seeds 12678) :=
  moveClause r 12678 (sparseMask 0x1b7041d04db090e) (by decide +kernel) fun h =>
  let h0 := neg h (eq623 r) rfl
  let h1 := neg h (eq528 r) rfl
  let h2 := neg h (eq221 r) rfl
  let h3 := pos h (eq1160 r) rfl
  by
    refine h3 (r.q.shortcut 9 3 10 h0 h1 h2 ?_ ?_)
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

theorem seed12689 (r : Model) : Yes (asgn r) (seeds 12689) :=
  moveClause r 12689 (sparseMask 0x5700e301ae05dd08fc1ef41ef61ef81efa1efc) (by decide +kernel) fun h =>
  let h0 := neg h (eq752 r) rfl
  let h1 := neg h (eq115 r) rfl
  let h2 := neg h (eq45 r) rfl
  let h3 := pos h (eq216 r) rfl
  let h4 := pos h (eq1151 r) rfl
  let h5 := pos h (eq4153 r) rfl
  let h6 := pos h (eq4154 r) rfl
  let h7 := pos h (eq4155 r) rfl
  let h8 := pos h (eq4156 r) rfl
  let h9 := pos h (eq4157 r) rfl
  by
    refine h3 (r.q.shortcut 9 4 0 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12707 (r : Model) : Yes (asgn r) (seeds 12707) :=
  moveClause r 12707 (sparseMask 0x21024b02c605dd09161efe1f001f021f041f06) (by decide +kernel) fun h =>
  let h0 := neg h (eq752 r) rfl
  let h1 := neg h (eq295 r) rfl
  let h2 := neg h (eq18 r) rfl
  let h3 := pos h (eq356 r) rfl
  let h4 := pos h (eq1164 r) rfl
  let h5 := pos h (eq4158 r) rfl
  let h6 := pos h (eq4159 r) rfl
  let h7 := pos h (eq4160 r) rfl
  let h8 := pos h (eq4161 r) rfl
  let h9 := pos h (eq4162 r) rfl
  by
    refine h3 (r.q.shortcut 9 4 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12727 (r : Model) : Yes (asgn r) (seeds 12727) :=
  moveClause r 12727 (sparseMask 0x81035903d405dd09241f081f0a1f0c1f0e1f10) (by decide +kernel) fun h =>
  let h0 := neg h (eq752 r) rfl
  let h1 := neg h (eq430 r) rfl
  let h2 := neg h (eq66 r) rfl
  let h3 := pos h (eq491 r) rfl
  let h4 := pos h (eq1171 r) rfl
  let h5 := pos h (eq4163 r) rfl
  let h6 := pos h (eq4164 r) rfl
  let h7 := pos h (eq4165 r) rfl
  let h8 := pos h (eq4166 r) rfl
  let h9 := pos h (eq4167 r) rfl
  by
    refine h3 (r.q.shortcut 9 4 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12747 (r : Model) : Yes (asgn r) (seeds 12747) :=
  moveClause r 12747 (sparseMask 0xbb046104dc05dd09321f121f141f161f181f1a) (by decide +kernel) fun h =>
  let h0 := neg h (eq752 r) rfl
  let h1 := neg h (eq562 r) rfl
  let h2 := neg h (eq95 r) rfl
  let h3 := pos h (eq623 r) rfl
  let h4 := pos h (eq1178 r) rfl
  let h5 := pos h (eq4168 r) rfl
  let h6 := pos h (eq4169 r) rfl
  let h7 := pos h (eq4170 r) rfl
  let h8 := pos h (eq4171 r) rfl
  let h9 := pos h (eq4172 r) rfl
  by
    refine h3 (r.q.shortcut 9 4 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12758 (r : Model) : Yes (asgn r) (seeds 12758) :=
  moveClause r 12758 (sparseMask 0x127050705dd06c4094e1f1c1f1e1f201f22) (by decide +kernel) fun h =>
  let h0 := neg h (eq752 r) rfl
  let h1 := neg h (eq645 r) rfl
  let h2 := neg h (eq149 r) rfl
  let h3 := pos h (eq867 r) rfl
  let h4 := pos h (eq1192 r) rfl
  let h5 := pos h (eq4173 r) rfl
  let h6 := pos h (eq4174 r) rfl
  let h7 := pos h (eq4175 r) rfl
  let h8 := pos h (eq4176 r) rfl
  by
    refine h3 (r.q.shortcut 9 4 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12771 (r : Model) : Yes (asgn r) (seeds 12771) :=
  moveClause r 12771 (sparseMask 0x153050d05dd0794095a1f241f261f28) (by decide +kernel) fun h =>
  let h0 := neg h (eq752 r) rfl
  let h1 := neg h (eq648 r) rfl
  let h2 := neg h (eq171 r) rfl
  let h3 := pos h (eq971 r) rfl
  let h4 := pos h (eq1198 r) rfl
  let h5 := pos h (eq4177 r) rfl
  let h6 := pos h (eq4178 r) rfl
  let h7 := pos h (eq4179 r) rfl
  by
    refine h3 (r.q.shortcut 9 4 6 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12781 (r : Model) : Yes (asgn r) (seeds 12781) :=
  moveClause r 12781 (sparseMask 0x179051305dd084e09641f2a1f2c) (by decide +kernel) fun h =>
  let h0 := neg h (eq752 r) rfl
  let h1 := neg h (eq651 r) rfl
  let h2 := neg h (eq190 r) rfl
  let h3 := pos h (eq1064 r) rfl
  let h4 := pos h (eq1203 r) rfl
  let h5 := pos h (eq4180 r) rfl
  let h6 := pos h (eq4181 r) rfl
  by
    refine h3 (r.q.shortcut 9 4 7 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12788 (r : Model) : Yes (asgn r) (seeds 12788) :=
  moveClause r 12788 (sparseMask 0x199051905dd08f2096c1f2e) (by decide +kernel) fun h =>
  let h0 := neg h (eq752 r) rfl
  let h1 := neg h (eq654 r) rfl
  let h2 := neg h (eq206 r) rfl
  let h3 := pos h (eq1146 r) rfl
  let h4 := pos h (eq1207 r) rfl
  let h5 := pos h (eq4182 r) rfl
  by
    refine h3 (r.q.shortcut 9 4 8 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12792 (r : Model) : Yes (asgn r) (seeds 12792) :=
  moveClause r 12792 (sparseMask 0x1b7052505dd090e) (by decide +kernel) fun h =>
  let h0 := neg h (eq752 r) rfl
  let h1 := neg h (eq660 r) rfl
  let h2 := neg h (eq221 r) rfl
  let h3 := pos h (eq1160 r) rfl
  by
    refine h3 (r.q.shortcut 9 4 10 h0 h1 h2 ?_ ?_)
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

theorem seed12799 (r : Model) : Yes (asgn r) (seeds 12799) :=
  moveClause r 12799 (sparseMask 0x57011901ae01b006c308fc1f301f321f341f36) (by decide +kernel) fun h =>
  let h0 := neg h (eq867 r) rfl
  let h1 := neg h (eq142 r) rfl
  let h2 := neg h (eq45 r) rfl
  let h3 := pos h (eq216 r) rfl
  let h4 := pos h (eq1151 r) rfl
  let h5 := pos h (eq217 r) rfl
  let h6 := pos h (eq4183 r) rfl
  let h7 := pos h (eq4184 r) rfl
  let h8 := pos h (eq4185 r) rfl
  let h9 := pos h (eq4186 r) rfl
  by
    refine h3 (r.q.shortcut 9 5 0 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact h5 ⟨hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

end ElevenFiveSAT
