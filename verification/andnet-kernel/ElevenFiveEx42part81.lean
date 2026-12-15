import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed12968 (r : Model) : Yes (asgn r) (seeds 12968) :=
  moveClause r 12968 (sparseMask 0x21029b02c602cc084d09161f9e1fa01fa21fa4) (by decide +kernel) fun h =>
  let h0 := neg h (eq1064 r) rfl
  let h1 := neg h (eq335 r) rfl
  let h2 := neg h (eq18 r) rfl
  let h3 := pos h (eq356 r) rfl
  let h4 := pos h (eq1164 r) rfl
  let h5 := pos h (eq4239 r) rfl
  let h6 := pos h (eq4240 r) rfl
  let h7 := pos h (eq359 r) rfl
  let h8 := pos h (eq4241 r) rfl
  let h9 := pos h (eq4242 r) rfl
  by
    refine h3 (r.q.shortcut 9 7 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12979 (r : Model) : Yes (asgn r) (seeds 12979) :=
  moveClause r 12979 (sparseMask 0x8103a903d403da084d09241fa61fa81faa1fac) (by decide +kernel) fun h =>
  let h0 := neg h (eq1064 r) rfl
  let h1 := neg h (eq470 r) rfl
  let h2 := neg h (eq66 r) rfl
  let h3 := pos h (eq491 r) rfl
  let h4 := pos h (eq1171 r) rfl
  let h5 := pos h (eq4243 r) rfl
  let h6 := pos h (eq4244 r) rfl
  let h7 := pos h (eq494 r) rfl
  let h8 := pos h (eq4245 r) rfl
  let h9 := pos h (eq4246 r) rfl
  by
    refine h3 (r.q.shortcut 9 7 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12994 (r : Model) : Yes (asgn r) (seeds 12994) :=
  moveClause r 12994 (sparseMask 0xbb04b104dc04e2084d09321fae1fb01fb21fb4) (by decide +kernel) fun h =>
  let h0 := neg h (eq1064 r) rfl
  let h1 := neg h (eq602 r) rfl
  let h2 := neg h (eq95 r) rfl
  let h3 := pos h (eq623 r) rfl
  let h4 := pos h (eq1178 r) rfl
  let h5 := pos h (eq4247 r) rfl
  let h6 := pos h (eq4248 r) rfl
  let h7 := pos h (eq626 r) rfl
  let h8 := pos h (eq4249 r) rfl
  let h9 := pos h (eq4250 r) rfl
  by
    refine h3 (r.q.shortcut 9 7 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed13007 (r : Model) : Yes (asgn r) (seeds 13007) :=
  moveClause r 13007 (sparseMask 0xf505b305de05e4084d09401fb61fb81fba1fbc) (by decide +kernel) fun h =>
  let h0 := neg h (eq1064 r) rfl
  let h1 := neg h (eq731 r) rfl
  let h2 := neg h (eq124 r) rfl
  let h3 := pos h (eq752 r) rfl
  let h4 := pos h (eq1185 r) rfl
  let h5 := pos h (eq4251 r) rfl
  let h6 := pos h (eq4252 r) rfl
  let h7 := pos h (eq755 r) rfl
  let h8 := pos h (eq4253 r) rfl
  let h9 := pos h (eq4254 r) rfl
  by
    refine h3 (r.q.shortcut 9 7 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed13015 (r : Model) : Yes (asgn r) (seeds 13015) :=
  moveClause r 13015 (sparseMask 0x127069d06c406c8084d094e1fbe1fc01fc2) (by decide +kernel) fun h =>
  let h0 := neg h (eq1064 r) rfl
  let h1 := neg h (eq848 r) rfl
  let h2 := neg h (eq149 r) rfl
  let h3 := pos h (eq867 r) rfl
  let h4 := pos h (eq1192 r) rfl
  let h5 := pos h (eq4255 r) rfl
  let h6 := pos h (eq869 r) rfl
  let h7 := pos h (eq4256 r) rfl
  let h8 := pos h (eq4257 r) rfl
  by
    refine h3 (r.q.shortcut 9 7 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed13025 (r : Model) : Yes (asgn r) (seeds 13025) :=
  moveClause r 13025 (sparseMask 0x19907b9084d08f2096c1fc4) (by decide +kernel) fun h =>
  let h0 := neg h (eq1064 r) rfl
  let h1 := neg h (eq990 r) rfl
  let h2 := neg h (eq206 r) rfl
  let h3 := pos h (eq1146 r) rfl
  let h4 := pos h (eq1207 r) rfl
  let h5 := pos h (eq4260 r) rfl
  by
    refine h3 (r.q.shortcut 9 7 8 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed13030 (r : Model) : Yes (asgn r) (seeds 13030) :=
  moveClause r 13030 (sparseMask 0x1b707c5084d090e) (by decide +kernel) fun h =>
  let h0 := neg h (eq1064 r) rfl
  let h1 := neg h (eq996 r) rfl
  let h2 := neg h (eq221 r) rfl
  let h3 := pos h (eq1160 r) rfl
  by
    refine h3 (r.q.shortcut 9 7 10 h0 h1 h2 ?_ ?_)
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

theorem seed13039 (r : Model) : Yes (asgn r) (seeds 13039) :=
  moveClause r 13039 (sparseMask 0x57019101ae01b608f108fc1fc61fc81fca1fcc) (by decide +kernel) fun h =>
  let h0 := neg h (eq1146 r) rfl
  let h1 := neg h (eq202 r) rfl
  let h2 := neg h (eq45 r) rfl
  let h3 := pos h (eq216 r) rfl
  let h4 := pos h (eq1151 r) rfl
  let h5 := pos h (eq4261 r) rfl
  let h6 := pos h (eq4262 r) rfl
  let h7 := pos h (eq4263 r) rfl
  let h8 := pos h (eq220 r) rfl
  let h9 := pos h (eq4264 r) rfl
  by
    refine h3 (r.q.shortcut 9 8 0 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed13048 (r : Model) : Yes (asgn r) (seeds 13048) :=
  moveClause r 13048 (sparseMask 0x2102b102c602ce08f109161fce1fd01fd21fd4) (by decide +kernel) fun h =>
  let h0 := neg h (eq1146 r) rfl
  let h1 := neg h (eq346 r) rfl
  let h2 := neg h (eq18 r) rfl
  let h3 := pos h (eq356 r) rfl
  let h4 := pos h (eq1164 r) rfl
  let h5 := pos h (eq4265 r) rfl
  let h6 := pos h (eq4266 r) rfl
  let h7 := pos h (eq4267 r) rfl
  let h8 := pos h (eq360 r) rfl
  let h9 := pos h (eq4268 r) rfl
  by
    refine h3 (r.q.shortcut 9 8 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed13059 (r : Model) : Yes (asgn r) (seeds 13059) :=
  moveClause r 13059 (sparseMask 0x8103bf03d403dc08f109241fd61fd81fda1fdc) (by decide +kernel) fun h =>
  let h0 := neg h (eq1146 r) rfl
  let h1 := neg h (eq481 r) rfl
  let h2 := neg h (eq66 r) rfl
  let h3 := pos h (eq491 r) rfl
  let h4 := pos h (eq1171 r) rfl
  let h5 := pos h (eq4269 r) rfl
  let h6 := pos h (eq4270 r) rfl
  let h7 := pos h (eq4271 r) rfl
  let h8 := pos h (eq495 r) rfl
  let h9 := pos h (eq4272 r) rfl
  by
    refine h3 (r.q.shortcut 9 8 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed13074 (r : Model) : Yes (asgn r) (seeds 13074) :=
  moveClause r 13074 (sparseMask 0xbb04c704dc04e408f109321fde1fe01fe21fe4) (by decide +kernel) fun h =>
  let h0 := neg h (eq1146 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq95 r) rfl
  let h3 := pos h (eq623 r) rfl
  let h4 := pos h (eq1178 r) rfl
  let h5 := pos h (eq4273 r) rfl
  let h6 := pos h (eq4274 r) rfl
  let h7 := pos h (eq4275 r) rfl
  let h8 := pos h (eq627 r) rfl
  let h9 := pos h (eq4276 r) rfl
  by
    refine h3 (r.q.shortcut 9 8 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed13088 (r : Model) : Yes (asgn r) (seeds 13088) :=
  moveClause r 13088 (sparseMask 0xf505c905de05e608f109401fe61fe81fea1fec) (by decide +kernel) fun h =>
  let h0 := neg h (eq1146 r) rfl
  let h1 := neg h (eq742 r) rfl
  let h2 := neg h (eq124 r) rfl
  let h3 := pos h (eq752 r) rfl
  let h4 := pos h (eq1185 r) rfl
  let h5 := pos h (eq4277 r) rfl
  let h6 := pos h (eq4278 r) rfl
  let h7 := pos h (eq4279 r) rfl
  let h8 := pos h (eq756 r) rfl
  let h9 := pos h (eq4280 r) rfl
  by
    refine h3 (r.q.shortcut 9 8 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed13099 (r : Model) : Yes (asgn r) (seeds 13099) :=
  moveClause r 13099 (sparseMask 0x15307830794079808f1095a1fee1ff0) (by decide +kernel) fun h =>
  let h0 := neg h (eq1146 r) rfl
  let h1 := neg h (eq963 r) rfl
  let h2 := neg h (eq171 r) rfl
  let h3 := pos h (eq971 r) rfl
  let h4 := pos h (eq1198 r) rfl
  let h5 := pos h (eq4284 r) rfl
  let h6 := pos h (eq973 r) rfl
  let h7 := pos h (eq4285 r) rfl
  by
    refine h3 (r.q.shortcut 9 8 6 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed13106 (r : Model) : Yes (asgn r) (seeds 13106) :=
  moveClause r 13106 (sparseMask 0x179083f084e085008f109641ff2) (by decide +kernel) fun h =>
  let h0 := neg h (eq1146 r) rfl
  let h1 := neg h (eq1057 r) rfl
  let h2 := neg h (eq190 r) rfl
  let h3 := pos h (eq1064 r) rfl
  let h4 := pos h (eq1203 r) rfl
  let h5 := pos h (eq1065 r) rfl
  let h6 := pos h (eq4286 r) rfl
  by
    refine h3 (r.q.shortcut 9 8 7 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed13110 (r : Model) : Yes (asgn r) (seeds 13110) :=
  moveClause r 13110 (sparseMask 0x1b7087708f1090e) (by decide +kernel) fun h =>
  let h0 := neg h (eq1146 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq221 r) rfl
  let h3 := pos h (eq1160 r) rfl
  by
    refine h3 (r.q.shortcut 9 8 10 h0 h1 h2 ?_ ?_)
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

end ElevenFiveSAT
