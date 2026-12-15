import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed13120 (r : Model) : Yes (asgn r) (seeds 13120) :=
  moveClause r 13120 (sparseMask 0x8103d403de03e3090d09241ff41ff61ff81ffa) (by decide +kernel) fun h =>
  let h0 := neg h (eq1160 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq66 r) rfl
  let h3 := pos h (eq491 r) rfl
  let h4 := pos h (eq1171 r) rfl
  let h5 := pos h (eq4295 r) rfl
  let h6 := pos h (eq4296 r) rfl
  let h7 := pos h (eq4297 r) rfl
  let h8 := pos h (eq4298 r) rfl
  let h9 := pos h (eq496 r) rfl
  by
    refine h3 (r.q.shortcut 9 10 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨hz,eb⟩

theorem seed13130 (r : Model) : Yes (asgn r) (seeds 13130) :=
  moveClause r 13130 (sparseMask 0xbb04dc04e604eb090d09321ffc1ffe20002002) (by decide +kernel) fun h =>
  let h0 := neg h (eq1160 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq95 r) rfl
  let h3 := pos h (eq623 r) rfl
  let h4 := pos h (eq1178 r) rfl
  let h5 := pos h (eq4299 r) rfl
  let h6 := pos h (eq4300 r) rfl
  let h7 := pos h (eq4301 r) rfl
  let h8 := pos h (eq4302 r) rfl
  let h9 := pos h (eq628 r) rfl
  by
    refine h3 (r.q.shortcut 9 10 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨hz,eb⟩

theorem seed13136 (r : Model) : Yes (asgn r) (seeds 13136) :=
  moveClause r 13136 (sparseMask 0xf505de05e805ed090d0940200420062008200a) (by decide +kernel) fun h =>
  let h0 := neg h (eq1160 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq124 r) rfl
  let h3 := pos h (eq752 r) rfl
  let h4 := pos h (eq1185 r) rfl
  let h5 := pos h (eq4303 r) rfl
  let h6 := pos h (eq4304 r) rfl
  let h7 := pos h (eq4305 r) rfl
  let h8 := pos h (eq4306 r) rfl
  let h9 := pos h (eq757 r) rfl
  by
    refine h3 (r.q.shortcut 9 10 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨hz,eb⟩

theorem seed13143 (r : Model) : Yes (asgn r) (seeds 13143) :=
  moveClause r 13143 (sparseMask 0x12706c406cc06d1090d094e200c200e2010) (by decide +kernel) fun h =>
  let h0 := neg h (eq1160 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq149 r) rfl
  let h3 := pos h (eq867 r) rfl
  let h4 := pos h (eq1192 r) rfl
  let h5 := pos h (eq4307 r) rfl
  let h6 := pos h (eq4308 r) rfl
  let h7 := pos h (eq4309 r) rfl
  let h8 := pos h (eq871 r) rfl
  by
    refine h3 (r.q.shortcut 9 10 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h8 ⟨hz,eb⟩

theorem seed13148 (r : Model) : Yes (asgn r) (seeds 13148) :=
  moveClause r 13148 (sparseMask 0x1530794079a079f090d095a20122014) (by decide +kernel) fun h =>
  let h0 := neg h (eq1160 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq171 r) rfl
  let h3 := pos h (eq971 r) rfl
  let h4 := pos h (eq1198 r) rfl
  let h5 := pos h (eq4310 r) rfl
  let h6 := pos h (eq4311 r) rfl
  let h7 := pos h (eq974 r) rfl
  by
    refine h3 (r.q.shortcut 9 10 6 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h7 ⟨hz,eb⟩

theorem seed13152 (r : Model) : Yes (asgn r) (seeds 13152) :=
  moveClause r 13152 (sparseMask 0x179084e08520857090d09642016) (by decide +kernel) fun h =>
  let h0 := neg h (eq1160 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq190 r) rfl
  let h3 := pos h (eq1064 r) rfl
  let h4 := pos h (eq1203 r) rfl
  let h5 := pos h (eq4312 r) rfl
  let h6 := pos h (eq1066 r) rfl
  by
    refine h3 (r.q.shortcut 9 10 7 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h6 ⟨hz,eb⟩

theorem seed13154 (r : Model) : Yes (asgn r) (seeds 13154) :=
  moveClause r 13154 (sparseMask 0x19908f208f408f7090d096c) (by decide +kernel) fun h =>
  let h0 := neg h (eq1160 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq206 r) rfl
  let h3 := pos h (eq1146 r) rfl
  let h4 := pos h (eq1207 r) rfl
  let h5 := pos h (eq1147 r) rfl
  by
    refine h3 (r.q.shortcut 9 10 8 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨hz,eb⟩

theorem seed13168 (r : Model) : Yes (asgn r) (seeds 13168) :=
  moveClause r 13168 (sparseMask 0x6b008501c103e42018201a201c201e2020) (by decide +kernel) fun h =>
  let h0 := neg h (eq226 r) rfl
  let h1 := neg h (eq55 r) rfl
  let h2 := neg h (eq68 r) rfl
  let h3 := pos h (eq499 r) rfl
  let h4 := pos h (eq4318 r) rfl
  let h5 := pos h (eq4319 r) rfl
  let h6 := pos h (eq4320 r) rfl
  let h7 := pos h (eq4321 r) rfl
  let h8 := pos h (eq4322 r) rfl
  by
    refine h3 (r.q.shortcut 10 0 2 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact h4 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13184 (r : Model) : Yes (asgn r) (seeds 13184) :=
  moveClause r 13184 (sparseMask 0x31012b01c106d22022202420262028) (by decide +kernel) fun h =>
  let h0 := neg h (eq226 r) rfl
  let h1 := neg h (eq26 r) rfl
  let h2 := neg h (eq151 r) rfl
  let h3 := pos h (eq874 r) rfl
  let h4 := pos h (eq4333 r) rfl
  let h5 := pos h (eq4334 r) rfl
  let h6 := pos h (eq4335 r) rfl
  let h7 := pos h (eq4336 r) rfl
  by
    refine h3 (r.q.shortcut 10 0 5 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact h4 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13191 (r : Model) : Yes (asgn r) (seeds 13191) :=
  moveClause r 13191 (sparseMask 0x3b015701c107a0202a202c202e) (by decide +kernel) fun h =>
  let h0 := neg h (eq226 r) rfl
  let h1 := neg h (eq31 r) rfl
  let h2 := neg h (eq173 r) rfl
  let h3 := pos h (eq977 r) rfl
  let h4 := pos h (eq4337 r) rfl
  let h5 := pos h (eq4338 r) rfl
  let h6 := pos h (eq4339 r) rfl
  by
    refine h3 (r.q.shortcut 10 0 6 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact h4 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13199 (r : Model) : Yes (asgn r) (seeds 13199) :=
  moveClause r 13199 (sparseMask 0x45017d01c1085820302032) (by decide +kernel) fun h =>
  let h0 := neg h (eq226 r) rfl
  let h1 := neg h (eq36 r) rfl
  let h2 := neg h (eq192 r) rfl
  let h3 := pos h (eq1069 r) rfl
  let h4 := pos h (eq4340 r) rfl
  let h5 := pos h (eq4341 r) rfl
  by
    refine h3 (r.q.shortcut 10 0 7 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact h4 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13206 (r : Model) : Yes (asgn r) (seeds 13206) :=
  moveClause r 13206 (sparseMask 0x5901b701c10970) (by decide +kernel) fun h =>
  let h0 := neg h (eq226 r) rfl
  let h1 := neg h (eq46 r) rfl
  let h2 := neg h (eq221 r) rfl
  let h3 := pos h (eq1209 r) rfl
  by
    refine h3 (r.q.shortcut 10 0 9 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact r.q.gir 10 eb

theorem seed13214 (r : Model) : Yes (asgn r) (seeds 13214) :=
  moveClause r 13214 (sparseMask 0x5006101c202d5203420362038203a203c) (by decide +kernel) fun h =>
  let h0 := neg h (eq364 r) rfl
  let h1 := neg h (eq4 r) rfl
  let h2 := neg h (eq50 r) rfl
  let h3 := pos h (eq226 r) rfl
  let h4 := pos h (eq4343 r) rfl
  let h5 := pos h (eq4344 r) rfl
  let h6 := pos h (eq4345 r) rfl
  let h7 := pos h (eq4346 r) rfl
  let h8 := pos h (eq4347 r) rfl
  by
    refine h3 (r.q.shortcut 10 1 0 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 0 (by decide) hz
      · exact nos r 1 0 (by decide) hz
      · exact nos r 2 0 (by decide) hz
      · exact nos r 3 0 (by decide) hz
      · exact nos r 4 0 (by decide) hz
      · exact h4 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13230 (r : Model) : Yes (asgn r) (seeds 13230) :=
  moveClause r 13230 (sparseMask 0x85020302d503e4203e2040204220442046) (by decide +kernel) fun h =>
  let h0 := neg h (eq364 r) rfl
  let h1 := neg h (eq259 r) rfl
  let h2 := neg h (eq68 r) rfl
  let h3 := pos h (eq499 r) rfl
  let h4 := pos h (eq4348 r) rfl
  let h5 := pos h (eq4349 r) rfl
  let h6 := pos h (eq4350 r) rfl
  let h7 := pos h (eq4351 r) rfl
  let h8 := pos h (eq4352 r) rfl
  by
    refine h3 (r.q.shortcut 10 1 2 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact h4 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13247 (r : Model) : Yes (asgn r) (seeds 13247) :=
  moveClause r 13247 (sparseMask 0xbf022502d504ec2048204a204c204e2050) (by decide +kernel) fun h =>
  let h0 := neg h (eq364 r) rfl
  let h1 := neg h (eq276 r) rfl
  let h2 := neg h (eq97 r) rfl
  let h3 := pos h (eq631 r) rfl
  let h4 := pos h (eq4353 r) rfl
  let h5 := pos h (eq4354 r) rfl
  let h6 := pos h (eq4355 r) rfl
  let h7 := pos h (eq4356 r) rfl
  let h8 := pos h (eq4357 r) rfl
  by
    refine h3 (r.q.shortcut 10 1 3 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact h4 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13263 (r : Model) : Yes (asgn r) (seeds 13263) :=
  moveClause r 13263 (sparseMask 0xf9024702d505ee2052205420562058205a) (by decide +kernel) fun h =>
  let h0 := neg h (eq364 r) rfl
  let h1 := neg h (eq293 r) rfl
  let h2 := neg h (eq126 r) rfl
  let h3 := pos h (eq760 r) rfl
  let h4 := pos h (eq4358 r) rfl
  let h5 := pos h (eq4359 r) rfl
  let h6 := pos h (eq4360 r) rfl
  let h7 := pos h (eq4361 r) rfl
  let h8 := pos h (eq4362 r) rfl
  by
    refine h3 (r.q.shortcut 10 1 4 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact h4 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13278 (r : Model) : Yes (asgn r) (seeds 13278) :=
  moveClause r 13278 (sparseMask 0x12b01dd02d506d2205c205e20602062) (by decide +kernel) fun h =>
  let h0 := neg h (eq364 r) rfl
  let h1 := neg h (eq240 r) rfl
  let h2 := neg h (eq151 r) rfl
  let h3 := pos h (eq874 r) rfl
  let h4 := pos h (eq4363 r) rfl
  let h5 := pos h (eq4364 r) rfl
  let h6 := pos h (eq4365 r) rfl
  let h7 := pos h (eq4366 r) rfl
  by
    refine h3 (r.q.shortcut 10 1 5 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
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
      · exact h4 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

end ElevenFiveSAT
