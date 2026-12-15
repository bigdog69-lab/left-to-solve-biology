import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed12812 (r : Model) : Yes (asgn r) (seeds 12812) :=
  moveClause r 12812 (sparseMask 0x21026902c602c806c309161f381f3a1f3c1f3e) (by decide +kernel) fun h =>
  let h0 := neg h (eq867 r) rfl
  let h1 := neg h (eq310 r) rfl
  let h2 := neg h (eq18 r) rfl
  let h3 := pos h (eq356 r) rfl
  let h4 := pos h (eq1164 r) rfl
  let h5 := pos h (eq357 r) rfl
  let h6 := pos h (eq4187 r) rfl
  let h7 := pos h (eq4188 r) rfl
  let h8 := pos h (eq4189 r) rfl
  let h9 := pos h (eq4190 r) rfl
  by
    refine h3 (r.q.shortcut 9 5 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12827 (r : Model) : Yes (asgn r) (seeds 12827) :=
  moveClause r 12827 (sparseMask 0x81037703d403d606c309241f401f421f441f46) (by decide +kernel) fun h =>
  let h0 := neg h (eq867 r) rfl
  let h1 := neg h (eq445 r) rfl
  let h2 := neg h (eq66 r) rfl
  let h3 := pos h (eq491 r) rfl
  let h4 := pos h (eq1171 r) rfl
  let h5 := pos h (eq492 r) rfl
  let h6 := pos h (eq4191 r) rfl
  let h7 := pos h (eq4192 r) rfl
  let h8 := pos h (eq4193 r) rfl
  let h9 := pos h (eq4194 r) rfl
  by
    refine h3 (r.q.shortcut 9 5 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12840 (r : Model) : Yes (asgn r) (seeds 12840) :=
  moveClause r 12840 (sparseMask 0xbb047f04dc04de06c309321f481f4a1f4c1f4e) (by decide +kernel) fun h =>
  let h0 := neg h (eq867 r) rfl
  let h1 := neg h (eq577 r) rfl
  let h2 := neg h (eq95 r) rfl
  let h3 := pos h (eq623 r) rfl
  let h4 := pos h (eq1178 r) rfl
  let h5 := pos h (eq624 r) rfl
  let h6 := pos h (eq4195 r) rfl
  let h7 := pos h (eq4196 r) rfl
  let h8 := pos h (eq4197 r) rfl
  let h9 := pos h (eq4198 r) rfl
  by
    refine h3 (r.q.shortcut 9 5 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12849 (r : Model) : Yes (asgn r) (seeds 12849) :=
  moveClause r 12849 (sparseMask 0xf5058105de05e006c309401f501f521f541f56) (by decide +kernel) fun h =>
  let h0 := neg h (eq867 r) rfl
  let h1 := neg h (eq706 r) rfl
  let h2 := neg h (eq124 r) rfl
  let h3 := pos h (eq752 r) rfl
  let h4 := pos h (eq1185 r) rfl
  let h5 := pos h (eq753 r) rfl
  let h6 := pos h (eq4199 r) rfl
  let h7 := pos h (eq4200 r) rfl
  let h8 := pos h (eq4201 r) rfl
  let h9 := pos h (eq4202 r) rfl
  by
    refine h3 (r.q.shortcut 9 5 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12859 (r : Model) : Yes (asgn r) (seeds 12859) :=
  moveClause r 12859 (sparseMask 0x153060706c30794095a1f581f5a1f5c) (by decide +kernel) fun h =>
  let h0 := neg h (eq867 r) rfl
  let h1 := neg h (eq773 r) rfl
  let h2 := neg h (eq171 r) rfl
  let h3 := pos h (eq971 r) rfl
  let h4 := pos h (eq1198 r) rfl
  let h5 := pos h (eq4203 r) rfl
  let h6 := pos h (eq4204 r) rfl
  let h7 := pos h (eq4205 r) rfl
  by
    refine h3 (r.q.shortcut 9 5 6 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12865 (r : Model) : Yes (asgn r) (seeds 12865) :=
  moveClause r 12865 (sparseMask 0x179060d06c3084e09641f5e1f60) (by decide +kernel) fun h =>
  let h0 := neg h (eq867 r) rfl
  let h1 := neg h (eq776 r) rfl
  let h2 := neg h (eq190 r) rfl
  let h3 := pos h (eq1064 r) rfl
  let h4 := pos h (eq1203 r) rfl
  let h5 := pos h (eq4206 r) rfl
  let h6 := pos h (eq4207 r) rfl
  by
    refine h3 (r.q.shortcut 9 5 7 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12870 (r : Model) : Yes (asgn r) (seeds 12870) :=
  moveClause r 12870 (sparseMask 0x199061306c308f2096c1f62) (by decide +kernel) fun h =>
  let h0 := neg h (eq867 r) rfl
  let h1 := neg h (eq779 r) rfl
  let h2 := neg h (eq206 r) rfl
  let h3 := pos h (eq1146 r) rfl
  let h4 := pos h (eq1207 r) rfl
  let h5 := pos h (eq4208 r) rfl
  by
    refine h3 (r.q.shortcut 9 5 8 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12874 (r : Model) : Yes (asgn r) (seeds 12874) :=
  moveClause r 12874 (sparseMask 0x1b7061f06c3090e) (by decide +kernel) fun h =>
  let h0 := neg h (eq867 r) rfl
  let h1 := neg h (eq785 r) rfl
  let h2 := neg h (eq221 r) rfl
  let h3 := pos h (eq1160 r) rfl
  by
    refine h3 (r.q.shortcut 9 5 10 h0 h1 h2 ?_ ?_)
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

theorem seed12882 (r : Model) : Yes (asgn r) (seeds 12882) :=
  moveClause r 12882 (sparseMask 0x57014701ae01b2079308fc1f641f661f681f6a) (by decide +kernel) fun h =>
  let h0 := neg h (eq971 r) rfl
  let h1 := neg h (eq165 r) rfl
  let h2 := neg h (eq45 r) rfl
  let h3 := pos h (eq216 r) rfl
  let h4 := pos h (eq1151 r) rfl
  let h5 := pos h (eq4209 r) rfl
  let h6 := pos h (eq218 r) rfl
  let h7 := pos h (eq4210 r) rfl
  let h8 := pos h (eq4211 r) rfl
  let h9 := pos h (eq4212 r) rfl
  by
    refine h3 (r.q.shortcut 9 6 0 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12893 (r : Model) : Yes (asgn r) (seeds 12893) :=
  moveClause r 12893 (sparseMask 0x21028302c602ca079309161f6c1f6e1f701f72) (by decide +kernel) fun h =>
  let h0 := neg h (eq971 r) rfl
  let h1 := neg h (eq323 r) rfl
  let h2 := neg h (eq18 r) rfl
  let h3 := pos h (eq356 r) rfl
  let h4 := pos h (eq1164 r) rfl
  let h5 := pos h (eq4213 r) rfl
  let h6 := pos h (eq358 r) rfl
  let h7 := pos h (eq4214 r) rfl
  let h8 := pos h (eq4215 r) rfl
  let h9 := pos h (eq4216 r) rfl
  by
    refine h3 (r.q.shortcut 9 6 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12906 (r : Model) : Yes (asgn r) (seeds 12906) :=
  moveClause r 12906 (sparseMask 0x81039103d403d8079309241f741f761f781f7a) (by decide +kernel) fun h =>
  let h0 := neg h (eq971 r) rfl
  let h1 := neg h (eq458 r) rfl
  let h2 := neg h (eq66 r) rfl
  let h3 := pos h (eq491 r) rfl
  let h4 := pos h (eq1171 r) rfl
  let h5 := pos h (eq4217 r) rfl
  let h6 := pos h (eq493 r) rfl
  let h7 := pos h (eq4218 r) rfl
  let h8 := pos h (eq4219 r) rfl
  let h9 := pos h (eq4220 r) rfl
  by
    refine h3 (r.q.shortcut 9 6 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12916 (r : Model) : Yes (asgn r) (seeds 12916) :=
  moveClause r 12916 (sparseMask 0xbb049904dc04e0079309321f7c1f7e1f801f82) (by decide +kernel) fun h =>
  let h0 := neg h (eq971 r) rfl
  let h1 := neg h (eq590 r) rfl
  let h2 := neg h (eq95 r) rfl
  let h3 := pos h (eq623 r) rfl
  let h4 := pos h (eq1178 r) rfl
  let h5 := pos h (eq4221 r) rfl
  let h6 := pos h (eq625 r) rfl
  let h7 := pos h (eq4222 r) rfl
  let h8 := pos h (eq4223 r) rfl
  let h9 := pos h (eq4224 r) rfl
  by
    refine h3 (r.q.shortcut 9 6 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12928 (r : Model) : Yes (asgn r) (seeds 12928) :=
  moveClause r 12928 (sparseMask 0xf5059b05de05e2079309401f841f861f881f8a) (by decide +kernel) fun h =>
  let h0 := neg h (eq971 r) rfl
  let h1 := neg h (eq719 r) rfl
  let h2 := neg h (eq124 r) rfl
  let h3 := pos h (eq752 r) rfl
  let h4 := pos h (eq1185 r) rfl
  let h5 := pos h (eq4225 r) rfl
  let h6 := pos h (eq754 r) rfl
  let h7 := pos h (eq4226 r) rfl
  let h8 := pos h (eq4227 r) rfl
  let h9 := pos h (eq4228 r) rfl
  by
    refine h3 (r.q.shortcut 9 6 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12937 (r : Model) : Yes (asgn r) (seeds 12937) :=
  moveClause r 12937 (sparseMask 0x127068706c406c60793094e1f8c1f8e1f90) (by decide +kernel) fun h =>
  let h0 := neg h (eq971 r) rfl
  let h1 := neg h (eq837 r) rfl
  let h2 := neg h (eq149 r) rfl
  let h3 := pos h (eq867 r) rfl
  let h4 := pos h (eq1192 r) rfl
  let h5 := pos h (eq868 r) rfl
  let h6 := pos h (eq4229 r) rfl
  let h7 := pos h (eq4230 r) rfl
  let h8 := pos h (eq4231 r) rfl
  by
    refine h3 (r.q.shortcut 9 6 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed12943 (r : Model) : Yes (asgn r) (seeds 12943) :=
  moveClause r 12943 (sparseMask 0x17906eb0793084e09641f921f94) (by decide +kernel) fun h =>
  let h0 := neg h (eq971 r) rfl
  let h1 := neg h (eq887 r) rfl
  let h2 := neg h (eq190 r) rfl
  let h3 := pos h (eq1064 r) rfl
  let h4 := pos h (eq1203 r) rfl
  let h5 := pos h (eq4232 r) rfl
  let h6 := pos h (eq4233 r) rfl
  by
    refine h3 (r.q.shortcut 9 6 7 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12950 (r : Model) : Yes (asgn r) (seeds 12950) :=
  moveClause r 12950 (sparseMask 0x1b706fd0793090e) (by decide +kernel) fun h =>
  let h0 := neg h (eq971 r) rfl
  let h1 := neg h (eq896 r) rfl
  let h2 := neg h (eq221 r) rfl
  let h3 := pos h (eq1160 r) rfl
  by
    refine h3 (r.q.shortcut 9 6 10 h0 h1 h2 ?_ ?_)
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

theorem seed12959 (r : Model) : Yes (asgn r) (seeds 12959) :=
  moveClause r 12959 (sparseMask 0x57016f01ae01b4084d08fc1f961f981f9a1f9c) (by decide +kernel) fun h =>
  let h0 := neg h (eq1064 r) rfl
  let h1 := neg h (eq185 r) rfl
  let h2 := neg h (eq45 r) rfl
  let h3 := pos h (eq216 r) rfl
  let h4 := pos h (eq1151 r) rfl
  let h5 := pos h (eq4235 r) rfl
  let h6 := pos h (eq4236 r) rfl
  let h7 := pos h (eq219 r) rfl
  let h8 := pos h (eq4237 r) rfl
  let h9 := pos h (eq4238 r) rfl
  by
    refine h3 (r.q.shortcut 9 7 0 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h7 ⟨hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 9 eb
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

end ElevenFiveSAT
