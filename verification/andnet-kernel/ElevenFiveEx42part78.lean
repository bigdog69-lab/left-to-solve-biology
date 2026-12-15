import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed12497 (r : Model) : Yes (asgn r) (seeds 12497) :=
  moveClause r 12497 (sparseMask 0xbb033303d304dc09321e901e921e941e961e98) (by decide +kernel) fun h =>
  let h0 := neg h (eq491 r) rfl
  let h1 := neg h (eq411 r) rfl
  let h2 := neg h (eq95 r) rfl
  let h3 := pos h (eq623 r) rfl
  let h4 := pos h (eq1178 r) rfl
  let h5 := pos h (eq4103 r) rfl
  let h6 := pos h (eq4104 r) rfl
  let h7 := pos h (eq4105 r) rfl
  let h8 := pos h (eq4106 r) rfl
  let h9 := pos h (eq4107 r) rfl
  by
    refine h3 (r.q.shortcut 9 2 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12515 (r : Model) : Yes (asgn r) (seeds 12515) :=
  moveClause r 12515 (sparseMask 0xf5035503d305de09401e9a1e9c1e9e1ea01ea2) (by decide +kernel) fun h =>
  let h0 := neg h (eq491 r) rfl
  let h1 := neg h (eq428 r) rfl
  let h2 := neg h (eq124 r) rfl
  let h3 := pos h (eq752 r) rfl
  let h4 := pos h (eq1185 r) rfl
  let h5 := pos h (eq4108 r) rfl
  let h6 := pos h (eq4109 r) rfl
  let h7 := pos h (eq4110 r) rfl
  let h8 := pos h (eq4111 r) rfl
  let h9 := pos h (eq4112 r) rfl
  by
    refine h3 (r.q.shortcut 9 2 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12531 (r : Model) : Yes (asgn r) (seeds 12531) :=
  moveClause r 12531 (sparseMask 0x12702f103d306c4094e1ea41ea61ea81eaa) (by decide +kernel) fun h =>
  let h0 := neg h (eq491 r) rfl
  let h1 := neg h (eq378 r) rfl
  let h2 := neg h (eq149 r) rfl
  let h3 := pos h (eq867 r) rfl
  let h4 := pos h (eq1192 r) rfl
  let h5 := pos h (eq4113 r) rfl
  let h6 := pos h (eq4114 r) rfl
  let h7 := pos h (eq4115 r) rfl
  let h8 := pos h (eq4116 r) rfl
  by
    refine h3 (r.q.shortcut 9 2 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12543 (r : Model) : Yes (asgn r) (seeds 12543) :=
  moveClause r 12543 (sparseMask 0x15302f703d30794095a1eac1eae1eb0) (by decide +kernel) fun h =>
  let h0 := neg h (eq491 r) rfl
  let h1 := neg h (eq381 r) rfl
  let h2 := neg h (eq171 r) rfl
  let h3 := pos h (eq971 r) rfl
  let h4 := pos h (eq1198 r) rfl
  let h5 := pos h (eq4117 r) rfl
  let h6 := pos h (eq4118 r) rfl
  let h7 := pos h (eq4119 r) rfl
  by
    refine h3 (r.q.shortcut 9 2 6 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12553 (r : Model) : Yes (asgn r) (seeds 12553) :=
  moveClause r 12553 (sparseMask 0x17902fd03d3084e09641eb21eb4) (by decide +kernel) fun h =>
  let h0 := neg h (eq491 r) rfl
  let h1 := neg h (eq384 r) rfl
  let h2 := neg h (eq190 r) rfl
  let h3 := pos h (eq1064 r) rfl
  let h4 := pos h (eq1203 r) rfl
  let h5 := pos h (eq4120 r) rfl
  let h6 := pos h (eq4121 r) rfl
  by
    refine h3 (r.q.shortcut 9 2 7 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12559 (r : Model) : Yes (asgn r) (seeds 12559) :=
  moveClause r 12559 (sparseMask 0x199030303d308f2096c1eb6) (by decide +kernel) fun h =>
  let h0 := neg h (eq491 r) rfl
  let h1 := neg h (eq387 r) rfl
  let h2 := neg h (eq206 r) rfl
  let h3 := pos h (eq1146 r) rfl
  let h4 := pos h (eq1207 r) rfl
  let h5 := pos h (eq4122 r) rfl
  by
    refine h3 (r.q.shortcut 9 2 8 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12563 (r : Model) : Yes (asgn r) (seeds 12563) :=
  moveClause r 12563 (sparseMask 0x1b7030f03d3090e) (by decide +kernel) fun h =>
  let h0 := neg h (eq491 r) rfl
  let h1 := neg h (eq393 r) rfl
  let h2 := neg h (eq221 r) rfl
  let h3 := pos h (eq1160 r) rfl
  by
    refine h3 (r.q.shortcut 9 2 10 h0 h1 h2 ?_ ?_)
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

theorem seed12574 (r : Model) : Yes (asgn r) (seeds 12574) :=
  moveClause r 12574 (sparseMask 0x5700a901ae04db08fc1eb81eba1ebc1ebe1ec0) (by decide +kernel) fun h =>
  let h0 := neg h (eq623 r) rfl
  let h1 := neg h (eq86 r) rfl
  let h2 := neg h (eq45 r) rfl
  let h3 := pos h (eq216 r) rfl
  let h4 := pos h (eq1151 r) rfl
  let h5 := pos h (eq4123 r) rfl
  let h6 := pos h (eq4124 r) rfl
  let h7 := pos h (eq4125 r) rfl
  let h8 := pos h (eq4126 r) rfl
  let h9 := pos h (eq4127 r) rfl
  by
    refine h3 (r.q.shortcut 9 3 0 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12591 (r : Model) : Yes (asgn r) (seeds 12591) :=
  moveClause r 12591 (sparseMask 0x21022902c604db09161ec21ec41ec61ec81eca) (by decide +kernel) fun h =>
  let h0 := neg h (eq623 r) rfl
  let h1 := neg h (eq278 r) rfl
  let h2 := neg h (eq18 r) rfl
  let h3 := pos h (eq356 r) rfl
  let h4 := pos h (eq1164 r) rfl
  let h5 := pos h (eq4128 r) rfl
  let h6 := pos h (eq4129 r) rfl
  let h7 := pos h (eq4130 r) rfl
  let h8 := pos h (eq4131 r) rfl
  let h9 := pos h (eq4132 r) rfl
  by
    refine h3 (r.q.shortcut 9 3 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12610 (r : Model) : Yes (asgn r) (seeds 12610) :=
  moveClause r 12610 (sparseMask 0x81033703d404db09241ecc1ece1ed01ed21ed4) (by decide +kernel) fun h =>
  let h0 := neg h (eq623 r) rfl
  let h1 := neg h (eq413 r) rfl
  let h2 := neg h (eq66 r) rfl
  let h3 := pos h (eq491 r) rfl
  let h4 := pos h (eq1171 r) rfl
  let h5 := pos h (eq4133 r) rfl
  let h6 := pos h (eq4134 r) rfl
  let h7 := pos h (eq4135 r) rfl
  let h8 := pos h (eq4136 r) rfl
  let h9 := pos h (eq4137 r) rfl
  by
    refine h3 (r.q.shortcut 9 3 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed12629 (r : Model) : Yes (asgn r) (seeds 12629) :=
  moveClause r 12629 (sparseMask 0xf5045d04db05de09401ed61ed81eda1edc1ede) (by decide +kernel) fun h =>
  let h0 := neg h (eq623 r) rfl
  let h1 := neg h (eq560 r) rfl
  let h2 := neg h (eq124 r) rfl
  let h3 := pos h (eq752 r) rfl
  let h4 := pos h (eq1185 r) rfl
  let h5 := pos h (eq4138 r) rfl
  let h6 := pos h (eq4139 r) rfl
  let h7 := pos h (eq4140 r) rfl
  let h8 := pos h (eq4141 r) rfl
  let h9 := pos h (eq4142 r) rfl
  by
    refine h3 (r.q.shortcut 9 3 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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
