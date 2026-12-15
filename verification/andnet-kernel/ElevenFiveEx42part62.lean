import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed9921 (r : Model) : Yes (asgn r) (seeds 9921) :=
  moveClause r 9921 (sparseMask 0x15301f5028306f8079b1858) (by decide +kernel) fun h =>
  let h0 := neg h (eq323 r) rfl
  let h1 := neg h (eq252 r) rfl
  let h2 := neg h (eq171 r) rfl
  let h3 := pos h (eq893 r) rfl
  let h4 := neg h (eq975 r) rfl
  let h5 := pos h (eq3252 r) rfl
  by
    refine h3 (r.q.shortcut 6 1 9 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h4).2.2 ⟨hz,eb⟩
      · exact (h4).2.1 ⟨hz,eb⟩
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

theorem seed9925 (r : Model) : Yes (asgn r) (seeds 9925) :=
  moveClause r 9925 (sparseMask 0x15701fb028306fe07a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq323 r) rfl
  let h1 := neg h (eq255 r) rfl
  let h2 := neg h (eq173 r) rfl
  let h3 := pos h (eq896 r) rfl
  let h4 := neg h (eq981 r) rfl
  by
    refine h3 (r.q.shortcut 6 1 10 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h4).2.2 ⟨hz,eb⟩
      · exact (h4).2.1 ⟨hz,eb⟩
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

theorem seed9941 (r : Model) : Yes (asgn r) (seeds 9941) :=
  moveClause r 9941 (sparseMask 0x39006f0148039106e5185a185c185e18601862) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := neg h (eq57 r) rfl
  let h2 := neg h (eq30 r) rfl
  let h3 := pos h (eq165 r) rfl
  let h4 := neg h (eq884 r) rfl
  let h5 := pos h (eq3253 r) rfl
  let h6 := pos h (eq3254 r) rfl
  let h7 := pos h (eq3255 r) rfl
  let h8 := pos h (eq3256 r) rfl
  let h9 := pos h (eq3257 r) rfl
  by
    refine h3 (r.q.shortcut 6 2 0 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h4).2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed9957 (r : Model) : Yes (asgn r) (seeds 9957) :=
  moveClause r 9957 (sparseMask 0xf020702840391070d186418661868186a186c) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := neg h (eq261 r) rfl
  let h2 := neg h (eq9 r) rfl
  let h3 := pos h (eq323 r) rfl
  let h4 := neg h (eq904 r) rfl
  let h5 := pos h (eq3258 r) rfl
  let h6 := pos h (eq3259 r) rfl
  let h7 := pos h (eq3260 r) rfl
  let h8 := pos h (eq3261 r) rfl
  let h9 := pos h (eq3262 r) rfl
  by
    refine h3 (r.q.shortcut 6 2 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h4).2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed9973 (r : Model) : Yes (asgn r) (seeds 9973) :=
  moveClause r 9973 (sparseMask 0xaf03330391049a0739186e1870187218741876) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := neg h (eq411 r) rfl
  let h2 := neg h (eq89 r) rfl
  let h3 := pos h (eq590 r) rfl
  let h4 := neg h (eq926 r) rfl
  let h5 := pos h (eq3263 r) rfl
  let h6 := pos h (eq3264 r) rfl
  let h7 := pos h (eq3265 r) rfl
  let h8 := pos h (eq3266 r) rfl
  let h9 := pos h (eq3267 r) rfl
  by
    refine h3 (r.q.shortcut 6 2 3 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h4).2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed9990 (r : Model) : Yes (asgn r) (seeds 9990) :=
  moveClause r 9990 (sparseMask 0xe903550391059c074f1878187a187c187e1880) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := neg h (eq428 r) rfl
  let h2 := neg h (eq118 r) rfl
  let h3 := pos h (eq719 r) rfl
  let h4 := neg h (eq937 r) rfl
  let h5 := pos h (eq3268 r) rfl
  let h6 := pos h (eq3269 r) rfl
  let h7 := pos h (eq3270 r) rfl
  let h8 := pos h (eq3271 r) rfl
  let h9 := pos h (eq3272 r) rfl
  by
    refine h3 (r.q.shortcut 6 2 4 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h4).2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed10006 (r : Model) : Yes (asgn r) (seeds 10006) :=
  moveClause r 10006 (sparseMask 0x11b02f10391068807651882188418861888) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := neg h (eq378 r) rfl
  let h2 := neg h (eq143 r) rfl
  let h3 := pos h (eq837 r) rfl
  let h4 := neg h (eq948 r) rfl
  let h5 := pos h (eq3273 r) rfl
  let h6 := pos h (eq3274 r) rfl
  let h7 := pos h (eq3275 r) rfl
  let h8 := pos h (eq3276 r) rfl
  by
    refine h3 (r.q.shortcut 6 2 5 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h4).2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact r.q.gir 6 eb
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed10018 (r : Model) : Yes (asgn r) (seeds 10018) :=
  moveClause r 10018 (sparseMask 0x14b02fd039106ec0779188a188c188e) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := neg h (eq384 r) rfl
  let h2 := neg h (eq167 r) rfl
  let h3 := pos h (eq887 r) rfl
  let h4 := neg h (eq958 r) rfl
  let h5 := pos h (eq3277 r) rfl
  let h6 := pos h (eq3278 r) rfl
  let h7 := pos h (eq3279 r) rfl
  by
    refine h3 (r.q.shortcut 6 2 7 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact r.q.gir 7 eb
      · exact (h4).2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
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
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed10029 (r : Model) : Yes (asgn r) (seeds 10029) :=
  moveClause r 10029 (sparseMask 0x14f0303039106f2078b18901892) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := neg h (eq387 r) rfl
  let h2 := neg h (eq169 r) rfl
  let h3 := pos h (eq890 r) rfl
  let h4 := neg h (eq967 r) rfl
  let h5 := pos h (eq3280 r) rfl
  let h6 := pos h (eq3281 r) rfl
  by
    refine h3 (r.q.shortcut 6 2 8 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h4).2.2 ⟨hz,eb⟩
      · exact r.q.gir 8 eb
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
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

theorem seed10036 (r : Model) : Yes (asgn r) (seeds 10036) :=
  moveClause r 10036 (sparseMask 0x1530309039106f8079b1894) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := neg h (eq390 r) rfl
  let h2 := neg h (eq171 r) rfl
  let h3 := pos h (eq893 r) rfl
  let h4 := neg h (eq975 r) rfl
  let h5 := pos h (eq3282 r) rfl
  by
    refine h3 (r.q.shortcut 6 2 9 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h4).2.2 ⟨hz,eb⟩
      · exact (h4).2.1 ⟨hz,eb⟩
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

theorem seed10041 (r : Model) : Yes (asgn r) (seeds 10041) :=
  moveClause r 10041 (sparseMask 0x157030f039106fe07a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := neg h (eq393 r) rfl
  let h2 := neg h (eq173 r) rfl
  let h3 := pos h (eq896 r) rfl
  let h4 := neg h (eq981 r) rfl
  by
    refine h3 (r.q.shortcut 6 2 10 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h4).2.2 ⟨hz,eb⟩
      · exact (h4).2.1 ⟨hz,eb⟩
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

theorem seed10057 (r : Model) : Yes (asgn r) (seeds 10057) :=
  moveClause r 10057 (sparseMask 0x3900a90148049906e518961898189a189c189e) (by decide +kernel) fun h =>
  let h0 := neg h (eq590 r) rfl
  let h1 := neg h (eq86 r) rfl
  let h2 := neg h (eq30 r) rfl
  let h3 := pos h (eq165 r) rfl
  let h4 := neg h (eq884 r) rfl
  let h5 := pos h (eq3283 r) rfl
  let h6 := pos h (eq3284 r) rfl
  let h7 := pos h (eq3285 r) rfl
  let h8 := pos h (eq3286 r) rfl
  let h9 := pos h (eq3287 r) rfl
  by
    refine h3 (r.q.shortcut 6 3 0 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h4).2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed10074 (r : Model) : Yes (asgn r) (seeds 10074) :=
  moveClause r 10074 (sparseMask 0xf022902840499070d18a018a218a418a618a8) (by decide +kernel) fun h =>
  let h0 := neg h (eq590 r) rfl
  let h1 := neg h (eq278 r) rfl
  let h2 := neg h (eq9 r) rfl
  let h3 := pos h (eq323 r) rfl
  let h4 := neg h (eq904 r) rfl
  let h5 := pos h (eq3288 r) rfl
  let h6 := pos h (eq3289 r) rfl
  let h7 := pos h (eq3290 r) rfl
  let h8 := pos h (eq3291 r) rfl
  let h9 := pos h (eq3292 r) rfl
  by
    refine h3 (r.q.shortcut 6 3 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 6 (by decide) hz
      · exact nos r 1 6 (by decide) hz
      · exact nos r 2 6 (by decide) hz
      · exact nos r 3 6 (by decide) hz
      · exact nos r 4 6 (by decide) hz
      · exact nos r 5 6 (by decide) hz
      · exact nos r 6 6 (by decide) hz
      · exact (h4).2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

end ElevenFiveSAT
