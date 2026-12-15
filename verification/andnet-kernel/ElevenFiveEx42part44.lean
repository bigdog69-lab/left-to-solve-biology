import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed7050 (r : Model) : Yes (asgn r) (seeds 7050) :=
  moveClause r 7050 (sparseMask 0x303035603570367055005c911201122112411261128) (by decide +kernel) fun h =>
  let h0 := neg h (eq387 r) rfl
  let h1 := neg h (eq742 r) rfl
  let h2 := neg h (eq429 r) rfl
  let h3 := pos h (eq428 r) rfl
  let h4 := neg h (eq437 r) rfl
  let h5 := pos h (eq2214 r) rfl
  let h6 := pos h (eq2215 r) rfl
  let h7 := pos h (eq2216 r) rfl
  let h8 := pos h (eq681 r) rfl
  let h9 := pos h (eq2217 r) rfl
  let h10 := pos h (eq2218 r) rfl
  by
    refine h3 (r.q.shortcut 2 8 4 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨eb,hz⟩
      · exact h9 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h10 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed7062 (r : Model) : Yes (asgn r) (seeds 7062) :=
  moveClause r 7062 (sparseMask 0x7102f203030383064406b1112a112c112e1130) (by decide +kernel) fun h =>
  let h0 := neg h (eq387 r) rfl
  let h1 := neg h (eq858 r) rfl
  let h2 := neg h (eq58 r) rfl
  let h3 := pos h (eq378 r) rfl
  let h4 := neg h (eq451 r) rfl
  let h5 := pos h (eq2219 r) rfl
  let h6 := pos h (eq2220 r) rfl
  let h7 := pos h (eq803 r) rfl
  let h8 := pos h (eq2221 r) rfl
  let h9 := pos h (eq2222 r) rfl
  by
    refine h3 (r.q.shortcut 2 8 5 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact r.q.gir 5 eb
      · exact (h4).2.2.2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨eb,hz⟩
      · exact h8 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h9 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed7072 (r : Model) : Yes (asgn r) (seeds 7072) :=
  moveClause r 7072 (sparseMask 0x7502f80303039d071e0783113211341136) (by decide +kernel) fun h =>
  let h0 := neg h (eq387 r) rfl
  let h1 := neg h (eq963 r) rfl
  let h2 := neg h (eq60 r) rfl
  let h3 := pos h (eq381 r) rfl
  let h4 := neg h (eq464 r) rfl
  let h5 := pos h (eq2223 r) rfl
  let h6 := pos h (eq912 r) rfl
  let h7 := pos h (eq2224 r) rfl
  let h8 := pos h (eq2225 r) rfl
  by
    refine h3 (r.q.shortcut 2 8 6 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact r.q.gir 6 eb
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h8 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed7078 (r : Model) : Yes (asgn r) (seeds 7078) :=
  moveClause r 7078 (sparseMask 0x7902fe030303b507e2083f1138113a) (by decide +kernel) fun h =>
  let h0 := neg h (eq387 r) rfl
  let h1 := neg h (eq1057 r) rfl
  let h2 := neg h (eq62 r) rfl
  let h3 := pos h (eq384 r) rfl
  let h4 := neg h (eq476 r) rfl
  let h5 := pos h (eq1010 r) rfl
  let h6 := pos h (eq2226 r) rfl
  let h7 := pos h (eq2227 r) rfl
  by
    refine h3 (r.q.shortcut 2 8 7 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.2.1 ⟨hz,eb⟩
      · exact r.q.gir 7 eb
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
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
      · exact h5 ⟨eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed7082 (r : Model) : Yes (asgn r) (seeds 7082) :=
  moveClause r 7082 (sparseMask 0x810303030a03df0871113c) (by decide +kernel) fun h =>
  let h0 := neg h (eq387 r) rfl
  let h1 := neg h (eq1082 r) rfl
  let h2 := neg h (eq66 r) rfl
  let h3 := pos h (eq390 r) rfl
  let h4 := neg h (eq497 r) rfl
  let h5 := pos h (eq2228 r) rfl
  by
    refine h3 (r.q.shortcut 2 8 9 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.2.1 ⟨hz,eb⟩
      · exact (h4).2.2.1 ⟨hz,eb⟩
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

theorem seed7086 (r : Model) : Yes (asgn r) (seeds 7086) :=
  moveClause r 7086 (sparseMask 0x850303031003ef0877) (by decide +kernel) fun h =>
  let h0 := neg h (eq387 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq68 r) rfl
  let h3 := pos h (eq393 r) rfl
  let h4 := neg h (eq505 r) rfl
  by
    refine h3 (r.q.shortcut 2 8 10 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.2.1 ⟨hz,eb⟩
      · exact (h4).2.2.1 ⟨hz,eb⟩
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

theorem seed7096 (r : Model) : Yes (asgn r) (seeds 7096) :=
  moveClause r 7096 (sparseMask 0x6d0070008401ad02ef0309113e1140114211441146) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq216 r) rfl
  let h2 := neg h (eq56 r) rfl
  let h3 := pos h (eq57 r) rfl
  let h4 := neg h (eq377 r) rfl
  let h5 := pos h (eq2229 r) rfl
  let h6 := pos h (eq2230 r) rfl
  let h7 := pos h (eq2231 r) rfl
  let h8 := pos h (eq2232 r) rfl
  let h9 := pos h (eq67 r) rfl
  let h10 := pos h (eq2233 r) rfl
  by
    refine h3 (r.q.shortcut 2 9 0 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩
      · exact h10 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed7105 (r : Model) : Yes (asgn r) (seeds 7105) :=
  moveClause r 7105 (sparseMask 0x2050208021202c5030903231148114a114c114e1150) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq260 r) rfl
  let h3 := pos h (eq261 r) rfl
  let h4 := neg h (eq403 r) rfl
  let h5 := pos h (eq2234 r) rfl
  let h6 := pos h (eq2235 r) rfl
  let h7 := pos h (eq2236 r) rfl
  let h8 := pos h (eq2237 r) rfl
  let h9 := pos h (eq266 r) rfl
  let h10 := pos h (eq2238 r) rfl
  by
    refine h3 (r.q.shortcut 2 9 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩
      · exact h10 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed7117 (r : Model) : Yes (asgn r) (seeds 7117) :=
  moveClause r 7117 (sparseMask 0x309033403350345044a04db1152115411561158115a) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq412 r) rfl
  let h3 := pos h (eq411 r) rfl
  let h4 := neg h (eq420 r) rfl
  let h5 := pos h (eq2239 r) rfl
  let h6 := pos h (eq2240 r) rfl
  let h7 := pos h (eq2241 r) rfl
  let h8 := pos h (eq2242 r) rfl
  let h9 := pos h (eq550 r) rfl
  let h10 := pos h (eq2243 r) rfl
  by
    refine h3 (r.q.shortcut 2 9 3 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h9 ⟨eb,hz⟩
      · exact h10 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed7130 (r : Model) : Yes (asgn r) (seeds 7130) :=
  moveClause r 7130 (sparseMask 0x309035603570367055205dd115c115e116011621164) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq429 r) rfl
  let h3 := pos h (eq428 r) rfl
  let h4 := neg h (eq437 r) rfl
  let h5 := pos h (eq2244 r) rfl
  let h6 := pos h (eq2245 r) rfl
  let h7 := pos h (eq2246 r) rfl
  let h8 := pos h (eq2247 r) rfl
  let h9 := pos h (eq682 r) rfl
  let h10 := pos h (eq2248 r) rfl
  by
    refine h3 (r.q.shortcut 2 9 4 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h9 ⟨eb,hz⟩
      · exact h10 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed7140 (r : Model) : Yes (asgn r) (seeds 7140) :=
  moveClause r 7140 (sparseMask 0x7102f203090383064606c311661168116a116c) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq867 r) rfl
  let h2 := neg h (eq58 r) rfl
  let h3 := pos h (eq378 r) rfl
  let h4 := neg h (eq451 r) rfl
  let h5 := pos h (eq2249 r) rfl
  let h6 := pos h (eq2250 r) rfl
  let h7 := pos h (eq2251 r) rfl
  let h8 := pos h (eq804 r) rfl
  let h9 := pos h (eq2252 r) rfl
  by
    refine h3 (r.q.shortcut 2 9 5 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact r.q.gir 5 eb
      · exact (h4).2.2.2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨eb,hz⟩
      · exact h9 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed7147 (r : Model) : Yes (asgn r) (seeds 7147) :=
  moveClause r 7147 (sparseMask 0x7502f80309039d07200793116e11701172) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq60 r) rfl
  let h3 := pos h (eq381 r) rfl
  let h4 := neg h (eq464 r) rfl
  let h5 := pos h (eq2253 r) rfl
  let h6 := pos h (eq2254 r) rfl
  let h7 := pos h (eq913 r) rfl
  let h8 := pos h (eq2255 r) rfl
  by
    refine h3 (r.q.shortcut 2 9 6 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact r.q.gir 6 eb
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨eb,hz⟩
      · exact h8 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed7154 (r : Model) : Yes (asgn r) (seeds 7154) :=
  moveClause r 7154 (sparseMask 0x7d0304030903cb089208f11174) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq64 r) rfl
  let h3 := pos h (eq387 r) rfl
  let h4 := neg h (eq487 r) rfl
  let h5 := pos h (eq1098 r) rfl
  let h6 := pos h (eq2258 r) rfl
  by
    refine h3 (r.q.shortcut 2 9 8 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.2.1 ⟨hz,eb⟩
      · exact (h4).2.2.1 ⟨hz,eb⟩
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
      · exact h5 ⟨eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed7158 (r : Model) : Yes (asgn r) (seeds 7158) :=
  moveClause r 7158 (sparseMask 0x850309031003ef090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq68 r) rfl
  let h3 := pos h (eq393 r) rfl
  let h4 := neg h (eq505 r) rfl
  by
    refine h3 (r.q.shortcut 2 9 10 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2 ⟨hz,eb⟩
      · exact (h4).2.2.2.1 ⟨hz,eb⟩
      · exact (h4).2.2.1 ⟨hz,eb⟩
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

theorem seed7167 (r : Model) : Yes (asgn r) (seeds 7167) :=
  moveClause r 7167 (sparseMask 0x6d0070008801c102ef030f11761178117a117c117e) (by decide +kernel) fun h =>
  let h0 := neg h (eq393 r) rfl
  let h1 := neg h (eq226 r) rfl
  let h2 := neg h (eq56 r) rfl
  let h3 := pos h (eq57 r) rfl
  let h4 := neg h (eq377 r) rfl
  let h5 := pos h (eq2259 r) rfl
  let h6 := pos h (eq2260 r) rfl
  let h7 := pos h (eq2261 r) rfl
  let h8 := pos h (eq2262 r) rfl
  let h9 := pos h (eq2263 r) rfl
  let h10 := pos h (eq69 r) rfl
  by
    refine h3 (r.q.shortcut 2 10 0 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h10 ⟨hz,eb⟩

theorem seed7179 (r : Model) : Yes (asgn r) (seeds 7179) :=
  moveClause r 7179 (sparseMask 0x2050208021402d5030f032311801182118411861188) (by decide +kernel) fun h =>
  let h0 := neg h (eq393 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq260 r) rfl
  let h3 := pos h (eq261 r) rfl
  let h4 := neg h (eq403 r) rfl
  let h5 := pos h (eq2264 r) rfl
  let h6 := pos h (eq2265 r) rfl
  let h7 := pos h (eq2266 r) rfl
  let h8 := pos h (eq2267 r) rfl
  let h9 := pos h (eq2268 r) rfl
  let h10 := pos h (eq267 r) rfl
  by
    refine h3 (r.q.shortcut 2 10 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.2.1 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h10 ⟨hz,eb⟩

theorem seed7187 (r : Model) : Yes (asgn r) (seeds 7187) :=
  moveClause r 7187 (sparseMask 0x30f033403350345044c04eb118a118c118e11901192) (by decide +kernel) fun h =>
  let h0 := neg h (eq393 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq412 r) rfl
  let h3 := pos h (eq411 r) rfl
  let h4 := neg h (eq420 r) rfl
  let h5 := pos h (eq2269 r) rfl
  let h6 := pos h (eq2270 r) rfl
  let h7 := pos h (eq2271 r) rfl
  let h8 := pos h (eq2272 r) rfl
  let h9 := pos h (eq2273 r) rfl
  let h10 := pos h (eq551 r) rfl
  by
    refine h3 (r.q.shortcut 2 10 3 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h9 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h10 ⟨eb,hz⟩

theorem seed7199 (r : Model) : Yes (asgn r) (seeds 7199) :=
  moveClause r 7199 (sparseMask 0x30f035603570367055405ed119411961198119a119c) (by decide +kernel) fun h =>
  let h0 := neg h (eq393 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq429 r) rfl
  let h3 := pos h (eq428 r) rfl
  let h4 := neg h (eq437 r) rfl
  let h5 := pos h (eq2274 r) rfl
  let h6 := pos h (eq2275 r) rfl
  let h7 := pos h (eq2276 r) rfl
  let h8 := pos h (eq2277 r) rfl
  let h9 := pos h (eq2278 r) rfl
  let h10 := pos h (eq683 r) rfl
  by
    refine h3 (r.q.shortcut 2 10 4 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact (h4).2.2.2.2.2 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).2.1 ⟨hz,(swap r _ _ eb)⟩
      · exact (h4).1 ⟨hz,(swap r _ _ eb)⟩
    · intro z hz eb
      apply Classical.byContradiction
      intro neg
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h9 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h10 ⟨eb,hz⟩

end ElevenFiveSAT
