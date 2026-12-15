import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed9772 (r : Model) : Yes (asgn r) (seeds 9772) :=
  moveClause r 9772 (sparseMask 0xdf00e90147059c074f18001802180418061808) (by decide +kernel) fun h =>
  let h0 := neg h (eq165 r) rfl
  let h1 := neg h (eq113 r) rfl
  let h2 := neg h (eq118 r) rfl
  let h3 := pos h (eq719 r) rfl
  let h4 := neg h (eq937 r) rfl
  let h5 := pos h (eq3208 r) rfl
  let h6 := pos h (eq3209 r) rfl
  let h7 := pos h (eq3210 r) rfl
  let h8 := pos h (eq3211 r) rfl
  let h9 := pos h (eq3212 r) rfl
  by
    refine h3 (r.q.shortcut 6 0 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed9787 (r : Model) : Yes (asgn r) (seeds 9787) :=
  moveClause r 9787 (sparseMask 0x31011b014706880765180a180c180e1810) (by decide +kernel) fun h =>
  let h0 := neg h (eq165 r) rfl
  let h1 := neg h (eq26 r) rfl
  let h2 := neg h (eq143 r) rfl
  let h3 := pos h (eq837 r) rfl
  let h4 := neg h (eq948 r) rfl
  let h5 := pos h (eq3213 r) rfl
  let h6 := pos h (eq3214 r) rfl
  let h7 := pos h (eq3215 r) rfl
  let h8 := pos h (eq3216 r) rfl
  by
    refine h3 (r.q.shortcut 6 0 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed9797 (r : Model) : Yes (asgn r) (seeds 9797) :=
  moveClause r 9797 (sparseMask 0x450147014b06ec0779181218141816) (by decide +kernel) fun h =>
  let h0 := neg h (eq165 r) rfl
  let h1 := neg h (eq36 r) rfl
  let h2 := neg h (eq167 r) rfl
  let h3 := pos h (eq887 r) rfl
  let h4 := neg h (eq958 r) rfl
  let h5 := pos h (eq3217 r) rfl
  let h6 := pos h (eq3218 r) rfl
  let h7 := pos h (eq3219 r) rfl
  by
    refine h3 (r.q.shortcut 6 0 7 h0 h1 h2 ?_ ?_)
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

theorem seed9806 (r : Model) : Yes (asgn r) (seeds 9806) :=
  moveClause r 9806 (sparseMask 0x4f0147014f06f2078b1818181a) (by decide +kernel) fun h =>
  let h0 := neg h (eq165 r) rfl
  let h1 := neg h (eq41 r) rfl
  let h2 := neg h (eq169 r) rfl
  let h3 := pos h (eq890 r) rfl
  let h4 := neg h (eq967 r) rfl
  let h5 := pos h (eq3220 r) rfl
  let h6 := pos h (eq3221 r) rfl
  by
    refine h3 (r.q.shortcut 6 0 8 h0 h1 h2 ?_ ?_)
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

theorem seed9812 (r : Model) : Yes (asgn r) (seeds 9812) :=
  moveClause r 9812 (sparseMask 0x590147015306f8079b181c) (by decide +kernel) fun h =>
  let h0 := neg h (eq165 r) rfl
  let h1 := neg h (eq46 r) rfl
  let h2 := neg h (eq171 r) rfl
  let h3 := pos h (eq893 r) rfl
  let h4 := neg h (eq975 r) rfl
  let h5 := pos h (eq3222 r) rfl
  by
    refine h3 (r.q.shortcut 6 0 9 h0 h1 h2 ?_ ?_)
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

theorem seed9826 (r : Model) : Yes (asgn r) (seeds 9826) :=
  moveClause r 9826 (sparseMask 0x500390148028306e5181e1820182218241826) (by decide +kernel) fun h =>
  let h0 := neg h (eq323 r) rfl
  let h1 := neg h (eq4 r) rfl
  let h2 := neg h (eq30 r) rfl
  let h3 := pos h (eq165 r) rfl
  let h4 := neg h (eq884 r) rfl
  let h5 := pos h (eq3223 r) rfl
  let h6 := pos h (eq3224 r) rfl
  let h7 := pos h (eq3225 r) rfl
  let h8 := pos h (eq3226 r) rfl
  let h9 := pos h (eq3227 r) rfl
  by
    refine h3 (r.q.shortcut 6 1 0 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed9842 (r : Model) : Yes (asgn r) (seeds 9842) :=
  moveClause r 9842 (sparseMask 0x7502030283039207231828182a182c182e1830) (by decide +kernel) fun h =>
  let h0 := neg h (eq323 r) rfl
  let h1 := neg h (eq259 r) rfl
  let h2 := neg h (eq60 r) rfl
  let h3 := pos h (eq458 r) rfl
  let h4 := neg h (eq915 r) rfl
  let h5 := pos h (eq3228 r) rfl
  let h6 := pos h (eq3229 r) rfl
  let h7 := pos h (eq3230 r) rfl
  let h8 := pos h (eq3231 r) rfl
  let h9 := pos h (eq3232 r) rfl
  by
    refine h3 (r.q.shortcut 6 1 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed9860 (r : Model) : Yes (asgn r) (seeds 9860) :=
  moveClause r 9860 (sparseMask 0xaf02250283049a07391832183418361838183a) (by decide +kernel) fun h =>
  let h0 := neg h (eq323 r) rfl
  let h1 := neg h (eq276 r) rfl
  let h2 := neg h (eq89 r) rfl
  let h3 := pos h (eq590 r) rfl
  let h4 := neg h (eq926 r) rfl
  let h5 := pos h (eq3233 r) rfl
  let h6 := pos h (eq3234 r) rfl
  let h7 := pos h (eq3235 r) rfl
  let h8 := pos h (eq3236 r) rfl
  let h9 := pos h (eq3237 r) rfl
  by
    refine h3 (r.q.shortcut 6 1 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed9878 (r : Model) : Yes (asgn r) (seeds 9878) :=
  moveClause r 9878 (sparseMask 0xe902470283059c074f183c183e184018421844) (by decide +kernel) fun h =>
  let h0 := neg h (eq323 r) rfl
  let h1 := neg h (eq293 r) rfl
  let h2 := neg h (eq118 r) rfl
  let h3 := pos h (eq719 r) rfl
  let h4 := neg h (eq937 r) rfl
  let h5 := pos h (eq3238 r) rfl
  let h6 := pos h (eq3239 r) rfl
  let h7 := pos h (eq3240 r) rfl
  let h8 := pos h (eq3241 r) rfl
  let h9 := pos h (eq3242 r) rfl
  by
    refine h3 (r.q.shortcut 6 1 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed9894 (r : Model) : Yes (asgn r) (seeds 9894) :=
  moveClause r 9894 (sparseMask 0x11b01dd02830688076518461848184a184c) (by decide +kernel) fun h =>
  let h0 := neg h (eq323 r) rfl
  let h1 := neg h (eq240 r) rfl
  let h2 := neg h (eq143 r) rfl
  let h3 := pos h (eq837 r) rfl
  let h4 := neg h (eq948 r) rfl
  let h5 := pos h (eq3243 r) rfl
  let h6 := pos h (eq3244 r) rfl
  let h7 := pos h (eq3245 r) rfl
  let h8 := pos h (eq3246 r) rfl
  by
    refine h3 (r.q.shortcut 6 1 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed9906 (r : Model) : Yes (asgn r) (seeds 9906) :=
  moveClause r 9906 (sparseMask 0x14b01e9028306ec0779184e18501852) (by decide +kernel) fun h =>
  let h0 := neg h (eq323 r) rfl
  let h1 := neg h (eq246 r) rfl
  let h2 := neg h (eq167 r) rfl
  let h3 := pos h (eq887 r) rfl
  let h4 := neg h (eq958 r) rfl
  let h5 := pos h (eq3247 r) rfl
  let h6 := pos h (eq3248 r) rfl
  let h7 := pos h (eq3249 r) rfl
  by
    refine h3 (r.q.shortcut 6 1 7 h0 h1 h2 ?_ ?_)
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

theorem seed9914 (r : Model) : Yes (asgn r) (seeds 9914) :=
  moveClause r 9914 (sparseMask 0x14f01ef028306f2078b18541856) (by decide +kernel) fun h =>
  let h0 := neg h (eq323 r) rfl
  let h1 := neg h (eq249 r) rfl
  let h2 := neg h (eq169 r) rfl
  let h3 := pos h (eq890 r) rfl
  let h4 := neg h (eq967 r) rfl
  let h5 := pos h (eq3250 r) rfl
  let h6 := pos h (eq3251 r) rfl
  by
    refine h3 (r.q.shortcut 6 1 8 h0 h1 h2 ?_ ?_)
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

end ElevenFiveSAT
