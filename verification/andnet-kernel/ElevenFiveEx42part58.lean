import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed9284 (r : Model) : Yes (asgn r) (seeds 9284) :=
  moveClause r 9284 (sparseMask 0x90229026a047f063116c016c216c416c616c8) (by decide +kernel) fun h =>
  let h0 := neg h (eq577 r) rfl
  let h1 := neg h (eq278 r) rfl
  let h2 := neg h (eq6 r) rfl
  let h3 := pos h (eq310 r) rfl
  let h4 := neg h (eq794 r) rfl
  let h5 := pos h (eq3008 r) rfl
  let h6 := pos h (eq3009 r) rfl
  let h7 := pos h (eq3010 r) rfl
  let h8 := pos h (eq3011 r) rfl
  let h9 := pos h (eq3012 r) rfl
  by
    refine h3 (r.q.shortcut 5 3 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2.2 ⟨(swap r _ _ eb),hz⟩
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
      · exact r.q.gir 5 eb
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed9301 (r : Model) : Yes (asgn r) (seeds 9301) :=
  moveClause r 9301 (sparseMask 0x7103370378047f064916ca16cc16ce16d016d2) (by decide +kernel) fun h =>
  let h0 := neg h (eq577 r) rfl
  let h1 := neg h (eq413 r) rfl
  let h2 := neg h (eq58 r) rfl
  let h3 := pos h (eq445 r) rfl
  let h4 := neg h (eq806 r) rfl
  let h5 := pos h (eq3013 r) rfl
  let h6 := pos h (eq3014 r) rfl
  let h7 := pos h (eq3015 r) rfl
  let h8 := pos h (eq3016 r) rfl
  let h9 := pos h (eq3017 r) rfl
  by
    refine h3 (r.q.shortcut 5 3 2 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact r.q.gir 5 eb
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed9314 (r : Model) : Yes (asgn r) (seeds 9314) :=
  moveClause r 9314 (sparseMask 0x11b0405047f0608069116d416d616d816da) (by decide +kernel) fun h =>
  let h0 := neg h (eq577 r) rfl
  let h1 := neg h (eq516 r) rfl
  let h2 := neg h (eq143 r) rfl
  let h3 := pos h (eq773 r) rfl
  let h4 := neg h (eq842 r) rfl
  let h5 := pos h (eq3023 r) rfl
  let h6 := pos h (eq3024 r) rfl
  let h7 := pos h (eq3025 r) rfl
  let h8 := pos h (eq3026 r) rfl
  by
    refine h3 (r.q.shortcut 5 3 6 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact r.q.gir 6 eb
      · exact (h4).2.2.2 ⟨hz,(swap r _ _ eb)⟩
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
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h8 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed9328 (r : Model) : Yes (asgn r) (seeds 9328) :=
  moveClause r 9328 (sparseMask 0x11f040b047f060e06a716dc16de16e0) (by decide +kernel) fun h =>
  let h0 := neg h (eq577 r) rfl
  let h1 := neg h (eq519 r) rfl
  let h2 := neg h (eq145 r) rfl
  let h3 := pos h (eq776 r) rfl
  let h4 := neg h (eq853 r) rfl
  let h5 := pos h (eq3027 r) rfl
  let h6 := pos h (eq3028 r) rfl
  let h7 := pos h (eq3029 r) rfl
  by
    refine h3 (r.q.shortcut 5 3 7 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2 ⟨hz,eb⟩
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
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed9339 (r : Model) : Yes (asgn r) (seeds 9339) :=
  moveClause r 9339 (sparseMask 0x1230411047f061406bb16e216e4) (by decide +kernel) fun h =>
  let h0 := neg h (eq577 r) rfl
  let h1 := neg h (eq522 r) rfl
  let h2 := neg h (eq147 r) rfl
  let h3 := pos h (eq779 r) rfl
  let h4 := neg h (eq863 r) rfl
  let h5 := pos h (eq3030 r) rfl
  let h6 := pos h (eq3031 r) rfl
  by
    refine h3 (r.q.shortcut 5 3 8 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2 ⟨hz,eb⟩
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
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed9346 (r : Model) : Yes (asgn r) (seeds 9346) :=
  moveClause r 9346 (sparseMask 0x1270417047f061a06cd16e6) (by decide +kernel) fun h =>
  let h0 := neg h (eq577 r) rfl
  let h1 := neg h (eq525 r) rfl
  let h2 := neg h (eq149 r) rfl
  let h3 := pos h (eq782 r) rfl
  let h4 := neg h (eq872 r) rfl
  let h5 := pos h (eq3032 r) rfl
  by
    refine h3 (r.q.shortcut 5 3 9 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2 ⟨hz,eb⟩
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

theorem seed9350 (r : Model) : Yes (asgn r) (seeds 9350) :=
  moveClause r 9350 (sparseMask 0x12b041d047f062006db) (by decide +kernel) fun h =>
  let h0 := neg h (eq577 r) rfl
  let h1 := neg h (eq528 r) rfl
  let h2 := neg h (eq151 r) rfl
  let h3 := pos h (eq785 r) rfl
  let h4 := neg h (eq879 r) rfl
  by
    refine h3 (r.q.shortcut 5 3 10 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2 ⟨hz,eb⟩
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

theorem seed9361 (r : Model) : Yes (asgn r) (seeds 9361) :=
  moveClause r 9361 (sparseMask 0x2f00e3011a0581060516e816ea16ec16ee16f0) (by decide +kernel) fun h =>
  let h0 := neg h (eq706 r) rfl
  let h1 := neg h (eq115 r) rfl
  let h2 := neg h (eq25 r) rfl
  let h3 := pos h (eq142 r) rfl
  let h4 := neg h (eq772 r) rfl
  let h5 := pos h (eq3033 r) rfl
  let h6 := pos h (eq3034 r) rfl
  let h7 := pos h (eq3035 r) rfl
  let h8 := pos h (eq3036 r) rfl
  let h9 := pos h (eq3037 r) rfl
  by
    refine h3 (r.q.shortcut 5 4 0 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2.2 ⟨(swap r _ _ eb),hz⟩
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
      · exact r.q.gir 5 eb
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed9373 (r : Model) : Yes (asgn r) (seeds 9373) :=
  moveClause r 9373 (sparseMask 0x9024b026a0581063116f216f416f616f816fa) (by decide +kernel) fun h =>
  let h0 := neg h (eq706 r) rfl
  let h1 := neg h (eq295 r) rfl
  let h2 := neg h (eq6 r) rfl
  let h3 := pos h (eq310 r) rfl
  let h4 := neg h (eq794 r) rfl
  let h5 := pos h (eq3038 r) rfl
  let h6 := pos h (eq3039 r) rfl
  let h7 := pos h (eq3040 r) rfl
  let h8 := pos h (eq3041 r) rfl
  let h9 := pos h (eq3042 r) rfl
  by
    refine h3 (r.q.shortcut 5 4 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2.2 ⟨(swap r _ _ eb),hz⟩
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
      · exact r.q.gir 5 eb
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed9384 (r : Model) : Yes (asgn r) (seeds 9384) :=
  moveClause r 9384 (sparseMask 0xab046104800581066116fc16fe170017021704) (by decide +kernel) fun h =>
  let h0 := neg h (eq706 r) rfl
  let h1 := neg h (eq562 r) rfl
  let h2 := neg h (eq87 r) rfl
  let h3 := pos h (eq577 r) rfl
  let h4 := neg h (eq818 r) rfl
  let h5 := pos h (eq3048 r) rfl
  let h6 := pos h (eq3049 r) rfl
  let h7 := pos h (eq3050 r) rfl
  let h8 := pos h (eq3051 r) rfl
  let h9 := pos h (eq3052 r) rfl
  by
    refine h3 (r.q.shortcut 5 4 3 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2.2 ⟨(swap r _ _ eb),hz⟩
      · exact (h4).2.2.2.1 ⟨(swap r _ _ eb),hz⟩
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
      · exact r.q.gir 5 eb
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed9393 (r : Model) : Yes (asgn r) (seeds 9393) :=
  moveClause r 9393 (sparseMask 0x11b050d05810608069117061708170a170c) (by decide +kernel) fun h =>
  let h0 := neg h (eq706 r) rfl
  let h1 := neg h (eq648 r) rfl
  let h2 := neg h (eq143 r) rfl
  let h3 := pos h (eq773 r) rfl
  let h4 := neg h (eq842 r) rfl
  let h5 := pos h (eq3053 r) rfl
  let h6 := pos h (eq3054 r) rfl
  let h7 := pos h (eq3055 r) rfl
  let h8 := pos h (eq3056 r) rfl
  by
    refine h3 (r.q.shortcut 5 4 6 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact r.q.gir 6 eb
      · exact (h4).2.2.2 ⟨hz,(swap r _ _ eb)⟩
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
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h8 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed9400 (r : Model) : Yes (asgn r) (seeds 9400) :=
  moveClause r 9400 (sparseMask 0x11f05130581060e06a7170e17101712) (by decide +kernel) fun h =>
  let h0 := neg h (eq706 r) rfl
  let h1 := neg h (eq651 r) rfl
  let h2 := neg h (eq145 r) rfl
  let h3 := pos h (eq776 r) rfl
  let h4 := neg h (eq853 r) rfl
  let h5 := pos h (eq3057 r) rfl
  let h6 := pos h (eq3058 r) rfl
  let h7 := pos h (eq3059 r) rfl
  by
    refine h3 (r.q.shortcut 5 4 7 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2 ⟨hz,eb⟩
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
      · exact h5 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed9410 (r : Model) : Yes (asgn r) (seeds 9410) :=
  moveClause r 9410 (sparseMask 0x127051f0581061a06cd1714) (by decide +kernel) fun h =>
  let h0 := neg h (eq706 r) rfl
  let h1 := neg h (eq657 r) rfl
  let h2 := neg h (eq149 r) rfl
  let h3 := pos h (eq782 r) rfl
  let h4 := neg h (eq872 r) rfl
  let h5 := pos h (eq3062 r) rfl
  by
    refine h3 (r.q.shortcut 5 4 9 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2 ⟨hz,eb⟩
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

theorem seed9414 (r : Model) : Yes (asgn r) (seeds 9414) :=
  moveClause r 9414 (sparseMask 0x12b05250581062006db) (by decide +kernel) fun h =>
  let h0 := neg h (eq706 r) rfl
  let h1 := neg h (eq660 r) rfl
  let h2 := neg h (eq151 r) rfl
  let h3 := pos h (eq785 r) rfl
  let h4 := neg h (eq879 r) rfl
  by
    refine h3 (r.q.shortcut 5 4 10 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2 ⟨hz,eb⟩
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

theorem seed9424 (r : Model) : Yes (asgn r) (seeds 9424) :=
  moveClause r 9424 (sparseMask 0x2f011a011e01470605060717161718171a171c) (by decide +kernel) fun h =>
  let h0 := neg h (eq773 r) rfl
  let h1 := neg h (eq165 r) rfl
  let h2 := neg h (eq25 r) rfl
  let h3 := pos h (eq142 r) rfl
  let h4 := neg h (eq772 r) rfl
  let h5 := pos h (eq144 r) rfl
  let h6 := pos h (eq3063 r) rfl
  let h7 := pos h (eq3064 r) rfl
  let h8 := pos h (eq3065 r) rfl
  let h9 := pos h (eq3066 r) rfl
  by
    refine h3 (r.q.shortcut 5 6 0 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2.2 ⟨(swap r _ _ eb),hz⟩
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
      · exact r.q.gir 5 eb
      · exact h5 ⟨hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed9435 (r : Model) : Yes (asgn r) (seeds 9435) :=
  moveClause r 9435 (sparseMask 0x9026a026c028306070631171e172017221724) (by decide +kernel) fun h =>
  let h0 := neg h (eq773 r) rfl
  let h1 := neg h (eq323 r) rfl
  let h2 := neg h (eq6 r) rfl
  let h3 := pos h (eq310 r) rfl
  let h4 := neg h (eq794 r) rfl
  let h5 := pos h (eq311 r) rfl
  let h6 := pos h (eq3067 r) rfl
  let h7 := pos h (eq3068 r) rfl
  let h8 := pos h (eq3069 r) rfl
  let h9 := pos h (eq3070 r) rfl
  by
    refine h3 (r.q.shortcut 5 6 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 5 (by decide) hz
      · exact nos r 1 5 (by decide) hz
      · exact nos r 2 5 (by decide) hz
      · exact nos r 3 5 (by decide) hz
      · exact nos r 4 5 (by decide) hz
      · exact nos r 5 5 (by decide) hz
      · exact (h4).2.2.2.2 ⟨(swap r _ _ eb),hz⟩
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
      · exact r.q.gir 5 eb
      · exact h5 ⟨hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

end ElevenFiveSAT
