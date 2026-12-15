import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed8009 (r : Model) : Yes (asgn r) (seeds 8009) :=
  moveClause r 8009 (sparseMask 0x417045e045f046f056e05dd13a413a613a813aa13ac) (by decide +kernel) fun h =>
  let h0 := neg h (eq525 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq561 r) rfl
  let h3 := pos h (eq560 r) rfl
  let h4 := neg h (eq569 r) rfl
  let h5 := pos h (eq2556 r) rfl
  let h6 := pos h (eq2557 r) rfl
  let h7 := pos h (eq2558 r) rfl
  let h8 := pos h (eq2559 r) rfl
  let h9 := pos h (eq696 r) rfl
  let h10 := pos h (eq2560 r) rfl
  by
    refine h3 (r.q.shortcut 3 9 4 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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

theorem seed8017 (r : Model) : Yes (asgn r) (seeds 8017) :=
  moveClause r 8017 (sparseMask 0xab04000417048b065e06c313ae13b013b213b4) (by decide +kernel) fun h =>
  let h0 := neg h (eq525 r) rfl
  let h1 := neg h (eq867 r) rfl
  let h2 := neg h (eq87 r) rfl
  let h3 := pos h (eq513 r) rfl
  let h4 := neg h (eq583 r) rfl
  let h5 := pos h (eq2561 r) rfl
  let h6 := pos h (eq2562 r) rfl
  let h7 := pos h (eq2563 r) rfl
  let h8 := pos h (eq816 r) rfl
  let h9 := pos h (eq2564 r) rfl
  by
    refine h3 (r.q.shortcut 3 9 5 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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

theorem seed8023 (r : Model) : Yes (asgn r) (seeds 8023) :=
  moveClause r 8023 (sparseMask 0xaf0406041704a50736079313b613b813ba) (by decide +kernel) fun h =>
  let h0 := neg h (eq525 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq89 r) rfl
  let h3 := pos h (eq516 r) rfl
  let h4 := neg h (eq596 r) rfl
  let h5 := pos h (eq2565 r) rfl
  let h6 := pos h (eq2566 r) rfl
  let h7 := pos h (eq924 r) rfl
  let h8 := pos h (eq2567 r) rfl
  by
    refine h3 (r.q.shortcut 3 9 6 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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

theorem seed8031 (r : Model) : Yes (asgn r) (seeds 8031) :=
  moveClause r 8031 (sparseMask 0xb3040c041704bd07f8084d13bc13be) (by decide +kernel) fun h =>
  let h0 := neg h (eq525 r) rfl
  let h1 := neg h (eq1064 r) rfl
  let h2 := neg h (eq91 r) rfl
  let h3 := pos h (eq519 r) rfl
  let h4 := neg h (eq608 r) rfl
  let h5 := pos h (eq2568 r) rfl
  let h6 := pos h (eq1021 r) rfl
  let h7 := pos h (eq2569 r) rfl
  by
    refine h3 (r.q.shortcut 3 9 7 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed8036 (r : Model) : Yes (asgn r) (seeds 8036) :=
  moveClause r 8036 (sparseMask 0xb70412041704d308a408f113c0) (by decide +kernel) fun h =>
  let h0 := neg h (eq525 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq93 r) rfl
  let h3 := pos h (eq522 r) rfl
  let h4 := neg h (eq619 r) rfl
  let h5 := pos h (eq1107 r) rfl
  let h6 := pos h (eq2570 r) rfl
  by
    refine h3 (r.q.shortcut 3 9 8 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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

theorem seed8040 (r : Model) : Yes (asgn r) (seeds 8040) :=
  moveClause r 8040 (sparseMask 0xbf0417041e04f7090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq525 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq97 r) rfl
  let h3 := pos h (eq528 r) rfl
  let h4 := neg h (eq637 r) rfl
  by
    refine h3 (r.q.shortcut 3 9 10 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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

theorem seed8052 (r : Model) : Yes (asgn r) (seeds 8052) :=
  moveClause r 8052 (sparseMask 0x227022a023602d5041d043113c213c413c613c813ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq528 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq277 r) rfl
  let h3 := pos h (eq278 r) rfl
  let h4 := neg h (eq538 r) rfl
  let h5 := pos h (eq2576 r) rfl
  let h6 := pos h (eq2577 r) rfl
  let h7 := pos h (eq2578 r) rfl
  let h8 := pos h (eq2579 r) rfl
  let h9 := pos h (eq2580 r) rfl
  let h10 := pos h (eq284 r) rfl
  by
    refine h3 (r.q.shortcut 3 10 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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

theorem seed8066 (r : Model) : Yes (asgn r) (seeds 8066) :=
  moveClause r 8066 (sparseMask 0x3350338034403e3041d044d13cc13ce13d013d213d4) (by decide +kernel) fun h =>
  let h0 := neg h (eq528 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq412 r) rfl
  let h3 := pos h (eq413 r) rfl
  let h4 := neg h (eq552 r) rfl
  let h5 := pos h (eq2581 r) rfl
  let h6 := pos h (eq2582 r) rfl
  let h7 := pos h (eq2583 r) rfl
  let h8 := pos h (eq2584 r) rfl
  let h9 := pos h (eq2585 r) rfl
  let h10 := pos h (eq419 r) rfl
  by
    refine h3 (r.q.shortcut 3 10 2 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h10 ⟨hz,eb⟩

theorem seed8080 (r : Model) : Yes (asgn r) (seeds 8080) :=
  moveClause r 8080 (sparseMask 0x41d045e045f046f057005ed13d613d813da13dc13de) (by decide +kernel) fun h =>
  let h0 := neg h (eq528 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq561 r) rfl
  let h3 := pos h (eq560 r) rfl
  let h4 := neg h (eq569 r) rfl
  let h5 := pos h (eq2586 r) rfl
  let h6 := pos h (eq2587 r) rfl
  let h7 := pos h (eq2588 r) rfl
  let h8 := pos h (eq2589 r) rfl
  let h9 := pos h (eq2590 r) rfl
  let h10 := pos h (eq697 r) rfl
  by
    refine h3 (r.q.shortcut 3 10 4 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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

theorem seed8093 (r : Model) : Yes (asgn r) (seeds 8093) :=
  moveClause r 8093 (sparseMask 0xab0400041d048b066006d113e013e213e413e6) (by decide +kernel) fun h =>
  let h0 := neg h (eq528 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq87 r) rfl
  let h3 := pos h (eq513 r) rfl
  let h4 := neg h (eq583 r) rfl
  let h5 := pos h (eq2591 r) rfl
  let h6 := pos h (eq2592 r) rfl
  let h7 := pos h (eq2593 r) rfl
  let h8 := pos h (eq2594 r) rfl
  let h9 := pos h (eq817 r) rfl
  by
    refine h3 (r.q.shortcut 3 10 5 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h9 ⟨eb,hz⟩

theorem seed8101 (r : Model) : Yes (asgn r) (seeds 8101) :=
  moveClause r 8101 (sparseMask 0xaf0406041d04a50738079f13e813ea13ec) (by decide +kernel) fun h =>
  let h0 := neg h (eq528 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq89 r) rfl
  let h3 := pos h (eq516 r) rfl
  let h4 := neg h (eq596 r) rfl
  let h5 := pos h (eq2595 r) rfl
  let h6 := pos h (eq2596 r) rfl
  let h7 := pos h (eq2597 r) rfl
  let h8 := pos h (eq925 r) rfl
  by
    refine h3 (r.q.shortcut 3 10 6 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h8 ⟨eb,hz⟩

theorem seed8109 (r : Model) : Yes (asgn r) (seeds 8109) :=
  moveClause r 8109 (sparseMask 0xb3040c041d04bd07fa085713ee13f0) (by decide +kernel) fun h =>
  let h0 := neg h (eq528 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq91 r) rfl
  let h3 := pos h (eq519 r) rfl
  let h4 := neg h (eq608 r) rfl
  let h5 := pos h (eq2598 r) rfl
  let h6 := pos h (eq2599 r) rfl
  let h7 := pos h (eq1022 r) rfl
  by
    refine h3 (r.q.shortcut 3 10 7 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨eb,hz⟩

theorem seed8114 (r : Model) : Yes (asgn r) (seeds 8114) :=
  moveClause r 8114 (sparseMask 0xb70412041d04d308a608f713f2) (by decide +kernel) fun h =>
  let h0 := neg h (eq528 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq93 r) rfl
  let h3 := pos h (eq522 r) rfl
  let h4 := neg h (eq619 r) rfl
  let h5 := pos h (eq2600 r) rfl
  let h6 := pos h (eq1108 r) rfl
  by
    refine h3 (r.q.shortcut 3 10 8 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨eb,hz⟩

theorem seed8117 (r : Model) : Yes (asgn r) (seeds 8117) :=
  moveClause r 8117 (sparseMask 0xbb0418041d04e70932096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq528 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq95 r) rfl
  let h3 := pos h (eq525 r) rfl
  let h4 := neg h (eq629 r) rfl
  let h5 := pos h (eq1178 r) rfl
  by
    refine h3 (r.q.shortcut 3 10 9 h0 h1 h2 ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 3 (by decide) hz
      · exact nos r 1 3 (by decide) hz
      · exact nos r 2 3 (by decide) hz
      · exact nos r 3 3 (by decide) hz
      · exact nos r 4 3 (by decide) hz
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
      · exact h5 ⟨eb,hz⟩

theorem seed8137 (r : Model) : Yes (asgn r) (seeds 8137) :=
  moveClause r 8137 (sparseMask 0x100e30249024c053913f413f613f813fa13fc13fe) (by decide +kernel) fun h =>
  let h0 := neg h (eq115 r) rfl
  let h1 := neg h (eq2 r) rfl
  let h2 := neg h (eq294 r) rfl
  let h3 := pos h (eq295 r) rfl
  let h4 := neg h (eq670 r) rfl
  let h5 := pos h (eq2601 r) rfl
  let h6 := pos h (eq2602 r) rfl
  let h7 := pos h (eq2603 r) rfl
  let h8 := pos h (eq2604 r) rfl
  let h9 := pos h (eq2605 r) rfl
  let h10 := pos h (eq2606 r) rfl
  by
    refine h3 (r.q.shortcut 4 0 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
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
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h10 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed8155 (r : Model) : Yes (asgn r) (seeds 8155) :=
  moveClause r 8155 (sparseMask 0x6b00e30357035a055514001402140414061408140a) (by decide +kernel) fun h =>
  let h0 := neg h (eq115 r) rfl
  let h1 := neg h (eq55 r) rfl
  let h2 := neg h (eq429 r) rfl
  let h3 := pos h (eq430 r) rfl
  let h4 := neg h (eq684 r) rfl
  let h5 := pos h (eq2607 r) rfl
  let h6 := pos h (eq2608 r) rfl
  let h7 := pos h (eq2609 r) rfl
  let h8 := pos h (eq2610 r) rfl
  let h9 := pos h (eq2611 r) rfl
  let h10 := pos h (eq2612 r) rfl
  by
    refine h3 (r.q.shortcut 4 0 2 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 4 (by decide) hz
      · exact nos r 1 4 (by decide) hz
      · exact nos r 2 4 (by decide) hz
      · exact nos r 3 4 (by decide) hz
      · exact nos r 4 4 (by decide) hz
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
      · exact nos r 0 2 (by decide) hz
      · exact nos r 1 2 (by decide) hz
      · exact nos r 2 2 (by decide) hz
      · exact nos r 3 2 (by decide) hz
      · exact nos r 4 2 (by decide) hz
      · exact h5 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h6 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h10 ⟨(fun gg => neg gg),hz,eb⟩

end ElevenFiveSAT
