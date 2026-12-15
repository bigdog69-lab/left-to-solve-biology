import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed10404 (r : Model) : Yes (asgn r) (seeds 10404) :=
  moveClause r 10404 (sparseMask 0x750392039803bf06f10723197419761978197a) (by decide +kernel) fun h =>
  let h0 := neg h (eq890 r) rfl
  let h1 := neg h (eq481 r) rfl
  let h2 := neg h (eq60 r) rfl
  let h3 := pos h (eq458 r) rfl
  let h4 := neg h (eq915 r) rfl
  let h5 := pos h (eq3403 r) rfl
  let h6 := pos h (eq3404 r) rfl
  let h7 := pos h (eq461 r) rfl
  let h8 := pos h (eq3405 r) rfl
  let h9 := pos h (eq3406 r) rfl
  by
    refine h3 (r.q.shortcut 6 8 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed10413 (r : Model) : Yes (asgn r) (seeds 10413) :=
  moveClause r 10413 (sparseMask 0xaf049a04a004c706f10739197c197e19801982) (by decide +kernel) fun h =>
  let h0 := neg h (eq890 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq89 r) rfl
  let h3 := pos h (eq590 r) rfl
  let h4 := neg h (eq926 r) rfl
  let h5 := pos h (eq3407 r) rfl
  let h6 := pos h (eq3408 r) rfl
  let h7 := pos h (eq593 r) rfl
  let h8 := pos h (eq3409 r) rfl
  let h9 := pos h (eq3410 r) rfl
  by
    refine h3 (r.q.shortcut 6 8 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed10424 (r : Model) : Yes (asgn r) (seeds 10424) :=
  moveClause r 10424 (sparseMask 0xe9059c05a205c906f1074f198419861988198a) (by decide +kernel) fun h =>
  let h0 := neg h (eq890 r) rfl
  let h1 := neg h (eq742 r) rfl
  let h2 := neg h (eq118 r) rfl
  let h3 := pos h (eq719 r) rfl
  let h4 := neg h (eq937 r) rfl
  let h5 := pos h (eq3411 r) rfl
  let h6 := pos h (eq3412 r) rfl
  let h7 := pos h (eq722 r) rfl
  let h8 := pos h (eq3413 r) rfl
  let h9 := pos h (eq3414 r) rfl
  by
    refine h3 (r.q.shortcut 6 8 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed10433 (r : Model) : Yes (asgn r) (seeds 10433) :=
  moveClause r 10433 (sparseMask 0x15306f106f8079b0871198c) (by decide +kernel) fun h =>
  let h0 := neg h (eq890 r) rfl
  let h1 := neg h (eq1082 r) rfl
  let h2 := neg h (eq171 r) rfl
  let h3 := pos h (eq893 r) rfl
  let h4 := neg h (eq975 r) rfl
  let h5 := pos h (eq3420 r) rfl
  by
    refine h3 (r.q.shortcut 6 8 9 h0 h1 h2 ?_ ?_)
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

theorem seed10437 (r : Model) : Yes (asgn r) (seeds 10437) :=
  moveClause r 10437 (sparseMask 0x15706f106fe07a70877) (by decide +kernel) fun h =>
  let h0 := neg h (eq890 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq173 r) rfl
  let h3 := pos h (eq896 r) rfl
  let h4 := neg h (eq981 r) rfl
  by
    refine h3 (r.q.shortcut 6 8 10 h0 h1 h2 ?_ ?_)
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

theorem seed10445 (r : Model) : Yes (asgn r) (seeds 10445) :=
  moveClause r 10445 (sparseMask 0x390148015601ad06e506f7198e199019921994) (by decide +kernel) fun h =>
  let h0 := neg h (eq893 r) rfl
  let h1 := neg h (eq216 r) rfl
  let h2 := neg h (eq30 r) rfl
  let h3 := pos h (eq165 r) rfl
  let h4 := neg h (eq884 r) rfl
  let h5 := pos h (eq3421 r) rfl
  let h6 := pos h (eq3422 r) rfl
  let h7 := pos h (eq3423 r) rfl
  let h8 := pos h (eq172 r) rfl
  let h9 := pos h (eq3424 r) rfl
  by
    refine h3 (r.q.shortcut 6 9 0 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed10456 (r : Model) : Yes (asgn r) (seeds 10456) :=
  moveClause r 10456 (sparseMask 0x750392039a03d306f7072319961998199a199c) (by decide +kernel) fun h =>
  let h0 := neg h (eq893 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq60 r) rfl
  let h3 := pos h (eq458 r) rfl
  let h4 := neg h (eq915 r) rfl
  let h5 := pos h (eq3429 r) rfl
  let h6 := pos h (eq3430 r) rfl
  let h7 := pos h (eq3431 r) rfl
  let h8 := pos h (eq462 r) rfl
  let h9 := pos h (eq3432 r) rfl
  by
    refine h3 (r.q.shortcut 6 9 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed10463 (r : Model) : Yes (asgn r) (seeds 10463) :=
  moveClause r 10463 (sparseMask 0xaf049a04a204db06f70739199e19a019a219a4) (by decide +kernel) fun h =>
  let h0 := neg h (eq893 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq89 r) rfl
  let h3 := pos h (eq590 r) rfl
  let h4 := neg h (eq926 r) rfl
  let h5 := pos h (eq3433 r) rfl
  let h6 := pos h (eq3434 r) rfl
  let h7 := pos h (eq3435 r) rfl
  let h8 := pos h (eq594 r) rfl
  let h9 := pos h (eq3436 r) rfl
  by
    refine h3 (r.q.shortcut 6 9 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed10473 (r : Model) : Yes (asgn r) (seeds 10473) :=
  moveClause r 10473 (sparseMask 0xe9059c05a405dd06f7074f19a619a819aa19ac) (by decide +kernel) fun h =>
  let h0 := neg h (eq893 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq118 r) rfl
  let h3 := pos h (eq719 r) rfl
  let h4 := neg h (eq937 r) rfl
  let h5 := pos h (eq3437 r) rfl
  let h6 := pos h (eq3438 r) rfl
  let h7 := pos h (eq3439 r) rfl
  let h8 := pos h (eq723 r) rfl
  let h9 := pos h (eq3440 r) rfl
  by
    refine h3 (r.q.shortcut 6 9 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed10478 (r : Model) : Yes (asgn r) (seeds 10478) :=
  moveClause r 10478 (sparseMask 0x11b0688068e06c306f7076519ae19b019b2) (by decide +kernel) fun h =>
  let h0 := neg h (eq893 r) rfl
  let h1 := neg h (eq867 r) rfl
  let h2 := neg h (eq143 r) rfl
  let h3 := pos h (eq837 r) rfl
  let h4 := neg h (eq948 r) rfl
  let h5 := pos h (eq3441 r) rfl
  let h6 := pos h (eq3442 r) rfl
  let h7 := pos h (eq840 r) rfl
  let h8 := pos h (eq3443 r) rfl
  by
    refine h3 (r.q.shortcut 6 9 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩

theorem seed10482 (r : Model) : Yes (asgn r) (seeds 10482) :=
  moveClause r 10482 (sparseMask 0x14b06ec06f707790832084d19b419b6) (by decide +kernel) fun h =>
  let h0 := neg h (eq893 r) rfl
  let h1 := neg h (eq1064 r) rfl
  let h2 := neg h (eq167 r) rfl
  let h3 := pos h (eq887 r) rfl
  let h4 := neg h (eq958 r) rfl
  let h5 := pos h (eq3444 r) rfl
  let h6 := pos h (eq1050 r) rfl
  let h7 := pos h (eq3445 r) rfl
  by
    refine h3 (r.q.shortcut 6 9 7 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨eb,hz⟩
      · exact h7 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed10485 (r : Model) : Yes (asgn r) (seeds 10485) :=
  moveClause r 10485 (sparseMask 0x14f06f206f7078b08d808f119b8) (by decide +kernel) fun h =>
  let h0 := neg h (eq893 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq169 r) rfl
  let h3 := pos h (eq890 r) rfl
  let h4 := neg h (eq967 r) rfl
  let h5 := pos h (eq1133 r) rfl
  let h6 := pos h (eq3446 r) rfl
  by
    refine h3 (r.q.shortcut 6 9 8 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨eb,hz⟩
      · exact h6 ⟨(fun gg => neg gg),eb,hz⟩

theorem seed10498 (r : Model) : Yes (asgn r) (seeds 10498) :=
  moveClause r 10498 (sparseMask 0xf0284028e02d506fd070d19ba19bc19be19c0) (by decide +kernel) fun h =>
  let h0 := neg h (eq896 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq9 r) rfl
  let h3 := pos h (eq323 r) rfl
  let h4 := neg h (eq904 r) rfl
  let h5 := pos h (eq3451 r) rfl
  let h6 := pos h (eq3452 r) rfl
  let h7 := pos h (eq3453 r) rfl
  let h8 := pos h (eq3454 r) rfl
  let h9 := pos h (eq328 r) rfl
  by
    refine h3 (r.q.shortcut 6 10 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩

theorem seed10507 (r : Model) : Yes (asgn r) (seeds 10507) :=
  moveClause r 10507 (sparseMask 0x750392039c03e306fd072319c219c419c619c8) (by decide +kernel) fun h =>
  let h0 := neg h (eq896 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq60 r) rfl
  let h3 := pos h (eq458 r) rfl
  let h4 := neg h (eq915 r) rfl
  let h5 := pos h (eq3455 r) rfl
  let h6 := pos h (eq3456 r) rfl
  let h7 := pos h (eq3457 r) rfl
  let h8 := pos h (eq3458 r) rfl
  let h9 := pos h (eq463 r) rfl
  by
    refine h3 (r.q.shortcut 6 10 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩

theorem seed10513 (r : Model) : Yes (asgn r) (seeds 10513) :=
  moveClause r 10513 (sparseMask 0xaf049a04a404eb06fd073919ca19cc19ce19d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq896 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq89 r) rfl
  let h3 := pos h (eq590 r) rfl
  let h4 := neg h (eq926 r) rfl
  let h5 := pos h (eq3459 r) rfl
  let h6 := pos h (eq3460 r) rfl
  let h7 := pos h (eq3461 r) rfl
  let h8 := pos h (eq3462 r) rfl
  let h9 := pos h (eq595 r) rfl
  by
    refine h3 (r.q.shortcut 6 10 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩

theorem seed10522 (r : Model) : Yes (asgn r) (seeds 10522) :=
  moveClause r 10522 (sparseMask 0xe9059c05a605ed06fd074f19d219d419d619d8) (by decide +kernel) fun h =>
  let h0 := neg h (eq896 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq118 r) rfl
  let h3 := pos h (eq719 r) rfl
  let h4 := neg h (eq937 r) rfl
  let h5 := pos h (eq3463 r) rfl
  let h6 := pos h (eq3464 r) rfl
  let h7 := pos h (eq3465 r) rfl
  let h8 := pos h (eq3466 r) rfl
  let h9 := pos h (eq724 r) rfl
  by
    refine h3 (r.q.shortcut 6 10 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 6 eb
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h7 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h8 ⟨(fun gg => neg (swap r _ _ gg)),hz,eb⟩
      · exact h9 ⟨hz,eb⟩

theorem seed10528 (r : Model) : Yes (asgn r) (seeds 10528) :=
  moveClause r 10528 (sparseMask 0x14b06ec06fd07790834085719da19dc) (by decide +kernel) fun h =>
  let h0 := neg h (eq896 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq167 r) rfl
  let h3 := pos h (eq887 r) rfl
  let h4 := neg h (eq958 r) rfl
  let h5 := pos h (eq3470 r) rfl
  let h6 := pos h (eq3471 r) rfl
  let h7 := pos h (eq1051 r) rfl
  by
    refine h3 (r.q.shortcut 6 10 7 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h7 ⟨eb,hz⟩

theorem seed10533 (r : Model) : Yes (asgn r) (seeds 10533) :=
  moveClause r 10533 (sparseMask 0x14f06f206fd078b08da08f719de) (by decide +kernel) fun h =>
  let h0 := neg h (eq896 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq169 r) rfl
  let h3 := pos h (eq890 r) rfl
  let h4 := neg h (eq967 r) rfl
  let h5 := pos h (eq3472 r) rfl
  let h6 := pos h (eq1134 r) rfl
  by
    refine h3 (r.q.shortcut 6 10 8 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),eb,hz⟩
      · exact h6 ⟨eb,hz⟩

theorem seed10537 (r : Model) : Yes (asgn r) (seeds 10537) :=
  moveClause r 10537 (sparseMask 0x15306f806fd079b095a096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq896 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq171 r) rfl
  let h3 := pos h (eq893 r) rfl
  let h4 := neg h (eq975 r) rfl
  let h5 := pos h (eq1198 r) rfl
  by
    refine h3 (r.q.shortcut 6 10 9 h0 h1 h2 ?_ ?_)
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
      · exact h5 ⟨eb,hz⟩

theorem seed10551 (r : Model) : Yes (asgn r) (seeds 10551) :=
  moveClause r 10551 (sparseMask 0x10015016f029c07d319e019e219e419e619e8) (by decide +kernel) fun h =>
  let h0 := neg h (eq185 r) rfl
  let h1 := neg h (eq2 r) rfl
  let h2 := neg h (eq12 r) rfl
  let h3 := pos h (eq335 r) rfl
  let h4 := neg h (eq1003 r) rfl
  let h5 := pos h (eq3473 r) rfl
  let h6 := pos h (eq3474 r) rfl
  let h7 := pos h (eq3475 r) rfl
  let h8 := pos h (eq3476 r) rfl
  let h9 := pos h (eq3477 r) rfl
  by
    refine h3 (r.q.shortcut 7 0 1 h0 h1 (swap r _ _ h2) ?_ ?_)
    · intro z hz eb
      rcases nine z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact nos r 0 7 (by decide) hz
      · exact nos r 1 7 (by decide) hz
      · exact nos r 2 7 (by decide) hz
      · exact nos r 3 7 (by decide) hz
      · exact nos r 4 7 (by decide) hz
      · exact nos r 5 7 (by decide) hz
      · exact nos r 6 7 (by decide) hz
      · exact nos r 7 7 (by decide) hz
      · exact (h4).2.2 ⟨(swap r _ _ eb),hz⟩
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
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 7 eb
      · exact h7 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h8 ⟨(fun gg => neg gg),hz,eb⟩
      · exact h9 ⟨(fun gg => neg gg),hz,eb⟩

end ElevenFiveSAT
