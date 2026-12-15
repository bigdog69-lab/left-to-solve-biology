import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed13768 (r : Model) : Yes (asgn r) (seeds 13768) :=
  moveClause r 13768 (sparseMask 0xbf049904ec04f0079f2160216221642166) (by decide +kernel) fun h =>
  let h0 := neg h (eq977 r) rfl
  let h1 := neg h (eq590 r) rfl
  let h2 := neg h (eq97 r) rfl
  let h3 := pos h (eq631 r) rfl
  let h4 := pos h (eq4501 r) rfl
  let h5 := pos h (eq633 r) rfl
  let h6 := pos h (eq4502 r) rfl
  let h7 := pos h (eq4503 r) rfl
  let h8 := pos h (eq4504 r) rfl
  by
    refine h3 (r.q.shortcut 10 6 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h4 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13782 (r : Model) : Yes (asgn r) (seeds 13782) :=
  moveClause r 13782 (sparseMask 0xf9059b05ee05f2079f2168216a216c216e) (by decide +kernel) fun h =>
  let h0 := neg h (eq977 r) rfl
  let h1 := neg h (eq719 r) rfl
  let h2 := neg h (eq126 r) rfl
  let h3 := pos h (eq760 r) rfl
  let h4 := pos h (eq4505 r) rfl
  let h5 := pos h (eq762 r) rfl
  let h6 := pos h (eq4506 r) rfl
  let h7 := pos h (eq4507 r) rfl
  let h8 := pos h (eq4508 r) rfl
  by
    refine h3 (r.q.shortcut 10 6 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h4 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13791 (r : Model) : Yes (asgn r) (seeds 13791) :=
  moveClause r 13791 (sparseMask 0x12b068706d206d4079f217021722174) (by decide +kernel) fun h =>
  let h0 := neg h (eq977 r) rfl
  let h1 := neg h (eq837 r) rfl
  let h2 := neg h (eq151 r) rfl
  let h3 := pos h (eq874 r) rfl
  let h4 := pos h (eq875 r) rfl
  let h5 := pos h (eq4509 r) rfl
  let h6 := pos h (eq4510 r) rfl
  let h7 := pos h (eq4511 r) rfl
  by
    refine h3 (r.q.shortcut 10 6 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h4 ⟨hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13799 (r : Model) : Yes (asgn r) (seeds 13799) :=
  moveClause r 13799 (sparseMask 0x17d06eb079f085821762178) (by decide +kernel) fun h =>
  let h0 := neg h (eq977 r) rfl
  let h1 := neg h (eq887 r) rfl
  let h2 := neg h (eq192 r) rfl
  let h3 := pos h (eq1069 r) rfl
  let h4 := pos h (eq4512 r) rfl
  let h5 := pos h (eq4513 r) rfl
  by
    refine h3 (r.q.shortcut 10 6 7 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed13806 (r : Model) : Yes (asgn r) (seeds 13806) :=
  moveClause r 13806 (sparseMask 0x19d06f1079f08f8217a) (by decide +kernel) fun h =>
  let h0 := neg h (eq977 r) rfl
  let h1 := neg h (eq890 r) rfl
  let h2 := neg h (eq208 r) rfl
  let h3 := pos h (eq1149 r) rfl
  let h4 := pos h (eq4514 r) rfl
  by
    refine h3 (r.q.shortcut 10 6 8 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 8 (by decide) hz
      · exact nos r 1 8 (by decide) hz
      · exact nos r 2 8 (by decide) hz
      · exact nos r 3 8 (by decide) hz
      · exact nos r 4 8 (by decide) hz
      · exact nos r 5 8 (by decide) hz
      · exact nos r 6 8 (by decide) hz
      · exact nos r 7 8 (by decide) hz
      · exact nos r 8 8 (by decide) hz
      · exact h4 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13809 (r : Model) : Yes (asgn r) (seeds 13809) :=
  moveClause r 13809 (sparseMask 0x1b706f7079f0970) (by decide +kernel) fun h =>
  let h0 := neg h (eq977 r) rfl
  let h1 := neg h (eq893 r) rfl
  let h2 := neg h (eq221 r) rfl
  let h3 := pos h (eq1209 r) rfl
  by
    refine h3 (r.q.shortcut 10 6 9 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed13817 (r : Model) : Yes (asgn r) (seeds 13817) :=
  moveClause r 13817 (sparseMask 0x61016f01c201c80857217c217e21802182) (by decide +kernel) fun h =>
  let h0 := neg h (eq1069 r) rfl
  let h1 := neg h (eq185 r) rfl
  let h2 := neg h (eq50 r) rfl
  let h3 := pos h (eq226 r) rfl
  let h4 := pos h (eq4515 r) rfl
  let h5 := pos h (eq4516 r) rfl
  let h6 := pos h (eq229 r) rfl
  let h7 := pos h (eq4517 r) rfl
  let h8 := pos h (eq4518 r) rfl
  by
    refine h3 (r.q.shortcut 10 7 0 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h4 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13828 (r : Model) : Yes (asgn r) (seeds 13828) :=
  moveClause r 13828 (sparseMask 0x27029b02d602dc0857218421862188218a) (by decide +kernel) fun h =>
  let h0 := neg h (eq1069 r) rfl
  let h1 := neg h (eq335 r) rfl
  let h2 := neg h (eq21 r) rfl
  let h3 := pos h (eq364 r) rfl
  let h4 := pos h (eq4519 r) rfl
  let h5 := pos h (eq4520 r) rfl
  let h6 := pos h (eq367 r) rfl
  let h7 := pos h (eq4521 r) rfl
  let h8 := pos h (eq4522 r) rfl
  by
    refine h3 (r.q.shortcut 10 7 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
      · exact h4 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13844 (r : Model) : Yes (asgn r) (seeds 13844) :=
  moveClause r 13844 (sparseMask 0x8503a903e403ea0857218c218e21902192) (by decide +kernel) fun h =>
  let h0 := neg h (eq1069 r) rfl
  let h1 := neg h (eq470 r) rfl
  let h2 := neg h (eq68 r) rfl
  let h3 := pos h (eq499 r) rfl
  let h4 := pos h (eq4523 r) rfl
  let h5 := pos h (eq4524 r) rfl
  let h6 := pos h (eq502 r) rfl
  let h7 := pos h (eq4525 r) rfl
  let h8 := pos h (eq4526 r) rfl
  by
    refine h3 (r.q.shortcut 10 7 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h4 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13856 (r : Model) : Yes (asgn r) (seeds 13856) :=
  moveClause r 13856 (sparseMask 0xbf04b104ec04f20857219421962198219a) (by decide +kernel) fun h =>
  let h0 := neg h (eq1069 r) rfl
  let h1 := neg h (eq602 r) rfl
  let h2 := neg h (eq97 r) rfl
  let h3 := pos h (eq631 r) rfl
  let h4 := pos h (eq4527 r) rfl
  let h5 := pos h (eq4528 r) rfl
  let h6 := pos h (eq634 r) rfl
  let h7 := pos h (eq4529 r) rfl
  let h8 := pos h (eq4530 r) rfl
  by
    refine h3 (r.q.shortcut 10 7 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h4 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13872 (r : Model) : Yes (asgn r) (seeds 13872) :=
  moveClause r 13872 (sparseMask 0xf905b305ee05f40857219c219e21a021a2) (by decide +kernel) fun h =>
  let h0 := neg h (eq1069 r) rfl
  let h1 := neg h (eq731 r) rfl
  let h2 := neg h (eq126 r) rfl
  let h3 := pos h (eq760 r) rfl
  let h4 := pos h (eq4531 r) rfl
  let h5 := pos h (eq4532 r) rfl
  let h6 := pos h (eq763 r) rfl
  let h7 := pos h (eq4533 r) rfl
  let h8 := pos h (eq4534 r) rfl
  by
    refine h3 (r.q.shortcut 10 7 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h4 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13880 (r : Model) : Yes (asgn r) (seeds 13880) :=
  moveClause r 13880 (sparseMask 0x12b069d06d206d6085721a421a621a8) (by decide +kernel) fun h =>
  let h0 := neg h (eq1069 r) rfl
  let h1 := neg h (eq848 r) rfl
  let h2 := neg h (eq151 r) rfl
  let h3 := pos h (eq874 r) rfl
  let h4 := pos h (eq4535 r) rfl
  let h5 := pos h (eq876 r) rfl
  let h6 := pos h (eq4536 r) rfl
  let h7 := pos h (eq4537 r) rfl
  by
    refine h3 (r.q.shortcut 10 7 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h4 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13887 (r : Model) : Yes (asgn r) (seeds 13887) :=
  moveClause r 13887 (sparseMask 0x157077107a007a2085721aa21ac) (by decide +kernel) fun h =>
  let h0 := neg h (eq1069 r) rfl
  let h1 := neg h (eq954 r) rfl
  let h2 := neg h (eq173 r) rfl
  let h3 := pos h (eq977 r) rfl
  let h4 := pos h (eq978 r) rfl
  let h5 := pos h (eq4538 r) rfl
  let h6 := pos h (eq4539 r) rfl
  by
    refine h3 (r.q.shortcut 10 7 6 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h4 ⟨hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13893 (r : Model) : Yes (asgn r) (seeds 13893) :=
  moveClause r 13893 (sparseMask 0x19d07b9085708f821ae) (by decide +kernel) fun h =>
  let h0 := neg h (eq1069 r) rfl
  let h1 := neg h (eq990 r) rfl
  let h2 := neg h (eq208 r) rfl
  let h3 := pos h (eq1149 r) rfl
  let h4 := pos h (eq4540 r) rfl
  by
    refine h3 (r.q.shortcut 10 7 8 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 8 (by decide) hz
      · exact nos r 1 8 (by decide) hz
      · exact nos r 2 8 (by decide) hz
      · exact nos r 3 8 (by decide) hz
      · exact nos r 4 8 (by decide) hz
      · exact nos r 5 8 (by decide) hz
      · exact nos r 6 8 (by decide) hz
      · exact nos r 7 8 (by decide) hz
      · exact nos r 8 8 (by decide) hz
      · exact h4 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13897 (r : Model) : Yes (asgn r) (seeds 13897) :=
  moveClause r 13897 (sparseMask 0x1b707bf08570970) (by decide +kernel) fun h =>
  let h0 := neg h (eq1069 r) rfl
  let h1 := neg h (eq993 r) rfl
  let h2 := neg h (eq221 r) rfl
  let h3 := pos h (eq1209 r) rfl
  by
    refine h3 (r.q.shortcut 10 7 9 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed13909 (r : Model) : Yes (asgn r) (seeds 13909) :=
  moveClause r 13909 (sparseMask 0x2702b102d602de08f721b021b221b421b6) (by decide +kernel) fun h =>
  let h0 := neg h (eq1149 r) rfl
  let h1 := neg h (eq346 r) rfl
  let h2 := neg h (eq21 r) rfl
  let h3 := pos h (eq364 r) rfl
  let h4 := pos h (eq4545 r) rfl
  let h5 := pos h (eq4546 r) rfl
  let h6 := pos h (eq4547 r) rfl
  let h7 := pos h (eq368 r) rfl
  let h8 := pos h (eq4548 r) rfl
  by
    refine h3 (r.q.shortcut 10 8 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact nos r 0 1 (by decide) hz
      · exact nos r 1 1 (by decide) hz
      · exact nos r 2 1 (by decide) hz
      · exact nos r 3 1 (by decide) hz
      · exact nos r 4 1 (by decide) hz
      · exact h4 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg (swap r _ _ gg)),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

end ElevenFiveSAT
