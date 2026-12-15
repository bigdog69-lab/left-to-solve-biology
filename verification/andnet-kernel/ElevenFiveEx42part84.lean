import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed13442 (r : Model) : Yes (asgn r) (seeds 13442) :=
  moveClause r 13442 (sparseMask 0x27022902d604eb20b620b820ba20bc20be) (by decide +kernel) fun h =>
  let h0 := neg h (eq631 r) rfl
  let h1 := neg h (eq278 r) rfl
  let h2 := neg h (eq21 r) rfl
  let h3 := pos h (eq364 r) rfl
  let h4 := pos h (eq4408 r) rfl
  let h5 := pos h (eq4409 r) rfl
  let h6 := pos h (eq4410 r) rfl
  let h7 := pos h (eq4411 r) rfl
  let h8 := pos h (eq4412 r) rfl
  by
    refine h3 (r.q.shortcut 10 3 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h4 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13461 (r : Model) : Yes (asgn r) (seeds 13461) :=
  moveClause r 13461 (sparseMask 0x85033703e404eb20c020c220c420c620c8) (by decide +kernel) fun h =>
  let h0 := neg h (eq631 r) rfl
  let h1 := neg h (eq413 r) rfl
  let h2 := neg h (eq68 r) rfl
  let h3 := pos h (eq499 r) rfl
  let h4 := pos h (eq4413 r) rfl
  let h5 := pos h (eq4414 r) rfl
  let h6 := pos h (eq4415 r) rfl
  let h7 := pos h (eq4416 r) rfl
  let h8 := pos h (eq4417 r) rfl
  by
    refine h3 (r.q.shortcut 10 3 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed13482 (r : Model) : Yes (asgn r) (seeds 13482) :=
  moveClause r 13482 (sparseMask 0xf9045d04eb05ee20ca20cc20ce20d020d2) (by decide +kernel) fun h =>
  let h0 := neg h (eq631 r) rfl
  let h1 := neg h (eq560 r) rfl
  let h2 := neg h (eq126 r) rfl
  let h3 := pos h (eq760 r) rfl
  let h4 := pos h (eq4418 r) rfl
  let h5 := pos h (eq4419 r) rfl
  let h6 := pos h (eq4420 r) rfl
  let h7 := pos h (eq4421 r) rfl
  let h8 := pos h (eq4422 r) rfl
  by
    refine h3 (r.q.shortcut 10 3 4 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed13498 (r : Model) : Yes (asgn r) (seeds 13498) :=
  moveClause r 13498 (sparseMask 0x12b03ff04eb06d220d420d620d820da) (by decide +kernel) fun h =>
  let h0 := neg h (eq631 r) rfl
  let h1 := neg h (eq513 r) rfl
  let h2 := neg h (eq151 r) rfl
  let h3 := pos h (eq874 r) rfl
  let h4 := pos h (eq4423 r) rfl
  let h5 := pos h (eq4424 r) rfl
  let h6 := pos h (eq4425 r) rfl
  let h7 := pos h (eq4426 r) rfl
  by
    refine h3 (r.q.shortcut 10 3 5 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed13509 (r : Model) : Yes (asgn r) (seeds 13509) :=
  moveClause r 13509 (sparseMask 0x157040504eb07a020dc20de20e0) (by decide +kernel) fun h =>
  let h0 := neg h (eq631 r) rfl
  let h1 := neg h (eq516 r) rfl
  let h2 := neg h (eq173 r) rfl
  let h3 := pos h (eq977 r) rfl
  let h4 := pos h (eq4427 r) rfl
  let h5 := pos h (eq4428 r) rfl
  let h6 := pos h (eq4429 r) rfl
  by
    refine h3 (r.q.shortcut 10 3 6 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed13519 (r : Model) : Yes (asgn r) (seeds 13519) :=
  moveClause r 13519 (sparseMask 0x17d040b04eb085820e220e4) (by decide +kernel) fun h =>
  let h0 := neg h (eq631 r) rfl
  let h1 := neg h (eq519 r) rfl
  let h2 := neg h (eq192 r) rfl
  let h3 := pos h (eq1069 r) rfl
  let h4 := pos h (eq4430 r) rfl
  let h5 := pos h (eq4431 r) rfl
  by
    refine h3 (r.q.shortcut 10 3 7 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed13526 (r : Model) : Yes (asgn r) (seeds 13526) :=
  moveClause r 13526 (sparseMask 0x19d041104eb08f820e6) (by decide +kernel) fun h =>
  let h0 := neg h (eq631 r) rfl
  let h1 := neg h (eq522 r) rfl
  let h2 := neg h (eq208 r) rfl
  let h3 := pos h (eq1149 r) rfl
  let h4 := pos h (eq4432 r) rfl
  by
    refine h3 (r.q.shortcut 10 3 8 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed13530 (r : Model) : Yes (asgn r) (seeds 13530) :=
  moveClause r 13530 (sparseMask 0x1b7041704eb0970) (by decide +kernel) fun h =>
  let h0 := neg h (eq631 r) rfl
  let h1 := neg h (eq525 r) rfl
  let h2 := neg h (eq221 r) rfl
  let h3 := pos h (eq1209 r) rfl
  by
    refine h3 (r.q.shortcut 10 3 9 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed13539 (r : Model) : Yes (asgn r) (seeds 13539) :=
  moveClause r 13539 (sparseMask 0x6100e301c205ed20e820ea20ec20ee20f0) (by decide +kernel) fun h =>
  let h0 := neg h (eq760 r) rfl
  let h1 := neg h (eq115 r) rfl
  let h2 := neg h (eq50 r) rfl
  let h3 := pos h (eq226 r) rfl
  let h4 := pos h (eq4433 r) rfl
  let h5 := pos h (eq4434 r) rfl
  let h6 := pos h (eq4435 r) rfl
  let h7 := pos h (eq4436 r) rfl
  let h8 := pos h (eq4437 r) rfl
  by
    refine h3 (r.q.shortcut 10 4 0 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed13558 (r : Model) : Yes (asgn r) (seeds 13558) :=
  moveClause r 13558 (sparseMask 0x27024b02d605ed20f220f420f620f820fa) (by decide +kernel) fun h =>
  let h0 := neg h (eq760 r) rfl
  let h1 := neg h (eq295 r) rfl
  let h2 := neg h (eq21 r) rfl
  let h3 := pos h (eq364 r) rfl
  let h4 := pos h (eq4438 r) rfl
  let h5 := pos h (eq4439 r) rfl
  let h6 := pos h (eq4440 r) rfl
  let h7 := pos h (eq4441 r) rfl
  let h8 := pos h (eq4442 r) rfl
  by
    refine h3 (r.q.shortcut 10 4 1 h0 h1 (swap r _ _ h2) ?_ ?_)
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
      · exact h4 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h5 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h6 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h7 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact h8 ⟨(fun gg => neg gg),hz,(swap r _ _ eb)⟩
      · exact r.q.gir 10 eb

theorem seed13577 (r : Model) : Yes (asgn r) (seeds 13577) :=
  moveClause r 13577 (sparseMask 0x85035903e405ed20fc20fe210021022104) (by decide +kernel) fun h =>
  let h0 := neg h (eq760 r) rfl
  let h1 := neg h (eq430 r) rfl
  let h2 := neg h (eq68 r) rfl
  let h3 := pos h (eq499 r) rfl
  let h4 := pos h (eq4443 r) rfl
  let h5 := pos h (eq4444 r) rfl
  let h6 := pos h (eq4445 r) rfl
  let h7 := pos h (eq4446 r) rfl
  let h8 := pos h (eq4447 r) rfl
  by
    refine h3 (r.q.shortcut 10 4 2 h0 h1 (swap r _ _ h2) ?_ ?_)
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

theorem seed13595 (r : Model) : Yes (asgn r) (seeds 13595) :=
  moveClause r 13595 (sparseMask 0xbf046104ec05ed21062108210a210c210e) (by decide +kernel) fun h =>
  let h0 := neg h (eq760 r) rfl
  let h1 := neg h (eq562 r) rfl
  let h2 := neg h (eq97 r) rfl
  let h3 := pos h (eq631 r) rfl
  let h4 := pos h (eq4448 r) rfl
  let h5 := pos h (eq4449 r) rfl
  let h6 := pos h (eq4450 r) rfl
  let h7 := pos h (eq4451 r) rfl
  let h8 := pos h (eq4452 r) rfl
  by
    refine h3 (r.q.shortcut 10 4 3 h0 h1 (swap r _ _ h2) ?_ ?_)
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

end ElevenFiveSAT
