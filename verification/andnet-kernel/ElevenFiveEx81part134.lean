import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed21440 (r : Model) : Yes (asgn r) (seeds 21440) :=
  moveClause r 21440 (sparseMask 0x1b004e2ec9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6270 r) rfl
  let h1 := neg h (eq15 r) rfl
  let h2 := pos h (eq40 r) rfl
  by
    suffices miss : ¬ r.g 1 8 from miss h1
    refine r.lex.2 0 1 8 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (8:Fin 11).val)) lt)

theorem seed21444 (r : Model) : Yes (asgn r) (seeds 21444) :=
  moveClause r 21444 (sparseMask 0x2100582ecd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6272 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := pos h (eq45 r) rfl
  by
    suffices miss : ¬ r.g 1 9 from miss h1
    refine r.lex.2 0 1 9 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (9:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (9:Fin 11).val)) lt)

theorem seed21448 (r : Model) : Yes (asgn r) (seeds 21448) :=
  moveClause r 21448 (sparseMask 0x2700622ed1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6274 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := pos h (eq50 r) rfl
  by
    suffices miss : ¬ r.g 1 10 from miss h1
    refine r.lex.2 0 1 10 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (10:Fin 11).val)) lt)

theorem seed21449 (r : Model) : Yes (asgn r) (seeds 21449) :=
  moveClause r 21449 0x1000000000000000000000000008 (by decide +kernel) fun h =>
  let h0 := neg h (eq56 r) rfl
  let h1 := pos h (eq3 r) rfl
  by
    suffices miss : ¬ r.g 2 0 from miss (swap r _ _ h0)
    refine r.lex.1 1 2 0 (by decide) (by decide) (by decide) (by decide) ?_ (fun edge => h1 (swap r _ _ edge))
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by decide : ¬((0:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (0:Fin 11).val)) lt)

theorem seed21451 (r : Model) : Yes (asgn r) (seeds 21451) :=
  moveClause r 21451 (sparseMask 0x22803352ed4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6277 r) rfl
  let h1 := neg h (eq412 r) rfl
  let h2 := pos h (eq277 r) rfl
  by
    suffices miss : ¬ r.g 2 3 from miss h1
    refine r.lex.1 1 2 3 (by decide) (by decide) (by decide) (by decide) ?_ (fun edge => h2 edge)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => h0 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (3:Fin 11).val)) lt)

theorem seed21457 (r : Model) : Yes (asgn r) (seeds 21457) :=
  moveClause r 21457 (sparseMask 0x24a03572ed7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6279 r) rfl
  let h1 := neg h (eq429 r) rfl
  let h2 := pos h (eq294 r) rfl
  by
    suffices miss : ¬ r.g 2 4 from miss h1
    refine r.lex.1 1 2 4 (by decide) (by decide) (by decide) (by decide) ?_ (fun edge => h2 edge)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (h0).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (4:Fin 11).val)) lt)

theorem seed21464 (r : Model) : Yes (asgn r) (seeds 21464) :=
  moveClause r 21464 (sparseMask 0x2d008c2edb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6281 r) rfl
  let h1 := pos h (eq71 r) rfl
  let h2 := neg h (eq24 r) rfl
  by
    apply h1
    refine r.lex.1 1 2 5 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((h0).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (5:Fin 11).val)) lt)

theorem seed21471 (r : Model) : Yes (asgn r) (seeds 21471) :=
  moveClause r 21471 (sparseMask 0x3700902edf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6283 r) rfl
  let h1 := pos h (eq73 r) rfl
  let h2 := neg h (eq29 r) rfl
  by
    apply h1
    refine r.lex.1 1 2 6 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((h0).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (6:Fin 11).val)) lt)

theorem seed21478 (r : Model) : Yes (asgn r) (seeds 21478) :=
  moveClause r 21478 (sparseMask 0x4100942ee3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6285 r) rfl
  let h1 := pos h (eq75 r) rfl
  let h2 := neg h (eq34 r) rfl
  by
    apply h1
    refine r.lex.1 1 2 7 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((h0).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (7:Fin 11).val)) lt)

theorem seed21485 (r : Model) : Yes (asgn r) (seeds 21485) :=
  moveClause r 21485 (sparseMask 0x4b00982ee7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6287 r) rfl
  let h1 := pos h (eq77 r) rfl
  let h2 := neg h (eq39 r) rfl
  by
    apply h1
    refine r.lex.1 1 2 8 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((h0).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (8:Fin 11).val)) lt)

theorem seed21492 (r : Model) : Yes (asgn r) (seeds 21492) :=
  moveClause r 21492 (sparseMask 0x55009c2eeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6289 r) rfl
  let h1 := pos h (eq79 r) rfl
  let h2 := neg h (eq44 r) rfl
  by
    apply h1
    refine r.lex.1 1 2 9 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((h0).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (9:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (9:Fin 11).val)) lt)

theorem seed21499 (r : Model) : Yes (asgn r) (seeds 21499) :=
  moveClause r 21499 (sparseMask 0x5f00a02eef) (by decide +kernel) fun h =>
  let h0 := neg h (eq6291 r) rfl
  let h1 := pos h (eq81 r) rfl
  let h2 := neg h (eq49 r) rfl
  by
    apply h1
    refine r.lex.1 1 2 10 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((((h0).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((((((h0).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (10:Fin 11).val)) lt)

theorem seed21506 (r : Model) : Yes (asgn r) (seeds 21506) :=
  moveClause r 21506 (sparseMask 0xa00712ef3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6293 r) rfl
  let h1 := neg h (eq58 r) rfl
  let h2 := pos h (eq6 r) rfl
  by
    suffices miss : ¬ r.g 2 5 from miss h1
    refine r.lex.2 1 2 5 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((((h0).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((((((((h0).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((((((h0).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (5:Fin 11).val)) lt)

theorem seed21512 (r : Model) : Yes (asgn r) (seeds 21512) :=
  moveClause r 21512 (sparseMask 0x1000752ef7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6295 r) rfl
  let h1 := neg h (eq60 r) rfl
  let h2 := pos h (eq9 r) rfl
  by
    suffices miss : ¬ r.g 2 6 from miss h1
    refine r.lex.2 1 2 6 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((((((h0).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((((((h0).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (6:Fin 11).val)) lt)

theorem seed21519 (r : Model) : Yes (asgn r) (seeds 21519) :=
  moveClause r 21519 (sparseMask 0x1600792efb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6297 r) rfl
  let h1 := neg h (eq62 r) rfl
  let h2 := pos h (eq12 r) rfl
  by
    suffices miss : ¬ r.g 2 7 from miss h1
    refine r.lex.2 1 2 7 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((((((h0).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (7:Fin 11).val)) lt)

theorem seed21524 (r : Model) : Yes (asgn r) (seeds 21524) :=
  moveClause r 21524 (sparseMask 0x1c007d2eff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6299 r) rfl
  let h1 := neg h (eq64 r) rfl
  let h2 := pos h (eq15 r) rfl
  by
    suffices miss : ¬ r.g 2 8 from miss h1
    refine r.lex.2 1 2 8 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (8:Fin 11).val)) lt)

theorem seed21529 (r : Model) : Yes (asgn r) (seeds 21529) :=
  moveClause r 21529 (sparseMask 0x2200812f03) (by decide +kernel) fun h =>
  let h0 := neg h (eq6301 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := pos h (eq18 r) rfl
  by
    suffices miss : ¬ r.g 2 9 from miss h1
    refine r.lex.2 1 2 9 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (9:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (9:Fin 11).val)) lt)

theorem seed21536 (r : Model) : Yes (asgn r) (seeds 21536) :=
  moveClause r 21536 (sparseMask 0x2800852f07) (by decide +kernel) fun h =>
  let h0 := neg h (eq6303 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := pos h (eq21 r) rfl
  by
    suffices miss : ¬ r.g 2 10 from miss h1
    refine r.lex.2 1 2 10 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (10:Fin 11).val)) lt)

theorem seed21537 (r : Model) : Yes (asgn r) (seeds 21537) :=
  moveClause r 21537 (sparseMask 0x6e00a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq85 r) rfl
  let h1 := pos h (eq56 r) rfl
  by
    suffices miss : ¬ r.g 3 0 from miss (swap r _ _ h0)
    refine r.lex.1 2 3 0 (by decide) (by decide) (by decide) (by decide) ?_ (fun edge => h1 (swap r _ _ edge))
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by decide : ¬((0:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (0:Fin 11).val)) lt)

theorem seed21541 (r : Model) : Yes (asgn r) (seeds 21541) :=
  moveClause r 21541 (sparseMask 0x20602272f0a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6306 r) rfl
  let h1 := neg h (eq277 r) rfl
  let h2 := pos h (eq260 r) rfl
  by
    suffices miss : ¬ r.g 3 1 from miss (swap r _ _ h1)
    refine r.lex.1 2 3 1 (by decide) (by decide) (by decide) (by decide) ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => h0 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (1:Fin 11).val)) lt)

theorem seed21548 (r : Model) : Yes (asgn r) (seeds 21548) :=
  moveClause r 21548 (sparseMask 0x358045f2f0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6308 r) rfl
  let h1 := neg h (eq561 r) rfl
  let h2 := pos h (eq429 r) rfl
  by
    suffices miss : ¬ r.g 3 4 from miss h1
    refine r.lex.1 2 3 4 (by decide) (by decide) (by decide) (by decide) ?_ (fun edge => h2 edge)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (h0).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (4:Fin 11).val)) lt)

theorem seed21555 (r : Model) : Yes (asgn r) (seeds 21555) :=
  moveClause r 21555 (sparseMask 0x8b00c62f11) (by decide +kernel) fun h =>
  let h0 := neg h (eq6310 r) rfl
  let h1 := pos h (eq100 r) rfl
  let h2 := neg h (eq71 r) rfl
  by
    apply h1
    refine r.lex.1 2 3 5 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((h0).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (5:Fin 11).val)) lt)

theorem seed21562 (r : Model) : Yes (asgn r) (seeds 21562) :=
  moveClause r 21562 (sparseMask 0x8f00ca2f15) (by decide +kernel) fun h =>
  let h0 := neg h (eq6312 r) rfl
  let h1 := pos h (eq102 r) rfl
  let h2 := neg h (eq73 r) rfl
  by
    apply h1
    refine r.lex.1 2 3 6 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((h0).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (6:Fin 11).val)) lt)

theorem seed21569 (r : Model) : Yes (asgn r) (seeds 21569) :=
  moveClause r 21569 (sparseMask 0x9300ce2f19) (by decide +kernel) fun h =>
  let h0 := neg h (eq6314 r) rfl
  let h1 := pos h (eq104 r) rfl
  let h2 := neg h (eq75 r) rfl
  by
    apply h1
    refine r.lex.1 2 3 7 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((h0).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (7:Fin 11).val)) lt)

theorem seed21576 (r : Model) : Yes (asgn r) (seeds 21576) :=
  moveClause r 21576 (sparseMask 0x9700d22f1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6316 r) rfl
  let h1 := pos h (eq106 r) rfl
  let h2 := neg h (eq77 r) rfl
  by
    apply h1
    refine r.lex.1 2 3 8 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((h0).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (8:Fin 11).val)) lt)

theorem seed21583 (r : Model) : Yes (asgn r) (seeds 21583) :=
  moveClause r 21583 (sparseMask 0x9b00d62f21) (by decide +kernel) fun h =>
  let h0 := neg h (eq6318 r) rfl
  let h1 := pos h (eq108 r) rfl
  let h2 := neg h (eq79 r) rfl
  by
    apply h1
    refine r.lex.1 2 3 9 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((h0).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (9:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (9:Fin 11).val)) lt)

theorem seed21590 (r : Model) : Yes (asgn r) (seeds 21590) :=
  moveClause r 21590 (sparseMask 0x9f00da2f25) (by decide +kernel) fun h =>
  let h0 := neg h (eq6320 r) rfl
  let h1 := pos h (eq110 r) rfl
  let h2 := neg h (eq81 r) rfl
  by
    apply h1
    refine r.lex.1 2 3 10 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((((h0).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((((h0).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (10:Fin 11).val)) lt)

theorem seed21596 (r : Model) : Yes (asgn r) (seeds 21596) :=
  moveClause r 21596 (sparseMask 0x7200ab2f29) (by decide +kernel) fun h =>
  let h0 := neg h (eq6322 r) rfl
  let h1 := neg h (eq87 r) rfl
  let h2 := pos h (eq58 r) rfl
  by
    suffices miss : ¬ r.g 3 5 from miss h1
    refine r.lex.2 2 3 5 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((((h0).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((((h0).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((((((h0).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (5:Fin 11).val)) lt)

end ElevenFiveSAT
