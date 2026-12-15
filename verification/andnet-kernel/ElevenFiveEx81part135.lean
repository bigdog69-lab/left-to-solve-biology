import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed21602 (r : Model) : Yes (asgn r) (seeds 21602) :=
  moveClause r 21602 (sparseMask 0x7600af2f2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6324 r) rfl
  let h1 := neg h (eq89 r) rfl
  let h2 := pos h (eq60 r) rfl
  by
    suffices miss : ¬ r.g 3 6 from miss h1
    refine r.lex.2 2 3 6 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((((((h0).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (6:Fin 11).val)) lt)

theorem seed21606 (r : Model) : Yes (asgn r) (seeds 21606) :=
  moveClause r 21606 (sparseMask 0x7a00b32f31) (by decide +kernel) fun h =>
  let h0 := neg h (eq6326 r) rfl
  let h1 := neg h (eq91 r) rfl
  let h2 := pos h (eq62 r) rfl
  by
    suffices miss : ¬ r.g 3 7 from miss h1
    refine r.lex.2 2 3 7 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((((((h0).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (7:Fin 11).val)) lt)

theorem seed21610 (r : Model) : Yes (asgn r) (seeds 21610) :=
  moveClause r 21610 (sparseMask 0x7e00b72f35) (by decide +kernel) fun h =>
  let h0 := neg h (eq6328 r) rfl
  let h1 := neg h (eq93 r) rfl
  let h2 := pos h (eq64 r) rfl
  by
    suffices miss : ¬ r.g 3 8 from miss h1
    refine r.lex.2 2 3 8 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (8:Fin 11).val)) lt)

theorem seed21614 (r : Model) : Yes (asgn r) (seeds 21614) :=
  moveClause r 21614 (sparseMask 0x8200bb2f39) (by decide +kernel) fun h =>
  let h0 := neg h (eq6330 r) rfl
  let h1 := neg h (eq95 r) rfl
  let h2 := pos h (eq66 r) rfl
  by
    suffices miss : ¬ r.g 3 9 from miss h1
    refine r.lex.2 2 3 9 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (9:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (9:Fin 11).val)) lt)

theorem seed21618 (r : Model) : Yes (asgn r) (seeds 21618) :=
  moveClause r 21618 (sparseMask 0x8600bf2f3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6332 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := pos h (eq68 r) rfl
  by
    suffices miss : ¬ r.g 3 10 from miss h1
    refine r.lex.2 2 3 10 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (10:Fin 11).val)) lt)

theorem seed21619 (r : Model) : Yes (asgn r) (seeds 21619) :=
  moveClause r 21619 (sparseMask 0xa800e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq114 r) rfl
  let h1 := pos h (eq85 r) rfl
  by
    suffices miss : ¬ r.g 4 0 from miss (swap r _ _ h0)
    refine r.lex.1 3 4 0 (by decide) (by decide) (by decide) (by decide) ?_ (fun edge => h1 (swap r _ _ edge))
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by decide : ¬((0:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (0:Fin 11).val)) lt)

theorem seed21623 (r : Model) : Yes (asgn r) (seeds 21623) :=
  moveClause r 21623 (sparseMask 0x22802492f40) (by decide +kernel) fun h =>
  let h0 := pos h (eq6335 r) rfl
  let h1 := neg h (eq294 r) rfl
  let h2 := pos h (eq277 r) rfl
  by
    suffices miss : ¬ r.g 4 1 from miss (swap r _ _ h1)
    refine r.lex.1 3 4 1 (by decide) (by decide) (by decide) (by decide) ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => h0 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (1:Fin 11).val)) lt)

theorem seed21630 (r : Model) : Yes (asgn r) (seeds 21630) :=
  moveClause r 21630 (sparseMask 0x33603572f43) (by decide +kernel) fun h =>
  let h0 := neg h (eq6337 r) rfl
  let h1 := neg h (eq429 r) rfl
  let h2 := pos h (eq412 r) rfl
  by
    suffices miss : ¬ r.g 4 2 from miss (swap r _ _ h1)
    refine r.lex.1 3 4 2 (by decide) (by decide) (by decide) (by decide) ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (h0).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (2:Fin 11).val)) lt)

theorem seed21637 (r : Model) : Yes (asgn r) (seeds 21637) :=
  moveClause r 21637 (sparseMask 0xc501002f47) (by decide +kernel) fun h =>
  let h0 := neg h (eq6339 r) rfl
  let h1 := pos h (eq129 r) rfl
  let h2 := neg h (eq100 r) rfl
  by
    apply h1
    refine r.lex.1 3 4 5 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((h0).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (5:Fin 11).val)) lt)

theorem seed21644 (r : Model) : Yes (asgn r) (seeds 21644) :=
  moveClause r 21644 (sparseMask 0xc901042f4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6341 r) rfl
  let h1 := pos h (eq131 r) rfl
  let h2 := neg h (eq102 r) rfl
  by
    apply h1
    refine r.lex.1 3 4 6 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((h0).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (6:Fin 11).val)) lt)

theorem seed21651 (r : Model) : Yes (asgn r) (seeds 21651) :=
  moveClause r 21651 (sparseMask 0xcd01082f4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6343 r) rfl
  let h1 := pos h (eq133 r) rfl
  let h2 := neg h (eq104 r) rfl
  by
    apply h1
    refine r.lex.1 3 4 7 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((h0).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (7:Fin 11).val)) lt)

theorem seed21657 (r : Model) : Yes (asgn r) (seeds 21657) :=
  moveClause r 21657 (sparseMask 0xd1010c2f53) (by decide +kernel) fun h =>
  let h0 := neg h (eq6345 r) rfl
  let h1 := pos h (eq135 r) rfl
  let h2 := neg h (eq106 r) rfl
  by
    apply h1
    refine r.lex.1 3 4 8 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((h0).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (8:Fin 11).val)) lt)

theorem seed21662 (r : Model) : Yes (asgn r) (seeds 21662) :=
  moveClause r 21662 (sparseMask 0xd501102f57) (by decide +kernel) fun h =>
  let h0 := neg h (eq6347 r) rfl
  let h1 := pos h (eq137 r) rfl
  let h2 := neg h (eq108 r) rfl
  by
    apply h1
    refine r.lex.1 3 4 9 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((h0).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (9:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (9:Fin 11).val)) lt)

theorem seed21668 (r : Model) : Yes (asgn r) (seeds 21668) :=
  moveClause r 21668 (sparseMask 0xd901142f5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6349 r) rfl
  let h1 := pos h (eq139 r) rfl
  let h2 := neg h (eq110 r) rfl
  by
    apply h1
    refine r.lex.1 3 4 10 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((((h0).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((((h0).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (10:Fin 11).val)) lt)

theorem seed21673 (r : Model) : Yes (asgn r) (seeds 21673) :=
  moveClause r 21673 (sparseMask 0xac00e52f5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6351 r) rfl
  let h1 := neg h (eq116 r) rfl
  let h2 := pos h (eq87 r) rfl
  by
    suffices miss : ¬ r.g 4 5 from miss h1
    refine r.lex.2 3 4 5 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((((h0).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((((h0).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((((h0).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (5:Fin 11).val)) lt)

theorem seed21678 (r : Model) : Yes (asgn r) (seeds 21678) :=
  moveClause r 21678 (sparseMask 0xb000e92f63) (by decide +kernel) fun h =>
  let h0 := neg h (eq6353 r) rfl
  let h1 := neg h (eq118 r) rfl
  let h2 := pos h (eq89 r) rfl
  by
    suffices miss : ¬ r.g 4 6 from miss h1
    refine r.lex.2 3 4 6 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((((((h0).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((((h0).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (6:Fin 11).val)) lt)

theorem seed21683 (r : Model) : Yes (asgn r) (seeds 21683) :=
  moveClause r 21683 (sparseMask 0xb400ed2f67) (by decide +kernel) fun h =>
  let h0 := neg h (eq6355 r) rfl
  let h1 := neg h (eq120 r) rfl
  let h2 := pos h (eq91 r) rfl
  by
    suffices miss : ¬ r.g 4 7 from miss h1
    refine r.lex.2 3 4 7 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((((((h0).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (7:Fin 11).val)) lt)

theorem seed21688 (r : Model) : Yes (asgn r) (seeds 21688) :=
  moveClause r 21688 (sparseMask 0xb800f12f6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6357 r) rfl
  let h1 := neg h (eq122 r) rfl
  let h2 := pos h (eq93 r) rfl
  by
    suffices miss : ¬ r.g 4 8 from miss h1
    refine r.lex.2 3 4 8 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (8:Fin 11).val)) lt)

theorem seed21692 (r : Model) : Yes (asgn r) (seeds 21692) :=
  moveClause r 21692 (sparseMask 0xbc00f52f6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6359 r) rfl
  let h1 := neg h (eq124 r) rfl
  let h2 := pos h (eq95 r) rfl
  by
    suffices miss : ¬ r.g 4 9 from miss h1
    refine r.lex.2 3 4 9 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (9:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (9:Fin 11).val)) lt)

theorem seed21697 (r : Model) : Yes (asgn r) (seeds 21697) :=
  moveClause r 21697 (sparseMask 0xc000f92f73) (by decide +kernel) fun h =>
  let h0 := neg h (eq6361 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := pos h (eq97 r) rfl
  by
    suffices miss : ¬ r.g 4 10 from miss h1
    refine r.lex.2 3 4 10 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact Classical.byContradiction (fun neg => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (10:Fin 11).val)) lt)

theorem seed21698 (r : Model) : Yes (asgn r) (seeds 21698) :=
  moveClause r 21698 0x2040 (by decide +kernel) fun h =>
  let h0 := pos h (eq8 r) rfl
  let h1 := neg h (eq5 r) rfl
  by
    apply h0
    refine r.lex.1 5 6 0 (by decide) (by decide) (by decide) (by decide) ?_ h1
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by decide : ¬((0:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (0:Fin 11).val)) lt)

theorem seed21701 (r : Model) : Yes (asgn r) (seeds 21701) :=
  moveClause r 21701 (sparseMask 0x2d00382f76) (by decide +kernel) fun h =>
  let h0 := pos h (eq6364 r) rfl
  let h1 := pos h (eq29 r) rfl
  let h2 := neg h (eq24 r) rfl
  by
    apply h1
    refine r.lex.1 5 6 1 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => h0 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (1:Fin 11).val)) lt)

theorem seed21707 (r : Model) : Yes (asgn r) (seeds 21707) :=
  moveClause r 21707 (sparseMask 0x8b00902f79) (by decide +kernel) fun h =>
  let h0 := neg h (eq6366 r) rfl
  let h1 := pos h (eq73 r) rfl
  let h2 := neg h (eq71 r) rfl
  by
    apply h1
    refine r.lex.1 5 6 2 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (h0).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (2:Fin 11).val)) lt)

theorem seed21714 (r : Model) : Yes (asgn r) (seeds 21714) :=
  moveClause r 21714 (sparseMask 0xc500ca2f7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6368 r) rfl
  let h1 := pos h (eq102 r) rfl
  let h2 := neg h (eq100 r) rfl
  by
    apply h1
    refine r.lex.1 5 6 3 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((h0).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (3:Fin 11).val)) lt)

theorem seed21721 (r : Model) : Yes (asgn r) (seeds 21721) :=
  moveClause r 21721 (sparseMask 0xff01042f81) (by decide +kernel) fun h =>
  let h0 := neg h (eq6370 r) rfl
  let h1 := pos h (eq131 r) rfl
  let h2 := neg h (eq129 r) rfl
  by
    apply h1
    refine r.lex.1 5 6 4 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((h0).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (4:Fin 11).val)) lt)

theorem seed21728 (r : Model) : Yes (asgn r) (seeds 21728) :=
  moveClause r 21728 (sparseMask 0x3000392f85) (by decide +kernel) fun h =>
  let h0 := neg h (eq6372 r) rfl
  let h1 := neg h (eq30 r) rfl
  let h2 := pos h (eq25 r) rfl
  by
    suffices miss : ¬ r.g 6 0 from miss (swap r _ _ h1)
    refine r.lex.2 5 6 0 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by decide : ¬((0:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (0:Fin 11).val)) lt)

theorem seed21735 (r : Model) : Yes (asgn r) (seeds 21735) :=
  moveClause r 21735 (sparseMask 0xa000f2f89) (by decide +kernel) fun h =>
  let h0 := neg h (eq6374 r) rfl
  let h1 := neg h (eq9 r) rfl
  let h2 := pos h (eq6 r) rfl
  by
    suffices miss : ¬ r.g 6 1 from miss (swap r _ _ h1)
    refine r.lex.2 5 6 1 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (1:Fin 11).val)) lt)

theorem seed21742 (r : Model) : Yes (asgn r) (seeds 21742) :=
  moveClause r 21742 (sparseMask 0x7200752f8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6376 r) rfl
  let h1 := neg h (eq60 r) rfl
  let h2 := pos h (eq58 r) rfl
  by
    suffices miss : ¬ r.g 6 2 from miss (swap r _ _ h1)
    refine r.lex.2 5 6 2 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (2:Fin 11).val)) lt)

theorem seed21749 (r : Model) : Yes (asgn r) (seeds 21749) :=
  moveClause r 21749 (sparseMask 0xac00af2f91) (by decide +kernel) fun h =>
  let h0 := neg h (eq6378 r) rfl
  let h1 := neg h (eq89 r) rfl
  let h2 := pos h (eq87 r) rfl
  by
    suffices miss : ¬ r.g 6 3 from miss (swap r _ _ h1)
    refine r.lex.2 5 6 3 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (3:Fin 11).val)) lt)

theorem seed21756 (r : Model) : Yes (asgn r) (seeds 21756) :=
  moveClause r 21756 (sparseMask 0xe600e92f95) (by decide +kernel) fun h =>
  let h0 := neg h (eq6380 r) rfl
  let h1 := neg h (eq118 r) rfl
  let h2 := pos h (eq116 r) rfl
  by
    suffices miss : ¬ r.g 6 4 from miss (swap r _ _ h1)
    refine r.lex.2 5 6 4 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (4:Fin 11).val)) lt)

end ElevenFiveSAT
