import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed21361 (r : Model) : Yes (asgn r) (seeds 21361) :=
  moveClause r 21361 (sparseMask 0x6e0205) (by decide +kernel) fun h =>
  let h0 := neg h (eq260 r) rfl
  let h1 := pos h (eq56 r) rfl
  by
    suffices miss : ¬ r.g 1 2 from miss h0
    refine r.lex.1 0 1 2 (by decide) (by decide) (by decide) (by decide) ?_ (fun edge => h1 edge)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (2:Fin 11).val)) lt)

theorem seed21365 (r : Model) : Yes (asgn r) (seeds 21365) :=
  moveClause r 21365 (sparseMask 0xa802272e9e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6248 r) rfl
  let h1 := neg h (eq277 r) rfl
  let h2 := pos h (eq85 r) rfl
  by
    suffices miss : ¬ r.g 1 3 from miss h1
    refine r.lex.1 0 1 3 (by decide) (by decide) (by decide) (by decide) ?_ (fun edge => h2 edge)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => h0 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (3:Fin 11).val)) lt)

theorem seed21372 (r : Model) : Yes (asgn r) (seeds 21372) :=
  moveClause r 21372 (sparseMask 0xe202492ea1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6250 r) rfl
  let h1 := neg h (eq294 r) rfl
  let h2 := pos h (eq114 r) rfl
  by
    suffices miss : ¬ r.g 1 4 from miss h1
    refine r.lex.1 0 1 4 (by decide) (by decide) (by decide) (by decide) ?_ (fun edge => h2 edge)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (h0).2 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (4:Fin 11).val)) lt)

theorem seed21379 (r : Model) : Yes (asgn r) (seeds 21379) :=
  moveClause r 21379 (sparseMask 0x7002e2ea5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6252 r) rfl
  let h1 := pos h (eq24 r) rfl
  let h2 := neg h (eq5 r) rfl
  by
    apply h1
    refine r.lex.1 0 1 5 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((h0).2).2 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (5:Fin 11).val)) lt)

theorem seed21386 (r : Model) : Yes (asgn r) (seeds 21386) :=
  moveClause r 21386 (sparseMask 0xd00382ea9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6254 r) rfl
  let h1 := pos h (eq29 r) rfl
  let h2 := neg h (eq8 r) rfl
  by
    apply h1
    refine r.lex.1 0 1 6 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((h0).2).2).2 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (6:Fin 11).val)) lt)

theorem seed21393 (r : Model) : Yes (asgn r) (seeds 21393) :=
  moveClause r 21393 (sparseMask 0x1300422ead) (by decide +kernel) fun h =>
  let h0 := neg h (eq6256 r) rfl
  let h1 := pos h (eq34 r) rfl
  let h2 := neg h (eq11 r) rfl
  by
    apply h1
    refine r.lex.1 0 1 7 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((((h0).2).2).2).2 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (7:Fin 11).val)) lt)

theorem seed21400 (r : Model) : Yes (asgn r) (seeds 21400) :=
  moveClause r 21400 (sparseMask 0x19004c2eb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6258 r) rfl
  let h1 := pos h (eq39 r) rfl
  let h2 := neg h (eq14 r) rfl
  by
    apply h1
    refine r.lex.1 0 1 8 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((((h0).2).2).2).2).2 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (8:Fin 11).val)) lt)

theorem seed21407 (r : Model) : Yes (asgn r) (seeds 21407) :=
  moveClause r 21407 (sparseMask 0x1f00562eb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6260 r) rfl
  let h1 := pos h (eq44 r) rfl
  let h2 := neg h (eq17 r) rfl
  by
    apply h1
    refine r.lex.1 0 1 9 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((((((h0).2).2).2).2).2).2 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (9:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (9:Fin 11).val)) lt)

theorem seed21414 (r : Model) : Yes (asgn r) (seeds 21414) :=
  moveClause r 21414 (sparseMask 0x2500602eb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6262 r) rfl
  let h1 := pos h (eq49 r) rfl
  let h2 := neg h (eq20 r) rfl
  by
    apply h1
    refine r.lex.1 0 1 10 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((((((h0).2).2).2).2).2).2).2 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (((((((h0).2).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (10:Fin 11).val)) lt)

theorem seed21421 (r : Model) : Yes (asgn r) (seeds 21421) :=
  moveClause r 21421 (sparseMask 0x900302ebd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6264 r) rfl
  let h1 := neg h (eq6 r) rfl
  let h2 := pos h (eq25 r) rfl
  by
    suffices miss : ¬ r.g 1 5 from miss h1
    refine r.lex.2 0 1 5 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((((((((h0).2).2).2).2).2).2).2).2 ⟨(fun gg => ja gg),edge⟩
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
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (5:Fin 11).val)) lt)

theorem seed21428 (r : Model) : Yes (asgn r) (seeds 21428) :=
  moveClause r 21428 (sparseMask 0xf003a2ec1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6266 r) rfl
  let h1 := neg h (eq9 r) rfl
  let h2 := pos h (eq30 r) rfl
  by
    suffices miss : ¬ r.g 1 6 from miss h1
    refine r.lex.2 0 1 6 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((((((((h0).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja gg),edge⟩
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
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (6:Fin 11).val)) lt)

theorem seed21434 (r : Model) : Yes (asgn r) (seeds 21434) :=
  moveClause r 21434 (sparseMask 0x1500442ec5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6268 r) rfl
  let h1 := neg h (eq12 r) rfl
  let h2 := pos h (eq35 r) rfl
  by
    suffices miss : ¬ r.g 1 7 from miss h1
    refine r.lex.2 0 1 7 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((((((((((h0).2).2).2).2).2).2).2).2).2).2 ⟨(fun gg => ja gg),edge⟩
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
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (7:Fin 11).val)) lt)

end ElevenFiveSAT
