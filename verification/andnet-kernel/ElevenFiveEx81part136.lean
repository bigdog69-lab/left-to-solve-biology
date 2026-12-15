import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed21761 (r : Model) : Yes (asgn r) (seeds 21761) :=
  moveClause r 21761 (sparseMask 0x120014b2f99) (by decide +kernel) fun h =>
  let h0 := neg h (eq6382 r) rfl
  let h1 := neg h (eq167 r) rfl
  let h2 := pos h (eq145 r) rfl
  by
    suffices miss : ¬ r.g 6 7 from miss h1
    refine r.lex.2 5 6 7 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (7:Fin 11).val)) lt)

theorem seed21767 (r : Model) : Yes (asgn r) (seeds 21767) :=
  moveClause r 21767 (sparseMask 0x124014f2f9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6384 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := pos h (eq147 r) rfl
  by
    suffices miss : ¬ r.g 6 8 from miss h1
    refine r.lex.2 5 6 8 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (8:Fin 11).val)) lt)

theorem seed21772 (r : Model) : Yes (asgn r) (seeds 21772) :=
  moveClause r 21772 (sparseMask 0x12801532fa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6386 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq149 r) rfl
  by
    suffices miss : ¬ r.g 6 9 from miss h1
    refine r.lex.2 5 6 9 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((((h0).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (9:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (9:Fin 11).val)) lt)

theorem seed21776 (r : Model) : Yes (asgn r) (seeds 21776) :=
  moveClause r 21776 (sparseMask 0x12c01572fa5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6388 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq151 r) rfl
  by
    suffices miss : ¬ r.g 6 10 from miss h1
    refine r.lex.2 5 6 10 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((((h0).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((((h0).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (10:Fin 11).val)) lt)

theorem seed21777 (r : Model) : Yes (asgn r) (seeds 21777) :=
  moveClause r 21777 0x81000 (by decide +kernel) fun h =>
  let h0 := pos h (eq11 r) rfl
  let h1 := neg h (eq8 r) rfl
  by
    apply h0
    refine r.lex.1 6 7 0 (by decide) (by decide) (by decide) (by decide) ?_ h1
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by decide : ¬((0:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (0:Fin 11).val)) lt)

theorem seed21781 (r : Model) : Yes (asgn r) (seeds 21781) :=
  moveClause r 21781 (sparseMask 0x3700422fa8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6391 r) rfl
  let h1 := pos h (eq34 r) rfl
  let h2 := neg h (eq29 r) rfl
  by
    apply h1
    refine r.lex.1 6 7 1 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => h0 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (1:Fin 11).val)) lt)

theorem seed21788 (r : Model) : Yes (asgn r) (seeds 21788) :=
  moveClause r 21788 (sparseMask 0x8f00942fab) (by decide +kernel) fun h =>
  let h0 := neg h (eq6393 r) rfl
  let h1 := pos h (eq75 r) rfl
  let h2 := neg h (eq73 r) rfl
  by
    apply h1
    refine r.lex.1 6 7 2 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (h0).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (2:Fin 11).val)) lt)

theorem seed21795 (r : Model) : Yes (asgn r) (seeds 21795) :=
  moveClause r 21795 (sparseMask 0xc900ce2faf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6395 r) rfl
  let h1 := pos h (eq104 r) rfl
  let h2 := neg h (eq102 r) rfl
  by
    apply h1
    refine r.lex.1 6 7 3 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((h0).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (3:Fin 11).val)) lt)

theorem seed21802 (r : Model) : Yes (asgn r) (seeds 21802) :=
  moveClause r 21802 (sparseMask 0x10301082fb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6397 r) rfl
  let h1 := pos h (eq133 r) rfl
  let h2 := neg h (eq131 r) rfl
  by
    apply h1
    refine r.lex.1 6 7 4 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((h0).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (4:Fin 11).val)) lt)

theorem seed21809 (r : Model) : Yes (asgn r) (seeds 21809) :=
  moveClause r 21809 (sparseMask 0x3a00432fb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6399 r) rfl
  let h1 := neg h (eq35 r) rfl
  let h2 := pos h (eq30 r) rfl
  by
    suffices miss : ¬ r.g 7 0 from miss (swap r _ _ h1)
    refine r.lex.2 6 7 0 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (0:Fin 11).val)) lt)

theorem seed21816 (r : Model) : Yes (asgn r) (seeds 21816) :=
  moveClause r 21816 (sparseMask 0x1000152fbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6401 r) rfl
  let h1 := neg h (eq12 r) rfl
  let h2 := pos h (eq9 r) rfl
  by
    suffices miss : ¬ r.g 7 1 from miss (swap r _ _ h1)
    refine r.lex.2 6 7 1 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (1:Fin 11).val)) lt)

theorem seed21823 (r : Model) : Yes (asgn r) (seeds 21823) :=
  moveClause r 21823 (sparseMask 0x7600792fbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6403 r) rfl
  let h1 := neg h (eq62 r) rfl
  let h2 := pos h (eq60 r) rfl
  by
    suffices miss : ¬ r.g 7 2 from miss (swap r _ _ h1)
    refine r.lex.2 6 7 2 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (2:Fin 11).val)) lt)

theorem seed21830 (r : Model) : Yes (asgn r) (seeds 21830) :=
  moveClause r 21830 (sparseMask 0xb000b32fc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6405 r) rfl
  let h1 := neg h (eq91 r) rfl
  let h2 := pos h (eq89 r) rfl
  by
    suffices miss : ¬ r.g 7 3 from miss (swap r _ _ h1)
    refine r.lex.2 6 7 3 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (3:Fin 11).val)) lt)

theorem seed21837 (r : Model) : Yes (asgn r) (seeds 21837) :=
  moveClause r 21837 (sparseMask 0xea00ed2fc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6407 r) rfl
  let h1 := neg h (eq120 r) rfl
  let h2 := pos h (eq118 r) rfl
  by
    suffices miss : ¬ r.g 7 4 from miss (swap r _ _ h1)
    refine r.lex.2 6 7 4 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (4:Fin 11).val)) lt)

theorem seed21844 (r : Model) : Yes (asgn r) (seeds 21844) :=
  moveClause r 21844 (sparseMask 0x11c011f2fcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6409 r) rfl
  let h1 := neg h (eq145 r) rfl
  let h2 := pos h (eq143 r) rfl
  by
    suffices miss : ¬ r.g 7 5 from miss (swap r _ _ h1)
    refine r.lex.2 6 7 5 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (5:Fin 11).val)) lt)

theorem seed21849 (r : Model) : Yes (asgn r) (seeds 21849) :=
  moveClause r 21849 (sparseMask 0x15001752fcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6411 r) rfl
  let h1 := neg h (eq188 r) rfl
  let h2 := pos h (eq169 r) rfl
  by
    suffices miss : ¬ r.g 7 8 from miss h1
    refine r.lex.2 6 7 8 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (8:Fin 11).val)) lt)

theorem seed21853 (r : Model) : Yes (asgn r) (seeds 21853) :=
  moveClause r 21853 (sparseMask 0x15401792fd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6413 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq171 r) rfl
  by
    suffices miss : ¬ r.g 7 9 from miss h1
    refine r.lex.2 6 7 9 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((((h0).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (9:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (9:Fin 11).val)) lt)

theorem seed21857 (r : Model) : Yes (asgn r) (seeds 21857) :=
  moveClause r 21857 (sparseMask 0x158017d2fd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6415 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq173 r) rfl
  by
    suffices miss : ¬ r.g 7 10 from miss h1
    refine r.lex.2 6 7 10 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((((h0).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((((h0).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja gg),edge⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (10:Fin 11).val)) lt)

theorem seed21858 (r : Model) : Yes (asgn r) (seeds 21858) :=
  moveClause r 21858 0x2040000 (by decide +kernel) fun h =>
  let h0 := pos h (eq14 r) rfl
  let h1 := neg h (eq11 r) rfl
  by
    apply h0
    refine r.lex.1 7 8 0 (by decide) (by decide) (by decide) (by decide) ?_ h1
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by decide : ¬((0:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (0:Fin 11).val)) lt)

theorem seed21862 (r : Model) : Yes (asgn r) (seeds 21862) :=
  moveClause r 21862 (sparseMask 0x41004c2fda) (by decide +kernel) fun h =>
  let h0 := pos h (eq6418 r) rfl
  let h1 := pos h (eq39 r) rfl
  let h2 := neg h (eq34 r) rfl
  by
    apply h1
    refine r.lex.1 7 8 1 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => h0 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (1:Fin 11).val)) lt)

theorem seed21869 (r : Model) : Yes (asgn r) (seeds 21869) :=
  moveClause r 21869 (sparseMask 0x9300982fdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6420 r) rfl
  let h1 := pos h (eq77 r) rfl
  let h2 := neg h (eq75 r) rfl
  by
    apply h1
    refine r.lex.1 7 8 2 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (h0).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (2:Fin 11).val)) lt)

theorem seed21876 (r : Model) : Yes (asgn r) (seeds 21876) :=
  moveClause r 21876 (sparseMask 0xcd00d22fe1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6422 r) rfl
  let h1 := pos h (eq106 r) rfl
  let h2 := neg h (eq104 r) rfl
  by
    apply h1
    refine r.lex.1 7 8 3 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((h0).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (3:Fin 11).val)) lt)

theorem seed21883 (r : Model) : Yes (asgn r) (seeds 21883) :=
  moveClause r 21883 (sparseMask 0x107010c2fe5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6424 r) rfl
  let h1 := pos h (eq135 r) rfl
  let h2 := neg h (eq133 r) rfl
  by
    apply h1
    refine r.lex.1 7 8 4 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((h0).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (4:Fin 11).val)) lt)

theorem seed21890 (r : Model) : Yes (asgn r) (seeds 21890) :=
  moveClause r 21890 (sparseMask 0x44004d2fe9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6426 r) rfl
  let h1 := neg h (eq40 r) rfl
  let h2 := pos h (eq35 r) rfl
  by
    suffices miss : ¬ r.g 8 0 from miss (swap r _ _ h1)
    refine r.lex.2 7 8 0 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by decide : ¬((0:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (0:Fin 11).val)) lt)

theorem seed21897 (r : Model) : Yes (asgn r) (seeds 21897) :=
  moveClause r 21897 (sparseMask 0x16001b2fed) (by decide +kernel) fun h =>
  let h0 := neg h (eq6428 r) rfl
  let h1 := neg h (eq15 r) rfl
  let h2 := pos h (eq12 r) rfl
  by
    suffices miss : ¬ r.g 8 1 from miss (swap r _ _ h1)
    refine r.lex.2 7 8 1 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (1:Fin 11).val)) lt)

theorem seed21903 (r : Model) : Yes (asgn r) (seeds 21903) :=
  moveClause r 21903 (sparseMask 0x7a007d2ff1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6430 r) rfl
  let h1 := neg h (eq64 r) rfl
  let h2 := pos h (eq62 r) rfl
  by
    suffices miss : ¬ r.g 8 2 from miss (swap r _ _ h1)
    refine r.lex.2 7 8 2 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (2:Fin 11).val)) lt)

theorem seed21910 (r : Model) : Yes (asgn r) (seeds 21910) :=
  moveClause r 21910 (sparseMask 0xb400b72ff5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6432 r) rfl
  let h1 := neg h (eq93 r) rfl
  let h2 := pos h (eq91 r) rfl
  by
    suffices miss : ¬ r.g 8 3 from miss (swap r _ _ h1)
    refine r.lex.2 7 8 3 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (3:Fin 11).val)) lt)

theorem seed21917 (r : Model) : Yes (asgn r) (seeds 21917) :=
  moveClause r 21917 (sparseMask 0xee00f12ff9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6434 r) rfl
  let h1 := neg h (eq122 r) rfl
  let h2 := pos h (eq120 r) rfl
  by
    suffices miss : ¬ r.g 8 4 from miss (swap r _ _ h1)
    refine r.lex.2 7 8 4 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (4:Fin 11).val)) lt)

end ElevenFiveSAT
