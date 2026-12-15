import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed21924 (r : Model) : Yes (asgn r) (seeds 21924) :=
  moveClause r 21924 (sparseMask 0x12001232ffd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6436 r) rfl
  let h1 := neg h (eq147 r) rfl
  let h2 := pos h (eq145 r) rfl
  by
    suffices miss : ¬ r.g 8 5 from miss (swap r _ _ h1)
    refine r.lex.2 7 8 5 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (5:Fin 11).val)) lt)

theorem seed21931 (r : Model) : Yes (asgn r) (seeds 21931) :=
  moveClause r 21931 (sparseMask 0x14c014f3001) (by decide +kernel) fun h =>
  let h0 := neg h (eq6438 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := pos h (eq167 r) rfl
  by
    suffices miss : ¬ r.g 8 6 from miss (swap r _ _ h1)
    refine r.lex.2 7 8 6 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (6:Fin 11).val)) lt)

theorem seed21938 (r : Model) : Yes (asgn r) (seeds 21938) :=
  moveClause r 21938 (sparseMask 0x17a01993005) (by decide +kernel) fun h =>
  let h0 := neg h (eq6440 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq190 r) rfl
  by
    suffices miss : ¬ r.g 8 9 from miss h1
    refine r.lex.2 7 8 9 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((9:Fin 11).val < (9:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (9:Fin 11).val)) lt)

theorem seed21943 (r : Model) : Yes (asgn r) (seeds 21943) :=
  moveClause r 21943 (sparseMask 0x17e019d3009) (by decide +kernel) fun h =>
  let h0 := neg h (eq6442 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq192 r) rfl
  by
    suffices miss : ¬ r.g 8 10 from miss h1
    refine r.lex.2 7 8 10 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact fun edge => (h0).1 ⟨(fun gg => ja gg),edge⟩
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (10:Fin 11).val)) lt)

theorem seed21944 (r : Model) : Yes (asgn r) (seeds 21944) :=
  moveClause r 21944 0x81000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq17 r) rfl
  let h1 := neg h (eq14 r) rfl
  by
    apply h0
    refine r.lex.1 8 9 0 (by decide) (by decide) (by decide) (by decide) ?_ h1
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by decide : ¬((0:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (0:Fin 11).val)) lt)

theorem seed21948 (r : Model) : Yes (asgn r) (seeds 21948) :=
  moveClause r 21948 (sparseMask 0x4b0056300c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6445 r) rfl
  let h1 := pos h (eq44 r) rfl
  let h2 := neg h (eq39 r) rfl
  by
    apply h1
    refine r.lex.1 8 9 1 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => h0 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (1:Fin 11).val)) lt)

theorem seed21955 (r : Model) : Yes (asgn r) (seeds 21955) :=
  moveClause r 21955 (sparseMask 0x97009c300f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6447 r) rfl
  let h1 := pos h (eq79 r) rfl
  let h2 := neg h (eq77 r) rfl
  by
    apply h1
    refine r.lex.1 8 9 2 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (h0).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (2:Fin 11).val)) lt)

theorem seed21962 (r : Model) : Yes (asgn r) (seeds 21962) :=
  moveClause r 21962 (sparseMask 0xd100d63013) (by decide +kernel) fun h =>
  let h0 := neg h (eq6449 r) rfl
  let h1 := pos h (eq108 r) rfl
  let h2 := neg h (eq106 r) rfl
  by
    apply h1
    refine r.lex.1 8 9 3 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((h0).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (3:Fin 11).val)) lt)

theorem seed21969 (r : Model) : Yes (asgn r) (seeds 21969) :=
  moveClause r 21969 (sparseMask 0x10b01103017) (by decide +kernel) fun h =>
  let h0 := neg h (eq6451 r) rfl
  let h1 := pos h (eq137 r) rfl
  let h2 := neg h (eq135 r) rfl
  by
    apply h1
    refine r.lex.1 8 9 4 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((h0).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (4:Fin 11).val)) lt)

theorem seed21975 (r : Model) : Yes (asgn r) (seeds 21975) :=
  moveClause r 21975 (sparseMask 0x4e0057301b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6453 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := pos h (eq40 r) rfl
  by
    suffices miss : ¬ r.g 9 0 from miss (swap r _ _ h1)
    refine r.lex.2 8 9 0 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (0:Fin 11).val)) lt)

theorem seed21982 (r : Model) : Yes (asgn r) (seeds 21982) :=
  moveClause r 21982 (sparseMask 0x1c0021301f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6455 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := pos h (eq15 r) rfl
  by
    suffices miss : ¬ r.g 9 1 from miss (swap r _ _ h1)
    refine r.lex.2 8 9 1 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (1:Fin 11).val)) lt)

theorem seed21987 (r : Model) : Yes (asgn r) (seeds 21987) :=
  moveClause r 21987 (sparseMask 0x7e00813023) (by decide +kernel) fun h =>
  let h0 := neg h (eq6457 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := pos h (eq64 r) rfl
  by
    suffices miss : ¬ r.g 9 2 from miss (swap r _ _ h1)
    refine r.lex.2 8 9 2 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (2:Fin 11).val)) lt)

theorem seed21992 (r : Model) : Yes (asgn r) (seeds 21992) :=
  moveClause r 21992 (sparseMask 0xb800bb3027) (by decide +kernel) fun h =>
  let h0 := neg h (eq6459 r) rfl
  let h1 := neg h (eq95 r) rfl
  let h2 := pos h (eq93 r) rfl
  by
    suffices miss : ¬ r.g 9 3 from miss (swap r _ _ h1)
    refine r.lex.2 8 9 3 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (3:Fin 11).val)) lt)

theorem seed21999 (r : Model) : Yes (asgn r) (seeds 21999) :=
  moveClause r 21999 (sparseMask 0xf200f5302b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6461 r) rfl
  let h1 := neg h (eq124 r) rfl
  let h2 := pos h (eq122 r) rfl
  by
    suffices miss : ¬ r.g 9 4 from miss (swap r _ _ h1)
    refine r.lex.2 8 9 4 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (4:Fin 11).val)) lt)

theorem seed22005 (r : Model) : Yes (asgn r) (seeds 22005) :=
  moveClause r 22005 (sparseMask 0x1240127302f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6463 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := pos h (eq147 r) rfl
  by
    suffices miss : ¬ r.g 9 5 from miss (swap r _ _ h1)
    refine r.lex.2 8 9 5 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (5:Fin 11).val)) lt)

theorem seed22010 (r : Model) : Yes (asgn r) (seeds 22010) :=
  moveClause r 22010 (sparseMask 0x15001533033) (by decide +kernel) fun h =>
  let h0 := neg h (eq6465 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq169 r) rfl
  by
    suffices miss : ¬ r.g 9 6 from miss (swap r _ _ h1)
    refine r.lex.2 8 9 6 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (6:Fin 11).val)) lt)

theorem seed22015 (r : Model) : Yes (asgn r) (seeds 22015) :=
  moveClause r 22015 (sparseMask 0x17601793037) (by decide +kernel) fun h =>
  let h0 := neg h (eq6467 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq188 r) rfl
  by
    suffices miss : ¬ r.g 9 7 from miss (swap r _ _ h1)
    refine r.lex.2 8 9 7 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((h0).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((((((h0).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (7:Fin 11).val)) lt)

theorem seed22020 (r : Model) : Yes (asgn r) (seeds 22020) :=
  moveClause r 22020 (sparseMask 0x19e01b7303b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6469 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq208 r) rfl
  by
    suffices miss : ¬ r.g 9 10 from miss h1
    refine r.lex.2 8 9 10 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 edge)
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((((h0).2).2).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((((h0).2).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((((((h0).2).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((((h0).2).2).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ja
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((((((((h0).2).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((((h0).2).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((((h0).2).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((((h0).2).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((((h0).2).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · exact False.elim ((by decide : ¬((10:Fin 11).val < (10:Fin 11).val)) lt)

theorem seed22021 (r : Model) : Yes (asgn r) (seeds 22021) :=
  moveClause r 22021 0x2040000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq20 r) rfl
  let h1 := neg h (eq17 r) rfl
  by
    apply h0
    refine r.lex.1 9 10 0 (by decide) (by decide) (by decide) (by decide) ?_ h1
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by decide : ¬((0:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)

theorem seed22025 (r : Model) : Yes (asgn r) (seeds 22025) :=
  moveClause r 22025 (sparseMask 0x550060303e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6472 r) rfl
  let h1 := pos h (eq49 r) rfl
  let h2 := neg h (eq44 r) rfl
  by
    apply h1
    refine r.lex.1 9 10 1 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => h0 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)

theorem seed22032 (r : Model) : Yes (asgn r) (seeds 22032) :=
  moveClause r 22032 (sparseMask 0x9b00a03041) (by decide +kernel) fun h =>
  let h0 := neg h (eq6474 r) rfl
  let h1 := pos h (eq81 r) rfl
  let h2 := neg h (eq79 r) rfl
  by
    apply h1
    refine r.lex.1 9 10 2 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (h0).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)

theorem seed22039 (r : Model) : Yes (asgn r) (seeds 22039) :=
  moveClause r 22039 (sparseMask 0xd500da3045) (by decide +kernel) fun h =>
  let h0 := neg h (eq6476 r) rfl
  let h1 := pos h (eq110 r) rfl
  let h2 := neg h (eq108 r) rfl
  by
    apply h1
    refine r.lex.1 9 10 3 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((h0).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)

theorem seed22046 (r : Model) : Yes (asgn r) (seeds 22046) :=
  moveClause r 22046 (sparseMask 0x10f01143049) (by decide +kernel) fun h =>
  let h0 := neg h (eq6478 r) rfl
  let h1 := pos h (eq139 r) rfl
  let h2 := neg h (eq137 r) rfl
  by
    apply h1
    refine r.lex.1 9 10 4 (by decide) (by decide) (by decide) (by decide) ?_ h2
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((h0).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)

theorem seed22053 (r : Model) : Yes (asgn r) (seeds 22053) :=
  moveClause r 22053 (sparseMask 0x580061304d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6480 r) rfl
  let h1 := neg h (eq50 r) rfl
  let h2 := pos h (eq45 r) rfl
  by
    suffices miss : ¬ r.g 10 0 from miss (swap r _ _ h1)
    refine r.lex.2 9 10 0 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (h0).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by decide : ¬((0:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (0:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)

theorem seed22060 (r : Model) : Yes (asgn r) (seeds 22060) :=
  moveClause r 22060 (sparseMask 0x2200273051) (by decide +kernel) fun h =>
  let h0 := neg h (eq6482 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := pos h (eq18 r) rfl
  by
    suffices miss : ¬ r.g 10 1 from miss (swap r _ _ h1)
    refine r.lex.2 9 10 1 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((h0).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((1:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (1:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)

theorem seed22067 (r : Model) : Yes (asgn r) (seeds 22067) :=
  moveClause r 22067 (sparseMask 0x8200853055) (by decide +kernel) fun h =>
  let h0 := neg h (eq6484 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := pos h (eq66 r) rfl
  by
    suffices miss : ¬ r.g 10 2 from miss (swap r _ _ h1)
    refine r.lex.2 9 10 2 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((h0).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((2:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (2:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)

theorem seed22074 (r : Model) : Yes (asgn r) (seeds 22074) :=
  moveClause r 22074 (sparseMask 0xbc00bf3059) (by decide +kernel) fun h =>
  let h0 := neg h (eq6486 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := pos h (eq95 r) rfl
  by
    suffices miss : ¬ r.g 10 3 from miss (swap r _ _ h1)
    refine r.lex.2 9 10 3 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
    · intro a hi hj ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).2 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((((h0).2).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((((h0).2).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => (((((h0).2).2).2).2).1 ⟨neg,ja⟩)
      · exact Classical.byContradiction (fun neg => ((((h0).2).2).2).1 ⟨neg,ja⟩)
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
    · intro a hi hj lt ja
      rcases nine a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun edge => (((h0).2).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => ((h0).2).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact fun edge => (h0).1 ⟨(fun gg => ja (swap r _ _ gg)),(swap r _ _ edge)⟩
      · exact False.elim ((by decide : ¬((3:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((4:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((5:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((6:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((7:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (3:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)

end ElevenFiveSAT
