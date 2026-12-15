import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed22081 (r : Model) : Yes (asgn r) (seeds 22081) :=
  moveClause r 22081 (sparseMask 0xf600f9305d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6488 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := pos h (eq124 r) rfl
  by
    suffices miss : ¬ r.g 10 4 from miss (swap r _ _ h1)
    refine r.lex.2 9 10 4 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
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
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (4:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)

theorem seed22088 (r : Model) : Yes (asgn r) (seeds 22088) :=
  moveClause r 22088 (sparseMask 0x128012b3061) (by decide +kernel) fun h =>
  let h0 := neg h (eq6490 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := pos h (eq149 r) rfl
  by
    suffices miss : ¬ r.g 10 5 from miss (swap r _ _ h1)
    refine r.lex.2 9 10 5 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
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
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (5:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)

theorem seed22093 (r : Model) : Yes (asgn r) (seeds 22093) :=
  moveClause r 22093 (sparseMask 0x15401573065) (by decide +kernel) fun h =>
  let h0 := neg h (eq6492 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq171 r) rfl
  by
    suffices miss : ¬ r.g 10 6 from miss (swap r _ _ h1)
    refine r.lex.2 9 10 6 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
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
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (6:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)

theorem seed22098 (r : Model) : Yes (asgn r) (seeds 22098) :=
  moveClause r 22098 (sparseMask 0x17a017d3069) (by decide +kernel) fun h =>
  let h0 := neg h (eq6494 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq190 r) rfl
  by
    suffices miss : ¬ r.g 10 7 from miss (swap r _ _ h1)
    refine r.lex.2 9 10 7 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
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
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (7:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)

theorem seed22102 (r : Model) : Yes (asgn r) (seeds 22102) :=
  moveClause r 22102 (sparseMask 0x19a019d306d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6496 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq206 r) rfl
  by
    suffices miss : ¬ r.g 10 8 from miss (swap r _ _ h1)
    refine r.lex.2 9 10 8 (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun edge => h2 (swap r _ _ edge))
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
      · exact False.elim ja
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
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
      · exact False.elim ((by decide : ¬((8:Fin 11).val < (8:Fin 11).val)) lt)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)

end ElevenFiveSAT
