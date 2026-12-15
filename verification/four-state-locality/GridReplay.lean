import FourStatePhylogeny

open Bio.perfect_phylogeny_local_obstructions_four_states
open Finset

/-- For any choice of pivot in the five-column grid, the four minimal
rejection masks are the four singleton subsets of the remaining columns. -/
def replayGrid (i : Fin 5) :=
  Binary.compute univ (univ.erase i) Grid.matrix i (univ.erase 0)

/- The first component is the number of minimal masks. The second lists
the column indices that form singleton masks. Expected (4, [0, 1, 2, 3]). -/
#eval
  let masks := replayGrid 4
  (masks.card, (List.finRange 5).filter (fun j => decide ({j} ∈ masks)))

/- With each grid column in turn as pivot, the other four together form
the unique minimal cover inside that pool. All five tests should return true. -/
#eval (List.finRange 5).map fun i =>
  let B : Finset (Fin 5) := univ.erase i
  decide (Binary.covers univ B Grid.matrix i 0 = {B})
