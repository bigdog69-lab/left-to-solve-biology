import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed14040 (r : Model) : Yes (asgn r) (seeds 14040) :=
  moveClause r 14040 (sparseMask 0x13a21f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4589 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed14041 (r : Model) : Yes (asgn r) (seeds 14041) :=
  moveClause r 14041 (sparseMask 0x19e21f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4589 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed14043 (r : Model) : Yes (asgn r) (seeds 14043) :=
  moveClause r 14043 (sparseMask 0x165016a01bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq180 r) rfl
  let h2 := pos h (eq182 r) rfl
  h2 (r.q.trans 10 9 6 h0 h1)

theorem seed14044 (r : Model) : Yes (asgn r) (seeds 14044) :=
  moveClause r 14044 (sparseMask 0x154015701bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq171 r) rfl
  h2 (swap r 9 6 (r.q.mono 10 9 6 h0 (swap r 6 10 h1)))

theorem seed14045 (r : Model) : Yes (asgn r) (seeds 14045) :=
  moveClause r 14045 (sparseMask 0x1bd06f7079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq893 r) rfl
  r.q.route 10 9 6 h0 h1 h2

theorem seed14047 (r : Model) : Yes (asgn r) (seeds 14047) :=
  moveClause r 14047 (sparseMask 0x187018c01bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq197 r) rfl
  let h2 := pos h (eq199 r) rfl
  h2 (r.q.trans 10 9 7 h0 h1)

theorem seed14048 (r : Model) : Yes (asgn r) (seeds 14048) :=
  moveClause r 14048 (sparseMask 0x17a017d01bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq190 r) rfl
  h2 (swap r 9 7 (r.q.mono 10 9 7 h0 (swap r 7 10 h1)))

theorem seed14049 (r : Model) : Yes (asgn r) (seeds 14049) :=
  moveClause r 14049 (sparseMask 0x1bd07bf0857) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq993 r) rfl
  r.q.route 10 9 7 h0 h1 h2

theorem seed14051 (r : Model) : Yes (asgn r) (seeds 14051) :=
  moveClause r 14051 (sparseMask 0x1a301a801bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := pos h (eq213 r) rfl
  h2 (r.q.trans 10 9 8 h0 h1)

theorem seed14052 (r : Model) : Yes (asgn r) (seeds 14052) :=
  moveClause r 14052 (sparseMask 0x19a019d01bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq206 r) rfl
  h2 (swap r 9 8 (r.q.mono 10 9 8 h0 (swap r 8 10 h1)))

theorem seed14053 (r : Model) : Yes (asgn r) (seeds 14053) :=
  moveClause r 14053 (sparseMask 0x1bd087108f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq1082 r) rfl
  r.q.route 10 9 8 h0 h1 h2

end ElevenFiveSAT
