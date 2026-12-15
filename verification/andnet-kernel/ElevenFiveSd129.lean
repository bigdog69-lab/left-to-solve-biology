import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed23236 (r : Model) : Yes (asgn r) (seeds 23236) :=
  moveClause r 23236 (sparseMask 0x1e201e801ee020034d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7061 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq248 r) rfl
  let h3 := pos h (eq245 r) rfl
  let h4 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23237 (r : Model) : Yes (asgn r) (seeds 23237) :=
  moveClause r 23237 (sparseMask 0x360040004a006834d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7062 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq38 r) rfl
  let h3 := pos h (eq33 r) rfl
  let h4 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23238 (r : Model) : Yes (asgn r) (seeds 23238) :=
  moveClause r 23238 (sparseMask 0x1e201e801ee01fa34d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7063 r) rfl
  let h1 := pos h (eq254 r) rfl
  let h2 := pos h (eq248 r) rfl
  let h3 := pos h (eq245 r) rfl
  let h4 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23239 (r : Model) : Yes (asgn r) (seeds 23239) :=
  moveClause r 23239 (sparseMask 0x360040004a005e34da) (by decide +kernel) fun h =>
  let h0 := pos h (eq7064 r) rfl
  let h1 := pos h (eq48 r) rfl
  let h2 := pos h (eq38 r) rfl
  let h3 := pos h (eq33 r) rfl
  let h4 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23263 (r : Model) : Yes (asgn r) (seeds 23263) :=
  moveClause r 23263 (sparseMask 0x1e201e801ee01f434dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7065 r) rfl
  let h1 := pos h (eq251 r) rfl
  let h2 := pos h (eq248 r) rfl
  let h3 := pos h (eq245 r) rfl
  let h4 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23264 (r : Model) : Yes (asgn r) (seeds 23264) :=
  moveClause r 23264 (sparseMask 0x360040004a005434de) (by decide +kernel) fun h =>
  let h0 := pos h (eq7066 r) rfl
  let h1 := pos h (eq43 r) rfl
  let h2 := pos h (eq38 r) rfl
  let h3 := pos h (eq33 r) rfl
  let h4 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

end ElevenFiveSAT
