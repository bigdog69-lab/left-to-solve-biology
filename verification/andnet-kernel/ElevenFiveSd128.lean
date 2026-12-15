import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed23112 (r : Model) : Yes (asgn r) (seeds 23112) :=
  moveClause r 23112 (sparseMask 0x1ee01f401fa020034a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7037 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq254 r) rfl
  let h3 := pos h (eq251 r) rfl
  let h4 := pos h (eq248 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23113 (r : Model) : Yes (asgn r) (seeds 23113) :=
  moveClause r 23113 (sparseMask 0x4a0054005e006834a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7038 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq48 r) rfl
  let h3 := pos h (eq43 r) rfl
  let h4 := pos h (eq38 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23114 (r : Model) : Yes (asgn r) (seeds 23114) :=
  moveClause r 23114 (sparseMask 0x1e801f401fa020034a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7039 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq254 r) rfl
  let h3 := pos h (eq251 r) rfl
  let h4 := pos h (eq245 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23115 (r : Model) : Yes (asgn r) (seeds 23115) :=
  moveClause r 23115 (sparseMask 0x400054005e006834aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq7040 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq48 r) rfl
  let h3 := pos h (eq43 r) rfl
  let h4 := pos h (eq33 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23116 (r : Model) : Yes (asgn r) (seeds 23116) :=
  moveClause r 23116 (sparseMask 0x1e801ee01fa020034ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq7041 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq254 r) rfl
  let h3 := pos h (eq248 r) rfl
  let h4 := pos h (eq245 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23117 (r : Model) : Yes (asgn r) (seeds 23117) :=
  moveClause r 23117 (sparseMask 0x40004a005e006834ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq7042 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq48 r) rfl
  let h3 := pos h (eq38 r) rfl
  let h4 := pos h (eq33 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23118 (r : Model) : Yes (asgn r) (seeds 23118) :=
  moveClause r 23118 (sparseMask 0x1e801ee01f4020034b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7043 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq251 r) rfl
  let h3 := pos h (eq248 r) rfl
  let h4 := pos h (eq245 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23119 (r : Model) : Yes (asgn r) (seeds 23119) :=
  moveClause r 23119 (sparseMask 0x40004a0054006834b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7044 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq43 r) rfl
  let h3 := pos h (eq38 r) rfl
  let h4 := pos h (eq33 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23120 (r : Model) : Yes (asgn r) (seeds 23120) :=
  moveClause r 23120 (sparseMask 0x1e801ee01f401fa34b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7045 r) rfl
  let h1 := pos h (eq254 r) rfl
  let h2 := pos h (eq251 r) rfl
  let h3 := pos h (eq248 r) rfl
  let h4 := pos h (eq245 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23121 (r : Model) : Yes (asgn r) (seeds 23121) :=
  moveClause r 23121 (sparseMask 0x40004a0054005e34b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7046 r) rfl
  let h1 := pos h (eq48 r) rfl
  let h2 := pos h (eq43 r) rfl
  let h3 := pos h (eq38 r) rfl
  let h4 := pos h (eq33 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23159 (r : Model) : Yes (asgn r) (seeds 23159) :=
  moveClause r 23159 (sparseMask 0x1e201f401fa020034b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7047 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq254 r) rfl
  let h3 := pos h (eq251 r) rfl
  let h4 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23160 (r : Model) : Yes (asgn r) (seeds 23160) :=
  moveClause r 23160 (sparseMask 0x360054005e006834ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq7048 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq48 r) rfl
  let h3 := pos h (eq43 r) rfl
  let h4 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23161 (r : Model) : Yes (asgn r) (seeds 23161) :=
  moveClause r 23161 (sparseMask 0x1e201ee01fa020034bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7049 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq254 r) rfl
  let h3 := pos h (eq248 r) rfl
  let h4 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23162 (r : Model) : Yes (asgn r) (seeds 23162) :=
  moveClause r 23162 (sparseMask 0x36004a005e006834be) (by decide +kernel) fun h =>
  let h0 := pos h (eq7050 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq48 r) rfl
  let h3 := pos h (eq38 r) rfl
  let h4 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23163 (r : Model) : Yes (asgn r) (seeds 23163) :=
  moveClause r 23163 (sparseMask 0x1e201ee01f4020034c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7051 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq251 r) rfl
  let h3 := pos h (eq248 r) rfl
  let h4 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23164 (r : Model) : Yes (asgn r) (seeds 23164) :=
  moveClause r 23164 (sparseMask 0x36004a0054006834c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7052 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq43 r) rfl
  let h3 := pos h (eq38 r) rfl
  let h4 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23165 (r : Model) : Yes (asgn r) (seeds 23165) :=
  moveClause r 23165 (sparseMask 0x1e201ee01f401fa34c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7053 r) rfl
  let h1 := pos h (eq254 r) rfl
  let h2 := pos h (eq251 r) rfl
  let h3 := pos h (eq248 r) rfl
  let h4 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23166 (r : Model) : Yes (asgn r) (seeds 23166) :=
  moveClause r 23166 (sparseMask 0x36004a0054005e34c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7054 r) rfl
  let h1 := pos h (eq48 r) rfl
  let h2 := pos h (eq43 r) rfl
  let h3 := pos h (eq38 r) rfl
  let h4 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23203 (r : Model) : Yes (asgn r) (seeds 23203) :=
  moveClause r 23203 (sparseMask 0x1e201e801fa020034c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7055 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq254 r) rfl
  let h3 := pos h (eq245 r) rfl
  let h4 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23204 (r : Model) : Yes (asgn r) (seeds 23204) :=
  moveClause r 23204 (sparseMask 0x360040005e006834ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq7056 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq48 r) rfl
  let h3 := pos h (eq33 r) rfl
  let h4 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23205 (r : Model) : Yes (asgn r) (seeds 23205) :=
  moveClause r 23205 (sparseMask 0x1e201e801f4020034cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7057 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq251 r) rfl
  let h3 := pos h (eq245 r) rfl
  let h4 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23206 (r : Model) : Yes (asgn r) (seeds 23206) :=
  moveClause r 23206 (sparseMask 0x3600400054006834ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq7058 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq43 r) rfl
  let h3 := pos h (eq33 r) rfl
  let h4 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23207 (r : Model) : Yes (asgn r) (seeds 23207) :=
  moveClause r 23207 (sparseMask 0x1e201e801f401fa34d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7059 r) rfl
  let h1 := pos h (eq254 r) rfl
  let h2 := pos h (eq251 r) rfl
  let h3 := pos h (eq245 r) rfl
  let h4 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23208 (r : Model) : Yes (asgn r) (seeds 23208) :=
  moveClause r 23208 (sparseMask 0x3600400054005e34d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7060 r) rfl
  let h1 := pos h (eq48 r) rfl
  let h2 := pos h (eq43 r) rfl
  let h3 := pos h (eq33 r) rfl
  let h4 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

end ElevenFiveSAT
