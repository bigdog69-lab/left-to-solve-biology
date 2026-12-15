import HHIO
import HHMixedTable
import HHMeshBounds

/-!
# Matching the physical tube to the mixed packets

The physical mesh and derivative mesh have different bit layouts. Compare
the decoded interval endpoints and check the auxiliary columns are inhabited.
Use the first gate direction, which exists even at the constrained node.
-/
noncomputable section
open HHBundle HHMesh HHVar HHMixed
namespace HHJoint

def rowsAt (k n : ℕ) (i : Column) : Raw := front ((quadRows k 1 i).drop n)

def populated (a : Box) : Bool :=
  decide (a.u.lo ≤ a.u.hi ∧ a.m.lo ≤ a.m.hi ∧ a.n.lo ≤ a.n.hi ∧ a.h.lo ≤ a.h.hi)

def agrees (k n : ℕ) (w : Box) (a : ℕ) : Bool :=
  let r := rowsAt k n (false,false)
  (decide (r.ticks = w.len) && fits (rowField a) (r.start 128) &&
    fits w (r.tube 128)) &&
    ((List.range 26).all fun i => fits (Box.row (r.coeffs 128) i) (Box.row (table a) i)) &&
    decide (∀ i : Column, n < (quadRows k 1 i).length ∧
      populated ((rowsAt k n i).start 128) = true ∧ populated ((rowsAt k n i).tube 128) = true)

def agreesAll (k : ℕ) : ℕ → List Box → List ℕ → Bool
  | _,[],[] => true
  | n,w::ws,a::as => agrees k n w a && agreesAll k (n+1) ws as
  | _,_,_ => false

def agreesAt (k : ℕ) := agreesAll k 0 (prefixBoxes k) (packets k)

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem agree0 : agreesAt 0 = true := by decide +kernel
private theorem agree1 : agreesAt 1 = true := by decide +kernel
private theorem agree2 : agreesAt 2 = true := by decide +kernel
private theorem agree3 : agreesAt 3 = true := by decide +kernel
private theorem agree4 : agreesAt 4 = true := by decide +kernel
private theorem agree5 : agreesAt 5 = true := by decide +kernel
private theorem agree6 : agreesAt 6 = true := by decide +kernel
private theorem agree7 : agreesAt 7 = true := by decide +kernel
private theorem agree8 : agreesAt 8 = true := by decide +kernel
private theorem agree9 : agreesAt 9 = true := by decide +kernel
private theorem agree10 : agreesAt 10 = true := by decide +kernel
private theorem agree11 : agreesAt 11 = true := by decide +kernel
private theorem agree12 : agreesAt 12 = true := by decide +kernel
private theorem agree13 : agreesAt 13 = true := by decide +kernel
private theorem agree14 : agreesAt 14 = true := by decide +kernel
private theorem agree15 : agreesAt 15 = true := by decide +kernel
private theorem agree16 : agreesAt 16 = true := by decide +kernel
private theorem agree17 : agreesAt 17 = true := by decide +kernel
private theorem agree18 : agreesAt 18 = true := by decide +kernel
private theorem agree19 : agreesAt 19 = true := by decide +kernel
private theorem agree20 : agreesAt 20 = true := by decide +kernel
private theorem agree21 : agreesAt 21 = true := by decide +kernel
private theorem agree22 : agreesAt 22 = true := by decide +kernel
private theorem agree23 : agreesAt 23 = true := by decide +kernel
private theorem agree24 : agreesAt 24 = true := by decide +kernel
private theorem agree25 : agreesAt 25 = true := by decide +kernel
private theorem agree26 : agreesAt 26 = true := by decide +kernel
private theorem agree27 : agreesAt 27 = true := by decide +kernel
private theorem agree28 : agreesAt 28 = true := by decide +kernel
private theorem agree29 : agreesAt 29 = true := by decide +kernel
private theorem agree30 : agreesAt 30 = true := by decide +kernel
private theorem agree31 : agreesAt 31 = true := by decide +kernel
private theorem agree32 : agreesAt 32 = true := by decide +kernel
private theorem agree33 : agreesAt 33 = true := by decide +kernel
private theorem agree34 : agreesAt 34 = true := by decide +kernel
private theorem agree35 : agreesAt 35 = true := by decide +kernel
private theorem agree36 : agreesAt 36 = true := by decide +kernel
private theorem agree37 : agreesAt 37 = true := by decide +kernel
private theorem agree38 : agreesAt 38 = true := by decide +kernel
private theorem agree39 : agreesAt 39 = true := by decide +kernel
private theorem agree40 : agreesAt 40 = true := by decide +kernel
private theorem agree41 : agreesAt 41 = true := by decide +kernel
private theorem agree42 : agreesAt 42 = true := by decide +kernel
private theorem agree43 : agreesAt 43 = true := by decide +kernel
private theorem agree44 : agreesAt 44 = true := by decide +kernel
private theorem agree45 : agreesAt 45 = true := by decide +kernel
private theorem agree46 : agreesAt 46 = true := by decide +kernel
private theorem agree47 : agreesAt 47 = true := by decide +kernel
theorem agree_last : agrees 47 (prefixBoxes 47).length endBox lastPacket = true := by decide +kernel

theorem matching {k : ℕ} (hk : k < 48) : agreesAt k = true := by
  interval_cases k
  · exact agree0
  · exact agree1
  · exact agree2
  · exact agree3
  · exact agree4
  · exact agree5
  · exact agree6
  · exact agree7
  · exact agree8
  · exact agree9
  · exact agree10
  · exact agree11
  · exact agree12
  · exact agree13
  · exact agree14
  · exact agree15
  · exact agree16
  · exact agree17
  · exact agree18
  · exact agree19
  · exact agree20
  · exact agree21
  · exact agree22
  · exact agree23
  · exact agree24
  · exact agree25
  · exact agree26
  · exact agree27
  · exact agree28
  · exact agree29
  · exact agree30
  · exact agree31
  · exact agree32
  · exact agree33
  · exact agree34
  · exact agree35
  · exact agree36
  · exact agree37
  · exact agree38
  · exact agree39
  · exact agree40
  · exact agree41
  · exact agree42
  · exact agree43
  · exact agree44
  · exact agree45
  · exact agree46
  · exact agree47

#print axioms matching
#print axioms agree_last
end HHJoint
