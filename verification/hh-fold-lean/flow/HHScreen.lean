import HHCompare
import HHBundleFinal

/-! Independent checks of all initial conditions and of the 47 regular
endpoint intervals against the physical residual and derivative tables. -/
noncomputable section
open HHMesh HHMatch HHRaw HHBundle HHShooting
namespace HHJoint

def startBox (P k c : ℕ) := (first P k c).start P
def endBoxOf (P k c : ℕ) := (last P k c).finish P

def cin (k : ℕ) :=
  tight (startBox 192 k 0) (initNum k) && tight (startBox 192 k 1) (tanNum k)

def din (k : ℕ) :=
  (startBox 128 k 0).fits (initNum k) (err k) (2^76) &&
  (startBox 128 k 1).fits (tanNum k) (err k) (2^76)

def dinj (k j : ℕ) :=
  (startBox 128 k (2+j)).fits (basis j) 0 0 &&
  (startBox 128 k (7+j)).fits (fun _ => 0) 0 0

def ctest (k i q : ℕ) :=
  covered (channel (endBoxOf 192 k q) i) (shift k q i) (pick (dst k i q) f0)

def dtest (k i j q : ℕ) :=
  covered (channel (endBoxOf 128 k (if q = 0 then 2+j else 7+j)) i) 0 (pull k i j q)

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

def initialsProp (k : ℕ) : Prop := cin k = true ∧ din k = true ∧ ∀ j : Fin 5, ¬(k = 0 ∧ j.val = 0) → dinj k j = true
instance (k : ℕ) : Decidable (initialsProp k) := by unfold initialsProp; infer_instance
private theorem initials0 : initialsProp 0 := by decide +kernel
private theorem initials1 : initialsProp 1 := by decide +kernel
private theorem initials2 : initialsProp 2 := by decide +kernel
private theorem initials3 : initialsProp 3 := by decide +kernel
private theorem initials4 : initialsProp 4 := by decide +kernel
private theorem initials5 : initialsProp 5 := by decide +kernel
private theorem initials6 : initialsProp 6 := by decide +kernel
private theorem initials7 : initialsProp 7 := by decide +kernel
private theorem initials8 : initialsProp 8 := by decide +kernel
private theorem initials9 : initialsProp 9 := by decide +kernel
private theorem initials10 : initialsProp 10 := by decide +kernel
private theorem initials11 : initialsProp 11 := by decide +kernel
private theorem initials12 : initialsProp 12 := by decide +kernel
private theorem initials13 : initialsProp 13 := by decide +kernel
private theorem initials14 : initialsProp 14 := by decide +kernel
private theorem initials15 : initialsProp 15 := by decide +kernel
private theorem initials16 : initialsProp 16 := by decide +kernel
private theorem initials17 : initialsProp 17 := by decide +kernel
private theorem initials18 : initialsProp 18 := by decide +kernel
private theorem initials19 : initialsProp 19 := by decide +kernel
private theorem initials20 : initialsProp 20 := by decide +kernel
private theorem initials21 : initialsProp 21 := by decide +kernel
private theorem initials22 : initialsProp 22 := by decide +kernel
private theorem initials23 : initialsProp 23 := by decide +kernel
private theorem initials24 : initialsProp 24 := by decide +kernel
private theorem initials25 : initialsProp 25 := by decide +kernel
private theorem initials26 : initialsProp 26 := by decide +kernel
private theorem initials27 : initialsProp 27 := by decide +kernel
private theorem initials28 : initialsProp 28 := by decide +kernel
private theorem initials29 : initialsProp 29 := by decide +kernel
private theorem initials30 : initialsProp 30 := by decide +kernel
private theorem initials31 : initialsProp 31 := by decide +kernel
private theorem initials32 : initialsProp 32 := by decide +kernel
private theorem initials33 : initialsProp 33 := by decide +kernel
private theorem initials34 : initialsProp 34 := by decide +kernel
private theorem initials35 : initialsProp 35 := by decide +kernel
private theorem initials36 : initialsProp 36 := by decide +kernel
private theorem initials37 : initialsProp 37 := by decide +kernel
private theorem initials38 : initialsProp 38 := by decide +kernel
private theorem initials39 : initialsProp 39 := by decide +kernel
private theorem initials40 : initialsProp 40 := by decide +kernel
private theorem initials41 : initialsProp 41 := by decide +kernel
private theorem initials42 : initialsProp 42 := by decide +kernel
private theorem initials43 : initialsProp 43 := by decide +kernel
private theorem initials44 : initialsProp 44 := by decide +kernel
private theorem initials45 : initialsProp 45 := by decide +kernel
private theorem initials46 : initialsProp 46 := by decide +kernel
private theorem initials47 : initialsProp 47 := by decide +kernel

theorem initials (k : Fin 48) : initialsProp k := by
  rcases k with ⟨k,hk⟩
  change initialsProp k
  interval_cases k
  · exact initials0
  · exact initials1
  · exact initials2
  · exact initials3
  · exact initials4
  · exact initials5
  · exact initials6
  · exact initials7
  · exact initials8
  · exact initials9
  · exact initials10
  · exact initials11
  · exact initials12
  · exact initials13
  · exact initials14
  · exact initials15
  · exact initials16
  · exact initials17
  · exact initials18
  · exact initials19
  · exact initials20
  · exact initials21
  · exact initials22
  · exact initials23
  · exact initials24
  · exact initials25
  · exact initials26
  · exact initials27
  · exact initials28
  · exact initials29
  · exact initials30
  · exact initials31
  · exact initials32
  · exact initials33
  · exact initials34
  · exact initials35
  · exact initials36
  · exact initials37
  · exact initials38
  · exact initials39
  · exact initials40
  · exact initials41
  · exact initials42
  · exact initials43
  · exact initials44
  · exact initials45
  · exact initials46
  · exact initials47

#print axioms HHJoint.initials

def centersProp (k : ℕ) : Prop := ∀ i : Fin 4, ∀ q : Fin 2, ctest k i q = true
instance (k : ℕ) : Decidable (centersProp k) := by unfold centersProp; infer_instance
private theorem centers0 : centersProp 0 := by decide +kernel
private theorem centers1 : centersProp 1 := by decide +kernel
private theorem centers2 : centersProp 2 := by decide +kernel
private theorem centers3 : centersProp 3 := by decide +kernel
private theorem centers4 : centersProp 4 := by decide +kernel
private theorem centers5 : centersProp 5 := by decide +kernel
private theorem centers6 : centersProp 6 := by decide +kernel
private theorem centers7 : centersProp 7 := by decide +kernel
private theorem centers8 : centersProp 8 := by decide +kernel
private theorem centers9 : centersProp 9 := by decide +kernel
private theorem centers10 : centersProp 10 := by decide +kernel
private theorem centers11 : centersProp 11 := by decide +kernel
private theorem centers12 : centersProp 12 := by decide +kernel
private theorem centers13 : centersProp 13 := by decide +kernel
private theorem centers14 : centersProp 14 := by decide +kernel
private theorem centers15 : centersProp 15 := by decide +kernel
private theorem centers16 : centersProp 16 := by decide +kernel
private theorem centers17 : centersProp 17 := by decide +kernel
private theorem centers18 : centersProp 18 := by decide +kernel
private theorem centers19 : centersProp 19 := by decide +kernel
private theorem centers20 : centersProp 20 := by decide +kernel
private theorem centers21 : centersProp 21 := by decide +kernel
private theorem centers22 : centersProp 22 := by decide +kernel
private theorem centers23 : centersProp 23 := by decide +kernel
private theorem centers24 : centersProp 24 := by decide +kernel
private theorem centers25 : centersProp 25 := by decide +kernel
private theorem centers26 : centersProp 26 := by decide +kernel
private theorem centers27 : centersProp 27 := by decide +kernel
private theorem centers28 : centersProp 28 := by decide +kernel
private theorem centers29 : centersProp 29 := by decide +kernel
private theorem centers30 : centersProp 30 := by decide +kernel
private theorem centers31 : centersProp 31 := by decide +kernel
private theorem centers32 : centersProp 32 := by decide +kernel
private theorem centers33 : centersProp 33 := by decide +kernel
private theorem centers34 : centersProp 34 := by decide +kernel
private theorem centers35 : centersProp 35 := by decide +kernel
private theorem centers36 : centersProp 36 := by decide +kernel
private theorem centers37 : centersProp 37 := by decide +kernel
private theorem centers38 : centersProp 38 := by decide +kernel
private theorem centers39 : centersProp 39 := by decide +kernel
private theorem centers40 : centersProp 40 := by decide +kernel
private theorem centers41 : centersProp 41 := by decide +kernel
private theorem centers42 : centersProp 42 := by decide +kernel
private theorem centers43 : centersProp 43 := by decide +kernel
private theorem centers44 : centersProp 44 := by decide +kernel
private theorem centers45 : centersProp 45 := by decide +kernel
private theorem centers46 : centersProp 46 := by decide +kernel

theorem centers (k : Fin 47) : centersProp k := by
  rcases k with ⟨k,hk⟩
  change centersProp k
  interval_cases k
  · exact centers0
  · exact centers1
  · exact centers2
  · exact centers3
  · exact centers4
  · exact centers5
  · exact centers6
  · exact centers7
  · exact centers8
  · exact centers9
  · exact centers10
  · exact centers11
  · exact centers12
  · exact centers13
  · exact centers14
  · exact centers15
  · exact centers16
  · exact centers17
  · exact centers18
  · exact centers19
  · exact centers20
  · exact centers21
  · exact centers22
  · exact centers23
  · exact centers24
  · exact centers25
  · exact centers26
  · exact centers27
  · exact centers28
  · exact centers29
  · exact centers30
  · exact centers31
  · exact centers32
  · exact centers33
  · exact centers34
  · exact centers35
  · exact centers36
  · exact centers37
  · exact centers38
  · exact centers39
  · exact centers40
  · exact centers41
  · exact centers42
  · exact centers43
  · exact centers44
  · exact centers45
  · exact centers46

#print axioms HHJoint.centers

def columnsProp (k : ℕ) : Prop := ∀ i : Fin 4, ∀ j : Fin 5, ∀ q : Fin 2, ¬(k = 0 ∧ j.val = 0) → dtest k i j q = true
instance (k : ℕ) : Decidable (columnsProp k) := by unfold columnsProp; infer_instance
private theorem columns0 : columnsProp 0 := by decide +kernel
private theorem columns1 : columnsProp 1 := by decide +kernel
private theorem columns2 : columnsProp 2 := by decide +kernel
private theorem columns3 : columnsProp 3 := by decide +kernel
private theorem columns4 : columnsProp 4 := by decide +kernel
private theorem columns5 : columnsProp 5 := by decide +kernel
private theorem columns6 : columnsProp 6 := by decide +kernel
private theorem columns7 : columnsProp 7 := by decide +kernel
private theorem columns8 : columnsProp 8 := by decide +kernel
private theorem columns9 : columnsProp 9 := by decide +kernel
private theorem columns10 : columnsProp 10 := by decide +kernel
private theorem columns11 : columnsProp 11 := by decide +kernel
private theorem columns12 : columnsProp 12 := by decide +kernel
private theorem columns13 : columnsProp 13 := by decide +kernel
private theorem columns14 : columnsProp 14 := by decide +kernel
private theorem columns15 : columnsProp 15 := by decide +kernel
private theorem columns16 : columnsProp 16 := by decide +kernel
private theorem columns17 : columnsProp 17 := by decide +kernel
private theorem columns18 : columnsProp 18 := by decide +kernel
private theorem columns19 : columnsProp 19 := by decide +kernel
private theorem columns20 : columnsProp 20 := by decide +kernel
private theorem columns21 : columnsProp 21 := by decide +kernel
private theorem columns22 : columnsProp 22 := by decide +kernel
private theorem columns23 : columnsProp 23 := by decide +kernel
private theorem columns24 : columnsProp 24 := by decide +kernel
private theorem columns25 : columnsProp 25 := by decide +kernel
private theorem columns26 : columnsProp 26 := by decide +kernel
private theorem columns27 : columnsProp 27 := by decide +kernel
private theorem columns28 : columnsProp 28 := by decide +kernel
private theorem columns29 : columnsProp 29 := by decide +kernel
private theorem columns30 : columnsProp 30 := by decide +kernel
private theorem columns31 : columnsProp 31 := by decide +kernel
private theorem columns32 : columnsProp 32 := by decide +kernel
private theorem columns33 : columnsProp 33 := by decide +kernel
private theorem columns34 : columnsProp 34 := by decide +kernel
private theorem columns35 : columnsProp 35 := by decide +kernel
private theorem columns36 : columnsProp 36 := by decide +kernel
private theorem columns37 : columnsProp 37 := by decide +kernel
private theorem columns38 : columnsProp 38 := by decide +kernel
private theorem columns39 : columnsProp 39 := by decide +kernel
private theorem columns40 : columnsProp 40 := by decide +kernel
private theorem columns41 : columnsProp 41 := by decide +kernel
private theorem columns42 : columnsProp 42 := by decide +kernel
private theorem columns43 : columnsProp 43 := by decide +kernel
private theorem columns44 : columnsProp 44 := by decide +kernel
private theorem columns45 : columnsProp 45 := by decide +kernel
private theorem columns46 : columnsProp 46 := by decide +kernel

theorem columns (k : Fin 47) : columnsProp k := by
  rcases k with ⟨k,hk⟩
  change columnsProp k
  interval_cases k
  · exact columns0
  · exact columns1
  · exact columns2
  · exact columns3
  · exact columns4
  · exact columns5
  · exact columns6
  · exact columns7
  · exact columns8
  · exact columns9
  · exact columns10
  · exact columns11
  · exact columns12
  · exact columns13
  · exact columns14
  · exact columns15
  · exact columns16
  · exact columns17
  · exact columns18
  · exact columns19
  · exact columns20
  · exact columns21
  · exact columns22
  · exact columns23
  · exact columns24
  · exact columns25
  · exact columns26
  · exact columns27
  · exact columns28
  · exact columns29
  · exact columns30
  · exact columns31
  · exact columns32
  · exact columns33
  · exact columns34
  · exact columns35
  · exact columns36
  · exact columns37
  · exact columns38
  · exact columns39
  · exact columns40
  · exact columns41
  · exact columns42
  · exact columns43
  · exact columns44
  · exact columns45
  · exact columns46

#print axioms HHJoint.columns

end HHJoint
