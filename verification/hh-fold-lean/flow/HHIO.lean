import HHScreen
import HHJetSteps

/-! The tuple-valued initial data and readouts use the exact coordinate
order of the integration code. Column 0 at node zero is never needed. -/
noncomputable section
open HHMesh HHMatch HHRaw HHBundle HHShooting HHVar HHActual
open HHBound (V radius)
open Metric
namespace HHJoint

def pairRows (k : ℕ) (b : Bool) := data 192 k (if b then 1 else 0)
def quadIndex (j : ℕ) : Bool × Bool → ℕ
  | (false,false) => 0
  | (false,true) => 2+j
  | (true,false) => 1
  | (true,true) => 7+j
def quadRows (k j : ℕ) (b : Bool × Bool) := data 128 k (quadIndex j b)

theorem pair_start {k : ℕ} (hk : k < 48) :
    Starts 192 pairRead (front ∘ pairRows k) (inputPair k) := by
  have h : cin k = true := (initials ⟨k,hk⟩).1
  rw [cin,Bool.and_eq_true] at h
  intro i
  cases i with
  | false => exact tight_in h.1 (start_scaled hk)
  | true => exact tight_in h.2 (tan_scaled hk)

theorem quad_start {k j : ℕ} (hk : k < 48) (hj : j < 5) (ok : ¬(k = 0 ∧ j = 0))
    {z : V} (hz : z ∈ closedBall trial radius) :
    Starts 128 quadRead (front ∘ quadRows k j) (inputQuad z k j) := by
  have h : din k = true := (initials ⟨k,hk⟩).2.1
  have m : dinj k j = true := (initials ⟨k,hk⟩).2.2 ⟨j,hj⟩ ok
  rw [din,Bool.and_eq_true] at h
  rw [dinj,Bool.and_eq_true] at m
  rintro ⟨u,v⟩
  cases u <;> cases v
  · exact convert (initial_from_check (p:=(z 3,state z k)) hk
      (HHWindow.near hz k).self_of_nhds (by intro h;subst k;rfl) h.1)
  · exact from_exact (basis_ok hj ok) m.1
  · exact tan_in hk hz h.2
  · exact from_exact (x:=0) (by simp [scaled]) m.2

theorem pair_out {k : ℕ} (hk : k < 47) {x : Pair}
    (res : ∀ i, ((back (pairRows k i)).finish 192).InP 192 (pairRead i x)) :
    outputPair k x := by
  intro i hi q hq _
  have h : ctest k i q = true := centers ⟨k,hk⟩ ⟨i,hi⟩ ⟨q,hq⟩
  simp only [firstOut,if_neg hk.ne]
  apply center_ok hk hi _ h
  rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl
  · exact res false
  · exact res true

theorem quad_out {k j : ℕ} (hk : k < 47) (hj : j < 5) (ok : ¬(k = 0 ∧ j = 0))
    {J : ℝ} {x : Quad}
    (res : ∀ i, ((back (quadRows k j i)).finish 128).InP 128 (quadRead i x)) :
    outputQuad k j J x := by
  intro i hi q hq _
  have h : dtest k i j q = true := columns ⟨k,hk⟩ ⟨i,hi⟩ ⟨j,hj⟩ ⟨q,hq⟩ ok
  simp only [firstOut,secondOut,if_neg hk.ne]
  apply column_ok hi _ h
  by_cases e : q = 0
  · simp only [if_pos e]; exact res (false,true)
  · simp only [if_neg e]; exact res (true,true)

#print axioms HHJoint.pair_start
#print axioms HHJoint.quad_start
#print axioms HHJoint.pair_out
#print axioms HHJoint.quad_out
end HHJoint
