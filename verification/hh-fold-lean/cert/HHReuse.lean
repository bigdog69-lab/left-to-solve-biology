import HHSelect
import HHSelectOut
import HHFoldVoltage

/-!
# The jet propagation uses no additional interval hypotheses

A single source direction isolates each needed first derivative and
mixed second derivative from one of the 383 sparse columns. The two
missing voltage directions vanish by construction of the initial
state and by the event condition at the last node.
-/
noncomputable section
namespace HHRaw
open HHShooting HHJet
open HHBound (I V e)

def drive (k j : Nat) : ℝ × Phase :=
  if j = 4 then (1,0) else (0,axis k j)

def elem (A : Arcs) (z : V) (k j q : Nat) : Phase :=
  if q = 0 then d1 A z k (drive k j)
  else fderiv ℝ (fderiv ℝ (joint A k)) (z 3,state z k) (drive k j) (0,variation z k)

theorem recovery {A : Arcs} {z : V} (hs : ArcSmooth A z) (h : DerivBox A z)
    (ht : NodeSteps A z) {k i j q : Nat} (hk : k < 48) (hi : i < 4)
    (hj : j < 5) (hq : q < 2) :
    holds (row i (elem A z k j q)) (pull k i j q) := by
  unfold pull
  by_cases first : k = 0 ∧ j = 0
  · rw [if_pos (Or.inl first)]
    obtain ⟨rfl,rfl⟩ := first
    have dz : drive 0 0 = 0 := rfl
    simp [elem,dz,holds,encl]
  by_cases last : k = 47 ∧ i = 0
  · rw [if_pos (Or.inr last)]
    obtain ⟨rfl,rfl⟩ := last
    have ve := voltageZero ht hs (drive 47 j)
    unfold elem
    split <;> simp [ve.1,ve.2,holds,encl]
  rw [if_neg (not_or.mpr ⟨first,last⟩)]
  let a : I := ⟨dst k i q,by unfold dst; split <;> omega⟩
  let b : I := ⟨src k j,by unfold src; split_ifs <;> omega⟩
  obtain ⟨hd,hv,hs',hv',hl⟩ := select (b:=b) hk hj first rfl
  change (e b 3,stateDir (e b) k) = drive k j at hd
  have he := selectOut A z (e b) hk hi hq last (a:=a) rfl hs' hv' hl
  have eq : predictor A z (e b) a = row i (elem A z k j q) := by
    rw [he]
    have ez : ((0:ℝ),variation (e b) k) = (0:ℝ × Phase) := by rw [hv]; rfl
    simp only [elem,dAdvance,dPropagate,d1,hd,ez,map_zero,add_zero]
  rw [← eq]
  exact data_cell h b a

theorem reuse {A : Arcs} {z : V} (hs : ArcSmooth A z) (h : DerivBox A z)
    (ht : NodeSteps A z) : MixedJets A z := by
  refine ⟨?_,?_,?_⟩
  · intro k hk i hi j hj
    rw [← (comparisons hk hi).1 j (by omega)]
    have he := recovery hs h ht hk hi (j:=j) (by omega) (q:=0) (by decide)
    simp only [elem,if_true,drive,if_neg (show j ≠ 4 by omega)] at he
    exact he
  · intro k hk i hi
    rw [← (comparisons hk hi).1 4 (by decide)]
    exact recovery hs h ht hk hi (j:=4) (by decide) (q:=0) (by decide)
  · intro k hk i hi j hj
    rw [← (comparisons hk hi).2 j hj]
    have he := recovery hs h ht hk hi (j:=j) (by omega) (q:=1) (by decide)
    simp only [elem,one_ne_zero,if_false,drive,if_neg (show j ≠ 4 by omega)] at he
    exact he

#print axioms HHRaw.reuse
end HHRaw
