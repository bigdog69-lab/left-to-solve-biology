import HHArcResidual
import HHFoldJets

/-!
# Selecting one local jet column from the packed residual

At node zero the voltage is fixed. The current perturbation always uses
column 3. Every other selected column perturbs a single state component
and leaves the tangent and the target coordinates unchanged.
-/
namespace HHRaw
open HHShooting
open HHBound (I e)

private theorem read_e (b : I) (n : ℕ) :
    HHShooting.read (e b) n = if n = b.val then 1 else 0 := by
  unfold HHShooting.read
  split
  · simp [e,Pi.single_apply, Fin.ext_iff]
  · exact (if_neg (by omega : n ≠ b.val)).symm

private theorem selector {k j : Nat} {b : I}
    (hj : j < 5) (hg : ¬(k = 0 ∧ j = 0))
    (hb : b.val = (if j = 4 then 3 else if k = 0 then j-1 else 7+8*(k-1)+j)) :
    stateDir (e b) k = (if j = 4 then 0 else HHJet.axis k j) := by
  cases k with
  | zero =>
    interval_cases j
    · exact False.elim (hg ⟨rfl,rfl⟩)
    all_goals
      apply Prod.ext
      · rfl
      · funext i
        fin_cases i <;> norm_num [stateDir,start,read_e,hb,HHJet.axis,HHFold.unit]
  | succ k =>
    interval_cases j <;> apply Prod.ext
    case «1».snd =>
      funext i
      change HHShooting.read (e b) (8+8*k+i.val) = HHFold.unit 0 i
      have hb' : b.val = 8 + 8*k := by norm_num at hb; omega
      rw [read_e,hb']
      fin_cases i <;> simp [HHFold.unit]
    all_goals first
      | (funext i; fin_cases i <;>
          norm_num [stateDir,state,read_e,hb,HHJet.axis,HHFold.unit] <;>
          first | rfl | omega)
      | (norm_num [stateDir,state,read_e,hb,HHJet.axis,HHFold.unit] <;>
          first | rfl | omega)

set_option maxHeartbeats 900000 in
theorem select {k j : Nat} {b : I} (hk : k < 48) (hj : j < 5) (hg : ¬(k = 0 ∧ j = 0))
    (hb : b.val = (if j = 4 then 3 else if k = 0 then j-1 else 7+8*(k-1)+j)) :
    (e b 3, stateDir (e b) k) = (if j = 4 then (1,0) else (0,HHJet.axis k j)) ∧
    variation (e b) k = 0 ∧ state (e b) (k+1) = 0 ∧ variation (e b) (k+1) = 0 ∧
    (k = 47 → (start (e b)).1 = 0 ∧ tangent (e b) = 0) := by
  have off (i : ℕ) (hi : i ≠ b.val) : HHShooting.read (e b) i = 0 := by
    rw [read_e,if_neg hi]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have e3 : e b 3 = if 3 = b.val then 1 else 0 := by simp [e,Pi.single_apply,Fin.ext_iff]
    rw [selector hj hg hb,e3]
    split_ifs at hb ⊢ <;> first | rfl | omega
  · cases k with
    | zero =>
      refine Prod.ext ?_ ?_
      · rfl
      funext i
      exact off (4+i.val) (by split_ifs at hb <;> omega)
    | succ k =>
      apply Prod.ext
      · exact off (11+8*k) (by split_ifs at hb <;> omega)
      · funext i
        exact off (12+8*k+i.val) (by split_ifs at hb <;> omega)
  · apply Prod.ext
    · exact off (7+8*k) (by split_ifs at hb <;> omega)
    · funext i
      exact off (8+8*k+i.val) (by split_ifs at hb <;> omega)
  · apply Prod.ext
    · exact off (11+8*k) (by split_ifs at hb <;> omega)
    · funext i
      exact off (12+8*k+i.val) (by split_ifs at hb <;> omega)
  · intro last
    constructor
    · funext i
      exact off i.val (by split_ifs at hb <;> omega)
    · funext i
      exact off (4+i.val) (by split_ifs at hb <;> omega)

#print axioms HHRaw.select
end HHRaw
