import HHArcResidual
import HHFoldJets

/-! Tangent and inactive input coordinates of the packed shooting residual. -/
namespace HHRaw
open HHShooting
open HHBound (I e)

private theorem read_entry (b : I) (n : ℕ) :
    HHShooting.read (e b) n = if n = b.val then 1 else 0 := by
  unfold HHShooting.read
  split
  · simp [e,Pi.single_apply, Fin.ext_iff]
  · exact (if_neg (by omega : n ≠ b.val)).symm

private theorem zero_current {b : I} (hb : 3 ≠ b.val) : e b 3 = 0 := by
  simp [e,Fin.ext_iff,hb]

private theorem away {b : I} (i : ℕ) (hi : i ≠ b.val) :
    HHShooting.read (e b) i = 0 := by rw [read_entry,if_neg hi]

theorem inactive {k : Nat} {b : I} (_hk : k < 48)
    (hb : ¬ (b.val = 3 ∨ (k = 0 ∧ b.val < 7) ∨
      (k ≠ 0 ∧ 7+8*(k-1) ≤ b.val ∧ b.val < 15+8*(k-1)))) :
    (e b 3, stateDir (e b) k) = 0 ∧ variation (e b) k = 0 := by
  refine ⟨Prod.ext (zero_current (by omega)) ?_,?_⟩
  · change stateDir (e b) k = 0
    cases k with
    | zero =>
      refine Prod.ext ?_ ?_
      · rfl
      · funext i
        exact away i.val (by omega)
    | succ k =>
      refine Prod.ext ?_ ?_
      · exact away (7+8*k) (by omega)
      · funext i
        exact away (8+8*k+i.val) (by omega)
  · cases k with
    | zero =>
      refine Prod.ext ?_ ?_
      · rfl
      · funext i
        exact away (4+i.val) (by omega)
    | succ k =>
      refine Prod.ext ?_ ?_
      · exact away (11+8*k) (by omega)
      · funext i
        exact away (12+8*k+i.val) (by omega)

set_option maxHeartbeats 900000 in
theorem selectTan {k j : Nat} {b : I} (_hk : k < 48) (hj : j < 4) (hg : ¬(k = 0 ∧ j = 0))
    (hb : b.val = (if k = 0 then 3+j else 11+8*(k-1)+j)) :
    (e b 3, stateDir (e b) k) = 0 ∧ variation (e b) k = HHJet.axis k j ∧
    state (e b) (k+1) = 0 ∧ variation (e b) (k+1) = 0 ∧
    (k = 47 → (start (e b)).1 = 0 ∧ tangent (e b) = 0) := by
  refine ⟨Prod.ext (zero_current (by split_ifs at hb <;> omega)) ?_,?_,?_,?_,?_⟩
  · change stateDir (e b) k = 0
    cases k with
    | zero =>
      refine Prod.ext ?_ ?_
      · rfl
      · funext i
        exact away i.val (by split_ifs at hb <;> omega)
    | succ k =>
      refine Prod.ext ?_ ?_
      · exact away (7+8*k) (by split_ifs at hb <;> omega)
      · funext i
        exact away (8+8*k+i.val) (by split_ifs at hb <;> omega)
  · cases k with
    | zero =>
      interval_cases j
      · exact False.elim (hg ⟨rfl,rfl⟩)
      all_goals
        apply Prod.ext
        · rfl
        · funext i
          fin_cases i <;> norm_num [variation,tangent,read_entry,hb,HHJet.axis,HHFold.unit]
    | succ k =>
      interval_cases j <;> apply Prod.ext
      case «1».snd =>
        funext i
        change HHShooting.read (e b) (12+8*k+i.val) = HHFold.unit 0 i
        have hb' : b.val = 12 + 8*k := by norm_num at hb; omega
        rw [read_entry,hb']
        fin_cases i <;> simp [HHFold.unit]
      all_goals first
        | (funext i; fin_cases i <;>
            norm_num [variation,read_entry,hb,HHJet.axis,HHFold.unit] <;>
            first | rfl | omega)
        | (norm_num [variation,read_entry,hb,HHJet.axis,HHFold.unit])
  · apply Prod.ext
    · exact away (7+8*k) (by split_ifs at hb <;> omega)
    · funext i
      exact away (8+8*k+i.val) (by split_ifs at hb <;> omega)
  · apply Prod.ext
    · exact away (11+8*k) (by split_ifs at hb <;> omega)
    · funext i
      exact away (12+8*k+i.val) (by split_ifs at hb <;> omega)
  · intro last
    constructor
    · funext i
      exact away i.val (by split_ifs at hb <;> omega)
    · funext i
      exact away (4+i.val) (by split_ifs at hb <;> omega)

#print axioms HHRaw.selectTan
#print axioms HHRaw.inactive
end HHRaw
