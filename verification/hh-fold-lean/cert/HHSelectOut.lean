import HHLookup
/-!
Extracting a single flight derivative from the corresponding scalar
matching equation. A basis input at the node or in the current gives
no contribution from the next node or the section closing subtraction.
-/
noncomputable section
namespace HHRaw
open HHBound (I V e)
open HHShooting HHJet

private theorem extractCoord (i : Nat) (hi : i < 4) (p : Phase) : coord p i = row i p := by
  interval_cases i <;> rfl

private theorem extractGate (i : Nat) (hi : i < 4) (hp : 0 < i) (p : Phase) :
    gate p.2 (i-1) = row i p := by
  interval_cases i <;> rfl

private theorem zeroGate (j : Nat) : gate 0 j = 0 := by
  unfold gate
  split <;> rfl

theorem selectOut (A : Arcs) (z d : V) {k i q : Nat} (hk : k < 48) (hi : i < 4) (hq : q < 2)
    (hg : ¬(k = 47 ∧ i = 0)) {a : I} (ha : a.val = dst k i q)
    (hs : state d (k+1) = 0) (hv : variation d (k+1) = 0)
    (hl : k = 47 → (start d).1 = 0 ∧ tangent d = 0) :
    predictor A z d a = row i (if q = 0 then dAdvance A z d k else dPropagate A z d k) := by
  unfold dst at ha
  by_cases he : k = 47
  · subst k
    simp only [if_true] at ha
    have hp : 0 < i := by omega
    have ha₀ : ¬ a.val < 376 := by omega
    obtain ⟨left,right⟩ := hl rfl
    rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl
    · have ha₁ : a.val < 379 := by omega
      have ai : a.val - 376 = i-1 := by omega
      simp only [predictor,if_neg ha₀,if_pos ha₁,ai,left,zeroGate,sub_zero,if_true]
      exact extractGate i hi hp _
    · have ha₁ : ¬ a.val < 379 := by omega
      have ha₂ : a.val < 382 := by omega
      have ai : a.val - 379 = i-1 := by omega
      simp only [predictor,if_neg ha₀,if_neg ha₁,if_pos ha₂,ai,right,zeroGate,sub_zero,
        one_ne_zero,if_false]
      exact extractGate i hi hp _
  · rw [if_neg he] at ha
    have ha₀ : a.val < 376 := by omega
    have hdiv : a.val / 8 = k := by omega
    rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl
    · have hmod : a.val % 8 = i := by omega
      simp only [predictor,if_pos ha₀,hdiv,hmod,if_pos hi,hs,extractCoord i hi,map_zero,
        sub_zero,if_true]
    · have hmod : a.val % 8 = 4+i := by omega
      have hp : ¬ 4+i < 4 := by omega
      simp only [predictor,if_pos ha₀,hdiv,hmod,if_neg hp,Nat.add_sub_cancel_left,hv,
        extractCoord i hi,map_zero,sub_zero,one_ne_zero,if_false]

#print axioms HHRaw.selectOut
end HHRaw
