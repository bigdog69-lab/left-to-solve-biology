import HHAssembly

/-!
# Center data before preconditioning

At the trial point only 382 absolute enclosures are needed. These
concern the arc value and the propagated input tangent. The normalization
is checked exactly. All the balls in this file use scale 2⁻¹⁹².
-/
noncomputable section
namespace HHRaw
open HHShooting HHJet
open HHBound (I)
set_option maxRecDepth 8192

def destination (k q : Nat) : Phase :=
  let n := if k = 47 then 0 else k+1
  if q = 0 then state trial n else variation trial n

def imageAt (A : Arcs) (k q : Nat) : Phase :=
  if q = 0 then joint A k (trial 3,state trial k)
  else d1 A trial k (0,variation trial k)

def CenterBoxes (A : Arcs) : Prop :=
  ∀ k < 48, ∀ i < 4, ∀ q < 2, ¬(k = 47 ∧ i = 0) →
    encl ((2:ℝ)^192 * (row i (imageAt A k q) - row i (destination k q))) (pick (dst k i q) f0)

private theorem centerJoint {A : Arcs} (h : ArcSmooth A trial) {k : Nat} (hk : k < 48) :
    propagate A trial k = d1 A trial k (0,variation trial k) := by
  have ins : HasFDerivAt (fun y : Phase => (trial 3,y))
      (ContinuousLinearMap.inr ℝ ℝ Phase) (state trial k) :=
    (hasFDerivAt_const (𝕜:=ℝ) (trial 3) (state trial k)).prodMk (hasFDerivAt_id _)
  have eq := (((h k hk).differentiableAt (by decide)).hasFDerivAt.comp
    (f := fun y : Phase => (trial 3, y)) (state trial k) ins).fderiv
  exact DFunLike.congr_fun eq (variation trial k)

private theorem scalar (i : Nat) (hi : i < 4) (p : Phase) : coord p i = row i p := by
  interval_cases i <;> rfl

private theorem atRow {A : Arcs} (h : ArcSmooth A trial) {k i q : Nat}
    (hk : k < 48) (hi : i < 4) (hq : q < 2) (hg : ¬(k = 47 ∧ i = 0)) {a : I}
    (ha : a.val = dst k i q) :
    residual A trial a = row i (imageAt A k q) - row i (destination k q) := by
  unfold dst at ha
  by_cases he : k = 47
  · subst k
    simp only [if_true] at ha
    have hp : 0 < i := by omega
    have ha₀ : ¬ a.val < 376 := by omega
    rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl
    · have ha₁ : a.val < 379 := by omega
      have ai : a.val - 376 = i-1 := by omega
      simp only [HHShooting.residual,if_neg ha₀,if_pos ha₁,ai,destination,imageAt,if_true]
      interval_cases i <;> rfl
    · have ha₁ : ¬ a.val < 379 := by omega
      have ha₂ : a.val < 382 := by omega
      have ai : a.val - 379 = i-1 := by omega
      simp only [HHShooting.residual,if_neg ha₀,if_neg ha₁,if_pos ha₂,ai,centerJoint h (k:=47) (by decide),
        destination,imageAt,if_true,one_ne_zero,if_false]
      interval_cases i <;> rfl
  · rw [if_neg he] at ha
    have ha₀ : a.val < 376 := by omega
    have hdiv : a.val / 8 = k := by omega
    rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl
    · have hmod : a.val % 8 = i := by omega
      simp only [HHShooting.residual,if_pos ha₀,hdiv,hmod,if_pos hi,scalar i hi,destination,imageAt,
        if_neg he,if_true]
      rfl
    · have hmod : a.val % 8 = 4+i := by omega
      have hp : ¬ 4+i < 4 := by omega
      simp only [HHShooting.residual,if_pos ha₀,hdiv,hmod,if_neg hp,Nat.add_sub_cancel_left,
        scalar i hi,centerJoint h hk,destination,imageAt,if_neg he,one_ne_zero,if_false]

theorem centerBoxes {A : Arcs} (h : ArcSmooth A trial) (f : CenterBoxes A) (a : I) :
    |(2:ℝ)^192 * residual A trial a - mid a f0| ≤ width a f0 := by
  rw [← (pick_correct a f0).1,← (pick_correct a f0).2]
  change encl ((2:ℝ)^192 * residual A trial a) (pick a.val f0)
  by_cases ha : a.val < 382
  · obtain ⟨k,i,q,hk,hi,hq,hg,hd,_⟩ := cover_indices ha
    rw [atRow h hk hi hq hg hd,hd]
    exact f k hk i hi q hq hg
  · have eq : a = 382 := Fin.ext (show a.val = 382 by omega)
    subst a
    change encl ((2:ℝ)^192 * (trial 6-1)) (pick 382 f0)
    rw [show pick 382 f0 = (0,0,0) by decide +kernel,trial,
      show trialNums.get (Fin.cast trial_length.symm (6:I)) = 2^192 by decide +kernel]
    norm_num [encl]

#print axioms HHRaw.centerBoxes
end HHRaw
