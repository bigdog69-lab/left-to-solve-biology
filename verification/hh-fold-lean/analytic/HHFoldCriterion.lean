import HHFoldDynamics
import HHSpectral

/-!
# Fold criterion with the numerical boxes of #269

It suffices to establish a C² three-gate return map, a fixed point with
its transported neutral tangent, and the stated dyadic enclosures at this
point. The transversality and quadratic signs, invertible bordering, unit
root, contraction of the remaining multipliers, local solution count and
stability of each side are all consequences. No continuity of individually
labelled complex eigenvalues is needed. The optional B can be any condition
holding throughout the local domain, e.g. well-defined transverse return.
-/
noncomputable section
open Set Filter Topology
namespace HHFold

def Enclosed (P : Point → Gates) (x : Point) (v : Gates) :=
  HHSpectrum.Enclosed (mat (fderiv ℝ P x)) v (jet P x v) (parameter (fderiv ℝ P x))

structure Result (P : Point → Gates) (x : Point) (v : Gates) (B : Point → Prop) : Prop where
  fixed : P x = x.1
  neutral : fderiv ℝ P x (v,0) = v
  normed : v 2 = 1
  spectral : Split (traceAt P x) (minorsAt P x) (detAt P x) 1
  coefficients : ∃ L : Gates →L[ℝ] ℝ, L v = 1 ∧
    (∀ y : Gates, L (fderiv ℝ P x (y,0)) = L y) ∧
    L (jet P x v) / 2 < 0 ∧ 0 < L (parameter (fderiv ℝ P x))
  count : Fold (augmented P x) x current
    (fun z => B z ∧ IsSaddle P z) (fun z => B z ∧ IsStable P z)

theorem normal_ident (A : DP) : normal A = HHSpectrum.cross (mat A) := by
  ext i
  fin_cases i <;>
    simp [normal, cross,vec, col,HHSpectrum.cross, mat,unit]

variable {P : Point → Gates} {x : Point} {v : Gates}

theorem enclosure_signs (bounds : Enclosed P x v) :
    0 < dot (normal (fderiv ℝ P x)) v ∧
    dot (normal (fderiv ℝ P x)) (jet P x v) < 0 ∧
    0 < dot (normal (fderiv ℝ P x)) (parameter (fderiv ℝ P x)) ∧
    |traceAt P x - 1| + |minorsAt P x - (traceAt P x - 1)| < 1 := by
  rw [normal_ident]
  exact HHSpectrum.signs _ _ _ _ bounds

set_option maxHeartbeats 800000 in
theorem section_fold
    (s : ContDiffAt ℝ 2 P x) (fixed : P x = x.1)
    (neutral : fderiv ℝ P x (v,0) = v)
    (bounds : Enclosed P x v) {B : Point → Prop} (good : ∀ᶠ z in 𝓝 x, B z) :
    Result P x v B := by
  have vh : v 2 = 1 := by
    have b := bounds.v2
    norm_num [HHSpectrum.Box] at b
    exact le_antisymm b.2 b.1
  let A := fderiv ℝ P x
  let L := dot (normal A)
  obtain ⟨hn,hq,hb,small⟩ := enclosure_signs bounds
  obtain ⟨hroot,proj⟩ := central A neutral vh
  change atOne P x = 0 at hroot
  have hd : minorsAt P x - (traceAt P x - 1) = detAt P x := by
    unfold atOne rp at hroot
    linarith
  rw [hd] at small
  obtain ⟨ht,hc,hdet⟩ := coefficient_continuity s
  obtain ⟨split,splitNear⟩ := local_split ht hc hdet hroot
    (by linarith [neg_le_abs (detAt P x)])
    (by linarith [le_abs_self (detAt P x),abs_nonneg (traceAt P x - 1)])
  refine ⟨fixed,neutral,vh,split,?_,?_⟩
  · change 0 < L v at hn
    change L (jet P x v) < 0 at hq
    change 0 < L (parameter A) at hb
    refine ⟨(L v)⁻¹ • L, ?_, ?_, ?_, ?_⟩
    · exact inv_mul_cancel₀ hn.ne'
    · intro y
      have h := proj (y,0)
      change L (A (y,0) - y) = L (parameter A) * 0 at h
      rw [map_sub, mul_zero, sub_eq_zero] at h
      change (L v)⁻¹ * L (A (y,0)) = (L v)⁻¹ * L y
      rw [h]
    · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (inv_pos.mpr hn) hq) (by norm_num)
    · exact mul_pos (inv_pos.mpr hn) hb
  · obtain ⟨D,hD⟩ := nonsingular A neutral vh hb
    let F := augmented P x
    have f0 : F x = (0,0) := by simp [F, augmented,fixed]
    have fd : HasFDerivAt F (D : Point →L[ℝ] Point) x := by
      rw [hD]
      exact aug_diff x s
    have dt : D (v,0) = ((0 : Gates), (1 : ℝ)) := by
      change (D : Point →L[ℝ] Point) (v,0) = _
      rw [hD]
      change (fderiv ℝ P x (v,0) - v, v 2) = _
      rw [neutral, sub_self,vh]
    obtain ⟨g,cg⟩ := construct_curve f0 (aug_smooth s) fd dt
    have lft : ∀ u, L (D u).1 = L (parameter A) * current u := by
      intro u
      change L ((D : Point →L[ℝ] Point) u).1 = _
      rw [hD]
      exact proj u
    have qu : L (fderiv ℝ (fderiv ℝ F) x (v,0) (v,0)).1 =
        2 * (L (jet P x v) / 2) := by
      unfold F
      rw [aug_hess s]
      unfold jet; ring
    obtain ⟨zj,dj⟩ := curvature cg fd dt (aug_smooth s) current L hb lft qu
    have pos : 0 < -2 * (L (jet P x v) / 2) / L (parameter A) :=
      div_pos (mul_pos_of_neg_of_neg (by norm_num)
        (div_neg_of_neg_of_pos hq (by norm_num))) hb
    apply classify_curve cg (aug_smooth s).continuousAt pos zj dj good
    have orient := oriented (det_crossing s neutral vh cg) (neg_pos.mpr hq)
      (show (atOne P ∘ g) 0 = 0 by rw [Function.comp_apply,cg.center,hroot])
    rw [← cg.center] at splitNear
    filter_upwards [orient,cg.smooth.continuousAt.eventually splitNear] with t st splitT
    obtain ⟨w,sw⟩ := splitT
    exact ⟨fun tn => sw.classify.2 (st.1 tn),fun tp => sw.classify.1 (st.2 tp)⟩

#print axioms HHFold.section_fold
end HHFold
