import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The preconditioned Newton lemma used by the 48-arc shooting certificate.
No nonsingularity of the preconditioner, existence of an orbit, or convergence
of Newton iteration is assumed. We use a uniform ball, avoiding any numerical
assumptions about the iteration used to choose the original component weights.
-/

namespace HHNewton
open Metric
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A strict norm bound makes the composed derivative injective and therefore
surjective. In particular the preconditioner is injective even if its
construction involved approximate arithmetic. -/
theorem preconditioner (R D : E →L[ℝ] E) {q : ℝ} (hq : q < 1)
    (h : ∀ v, ‖v - R (D v)‖ ≤ q * ‖v‖) :
    Function.Injective R ∧ Function.Bijective D := by
  have hi : Function.Injective ((R.comp D).toLinearMap : E → E) := by
    intro x y hxy
    change R (D x) = R (D y) at hxy
    by_contra hne
    have z := h (x-y)
    rw [map_sub, map_sub, hxy, sub_self, sub_zero] at z
    have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact (not_lt_of_ge z) (by simpa using mul_lt_mul_of_pos_right hq hp)
  have hs : Function.Surjective R := by
    intro y
    obtain ⟨x,hx⟩ := (LinearMap.surjective_of_injective hi) y
    exact ⟨D x,hx⟩
  have hd : Function.Injective D := by
    intro x y hxy
    exact hi (congrArg R hxy)
  exact ⟨(LinearMap.injective_iff_surjective (f:=R.toLinearMap)).mpr hs,
    hd, LinearMap.surjective_of_injective (f:=D.toLinearMap) hd⟩

/-- An explicit existence, nonsingularity and uniqueness theorem on a closed
ball. The conclusion also bounds the error of the first Newton correction
using the uniform derivative bound on the same ball. -/
theorem newton {F : E → E} {D : E → E →L[ℝ] E} {R : E →L[ℝ] E}
    {c : E} {r y q : ℝ} (hr : 0 ≤ r) (hq0 : 0 ≤ q) (hq : q < 1)
    (budget : q * r + y ≤ r) (res : ‖R (F c)‖ ≤ y)
    (deriv : ∀ x ∈ closedBall c r, HasFDerivAt F (D x) x)
    (jac : ∀ x ∈ closedBall c r, ∀ v, ‖v - R (D x v)‖ ≤ q * ‖v‖) :
    ∃ x ∈ closedBall c r, F x = 0 ∧ Function.Bijective (D x) ∧
      ‖x - (c - R (F c))‖ ≤ q * r ∧
      ∀ z ∈ closedBall c r, F z = 0 → z = x := by
  let T : E → E := fun x ↦ x - R (F x)
  let DT : E → E →L[ℝ] E := fun x ↦ ContinuousLinearMap.id ℝ E - R.comp (D x)
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have ht : ∀ x ∈ closedBall c r, HasFDerivWithinAt T (DT x) (closedBall c r) x := by
    intro x hx
    exact ((hasFDerivAt_id (𝕜:=ℝ) x).sub (R.hasFDerivAt.comp x (deriv x hx))).hasFDerivWithinAt
  have hb : ∀ x ∈ closedBall c r, ‖DT x‖ ≤ q := by
    intro x hx
    exact (DT x).opNorm_le_bound hq0 (jac x hx)
  have hl : ∀ x ∈ closedBall c r, ∀ z ∈ closedBall c r, ‖T x - T z‖ ≤ q * ‖x-z‖ :=
    fun _ hx _ hz ↦ (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      ht hb hz hx
  have hcorr : ∀ x ∈ closedBall c r, ‖T x - T c‖ ≤ q * r := by
    intro x hx
    exact (hl x hx c hc).trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall, dist_eq_norm] using hx) hq0)
  have hst : Set.MapsTo T (closedBall c r) (closedBall c r) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    have htcy : ‖T c - c‖ ≤ y := by simpa [T,sub_eq_add_neg,add_comm,add_left_comm] using res
    exact (norm_sub_le_norm_sub_add_norm_sub (T x) (T c) c).trans
      ((add_le_add (hcorr x hx) htcy).trans budget)
  let K : ℝ≥0 := ⟨q,hq0⟩
  have hcon : ContractingWith K (hst.restrict T _ _) := by
    refine ⟨show (K:ℝ) < ((1:ℝ≥0):ℝ) from by rw [NNReal.coe_one];exact hq, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x z
    change dist (T x.val) (T z.val) ≤ q * dist x.val z.val
    simpa only [dist_eq_norm] using hl x.val x.property z.val z.property
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    (isClosed_closedBall.isComplete) hst hcon hc (edist_ne_top _ _)
  obtain ⟨hR,hD⟩ := preconditioner R (D x) hq (jac x hx)
  have hfx : F x = 0 := by
    apply hR
    rw [map_zero]
    exact sub_eq_self.mp (show x - R (F x) = x from hfix)
  refine ⟨x,hx,hfx,hD,?_,?_⟩
  · simpa only [hfix.eq] using (hcorr x hx)
  · intro z hz hfz
    have hi := hl z hz x hx
    have htz : T z = z := by simp [T,hfz]
    rw [htz,hfix.eq] at hi
    by_contra hn
    have hp : 0 < ‖z-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    exact (not_lt_of_ge hi) (by simpa using mul_lt_mul_of_pos_right hq hp)

end HHNewton
