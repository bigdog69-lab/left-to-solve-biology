import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Twice-differentiable superposition on continuous paths

For a compact parameter space, postcomposition by the vector field is a
map between spaces with the uniform norm. To bound the first-order remainder,
use continuity of postcomposition by the derivative and the mean value
inequality. The argument works for any compact domain and real normed spaces.
-/
noncomputable section
open Set Filter Topology
namespace HHFlow

variable {K E F : Type} [TopologicalSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def superposition (f : E → F) (hf : Continuous f) : C(K,E) → C(K,F) :=
  ContinuousMap.comp (⟨f,hf⟩ : C(E,F))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[simp] theorem superposition_apply (f : E → F) (hf : Continuous f)
    (Y : C(K,E)) (t : K) : superposition f hf Y t = f (Y t) := rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_superposition (f : E → F) (hf : Continuous f) :
    Continuous (superposition (K:=K) f hf) :=
  ContinuousMap.continuous_postcomp _

variable [CompactSpace K]

/-- Continuous linear action of a path of operators on a path of vectors. -/
def pathAction :
    C(K, E →L[ℝ] F) →L[ℝ] (C(K,E) →L[ℝ] C(K,F)) :=
  let a : C(K, E →L[ℝ] F) →ₗ[ℝ] C(K,E) →ₗ[ℝ] C(K,F) :=
    LinearMap.mk₂ ℝ
      (fun (D : C(K, E →L[ℝ] F)) (Z : C(K,E)) =>
        (⟨fun t => D t (Z t), D.continuous.clm_apply Z.continuous⟩ : C(K,F)))
      (by intros; ext; rfl)
      (by intros; ext; rfl)
      (by intro D Z W; ext t; exact map_add (D t) (Z t) (W t))
      (by intro c D Z; ext t; exact map_smul (D t) c (Z t))
  have h : ∀ D Z, ‖a D Z‖ ≤ 1 * ‖D‖ * ‖Z‖ := by
    intro D Z
    rw [one_mul]
    apply (ContinuousMap.norm_le (a D Z) (mul_nonneg (norm_nonneg D) (norm_nonneg Z))).mpr
    intro t
    exact ((D t).le_opNorm (Z t)).trans (mul_le_mul
      (D.norm_coe_le_norm t) (Z.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))
  LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := C(K, E →L[ℝ] F)) (F := C(K,E)) (G := C(K,F)) a 1 h

@[simp] theorem pathAction_apply (D : C(K, E →L[ℝ] F)) (Z : C(K,E)) (t : K) :
    pathAction D Z t = D t (Z t) := rfl

variable {f : E → F}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A uniform estimate around every value along the path. To test the derivative
at a nearby point we translate the whole path by a constant vector. -/
theorem uniform_near_path (hf : Continuous f) (Y : C(K,E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : K, ∀ z ∈ Metric.ball (Y t) δ, ‖f z - f (Y t)‖ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    ((continuous_superposition f hf).continuousAt (x:=Y)) ε hε
  refine ⟨δ,hδ,?_⟩
  intro t z hz
  let W := Y + ContinuousMap.const K (z - Y t)
  have hW : dist W Y < δ := by
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (show dist z (Y t) < δ from hz)
    rw [dist_eq_norm, ContinuousMap.norm_le _ (norm_nonneg _)]
    intro u
    simp [W]
  have hb := h hW
  rw [dist_eq_norm] at hb
  have p := ((superposition f hf W - superposition f hf Y).norm_coe_le_norm t).trans hb.le
  simpa [W] using p

theorem hasFDerivAt_superposition (hf : ContDiff ℝ 1 f) (Y : C(K,E)) :
    HasFDerivAt (superposition f hf.continuous)
      (pathAction (superposition (fderiv ℝ f) (hf.continuous_fderiv one_ne_zero) Y)) Y := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := uniform_near_path (hf.continuous_fderiv one_ne_zero) Y hε
  filter_upwards [Metric.ball_mem_nhds Y hδ] with Z hZ
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro t
  have ht : Z t ∈ Metric.ball (Y t) δ := by
    rw [Metric.mem_ball,dist_eq_norm] at hZ ⊢
    exact lt_of_le_of_lt ((Z - Y).norm_coe_le_norm t) hZ
  have d := (contDiff_one_iff_fderiv.mp hf).1
  have hest := (convex_ball (Y t) δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => d z) (h t) (Metric.mem_ball_self hδ) ht
  exact hest.trans (mul_le_mul_of_nonneg_left ((Z - Y).norm_coe_le_norm t) hε.le)

theorem fderiv_superposition (hf : ContDiff ℝ 1 f) :
    fderiv ℝ (superposition (K:=K) f hf.continuous) =
      pathAction ∘ superposition (fderiv ℝ f) (hf.continuous_fderiv one_ne_zero) :=
  funext fun Y => (hasFDerivAt_superposition hf Y).fderiv

theorem contDiff_one_superposition (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (superposition (K:=K) f hf.continuous) := by
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun Y => (hasFDerivAt_superposition hf Y).differentiableAt,?_⟩
  rw [fderiv_superposition hf]
  exact pathAction.continuous.comp (continuous_superposition _ _)

theorem contDiff_superposition (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (superposition (K:=K) f hf.continuous) := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) f by simpa only [one_add_one_eq_two] using hf)).2.2
  have h : ContDiff ℝ (1 + 1) (superposition (K:=K) f hf.continuous) := by
    apply contDiff_succ_iff_fderiv.mpr
    refine ⟨fun Y => (hasFDerivAt_superposition h1 Y).differentiableAt, by simp, ?_⟩
    rw [fderiv_superposition h1]
    exact (pathAction (K:=K) (E:=E) (F:=F)).contDiff.comp (contDiff_one_superposition (K:=K) h2)
  simpa only [one_add_one_eq_two] using h

theorem fderiv_superposition_apply (hf : ContDiff ℝ 2 f)
    (Y Z : C(K,E)) (t : K) :
    (fderiv ℝ (superposition f hf.continuous) Y Z) t = fderiv ℝ f (Y t) (Z t) := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  rw [fderiv_superposition h1]
  rfl

theorem bound_superposition (hf : ContDiff ℝ 2 f) (Y : C(K,E)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Z : C(K,E)) (t : K),
      ‖(fderiv ℝ (superposition f hf.continuous) Y Z) t‖ ≤ B * ‖Z t‖ := by
  let D := superposition (fderiv ℝ f) (hf.continuous_fderiv two_ne_zero) Y
  refine ⟨‖D‖,norm_nonneg _,?_⟩
  intro Z t
  rw [fderiv_superposition_apply hf]
  exact ((D t).le_opNorm (Z t)).trans
    (mul_le_mul_of_nonneg_right (D.norm_coe_le_norm t) (norm_nonneg _))

#print axioms contDiff_superposition
#print axioms fderiv_superposition_apply
#print axioms bound_superposition
end HHFlow
