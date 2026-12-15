import HHPath
import HHVolterra
import HHSuper

/-!
## Smooth dependence of the actual autonomous flow on duration and initial state

We work on the fixed interval [0,1] in the Banach space of continuous paths.
A trajectory of any positive duration gives a zero of the integral equation.
The derivative in the path variable is invertible by the Volterra argument.
Thus the implicit function theorem supplies a local family of actual trajectories,
with two continuous derivatives. A fixed endpoint evaluation is linear.
-/
noncomputable section
open Set Filter Topology HHVolterra
namespace HHFlow
local notation "S" => Set.Icc (0 : ℝ) 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : E → E} {T : ℝ} {γ : ℝ → E}

def defect (hc : Continuous F) (q : (E × ℝ) × C(S,E)) : C(S,E) :=
  q.2 - ContinuousLinearMap.const ℝ S q.1.1 -
    V (q.1.2 • superposition F hc q.2)

omit [CompleteSpace E] in
theorem defect_eq (hc : Continuous F) (p : E × ℝ) (Y : C(S,E)) :
    defect hc (p,Y) = 0 ↔ PathEq F p Y := by
  unfold defect
  rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm]
  exact ContinuousMap.ext_iff

omit [CompleteSpace E] in
theorem smooth_defect (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (defect hF.continuous) :=
  (contDiff_snd.sub ((ContinuousLinearMap.const ℝ S).contDiff.comp
    (contDiff_fst.comp contDiff_fst))).sub
    (V.contDiff.comp ((contDiff_snd.comp contDiff_fst).smul
      ((contDiff_superposition hF).comp contDiff_snd)))

theorem invertible_defect (hF : ContDiff ℝ 2 F) (p : E × ℝ) (Y : C(S,E)) :
    (fderiv ℝ (defect hF.continuous) (p,Y) ∘L
      ContinuousLinearMap.inr ℝ (E × ℝ) C(S,E)).IsInvertible := by
  let L : C(S,E) →L[ℝ] C(S,E) := p.2 • fderiv ℝ (superposition F hF.continuous) Y
  have der : HasFDerivAt (fun Z => defect hF.continuous (p,Z))
      (ContinuousLinearMap.id ℝ C(S,E) - V.comp L) Y :=
    ((hasFDerivAt_id Y).sub_const (ContinuousLinearMap.const ℝ S p.1)).sub
      ((V (E:=E)).hasFDerivAt.comp Y (((contDiff_superposition hF).differentiable
        two_ne_zero Y).hasFDerivAt.const_smul p.2))
  have deriv := ((smooth_defect hF).differentiable two_ne_zero (p,Y)).hasFDerivAt.comp Y
      (hasFDerivAt_prodMk_right p Y)
  rw [deriv.unique der]
  obtain ⟨B, hB, hL⟩ := bound_superposition hF Y
  have bound (Z : C(S,E)) (s : S) : ‖L Z s‖ ≤ ‖p.2‖ * B * ‖Z s‖ := by
    change ‖p.2 • (fderiv ℝ (superposition F hF.continuous) Y Z) s‖ ≤ _
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL Z s) (norm_nonneg _)
  have bij := invertibleV L _ (mul_nonneg (norm_nonneg _) hB) bound
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr bij.1)
    (LinearMap.range_eq_top.mpr bij.2), rfl⟩

theorem smooth_path (hF : ContDiff ℝ 2 F) (hp : 0 < T)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt γ (F (γ t)) t) :
    ∃ Y : E × ℝ → C(S,E), ContDiffAt ℝ 2 Y (γ 0,T) ∧
      ∀ᶠ p in 𝓝 (γ 0,T), PathEq F p (Y p) := by
  obtain ⟨Y,hy⟩ := normalize hF.continuous hp h
  have dz := (defect_eq hF.continuous _ _).mpr hy
  have cd := (smooth_defect hF).contDiffAt (x := ((γ 0,T),Y))
  have inv := invertible_defect hF (γ 0,T) Y
  refine ⟨_, cd.contDiffAt_implicitFunction two_ne_zero inv, ?_⟩
  exact (cd.eventually_apply_implicitFunction two_ne_zero inv).mono fun p eq =>
    (defect_eq hF.continuous p _).mp (eq.trans dz)

/-- No a priori regularity or existence assumption on nearby solutions is needed. -/
theorem smooth_endpoint (hF : ContDiff ℝ 2 F) (hp : 0 < T)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt γ (F (γ t)) t) :
    ContDiffAt ℝ 2 (endpoint F) (γ 0,T) := by
  obtain ⟨Y,hy,he⟩ := smooth_path hF hp h
  let last : C(S,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ ⟨1,zero_le_one,le_rfl⟩
  refine (last.contDiff.contDiffAt.comp _ hy).congr_of_eventuallyEq ?_
  have ev : ∀ᶠ p in 𝓝 (γ 0,T), 0 < p.2 := continuousAt_snd.eventually (eventually_gt_nhds hp)
  filter_upwards [he,ev] with p eq hpos
  exact eq.last hF hpos

theorem eventually_reaches (hF : ContDiff ℝ 2 F) (hp : 0 < T)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt γ (F (γ t)) t) :
    ∀ᶠ p in 𝓝 (γ 0,T), Reaches F p (endpoint F p) := by
  obtain ⟨Y,_,he⟩ := smooth_path hF hp h
  have ev : ∀ᶠ p in 𝓝 (γ 0,T), 0 < p.2 := continuousAt_snd.eventually (eventually_gt_nhds hp)
  filter_upwards [he,ev] with p eq hpos
  obtain ⟨δ,init,_,ode⟩ := denormalize hF.continuous hpos eq
  refine ⟨δ,init,?_,ode⟩
  simpa only [init, Prod.mk.eta] using (endpoint_eq hF hpos ode).symm

#print axioms HHFlow.smooth_path
#print axioms HHFlow.smooth_endpoint
#print axioms HHFlow.eventually_reaches
end HHFlow
