import HHJointRules
import HHFlow

/-!
# Variational equations for the first and mixed second derivatives

The parameter coordinate in an augmented autonomous equation can vary along
with the initial state. All derivatives below use fixed physical duration.
We differentiate the normalized path equation in the uniform norm, evaluate
the resulting paths and return to physical time. In particular the endpoint
derivatives here refer to the actual trajectories of the original field.
-/
noncomputable section
open Set Filter Topology HHVolterra
namespace HHFlow
local notation "S" => Set.Icc (0 : ℝ) 1
local notation "π₀" => Set.projIcc (0 : ℝ) 1 zero_le_one
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {T : ℝ} {γ : ℝ → E}
    {p : E × ℝ} {Y : E × ℝ → C(S,E)}

private def startMap : E × ℝ →L[ℝ] C(S,E) :=
  (ContinuousLinearMap.const ℝ S).comp (.fst ℝ E ℝ)

private def force (c : Continuous F) (Y : E × ℝ → C(S,E)) (q : E × ℝ) : C(S,E) :=
  q.2 • superposition F c (Y q)

private theorem smooth_force (hF : ContDiff ℝ 2 F) (hy : ContDiffAt ℝ 2 Y p) :
    ContDiffAt ℝ 2 (force hF.continuous Y) p :=
  contDiffAt_snd.smul ((contDiff_superposition hF).contDiffAt.comp p hy)

private theorem path_form (c : Continuous F)
    (eq : ∀ᶠ q in 𝓝 p, PathEq F q (Y q)) :
    Y =ᶠ[𝓝 p] fun q => startMap q + V (force c Y q) := by
  filter_upwards [eq] with q hq
  exact ContinuousMap.ext hq

private theorem var_one (hF : ContDiff ℝ 2 F) (hy : ContDiffAt ℝ 2 Y p)
    (eq : ∀ᶠ q in 𝓝 p, PathEq F q (Y q)) (u : E) :
    fderiv ℝ Y p (u,0) =
      ContinuousLinearMap.const ℝ S u + V (fderiv ℝ (force hF.continuous Y) p (u,0)) := by
  have d := (smooth_force hF hy).differentiableAt two_ne_zero
  have h := (startMap (E:=E)).hasFDerivAt.add ((V (E:=E)).hasFDerivAt.comp p d.hasFDerivAt)
  exact DFunLike.congr_fun (h.congr_of_eventuallyEq (path_form hF.continuous eq)).fderiv (u,0)

private theorem var_two (hF : ContDiff ℝ 2 F) (hy : ContDiffAt ℝ 2 Y p)
    (eq : ∀ᶠ q in 𝓝 p, PathEq F q (Y q)) (u v : E) :
    fderiv ℝ (fderiv ℝ Y) p (u,0) (v,0) =
      ContinuousLinearMap.const ℝ S (0:E) +
        V (fderiv ℝ (fderiv ℝ (force hF.continuous Y)) p (u,0) (v,0)) := by
  have df := smooth_force hF hy
  have dv := (V (E:=E)).contDiff.contDiffAt.comp p df
  rw [map_zero, zero_add, ← mixed_linear df V,
      ← mixed_add_linear startMap dv, (path_form hF.continuous eq).fderiv.fderiv_eq]
  rfl

private theorem force_one (hF : ContDiff ℝ 2 F) (hy : ContDiffAt ℝ 2 Y p)
    (u : E) (s : S) :
    (fderiv ℝ (force hF.continuous Y) p (u,0)) s =
      p.2 • fderiv ℝ F (Y p s) (fderiv ℝ Y p (u,0) s) := by
  let ev : C(S,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ s
  have hs := ev.contDiff.contDiffAt.comp p hy
  have hf := hF.contDiffAt.comp p hs
  have d := ((hF.differentiable two_ne_zero _).hasFDerivAt.comp p
    (hs.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  have de := first_linear hy ev (u,0)
  have h := first_smul_linear (ContinuousLinearMap.snd ℝ E ℝ) hf (u,0)
  have he := first_linear (smooth_force hF hy) ev (u,0)
  change fderiv ℝ (ev ∘ force hF.continuous Y) p (u,0) = _ at h
  rw [he,d,ContinuousLinearMap.comp_apply,de] at h
  change _ = p.2 • _ + (0:ℝ) • _ at h
  rw [zero_smul, add_zero] at h
  exact h

private theorem force_two (hF : ContDiff ℝ 2 F) (hy : ContDiffAt ℝ 2 Y p)
    (u v : E) (s : S) :
    (fderiv ℝ (fderiv ℝ (force hF.continuous Y)) p (u,0) (v,0)) s =
      p.2 • (fderiv ℝ F (Y p s) (fderiv ℝ (fderiv ℝ Y) p (u,0) (v,0) s) +
        fderiv ℝ (fderiv ℝ F) (Y p s) (fderiv ℝ Y p (u,0) s) (fderiv ℝ Y p (v,0) s)) := by
  let ev : C(S,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ s
  have hs := ev.contDiff.contDiffAt.comp p hy
  have hf := hF.contDiffAt.comp p hs
  have h := mixed_smul_linear (ContinuousLinearMap.snd ℝ E ℝ) hf (u,0) (v,0)
  have he := mixed_linear (smooth_force hF hy) ev (u,0) (v,0)
  change fderiv ℝ (fderiv ℝ (ev ∘ force hF.continuous Y)) p (u,0) (v,0) = _ at h
  rw [he, mixed_comp hs hF.contDiffAt, mixed_linear hy ev,
      first_linear hy ev, first_linear hy ev] at h
  change _ = p.2 • _ + (0:ℝ) • _ + (0:ℝ) • _ at h
  rw [zero_smul,add_zero,zero_smul,add_zero] at h
  exact h

variable [CompleteSpace E]

private theorem in_unit (hp : 0 < T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    T⁻¹ * t ∈ S :=
  ⟨mul_nonneg (inv_pos.mpr hp).le ht.1, by rw [inv_mul_le_iff₀ hp, mul_one]; exact ht.2⟩

private theorem realize (hp : 0 < T) {a : E} {Z G : C(S,E)}
    (e : Z = ContinuousLinearMap.const ℝ S a + V G) :
    ∃ W : ℝ → E, W 0 = a ∧ W T = Z ⟨1,zero_le_one,le_rfl⟩ ∧
      (∀ t ∈ Icc 0 T, W t = Z (π₀ (T⁻¹*t))) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt W (T⁻¹ • G (π₀ (T⁻¹*t))) t := by
  let W := fun t : ℝ => a + ∫ r in (0:ℝ)..(T⁻¹*t), G (π₀ r)
  have hw : ∀ t ∈ Icc 0 T, W t = Z (π₀ (T⁻¹*t)) := by
    intro t ht
    rw [projIcc_of_mem _ (in_unit hp ht),e]
    rfl
  refine ⟨W,by simp [W], ?_, hw, ?_⟩
  · rw [hw T (right_mem_Icc.mpr hp.le), inv_mul_cancel₀ hp.ne',
       projIcc_of_mem _ (show (1:ℝ) ∈ S from ⟨zero_le_one,le_rfl⟩)]
  · intro t _
    have cg : Continuous (fun r => G (π₀ r)) := G.continuous.comp continuous_projIcc
    have d := (intervalIntegral.integral_hasDerivAt_right
      (cg.intervalIntegrable 0 (T⁻¹*t)) cg.aestronglyMeasurable.stronglyMeasurableAtFilter
      cg.continuousAt).scomp t ((hasDerivAt_id' t).const_mul T⁻¹)
    rw [mul_one] at d
    exact d.const_add a

private theorem at_time (hF : ContDiff ℝ 2 F) (hp : 0 < T)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt γ (F (γ t)) t)
    {Z : C(S,E)} (eq : PathEq F (γ 0,T) Z) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Z (π₀ (T⁻¹*t)) = γ t := by
  obtain ⟨δ, init, all, ode⟩ := denormalize hF.continuous hp eq
  rw [← all, projIcc_of_mem _ (in_unit hp ht)]
  change δ (T*(T⁻¹*t)) = _
  rw [mul_inv_cancel_left₀ hp.ne']
  exact trajectory_unique hF ode h init ht

/-- The first and mixed second endpoint derivatives are solutions of the
classical variational equations. Directions can include changes of the
current when it is included as an extra coordinate of velocity zero. -/
theorem fixed_jets (hF : ContDiff ℝ 2 F) (hp : 0 < T)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt γ (F (γ t)) t) (u v : E) :
    ∃ U V W : ℝ → E, U 0 = u ∧ V 0 = v ∧ W 0 = 0 ∧
      U T = fderiv ℝ (endpoint F) (γ 0,T) (u,0) ∧
      V T = fderiv ℝ (endpoint F) (γ 0,T) (v,0) ∧
      W T = fderiv ℝ (fderiv ℝ (endpoint F)) (γ 0,T) (u,0) (v,0) ∧
      ∀ t ∈ Icc 0 T,
        HasDerivAt U (fderiv ℝ F (γ t) (U t)) t ∧
        HasDerivAt V (fderiv ℝ F (γ t) (V t)) t ∧
        HasDerivAt W (fderiv ℝ F (γ t) (W t) +
          fderiv ℝ (fderiv ℝ F) (γ t) (U t) (V t)) t := by
  obtain ⟨Y,hy,eq⟩ := smooth_path hF hp h
  let last : C(S,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ ⟨1,zero_le_one,le_rfl⟩
  have ef : endpoint F =ᶠ[𝓝 (γ 0,T)] last ∘ Y := by
    have hp' : ∀ᶠ q : E × ℝ in 𝓝 (γ 0,T), 0 < q.2 :=
      continuousAt_snd.eventually (eventually_gt_nhds hp)
    filter_upwards [eq,hp'] with q e pos
    exact e.last hF pos
  obtain ⟨U, u0, uT, ueq, du⟩ := realize hp (var_one hF hy eq u)
  obtain ⟨Z, v0, vT, veq, dv⟩ := realize hp (var_one hF hy eq v)
  obtain ⟨W, w0, wT, weq, dw⟩ := realize hp (var_two hF hy eq u v)
  refine ⟨U,Z,W,u0,v0,w0,?_,?_,?_,?_⟩
  · rw [ef.fderiv_eq, first_linear hy last]; exact uT
  · rw [ef.fderiv_eq, first_linear hy last]; exact vT
  · rw [ef.fderiv.fderiv_eq, mixed_linear hy last]; exact wT
  · intro t ht
    have hh := at_time hF hp h eq.self_of_nhds ht
    have uD := du t ht
    have vD := dv t ht
    have wD := dw t ht
    rw [force_one hF hy,hh,← ueq t ht, inv_smul_smul₀ hp.ne'] at uD
    rw [force_one hF hy,hh,← veq t ht, inv_smul_smul₀ hp.ne'] at vD
    rw [force_two hF hy,hh,← ueq t ht,← veq t ht,← weq t ht,
        inv_smul_smul₀ hp.ne'] at wD
    exact ⟨uD,vD,wD⟩

#print axioms HHFlow.fixed_jets
end HHFlow
