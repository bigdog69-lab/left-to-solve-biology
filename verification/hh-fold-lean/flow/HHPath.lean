import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
## Physical time and normalized paths

A continuous solution of the normalized integral equation extends to
a function on the real line with the correct two-sided derivatives on
the closed physical interval. The extension is only used for endpoint
derivatives. The value of the flow is defined by trajectories, independently
of the integral equation and the implicit function theorem.
-/

noncomputable section
open Set Filter Topology
namespace HHFlow

local notation "S" => Set.Icc (0 : ℝ) 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : E → E} {T : ℝ} {γ : ℝ → E}

/-- An endpoint witnessed by an actual autonomous trajectory. -/
def Reaches (F : E → E) (p : E × ℝ) (y : E) : Prop :=
  ∃ γ : ℝ → E, γ 0 = p.1 ∧ γ p.2 = y ∧
    ∀ t ∈ Icc 0 p.2, HasDerivAt γ (F (γ t)) t

/-- Value at the end of the trajectory, arbitrary off its domain. -/
def endpoint (F : E → E) (p : E × ℝ) : E := Classical.epsilon (Reaches F p)

omit [CompleteSpace E] in
theorem trajectory_unique (hF : ContDiff ℝ 2 F) {δ : ℝ → E}
    (h : ∀ t ∈ Icc 0 T, HasDerivAt γ (F (γ t)) t)
    (k : ∀ t ∈ Icc 0 T, HasDerivAt δ (F (δ t)) t)
    (init : γ 0 = δ 0) : EqOn γ δ (Icc 0 T) := by
  have cf : ContinuousOn γ (Icc 0 T) := fun t ht => (h t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn δ (Icc 0 T) := fun t ht => (k t ht).continuousAt.continuousWithinAt
  let U := γ '' Icc 0 T ∪ δ '' Icc 0 T
  have compact : IsCompact U :=
    (isCompact_Icc.image_of_continuousOn cf).union (isCompact_Icc.image_of_continuousOn cg)
  have lip : LocallyLipschitzOn U F := by
    intro z _
    obtain ⟨K,t,ht,hl⟩ := (hF.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)).locallyLipschitz z
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hl⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact lip
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => U)
    (fun _ _ => hK) cf (fun t ht => (h t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩)
    cg (fun t ht => (k t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) init

omit [CompleteSpace E] in
theorem endpoint_eq (hF : ContDiff ℝ 2 F) (hp : 0 < T)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt γ (F (γ t)) t) :
    endpoint F (γ 0, T) = γ T := by
  have hex : ∃ y, Reaches F (γ 0,T) y := ⟨γ T,γ,rfl,rfl,h⟩
  have he : Reaches F (γ 0,T) (endpoint F (γ 0,T)) := Classical.epsilon_spec hex
  obtain ⟨δ, init, stop, k⟩ := he
  exact stop.symm.trans (trajectory_unique hF k h init (right_mem_Icc.mpr hp.le))

/-- Rescale the time interval to the unit interval before solving for the path. -/
def PathEq (F : E → E) (p : E × ℝ) (Y : C(S,E)) : Prop :=
  ∀ s : S, Y s = p.1 +
    ∫ r in (0:ℝ)..(s:ℝ), p.2 • F (Y (projIcc 0 1 zero_le_one r))

theorem normalize (hF : Continuous F) (hp : 0 < T)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt γ (F (γ t)) t) :
    ∃ Y, PathEq F (γ 0,T) Y := by
  have ht (r : ℝ) (hr : r ∈ S) : T * r ∈ Icc 0 T :=
    ⟨mul_nonneg hp.le hr.1, mul_le_of_le_one_right hp.le hr.2⟩
  let Y : C(S,E) := ⟨fun s => γ (T * s), continuous_iff_continuousAt.mpr fun s =>
    (h _ (ht s s.property)).continuousAt.comp (f := fun z : S => T * z)
      (continuousAt_const.mul continuous_subtype_val.continuousAt)⟩
  let g : ℝ → E := fun r => T • F (Y (projIcc 0 1 zero_le_one r))
  have cg : Continuous g := continuous_const.smul
    (hF.comp (Y.continuous.comp continuous_projIcc))
  refine ⟨Y, ?_⟩
  intro s
  have der (r : ℝ) (hr : r ∈ uIcc (0:ℝ) (s:ℝ)) :
      HasDerivAt (fun z => γ (T*z)) (g r) r := by
    rw [uIcc_of_le s.property.1] at hr
    have hr' : r ∈ S := ⟨hr.1, hr.2.trans s.property.2⟩
    dsimp [g]
    rw [projIcc_of_mem _ hr']
    have D := (h _ (ht r hr')).scomp r ((hasDerivAt_id' r).const_mul T)
    rw [mul_one] at D
    exact D
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt der (cg.intervalIntegrable _ _)
  change γ (T * s) = γ 0 + ∫ r in (0:ℝ)..(s:ℝ), g r
  rw [e, mul_zero, add_sub_cancel]

theorem denormalize (hF : Continuous F) {p : E × ℝ} (hp : 0 < p.2)
    {Y : C(S,E)} (eq : PathEq F p Y) :
    ∃ γ : ℝ → E, γ 0 = p.1 ∧ (∀ s : S, γ (p.2 * s) = Y s) ∧
      ∀ t ∈ Icc 0 p.2, HasDerivAt γ (F (γ t)) t := by
  let g : ℝ → E := fun r => p.2 • F (Y (projIcc 0 1 zero_le_one r))
  have cg : Continuous g := continuous_const.smul
    (hF.comp (Y.continuous.comp continuous_projIcc))
  let γ : ℝ → E := fun t => p.1 + ∫ r in (0:ℝ)..(p.2⁻¹*t), g r
  refine ⟨γ, by simp [γ], ?_, ?_⟩
  · intro s
    dsimp [γ]
    rw [inv_mul_cancel_left₀ hp.ne']
    exact (eq s).symm
  · intro t ht
    have hm : p.2⁻¹ * t ∈ S := ⟨mul_nonneg (inv_pos.mpr hp).le ht.1, by
      rw [inv_mul_le_iff₀ hp, mul_one]; exact ht.2⟩
    have D := (intervalIntegral.integral_hasDerivAt_right
      (cg.intervalIntegrable 0 (p.2⁻¹ * t)) cg.aestronglyMeasurable.stronglyMeasurableAtFilter
      cg.continuousAt).scomp t ((hasDerivAt_id' t).const_mul p.2⁻¹)
    rw [mul_one] at D
    have val : Y (projIcc 0 1 zero_le_one (p.2⁻¹ * t)) = γ t := by
      rw [projIcc_of_mem _ hm]
      exact eq ⟨_,hm⟩
    dsimp [g] at D
    rw [val, inv_smul_smul₀ hp.ne'] at D
    exact D.const_add p.1

theorem PathEq.last (hF : ContDiff ℝ 2 F) {p : E × ℝ} (hp : 0 < p.2)
    {Y : C(S,E)} (eq : PathEq F p Y) : endpoint F p = Y ⟨1, zero_le_one, le_rfl⟩ := by
  obtain ⟨γ, init, all, ode⟩ := denormalize hF.continuous hp eq
  have q := endpoint_eq hF hp ode
  rw [init, Prod.mk.eta] at q
  have r := all ⟨1,zero_le_one,le_rfl⟩
  simp only [mul_one] at r
  exact q.trans r

end HHFlow
