import Compact
import MinorFlow
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Strict differentiability of a forward flow by divided differences

For an autonomous field F, suppose F(x) − F(y) = L(x,y)(x−y) with a
smooth operator L. Solve the linear equation for this operator along
a *pair* of trajectories. By uniqueness this evolves their exact
difference. Continuity on the enlarged state space gives a continuous
partial derivative in the initial point. The time derivative is F itself.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.Secant
open Filter Set Function Topology Shooting.Augmented ContinuousLinearMap

/-- All initial values in the open set U have a forward solution. -/
structure Family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (L : E × E → E →L[ℝ] E) (φ : E → ℝ → E) (U : Set E) : Prop where
  field : ContDiff ℝ 1 F
  diff : ContDiff ℝ 1 L
  law : ∀ x y : E, F x - F y = L (x,y) (x-y)
  domain : IsOpen U
  runs : ∀ x ∈ U, Runs F (φ x)
  init : ∀ x ∈ U, φ x 0 = x

theorem cont {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [TopologicalSpace A] {F : E → E} {f : A → ℝ → E}
    {U : Set A} (hF : LocallyLipschitz F) (ho : IsOpen U) (hf : ∀ x ∈ U, Runs F (f x))
    (hi : ContinuousOn (fun x => f x 0) U) {p : A × ℝ} (hp : p.1 ∈ U) (ht : 0 < p.2) :
    ContinuousAt (uncurry f) p := by
  let V := U ×ˢ Ioo 0 (p.2+1)
  have hv : V ∈ 𝓝 p :=
    (ho.prod isOpen_Ioo).mem_nhds ⟨hp,ht,lt_add_one _⟩
  exact (joint (r := V) (f := fun z => f z.1) (T := p.2+1) hF
    (fun _ h => hf _ h.1) (hi.comp continuousOn_fst (fun _ h => h.1))
    continuous_snd (fun _ h => Ioo_subset_Icc_self h.2)).continuousAt hv

/-- Operator equation along any pair of forward solutions. -/
theorem evolution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : E × E → E →L[ℝ] E} (hl : Continuous L)
    {f g : ℝ → E} (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    ∃ K : ℝ → E →L[ℝ] E, K 0 = .id ℝ E ∧
      ∀ t : ℝ, 0 ≤ t → HasDerivAt K (L (f t,g t) ∘L K t) t := by
  let P := fun t : ℝ => (f (max t 0),g (max t 0))
  have cp : Continuous P := (hf.prodMk hg).comp_continuous
    (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  obtain ⟨K,dK,iK⟩ := LinearTime.solve
    ((compL ℝ E E E).continuous.comp (hl.comp cp)) (.id ℝ E)
  refine ⟨K,iK,fun t ht => ?_⟩
  have d : HasDerivAt K (L (P t) ∘L K t) t := dK t
  simpa only [P,max_eq_left ht] using d

def K {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E × E → E →L[ℝ] E) (φ : E → ℝ → E) (q : E × E) : ℝ → E →L[ℝ] E := by
  classical
  exact if h : ∃ k : ℝ → E →L[ℝ] E, k 0 = .id ℝ E ∧ ∀ t : ℝ, 0 ≤ t →
        HasDerivAt k (L (φ q.1 t,φ q.2 t) ∘L k t) t
    then h.choose else fun _ => 0

theorem Family.eqn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {L : E × E → E →L[ℝ] E}
    {φ : E → ℝ → E} {U : Set E} (h : Family F L φ U)
    {p q : E} (hp : p ∈ U) (hq : q ∈ U) :
    K L φ (p,q) 0 = .id ℝ E ∧
      ∀ t : ℝ, 0 ≤ t → HasDerivAt (K L φ (p,q)) (L (φ p t,φ q t) ∘L K L φ (p,q) t) t := by
  have ex := evolution (f := φ p) (g := φ q) h.diff.continuous
    (fun _ ht => (h.runs _ hp _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (h.runs _ hq _ ht).continuousAt.continuousWithinAt)
  unfold K
  rw [dif_pos ex]
  exact ex.choose_spec

theorem Family.applied {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {L : E × E → E →L[ℝ] E}
    {φ : E → ℝ → E} {U : Set E} (h : Family F L φ U)
    {p q : E} (hp : p ∈ U) (hq : q ∈ U) (u : E) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun t => K L φ (p,q) t u)
      (L (φ p t,φ q t) (K L φ (p,q) t u)) t := by
  apply (((h.eqn hp hq).2 t ht).clm_apply (hasDerivAt_const t u)).congr_deriv
  rw [map_zero,add_zero]
  rfl

/-- Exact evolution of differences at distinct initial points. -/
theorem Family.exact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {L : E × E → E →L[ℝ] E}
    {φ : E → ℝ → E} {U : Set E} (h : Family F L φ U)
    {p q : E} (hp : p ∈ U) (hq : q ∈ U) (T : ℝ) (ht : 0 ≤ T) :
    φ p T - φ q T = K L φ (p,q) T (p-q) := by
  let A := fun t => L (φ p t,φ q t)
  have hc : ContinuousOn A (Icc 0 T) := fun t hs =>
    (h.diff.continuous.continuousAt.comp
      ((h.runs _ hp _ hs.1).continuousAt.prodMk (h.runs _ hq _ hs.1).continuousAt)).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hl (t : ℝ) (hs : t ∈ Ico 0 T) : LipschitzWith C.toNNReal (A t) :=
    lipschitzWith_of_opNorm_le ((hC t (Ico_subset_Icc_self hs)).trans (Real.le_coe_toNNReal _))
  have df (t : ℝ) (hs : 0 ≤ t) :
      HasDerivAt (fun t => φ p t-φ q t) (A t (φ p t-φ q t)) t := by
    exact ((h.runs _ hp t hs).sub (h.runs _ hq t hs)).congr_deriv (h.law _ _)
  have dg := h.applied hp hq (p-q)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t => A t) (s := fun _ => univ)
    (K := C.toNNReal) (fun t hs => (hl t hs).lipschitzOnWith)
    (fun t hs => (df t hs.1).continuousAt.continuousWithinAt)
    (fun t hs => (df t hs.1).hasDerivWithinAt) (fun _ _ => trivial)
    (fun t hs => (dg t hs.1).continuousAt.continuousWithinAt)
    (fun t hs => (dg t hs.1).hasDerivWithinAt) (fun _ _ => trivial)
    (by simp only [h.init _ hp,h.init _ hq,(h.eqn hp hq).1,id_apply])
    (show T ∈ Icc 0 T from ⟨ht,le_rfl⟩)


theorem Family.continuous_K {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {L : E × E → E →L[ℝ] E}
    {φ : E → ℝ → E} {U : Set E} (h : Family F L φ U)
    {p q : E} (hp : p ∈ U) (hq : q ∈ U) {T : ℝ} (ht : 0 < T) :
    ContinuousAt (uncurry (K L φ)) ((p,q),T) := by
  let D := fun a : (E × E) × (E →L[ℝ] E) => ((F a.1.1,F a.1.2),L a.1 ∘L a.2)
  let ψ := fun (z : E × E) (t : ℝ) => ((φ z.1 t,φ z.2 t),K L φ z t)
  have hD : ContDiff ℝ 1 D :=
    ((h.field.comp contDiff_fst.fst).prodMk
      (h.field.comp contDiff_fst.snd)).prodMk ((h.diff.comp contDiff_fst).clm_comp contDiff_snd)
  have dh (z : E × E) (hz : z ∈ U ×ˢ U) : Runs D (ψ z) :=
    fun t hs => ((h.runs _ hz.1 t hs).prodMk (h.runs _ hz.2 t hs)).prodMk
      ((h.eqn hz.1 hz.2).2 t hs)
  have hi : ContinuousOn (fun z => ψ z 0) (U ×ˢ U) := by
    apply (continuousOn_id.prodMk (continuousOn_const (c := ContinuousLinearMap.id ℝ E))).congr
    intro z hz
    simp only [ψ,h.init _ hz.1,h.init _ hz.2,(h.eqn hz.1 hz.2).1,id_eq]
  exact (cont (p := ((p,q),T)) hD.locallyLipschitz
    (h.domain.prod h.domain) dh hi ⟨hp,hq⟩ ht).snd

theorem Family.initial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {L : E × E → E →L[ℝ] E}
    {φ : E → ℝ → E} {U : Set E} (h : Family F L φ U)
    {p : E} (hp : p ∈ U) {T : ℝ} (ht : 0 < T) :
    HasFDerivAt (fun q => φ q T) (K L φ (p,p) T) p := by
  have hc : ContinuousAt (fun q => K L φ (q,p) T) p :=
    (h.continuous_K hp hp ht).comp_of_eq
      ((continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const) rfl
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  filter_upwards [h.domain.mem_nhds hp, Metric.tendsto_nhds.mp hc ε he] with q hq hs
  rw [dist_eq_norm] at hs
  rw [h.exact hq hp T ht.le,← sub_apply]
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hs.le (norm_nonneg _))

def derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (L : E × E → E →L[ℝ] E) (φ : E → ℝ → E) (p : E) (T : ℝ) :
    E × ℝ →L[ℝ] E :=
  (K L φ (p,p) T).coprod (ContinuousLinearMap.toSpanSingleton ℝ (F (φ p T)))

theorem Family.strict {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {L : E × E → E →L[ℝ] E}
    {φ : E → ℝ → E} {U : Set E} (h : Family F L φ U)
    {p : E} (hp : p ∈ U) {T : ℝ} (ht : 0 < T) :
    HasStrictFDerivAt (uncurry φ) (derivative F L φ p T) (p,T) := by
  have hg : ∀ᶠ z in 𝓝 (p,T), z ∈ U ×ˢ Ioi (0:ℝ) :=
    (h.domain.prod isOpen_Ioi).mem_nhds ⟨hp,ht⟩
  have hi : ContinuousOn (fun q => φ q 0) U := continuousOn_id.congr h.init
  have hc : ContinuousAt (uncurry φ) (p,T) :=
    cont (p := (p,T)) h.field.locallyLipschitz h.domain h.runs hi hp ht
  refine hasStrictFDerivAt_uncurry_coprod (u := (p,T)) (f := φ) (f₁ := fun q => K L φ (q,q))
    (f₂ := fun q t => ContinuousLinearMap.toSpanSingleton ℝ (F (φ q t))) ?_ ?_ ?_ ?_
  · exact hg.mono fun _ hz => h.initial hz.1 hz.2
  · exact hg.mono fun z hz => (h.runs _ hz.1 _ (le_of_lt hz.2)).hasFDerivAt
  · exact (h.continuous_K hp hp ht).comp_of_eq
      ((continuousAt_fst.prodMk continuousAt_fst).prodMk continuousAt_snd) rfl
  · exact (ContinuousLinearMap.smulRightL ℝ ℝ E (.id ℝ ℝ)).continuous.continuousAt.comp
      (h.field.continuous.continuousAt.comp hc)

#print axioms Family.strict
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.Secant
