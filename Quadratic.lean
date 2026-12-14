import Secant

/-!
# Smooth dependence for a quadratic autonomous field

Taking the first variation enlarges the state space by a linear operator.
The enlarged field is again quadratic. Induction over differentiability
orders therefore applies to all finite-dimensional quadratic systems at
once, with no assumption of global existence outside the chosen open set.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.Secant
open Set Function Topology Filter Shooting.Augmented ContinuousLinearMap
open scoped ContDiff

def slope {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) (z : E × E) :=
  A + B z.1 + B.flip z.2

theorem quadratic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E)
    (hq : ∀ x : E, F x = F 0 + A x + B x x) {n : WithTop ℕ∞} :
    ContDiff ℝ n F := by
  rw [show F = fun x => F 0 + A x + B x x from funext hq]
  exact (contDiff_const.add A.contDiff).add (B.contDiff.clm_apply contDiff_id)

theorem quadratic_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {φ : E → ℝ → E} {U : Set E}
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) (hq : ∀ x : E, F x = F 0 + A x + B x x)
    (ho : IsOpen U) (runs : ∀ x ∈ U, Runs F (φ x)) (init : ∀ x ∈ U, φ x 0 = x) :
    Family F (slope A B) φ U := by
  refine ⟨quadratic A B hq,?_,?_,ho,runs,init⟩
  · exact (contDiff_const.add (B.contDiff.comp contDiff_fst)).add
      (B.flip.contDiff.comp contDiff_snd)
  · intro x y
    rw [hq x,hq y]
    simp only [slope,add_apply,ContinuousLinearMap.flip_apply,map_sub]
    abel

abbrev Prolong (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × (E →L[ℝ] E)

def lifted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (L : E × E → E →L[ℝ] E) (q : Prolong E) : Prolong E :=
  (F q.1,L (q.1,q.1) ∘L q.2)

def linearPart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) : Prolong E →L[ℝ] Prolong E :=
  (A ∘L .fst ℝ E _).prod (compL ℝ E E E A ∘L .snd ℝ E _)

def bilinearPart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] E) :
    Prolong E →L[ℝ] Prolong E →L[ℝ] Prolong E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => ((B x.1) ∘L .fst ℝ E _).prod
      (compL ℝ E E E (B x.1 + B.flip x.1) ∘L .snd ℝ E _)
    map_add' := by
      intro x y
      ext <;> simp [add_apply]
      abel
    map_smul' := by
      intro r x
      ext <;> simp [smul_add] }

theorem lifted_quadratic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E}
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) (hq : ∀ x : E, F x = F 0 + A x + B x x)
    (x : Prolong E) : lifted F (slope A B) x = lifted F (slope A B) 0 +
      linearPart A x + bilinearPart B x x := by
  apply Prod.ext
  · exact hq x.1
  · apply ContinuousLinearMap.ext
    intro y
    change (A + B x.1 + B.flip x.1) (x.2 y) =
      ((A + B 0 + B.flip 0) 0 + A (x.2 y)) + (B x.1+B.flip x.1) (x.2 y)
    simp [add_assoc]


def transport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E × E → E →L[ℝ] E) (φ : E → ℝ → E) (x : Prolong E) (t : ℝ) : Prolong E :=
  (φ x.1 t,K L φ (x.1,x.1) t ∘L x.2)

theorem Family.transport_runs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {L : E × E → E →L[ℝ] E}
    {φ : E → ℝ → E} {U : Set E} (h : Family F L φ U)
    (x : Prolong E) (hx : x.1 ∈ U) :
    Runs (lifted F L) (transport L φ x) := by
  intro t ht
  apply (h.runs _ hx t ht).prodMk
  apply (((h.eqn hx hx).2 t ht).clm_comp (hasDerivAt_const t x.2)).congr_deriv
  rw [comp_zero,add_zero]
  rfl

theorem Family.transport_init {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {L : E × E → E →L[ℝ] E}
    {φ : E → ℝ → E} {U : Set E} (h : Family F L φ U)
    (x : Prolong E) (hx : x.1 ∈ U) : transport L φ x 0 = x := by
  simp only [transport,h.init _ hx,(h.eqn hx hx).1]
  rfl

/-- Recover smoothness of the differential from the enlarged flow
initialized at the identity operator. -/
theorem raise {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {L : E × E → E →L[ℝ] E}
    {φ : E → ℝ → E} {U : Set E} (h : Family F L φ U) {n : ℕ} (hf : ContDiff ℝ n F)
    (hd : ContDiffOn ℝ n (uncurry (transport L φ)) ((U ×ˢ univ) ×ˢ Ioi 0)) :
    ContDiffOn ℝ ((n : WithTop ℕ∞)+1) (uncurry φ) (U ×ˢ Ioi 0) := by
  have d (z : E × ℝ) (hz : z ∈ U ×ˢ Ioi (0:ℝ)) :
      HasFDerivAt (uncurry φ) (derivative F L φ z.1 z.2) z :=
    (h.strict hz.1 hz.2).hasFDerivAt
  rw [contDiffOn_succ_iff_fderiv_of_isOpen (h.domain.prod isOpen_Ioi)]
  refine ⟨fun z hz => (d z hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
  let i := fun z : E × ℝ => ((z.1,ContinuousLinearMap.id ℝ E),z.2)
  have hi : ContDiff ℝ n i :=
    (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
  have H := hd.comp (s := U ×ˢ Ioi (0:ℝ)) hi.contDiffOn
    (show MapsTo i (U ×ˢ Ioi (0:ℝ)) ((U ×ˢ univ) ×ˢ Ioi 0) from
      fun _ hz => ⟨⟨hz.1,trivial⟩,hz.2⟩)
  have hK : ContDiffOn ℝ n (fun z => K L φ (z.1,z.1) z.2) (U ×ˢ Ioi 0) :=
    H.snd.congr (fun _ _ => rfl)
  have hφ : ContDiffOn ℝ n (uncurry φ) (U ×ˢ Ioi 0) := H.fst
  have ht : ContDiffOn ℝ n (fun z => F (φ z.1 z.2)) (U ×ˢ Ioi 0) := hf.comp_contDiffOn hφ
  apply contDiffOn_clm_apply.mpr
  intro u
  apply ((hK.clm_apply (contDiffOn_const (c := u.1))).add
    ((contDiffOn_const (c := u.2)).smul ht)).congr
  intro z hz
  rw [(d z hz).fderiv]
  rfl

/-- Joint smoothness in the initial value and the elapsed positive time. -/
theorem smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {φ : E → ℝ → E} {U : Set E}
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) (hq : ∀ x : E, F x = F 0 + A x + B x x)
    (ho : IsOpen U) (runs : ∀ x ∈ U, Runs F (φ x)) (init : ∀ x ∈ U, φ x 0 = x) :
    ContDiffOn ℝ ∞ (uncurry φ) (U ×ˢ Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    intro p hp
    have h := quadratic_family A B hq ho runs init
    exact (cont (p := p) h.field.locallyLipschitz ho runs
      (continuousOn_id.congr init) hp.1 hp.2).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ]
    have h := quadratic_family A B hq ho runs init
    apply raise h (quadratic A B hq)
    exact ih (linearPart A) (bilinearPart B) (lifted_quadratic A B hq)
      (ho.prod isOpen_univ) (fun x hx => h.transport_runs x hx.1)
      (fun x hx => h.transport_init x hx.1)

#print axioms smooth
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.Secant
