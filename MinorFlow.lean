import Extension

/-!
The signed minors form a nonautonomous linear system. Its time map exists
globally, including for negative times. The construction via finite-window bounds
does not need a uniform bound on the coefficient on the whole line.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Function Filter Topology Set
open scoped NNReal

def minor (b X : ℝ) (v : State) : State :=
  (v.2.1-b*v.1, v.2.2-(1-b)*v.2.1,b*(1-b)*X*v.1-v.2.2)

def minorOp (b X : ℝ) : State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap {
    toFun := minor b X
    map_add' := by
      intro u v
      ext <;> simp [minor] <;> ring
    map_smul' := by
      intro r v
      ext <;> simp [minor] <;> ring }

theorem minorOp_cont (b : ℝ) {X : ℝ → ℝ} (hc : Continuous X) :
    Continuous (fun t => minorOp b (X t)) := by
  apply continuous_clm_apply.mpr
  intro v
  change Continuous (fun t => minor b (X t) v)
  unfold minor
  fun_prop

namespace LinearTime

theorem bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} (hc : Continuous A) (a b : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith K (A t) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a b) hc.continuousOn
  exact ⟨C.toNNReal, fun t ht => ContinuousLinearMap.lipschitzWith_of_opNorm_le
    ((hC t ht).trans (Real.le_coe_toNNReal _))⟩

theorem agree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} (hc : Continuous A) {f g : ℝ → E} {a b : ℝ}
    (h : 0 ∈ Ioo a b)
    (df : ∀ t ∈ Ioo a b, HasDerivAt f (A t (f t)) t)
    (dg : ∀ t ∈ Ioo a b, HasDerivAt g (A t (g t)) t) (he : f 0 = g 0) :
    EqOn f g (Ioo a b) := by
  obtain ⟨K,hK⟩ := bound hc a b
  exact ODE_solution_unique_of_mem_Ioo (v := fun t => A t) (s := fun _ => univ)
    (fun t ht => (hK t (Ioo_subset_Icc_self ht)).lipschitzOnWith) h
    (fun t ht => ⟨df t ht, trivial⟩) (fun t ht => ⟨dg t ht, trivial⟩) he

theorem unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} (hc : Continuous A) {f g : ℝ → E}
    (df : ∀ t, HasDerivAt f (A t (f t)) t)
    (dg : ∀ t, HasDerivAt g (A t (g t)) t) (he : f 0 = g 0) : f = g := by
  funext t
  exact agree hc (a := -(|t|+1)) (b := |t|+1)
    ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
    (fun s _ => df s) (fun s _ => dg s) he
    ⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩

end LinearTime

theorem minor_unique {b : ℝ} {X : ℝ → ℝ} (hc : Continuous X) {f g : ℝ → State}
    (df : ∀ t, HasDerivAt f (minor b (X t) (f t)) t)
    (dg : ∀ t, HasDerivAt g (minor b (X t) (g t)) t) (he : f 0 = g 0) : f = g :=
  LinearTime.unique (minorOp_cont b hc) df dg he

theorem minor_eqOn {b : ℝ} {X : ℝ → ℝ} (hc : Continuous X) {f g : ℝ → State} {T : ℝ}
    (df : ∀ t ∈ Icc 0 T, HasDerivAt f (minor b (X t) (f t)) t)
    (dg : ∀ t ∈ Icc 0 T, HasDerivAt g (minor b (X t) (g t)) t) (he : f 0 = g 0) :
    EqOn f g (Icc 0 T) := by
  obtain ⟨K,hK⟩ := LinearTime.bound (minorOp_cont b hc) 0 T
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t => minor b (X t))
    (s := fun _ => univ) (K := K) (fun t ht => (hK t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (fun t ht => (df t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => trivial)
    (fun t ht => (dg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dg t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => trivial) he

namespace LinearTime

theorem one_side {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {A : ℝ → E →L[ℝ] E} (hc : Continuous A) (p : E) :
    ∃ f : ℝ → E, f 0 = p ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt f (A t (f t)) t := by
  apply Extension.linear (F := fun t => A t) _ (fun _ => map_zero _) (fun T => bound hc _ _) p
  exact (hc.comp continuous_fst).clm_apply continuous_snd

/-- Global linear evolution, with a genuine two-sided derivative at the splice. -/
theorem solve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {A : ℝ → E →L[ℝ] E} (hc : Continuous A) (p : E) :
    ∃ f : ℝ → E, (∀ t, HasDerivAt f (A t (f t)) t) ∧ f 0 = p := by
  obtain ⟨f,fi,df⟩ := one_side hc p
  obtain ⟨g,gi,dg⟩ := one_side (A := fun t => -A (-t)) (hc.comp continuous_neg).neg p
  let u := fun t : ℝ => g (-t)
  have du (t : ℝ) (ht : t ≤ 0) : HasDerivAt u (A t (u t)) t := by
    simpa only [u,neg_neg,neg_apply,neg_one_smul,Function.comp_def]
      using (dg (-t) (neg_nonneg.mpr ht)).scomp t (hasDerivAt_neg t)
  let w := fun t : ℝ => if t ≤ 0 then u t else f t
  have left (t : ℝ) (ht : t ≤ 0) : w t = u t := if_pos ht
  have right (t : ℝ) (ht : 0 ≤ t) : w t = f t := by
    rcases ht.eq_or_lt with e|h
    · subst t
      simp [w,u,gi,fi]
    exact if_neg h.not_ge
  refine ⟨w,?_,(right 0 le_rfl).trans fi⟩
  intro t
  rcases lt_trichotomy t 0 with h|h|h
  · rw [left t h.le]
    exact (du t h.le).congr_of_eventuallyEq ((gt_mem_nhds h).mono fun s hs => left s (le_of_lt hs))
  · subst t
    have l : HasDerivWithinAt w (A 0 (w 0)) (Iic 0) 0 := by
      rw [left 0 le_rfl]
      exact (du 0 le_rfl).hasDerivWithinAt.congr_of_mem left self_mem_Iic
    have r : HasDerivWithinAt w (A 0 (w 0)) (Ici 0) 0 := by
      rw [right 0 le_rfl]
      exact (df 0 le_rfl).hasDerivWithinAt.congr_of_mem right self_mem_Ici
    exact (l.union r).hasDerivAt (by simp)
  · rw [right t h.le]
    exact (df t h.le).congr_of_eventuallyEq ((lt_mem_nhds h).mono fun s hs => right s (le_of_lt hs))

end LinearTime

theorem minor_exists (b : ℝ) {X : ℝ → ℝ} (hc : Continuous X) (w : State) :
    ∃ f : ℝ → State, (∀ t, HasDerivAt f (minor b (X t) (f t)) t) ∧ f 0 = w :=
  LinearTime.solve (minorOp_cont b hc) w

theorem minor_forward (b : ℝ) (X : ℝ → ℝ) (hc : ContinuousOn X (Ici 0)) (w : State) :
    ∃ f : ℝ → State, (∀ t, 0 ≤ t → HasDerivAt f (minor b (X t) (f t)) t) ∧ f 0 = w := by
  have h : Continuous (fun t : ℝ => X (max t 0)) :=
    hc.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  obtain ⟨f,df,e⟩ := minor_exists b h w
  refine ⟨f,fun t ht => ?_,e⟩
  simpa only [max_eq_left ht] using df t

#print axioms minor_exists

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
