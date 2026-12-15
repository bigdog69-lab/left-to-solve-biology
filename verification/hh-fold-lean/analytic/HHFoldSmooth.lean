import HHFoldOrbits
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Smooth rate extension, uniqueness and well-defined return map

The apparent singularities of the m,n gate equations are removable, since
the reciprocal of psi is the exponential's analytic divided difference,
with value one at zero. Compactness of the two trajectory images gives
a common Lipschitz bound without imposing a global bound on the field.
-/
noncomputable section
open Set Filter Topology
namespace HHFold

theorem psi_d : psi = (dslope Real.exp 0)⁻¹ := by
  ext z
  by_cases hz : z = 0
  · subst z; simp [psi,dslope_same,Real.deriv_exp]
  · rw [Pi.inv_apply,dslope_of_ne _ hz,slope_def_field,Real.exp_zero,sub_zero,inv_div]
    simp [psi,hz]

theorem analytic_psi (x : ℝ) : AnalyticAt ℝ psi x := by
  by_cases hx : x = 0
  · subst x
    rw [psi_d]
    obtain ⟨p,hp⟩ := (analyticAt_rexp (x := 0))
    exact hp.has_fpower_series_dslope_fslope.analyticAt.inv
      (by simp [dslope_same, Real.deriv_exp])
  · have den : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp hx)
    have a := (analyticAt_id (𝕜 := ℝ) (z := x)).div
      (analyticAt_rexp.sub (analyticAt_const (v := (1:ℝ)))) den
    apply a.congr
    filter_upwards [eventually_ne_nhds hx] with z hz
    simp [psi,hz]

@[fun_prop]
theorem smooth_psi {n : WithTop ℕ∞} : ContDiff ℝ n psi :=
  contDiff_iff_contDiffAt.mpr fun z => (analytic_psi z).contDiffAt

set_option maxHeartbeats 600000 in
theorem smooth_field {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × Phase => rhs p.1 p.2) := by
  unfold rhs
  apply ContDiff.prodMk
  · fun_prop
  · rw [contDiff_pi]
    intro i
    fin_cases i <;> norm_num [vec] <;>
      fun_prop (disch := intro p; exact ne_of_gt (add_pos (Real.exp_pos _) zero_lt_one))

theorem smooth_at_current (J : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (rhs J) :=
  smooth_field.comp ((contDiff_const (c := J)).prodMk contDiff_id)

theorem ode_unique {J a b : ℝ} {f g : ℝ → Phase}
    (df : ∀ t ∈ Icc a b, HasDerivAt f (rhs J (f t)) t)
    (dg : ∀ t ∈ Icc a b, HasDerivAt g (rhs J (g t)) t)
    (init : f a = g a) : EqOn f g (Icc a b) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (df t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (dg t ht).continuousAt.continuousWithinAt
  let S := f '' Icc a b ∪ g '' Icc a b
  have compact : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn cf).union (isCompact_Icc.image_of_continuousOn cg)
  have lip : LocallyLipschitzOn S (rhs J) := by
    intro z _
    obtain ⟨K,t,ht,h⟩ := (smooth_at_current J).locallyLipschitz z
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,h⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact lip
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => rhs J) (s := fun _ => S)
    (fun _ _ => hK) cf (fun t ht => (df t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩)
    cg (fun t ht => (dg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) init

/-- Local first returns are uniquely determined by the equations and the section. -/
theorem unique_return {P Q : Point → Gates} {x : Point}
    (f : ReturnSegment P x) (g : ReturnSegment Q x) : P x = Q x := by
  obtain ⟨T,tp,h,hs,he,_,hr,dh,hh⟩ := f
  obtain ⟨U,up,k,ks,ke,_,kr,dk,hk⟩ := g
  have both : h (min T U) = k (min T U) :=
    ode_unique (J := x.2) (a := 0) (b := min T U)
      (fun t ht => dh t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩)
      (fun t ht => dk t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩)
      (hs.trans ks.symm) (right_mem_Icc.mpr (le_min tp.le up.le))
  rcases lt_trichotomy T U with lt|eq|gt
  · rw [min_eq_left lt.le] at both
    exact (hk T ⟨tp,lt⟩ (both ▸ hr)).elim
  · subst U
    rw [min_self,he,ke] at both
    exact congrArg Prod.snd both
  · rw [min_eq_right gt.le] at both
    exact (hh U ⟨up,gt⟩ (both.symm ▸ kr)).elim

#print axioms HHFold.unique_return
end HHFold
