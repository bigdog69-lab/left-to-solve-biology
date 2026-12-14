import RoundTen

/-!
# The same uniqueness conclusion for all real periodic solutions

The reaction network is usually considered at positive concentrations.
For completeness, a nonconstant periodic solution of these equations on
all of real three-space is automatically positive above the threshold.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.AllReal
open Set Filter Function Topology

/-- The same cycle definition with no restriction on the signs. -/
def RealCycle (k₁ k₂ k₃ k₄ k₅ : ℝ) (x y z : ℝ → ℝ) : Prop :=
  (∀ t : ℝ,
    HasDerivAt x ((k₁ - k₄) * x t - k₂ * x t * y t) t ∧
    HasDerivAt y (k₅ * z t - k₃ * y t) t ∧
    HasDerivAt z (k₄ * x t - k₅ * z t) t) ∧
  (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ,
    x (t + T) = x t ∧ y (t + T) = y t ∧ z (t + T) = z t) ∧
  (∃ s t : ℝ, x s ≠ x t ∨ y s ≠ y t ∨ z s ≠ z t)

private theorem extrema {x g : Path} {T : ℝ} (ht : 0 < T) (per : Periodic x T)
    (dx : ∀ t, HasDerivAt x (g t) t) :
    ∃ s r, g s = 0 ∧ g r = 0 ∧ (∀ t, x s ≤ x t) ∧ ∀ t, x t ≤ x r := by
  have c : Continuous x := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
  have hn := nonempty_Icc.mpr (le_add_of_nonneg_right ht.le : (0:ℝ) ≤ 0+T)
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn hn c.continuousOn
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn hn c.continuousOn
  have bounds (t : ℝ) : x s ≤ x t ∧ x t ≤ x r := by
    obtain ⟨u,hu,e⟩ := per.exists_mem_Ioc ht t 0
    rw [e]
    exact ⟨isMinOn_iff.mp hs u (Ioc_subset_Icc_self hu),
      isMaxOn_iff.mp hr u (Ioc_subset_Icc_self hu)⟩
  have low : IsLocalMin x s := Eventually.of_forall fun t => (bounds t).1
  have high : IsLocalMax x r := Eventually.of_forall fun t => (bounds t).2
  exact ⟨s,r,low.hasDerivAt_eq_zero (dx s),high.hasDerivAt_eq_zero (dx r),
    fun t => (bounds t).1,fun t => (bounds t).2⟩

private theorem zero {x a : Path} (ha : Continuous a)
    (dx : ∀ t, HasDerivAt x (a t*x t) t) {s : ℝ} (hs : x s = 0) : ∀ t, x t = 0 := by
  let A := fun t => ContinuousLinearMap.toSpanSingleton ℝ (a (t+s))
  have hc : Continuous A :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (.id ℝ ℝ)).continuous.comp
      (ha.comp (continuous_id.add continuous_const))
  have du (t : ℝ) : HasDerivAt (fun t => x (t+s)) (A t (x (t+s))) t := by
    apply ((dx (t+s)).comp_add_const t s).congr_deriv
    simp [A,mul_comm]
  have dv (t : ℝ) : HasDerivAt (fun _ => (0:ℝ)) (A t 0) t := by
    rw [map_zero]
    exact hasDerivAt_const _ _
  have eq := Basins.LinearTime.unique hc du dv (by simpa using hs)
  exact fun t => by simpa only [sub_add_cancel] using congrFun eq (t-s)

/-- If X were nonpositive, the maxima of the two filters would be
nonpositive. The minimum of X would then be zero, giving the constant
zero solution. Scalar uniqueness propagates strict positivity. -/
theorem positive {k₁ k₂ k₃ k₄ k₅ : ℝ} {x y z : Path}
    (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) (h₅ : 0 < k₅)
    (hosc : k₃ + k₅ < k₁ - k₄) (h : RealCycle k₁ k₂ k₃ k₄ k₅ x y z) :
    IsCycle k₁ k₂ k₃ k₄ k₅ x y z := by
  have hc := h
  obtain ⟨d,⟨T,ht,per⟩,i,j,ne⟩ := hc
  let a := fun t => k₁-k₄-k₂*y t
  have dx (t : ℝ) : HasDerivAt x (a t*x t) t := by
    apply (d t).1.congr_deriv
    unfold a
    ring
  obtain ⟨s,r,ds,_,lo,hi⟩ := extrema ht (fun t => (per t).1) dx
  obtain ⟨u,v,du,dv,ly,hy⟩ := extrema ht (fun t => (per t).2.1) (fun t => (d t).2.1)
  obtain ⟨w,q,dw,dq,lz,hz⟩ := extrema ht (fun t => (per t).2.2) (fun t => (d t).2.2)
  have gt : 0 < x r := by
    by_contra! nx
    have nz : z q ≤ 0 := nonpos_of_mul_nonpos_right
      ((sub_eq_zero.mp dq).symm.trans_le
        (mul_nonpos_of_nonneg_of_nonpos h₄.le ((hi q).trans nx))) h₅
    have ny : y v ≤ 0 := nonpos_of_mul_nonpos_right
      ((sub_eq_zero.mp dv).symm.trans_le
        (mul_nonpos_of_nonneg_of_nonpos h₅.le ((hz v).trans nz))) h₃
    have pa : 0 < a s := sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos h₂.le
      ((hy s).trans ny)).trans_lt ((add_pos h₃ h₅).trans hosc))
    have xs := (mul_eq_zero.mp ds).resolve_left pa.ne'
    have x0 (t : ℝ) := le_antisymm ((hi t).trans nx) (xs.symm.trans_le (lo t))
    have zw := (mul_eq_zero.mp ((sub_eq_zero.mp dw).symm.trans
      (by rw [x0 w,mul_zero]))).resolve_left h₅.ne'
    have z0 (t : ℝ) := le_antisymm ((hz t).trans nz) (zw.symm.trans_le (lz t))
    have yu := (mul_eq_zero.mp ((sub_eq_zero.mp du).symm.trans
      (by rw [z0 u,mul_zero]))).resolve_left h₃.ne'
    have y0 (t : ℝ) := le_antisymm ((hy t).trans ny) (yu.symm.trans_le (ly t))
    simp only [x0,y0,z0,ne_eq,not_true_eq_false,or_self] at ne
  have px : ∀ t, 0 < x t := by
    intro t
    by_contra! bad
    have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
    have cy : Continuous y :=
      continuous_iff_continuousAt.mpr fun t => (d t).2.1.continuousAt
    obtain ⟨s',_,e⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ r)
      cx.continuousOn (show (0:ℝ) ∈ Icc (x t) (x r) from ⟨bad,gt.le⟩)
    exact gt.ne' (zero (a := a) (continuous_const.sub (continuous_const.mul cy)) dx e r)
  have pz (t : ℝ) : 0 < z t := ((mul_pos_iff_of_pos_left h₅).mp
    ((mul_pos h₄ (px w)).trans_eq (sub_eq_zero.mp dw))).trans_le (lz t)
  have py (t : ℝ) : 0 < y t := ((mul_pos_iff_of_pos_left h₃).mp
    ((mul_pos h₅ (pz u)).trans_eq (sub_eq_zero.mp du))).trans_le (ly t)
  exact ⟨fun t => ⟨px t,py t,pz t⟩,h⟩

/-- The positive periodic orbit is unique even among unrestricted
real, nonconstant periodic solutions. -/
theorem uniqueness (k₁ k₂ k₃ k₄ k₅ : ℝ)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) (h₅ : 0 < k₅)
    (hosc : k₃ + k₅ < k₁ - k₄) :
    ∃ x y z : ℝ → ℝ, IsCycle k₁ k₂ k₃ k₄ k₅ x y z ∧
      ∀ u v w : ℝ → ℝ, RealCycle k₁ k₂ k₃ k₄ k₅ u v w →
        ∃ τ : ℝ, ∀ t : ℝ,
          u t = x (t + τ) ∧ v t = y (t + τ) ∧ w t = z (t + τ) := by
  obtain ⟨x,y,z,hx,h⟩ := proof k₁ k₂ k₃ k₄ k₅ h₁ h₂ h₃ h₄ h₅ hosc
  exact ⟨x,y,z,hx,fun u v w hu => h u v w (positive h₂ h₃ h₄ h₅ hosc hu)⟩

#print axioms positive
#print axioms uniqueness
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.AllReal
