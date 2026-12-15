import HHFoldMicrosteps
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A priori Taylor tubes for physical trajectories

For a smooth finite-dimensional field, enclosures of the coefficients at the
initial point and of the last coefficient on a compact set suffice for both
existence and validity of a Taylor step. Each linear readout has its own
Lagrange remainder point. There is no assumption that the solution exists
or remains in the set.

To construct the solution, cap the vector field outside the proposed tube,
solve the capped ODE on a strictly longer interval and use continuous
induction to prove the cap is inactive throughout the step. The same proof
applies to the field extended by its variational equations.
-/

noncomputable section

open Set Metric Filter
open scoped ContDiff NNReal Topology
namespace HHEnclose
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lie derivatives divided by factorials, without time scaling. -/
def coeff (G : E → E) : ℕ → E → E
  | 0 => id
  | k + 1 => fun x => ((k : ℝ) + 1)⁻¹ • (fderiv ℝ (coeff G k) x) (G x)

/-- Degree p approximation to a linear readout at time t. -/
def poly (G : E → E) (p : ℕ) (L : E →L[ℝ] ℝ) (x : E) (t : ℝ) :=
  ∑ k ∈ Finset.range (p + 1), t^k * L (coeff G k x)

/-- The remainder can be evaluated at a different point for each readout.
This permits componentwise interval bounds even for vector-valued flows. -/
def enclosure (G : E → E) (p : ℕ) (W : Set E) (x : E) (t : ℝ) (y : E) : Prop :=
  ∀ L : E →L[ℝ] ℝ, ∃ w ∈ W, L y = poly G p L x t + t^(p+1) * L (coeff G (p+1) w)

variable {G : E → E} {p : ℕ} {h : ℝ} {W : Set E} {x : E}

@[simp] theorem coeff_zero (G : E → E) (x : E) : coeff G 0 x = x := rfl

@[simp] theorem coeff_one (G : E → E) (x : E) : coeff G 1 x = G x := by
  simp [coeff, fderiv_id]

@[simp] theorem poly_zero (G : E → E) (p : ℕ) (L : E →L[ℝ] ℝ) (x : E) :
    poly G p L x 0 = L x := by
  induction p with
  | zero => simp [poly]
  | succ n ih => simpa [poly, Finset.sum_range_succ] using ih

theorem smooth_coeff (smooth : ContDiff ℝ ∞ G) (k : ℕ) : ContDiff ℝ ∞ (coeff G k) := by
  induction k with
  | zero => exact contDiff_id
  | succ k ih =>
    exact contDiff_const.smul ((ih.fderiv_right (m := ∞) (by simp)).clm_apply smooth)

theorem coeff_deriv (smooth : ContDiff ℝ ∞ G) {γ : ℝ → E} {s : ℝ}
    (d : HasDerivAt γ (G (γ s)) s) (L : E →L[ℝ] ℝ) (k : ℕ) :
    HasDerivAt (fun r => L (coeff G k (γ r)))
      (((k : ℝ) + 1) * L (coeff G (k+1) (γ s))) s := by
  have df := ((smooth_coeff smooth k).differentiable (by simp) (γ s)).hasFDerivAt
  apply (L.hasFDerivAt.comp_hasDerivAt s (df.comp_hasDerivAt s d)).congr_deriv
  rw [coeff, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Differentiating the polynomial with a moving base point cancels all
lower coefficients. -/
theorem poly_deriv (smooth : ContDiff ℝ ∞ G) {γ : ℝ → E} {s : ℝ}
    (d : HasDerivAt γ (G (γ s)) s) (L : E →L[ℝ] ℝ) (p : ℕ) (t : ℝ) :
    HasDerivAt (fun r => poly G p L (γ r) (t-r))
      (((p : ℝ) + 1) * (t-s)^p * L (coeff G (p+1) (γ s))) s := by
  induction p with
  | zero => simpa [poly] using coeff_deriv smooth d L 0
  | succ p ih =>
    have dt := ((hasDerivAt_id' s).const_sub t).pow (p+1)
    have mul := dt.mul (coeff_deriv smooth d L (p+1))
    have add := ih.add mul
    simp only [Pi.pow_apply, Nat.cast_succ, Nat.add_sub_cancel] at add
    have eq : (fun r => poly G (p+1) L (γ r) (t-r)) =
        fun r => poly G p L (γ r) (t-r) + (t-r)^(p+1) * L (coeff G (p+1) (γ r)) := by
      funext r
      exact Finset.sum_range_succ (fun k => (t-r)^k * L (coeff G k (γ r))) (p+1)
    rw [eq]
    apply add.congr_deriv
    push_cast
    ring

theorem taylor (smooth : ContDiff ℝ ∞ G) {γ : ℝ → E} (p : ℕ)
    (hpos : 0 ≤ h)
    (d : ∀ s ∈ Icc 0 h, HasDerivAt γ (G (γ s)) s)
    (stay : ∀ s ∈ Icc 0 h, γ s ∈ W) :
    enclosure G p W (γ 0) h (γ h) := by
  intro L
  rcases hpos.eq_or_lt with rfl | hp
  · exact ⟨γ 0,stay 0 (by simp), by simp⟩
  let f (s : ℝ) := poly G p L (γ s) (h-s)
  let g (s : ℝ) := (h-s)^(p+1)
  have df : ∀ s ∈ Icc 0 h, HasDerivAt f
      (((p : ℝ) + 1) * (h-s)^p * L (coeff G (p+1) (γ s))) s :=
    fun s hs => poly_deriv smooth (d s hs) L p h
  have dg : ∀ s : ℝ, HasDerivAt g (-(((p : ℝ) + 1) * (h-s)^p)) s := by
    intro s
    simpa [g, Pi.pow_def] using ((hasDerivAt_id' s).const_sub h).pow (p+1)
  obtain ⟨s,hs,H⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
    (fun s => ((p : ℝ) + 1) * (h-s)^p * L (coeff G (p+1) (γ s))) hp
    (fun s hs => (df s hs).continuousAt.continuousWithinAt)
    (fun s hs => df s (Ioo_subset_Icc_self hs)) g
    (fun s => -(((p : ℝ) + 1) * (h-s)^p))
    (fun s _ => (dg s).continuousAt.continuousWithinAt) (fun s _ => dg s)
  refine ⟨γ s, stay s (Ioo_subset_Icc_self hs), ?_⟩
  simp only [g,f,sub_self,sub_zero,poly_zero,zero_pow (Nat.succ_ne_zero _),zero_sub] at H
  have pos : 0 < ((p : ℝ) + 1) * (h-s)^p :=
    mul_pos (by positivity) (pow_pos (sub_pos.mpr hs.2) p)
  apply mul_left_cancel₀ pos.ne'
  linear_combination H

/-- Radial cap on the vector field. -/
private def cap (R : ℝ) (z : E) := (R / max ‖z‖ R) • z

private theorem norm_cap {R : ℝ} (pos : 0 < R) (z : E) : ‖cap R z‖ ≤ R := by
  have hz : 0 < max ‖z‖ R := lt_max_of_lt_right pos
  rw [cap,norm_smul_of_nonneg (div_nonneg pos.le hz.le)]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg pos.le hz.le)).trans_eq
    (div_mul_cancel₀ R hz.ne')

private theorem lipschitz_cap {R : ℝ} (pos : 0 < R) :
    LipschitzWith 2 (cap (E := E) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a := max ‖x‖ R
  let b := max ‖y‖ R
  have ha : 0 < a := lt_max_of_lt_right pos
  have hb : 0 < b := lt_max_of_lt_right pos
  have hr : 0 ≤ R / a := div_nonneg pos.le ha.le
  have hr' : R / a ≤ 1 := (div_le_one ha).2 (le_max_right _ _)
  have hq : R / a - R / b = R / a * (b - a) / b := by field_simp
  have hdist : |b - a| ≤ ‖x - y‖ := by
    rw [abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le _ _)
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat, two_mul]
  have e : cap R x - cap R y = (R / a) • (x - y) + (R / a - R / b) • y := by
    rw [smul_sub, sub_smul, sub_add_sub_cancel]
    rfl
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul_of_nonneg hr]
    exact mul_le_of_le_one_left (norm_nonneg _) hr'
  · rw [norm_smul, Real.norm_eq_abs, hq, abs_div, abs_mul, abs_of_pos hb, abs_of_nonneg hr]
    calc
      _ ≤ R / a * |b - a| / b * b :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ = R / a * |b - a| := div_mul_cancel₀ _ hb.ne'
      _ ≤ ‖x - y‖ := (mul_le_of_le_one_left (abs_nonneg _) hr').trans hdist

variable [FiniteDimensional ℝ E]

/-- Solve a capped field across the whole step, with ordinary two-sided
derivatives at the endpoints. The solution follows G whenever in W. -/
theorem local_solve (smooth : ContDiff ℝ 1 G) (hpos : 0 < h) (compact : IsCompact W) (x : E) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t ∈ Icc 0 h,
      ContinuousAt γ t ∧ (γ t ∈ W → HasDerivAt γ (G (γ t)) t) := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨C,hC⟩ := compact.exists_bound_of_continuousOn smooth.continuous.continuousOn
  let R : ℝ≥0 := ⟨max 1 C, le_max_of_le_left zero_le_one⟩
  have pos : 0 < (R : ℝ) := lt_max_of_lt_left zero_lt_one
  let a : ℝ≥0 := ⟨(R : ℝ) * (h+1), by positivity⟩
  obtain ⟨K,hK⟩ := smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall x (a:ℝ)) (isCompact_closedBall _ _)
  let z : Icc (-1 : ℝ) (h+1) := ⟨0,by constructor <;> linarith⟩
  have pl : IsPicardLindelof (fun _ => (cap (E:=E) R) ∘ G) z x a 0 R (2*K) := by
    refine ⟨fun _ _ => (lipschitz_cap pos).comp_lipschitzOnWith hK,
      fun _ _ => continuousOn_const, fun _ _ y _ => norm_cap pos (G y), ?_⟩
    change (R : ℝ) * max (h + 1 - 0) (0 - -1) ≤ ↑a - ↑(0 : ℝ≥0)
    rw [max_eq_left (by linarith),sub_zero,NNReal.coe_zero,sub_zero]
    exact le_rfl
  obtain ⟨γ,hx,ode⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨γ,hx,?_⟩
  intro t ht
  have hi : t ∈ Ioo (-1 : ℝ) (h+1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have d := (ode t (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)
  refine ⟨d.continuousAt, fun hw => d.congr_deriv ?_⟩
  have H : ‖G (γ t)‖ ≤ R := (hC _ hw).trans (le_max_right _ _)
  simp only [Function.comp_apply,cap,max_eq_right H,div_self pos.ne',one_smul]


/-- Taylor validity on a full time interval by continuous induction.
The strict inclusion in the interior is the numerical test at order p+1. -/
theorem solve (smooth : ContDiff ℝ ∞ G) (hpos : 0 < h) (compact : IsCompact W)
    (init : x ∈ interior W)
    (inside : ∀ t ∈ Icc 0 h, ∀ y, enclosure G p W x t y → y ∈ interior W) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t ∈ Icc 0 h,
      HasDerivAt γ (G (γ t)) t ∧ γ t ∈ interior W ∧ enclosure G p W x t (γ t) := by
  obtain ⟨γ,hx,hγ⟩ := local_solve (smooth.of_le (by simp)) hpos compact x
  have hC : ContinuousOn γ (Icc 0 h) := fun s hs => (hγ s hs).1.continuousWithinAt
  have closed : IsClosed (γ ⁻¹' W ∩ Icc 0 h) := by
    rw [inter_comm]
    exact hC.preimage_isClosed_of_isClosed isClosed_Icc compact.isClosed
  have step (t : ℝ) (ht : t ∈ Icc 0 h) (stay : Icc 0 t ⊆ γ ⁻¹' W) :
      enclosure G p W x t (γ t) := by
    rw [← hx]
    exact taylor smooth p ht.1
      (fun s hs => (hγ s ⟨hs.1,hs.2.trans ht.2⟩).2 (stay hs))
      (fun _ hs => stay hs)
  have all : Icc 0 h ⊆ γ ⁻¹' W := by
    apply closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    · exact show γ 0 ∈ W from hx.symm ▸ interior_subset init
    intro t ht stay
    have ht' := Ico_subset_Icc_self ht
    have mem := inside t ht' _ (step t ht' stay)
    exact mem_nhdsWithin_of_mem_nhds ((hγ t ht').1.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp mem))
  refine ⟨γ,hx,fun t ht => ?_⟩
  have enc := step t ht ((Icc_subset_Icc_right ht.2).trans all)
  exact ⟨(hγ t ht).2 (all ht),inside t ht _ enc,enc⟩

#print axioms solve
end HHEnclose
