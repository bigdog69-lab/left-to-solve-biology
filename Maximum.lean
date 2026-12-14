import Reduction
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact

/-!
The fixed-ratio maximum argument for the Wilhelm–Heinrich oscillator.

First deduce the strict sign from two differential inequalities. The charts
need only that sign, also allowing the shifted chord. Derive a failing
cycle at a higher gain from either kind of chart, and the contradiction with
compactness. The last theorem relates these hypotheses to the proposed type.
-/

namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle
open Set Filter Topology

/-- At a neutral cycle, u is the multiplier derivative and t is the period
derivative. A is the intercept of the chord minus p m and B its slope. -/
def NeutralInequalities (u : ℝ) : Prop :=
  ∃ A B d t : ℝ, 0 < A ∧ 0 < B ∧ 0 < d ∧ A*t + B*u < 0 ∧ u < d*t

theorem multiplier_slope_negative {u : ℝ} (h : NeutralInequalities u) : u < 0 := by
  obtain ⟨A, B, d, t, hA, hB, hd, hc, hp⟩ := h
  by_contra! hu
  have ht : 0 < t := pos_of_mul_pos_right (hu.trans_lt hp) hd.le
  exact hc.not_ge (add_nonneg (mul_pos hA ht).le (mul_nonneg hB.le hu))

/-- The neutral chart is the only case where derivatives of the
multiplier and the gain are needed. -/
def NeutralCharts (C : ℝ → ℝ → Prop) : Prop :=
  ∀ m : ℝ, 1 < m → C m 1 →
    ∃ (M R θ : ℝ → ℝ) (u : ℝ), M 0 = m ∧ R 0 = 1 ∧
      HasDerivAt R u 0 ∧ u < 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), C (M t) (R t) ∧ 0 < θ t ∧
        HasDerivAt M (θ t * (1 - R t)) t

/-- An unstable cycle only needs to yield another failing cycle
at some greater gain, possibly with a different least period. -/
def UpCharts (C : ℝ → ℝ → Prop) : Prop :=
  ∀ m r : ℝ, 1 < m → C m r → 1 < r → ∃ x s : ℝ, m < x ∧ C x s ∧ 1 ≤ s

/-- C m r records existence of a cycle of gain m with multiplier r at one
fixed filter ratio. Each chart is local and the action is translated to zero. -/
structure GainCharts (C : ℝ → ℝ → Prop) : Prop where
  unstable : ∀ m r : ℝ, 1 < m → C m r → 1 < r →
    ∃ R : ℝ → ℝ, R m = r ∧ ContinuousAt R m ∧ ∀ᶠ x in 𝓝 m, C x (R x)
  neutral : NeutralCharts C

private theorem left_above_one {R : ℝ → ℝ} {u : ℝ}
    (h0 : R 0 = 1) (hd : HasDerivAt R u 0) (hu : u < 0) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), 1 < R t := by
  filter_upwards [hd.tendsto_slope_zero_left.eventually (gt_mem_nhds hu),
    self_mem_nhdsWithin] with t h ht
  change t < 0 at ht
  simp only [zero_add, h0, smul_eq_mul] at h
  by_contra! hn
  exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.le) (sub_nonpos.mpr hn))

/-- The neutral chart forces a larger gain with multiplier strictly above one.
The mean value theorem is applied on the left of the neutral action. -/
theorem higher_detached {m : ℝ} {C : ℝ → ℝ → Prop}
    (data : ∃ (M R θ : ℝ → ℝ) (u : ℝ), M 0 = m ∧ R 0 = 1 ∧
      HasDerivAt R u 0 ∧ u < 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), C (M t) (R t) ∧
        0 < θ t ∧ HasDerivAt M (θ t * (1 - R t)) t) :
    ∃ x r : ℝ, m < x ∧ C x r ∧ 1 < r := by
  obtain ⟨M, R, θ, u, hm0, hr0, hd, hs, h⟩ := data
  have hleft := left_above_one hr0 hd hs
  have he := hleft.and (h.filter_mono nhdsWithin_le_nhds)
  obtain ⟨a, ha, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  change a < 0 at ha
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have hcont : ContinuousOn M (Icc b 0) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | ht'
    · exact h.self_of_nhds.2.2.continuousAt.continuousWithinAt
    · exact (hsub ⟨hab.trans_le ht.1, ht'⟩).2.2.2.continuousAt.continuousWithinAt
  obtain ⟨c, hc', hsec⟩ := exists_hasDerivAt_eq_slope M (fun t => θ t * (1 - R t)) hb
    hcont (fun t ht => (hsub ⟨hab.trans ht.1, ht.2⟩).2.2.2)
  have hcb := hsub (show c ∈ Ioo a 0 from ⟨hab.trans hc'.1, hc'.2⟩)
  have hbb := hsub (show b ∈ Ioo a 0 from ⟨hab, hb⟩)
  refine ⟨M b, R b, ?_, hbb.2.1, hbb.1⟩
  have hn := mul_neg_of_pos_of_neg hcb.2.2.1 (sub_neg.mpr hcb.1)
  rw [hsec, hm0] at hn
  by_contra! hle
  exact hn.not_ge (div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr hb).le)

theorem NeutralCharts.higher {C : ℝ → ℝ → Prop} (data : NeutralCharts C)
    {m : ℝ} (hm : 1 < m) (hc : C m 1) :
    ∃ x r : ℝ, m < x ∧ C x r ∧ 1 < r :=
  higher_detached (data m hm hc)

theorem higher_gain_of_neutral {C : ℝ → ℝ → Prop} (data : GainCharts C)
    {m : ℝ} (hm : 1 < m) (hc : C m 1) :
    ∃ x r : ℝ, m < x ∧ C x r ∧ 1 < r :=
  data.neutral.higher hm hc

/-- Gains in a closed upper portion of the parameter interval at which some
cycle fails strict transverse stability. -/
def FailingGains (C : ℝ → ℝ → Prop) (lo : ℝ) : Set ℝ :=
  {m | lo ≤ m ∧ ∃ r : ℝ, C m r ∧ 1 ≤ r}

/-- The upper portion is assumed compact. No lower bound on the distance
of the full failure set from the onset of oscillation is needed. -/
theorem no_failure_of_neutral {C : ℝ → ℝ → Prop} (up : UpCharts C)
    (neutral : ∀ m : ℝ, 1 < m → C m 1 → ∃ x r : ℝ, m < x ∧ C x r ∧ 1 ≤ r)
    {lo : ℝ} (hlo : 1 < lo) (compact : IsCompact (FailingGains C lo)) :
    ¬(FailingGains C lo).Nonempty := by
  intro hne
  obtain ⟨m, ⟨hl, r, hc, hr⟩, hmax⟩ :=
    compact.exists_isMaxOn hne (continuous_id.continuousOn)
  have hm := hlo.trans_le hl
  have bigger : ∃ x s : ℝ, m < x ∧ C x s ∧ 1 ≤ s := by
    rcases hr.eq_or_lt with he | hu
    · exact neutral m hm (he ▸ hc)
    · exact up m r hm hc hu
  obtain ⟨x, s, hx, hxc, hs⟩ := bigger
  exact hx.not_ge (isMaxOn_iff.mp hmax x ⟨hl.trans hx.le, s, hxc, hs⟩)

theorem no_failure {C : ℝ → ℝ → Prop} (up : UpCharts C) (neutral : NeutralCharts C)
    {lo : ℝ} (hlo : 1 < lo) (compact : IsCompact (FailingGains C lo)) :
    ¬(FailingGains C lo).Nonempty := by
  apply no_failure_of_neutral up _ hlo compact
  intro _ hm hc
  obtain ⟨x,s,hx,hc',hs⟩ := neutral.higher hm hc
  exact ⟨x,s,hx,hc',hs.le⟩

theorem no_failing_gain {C : ℝ → ℝ → Prop} (data : GainCharts C)
    {lo : ℝ} (hlo : 1 < lo) (compact : IsCompact (FailingGains C lo)) :
    ¬(FailingGains C lo).Nonempty := by
  apply no_failure _ data.neutral hlo compact
  intro m r hm hc hu
  obtain ⟨R, hR, hcont, hC⟩ := data.unstable m r hm hc hu
  rw [← hR] at hu
  have hp : ∀ᶠ x in 𝓝 m, 1 < R x := hcont.eventually (lt_mem_nhds hu)
  obtain ⟨x, ⟨hx, hx'⟩, hx''⟩ :=
    (((hC.and hp).filter_mono (nhdsWithin_le_nhds (s := Ioi m))).and
      self_mem_nhdsWithin).exists
  exact ⟨x, R x, hx'', hx, hx'.le⟩

/-- Conditional route to the exact project type. Compactness and chart
construction for the oscillator, the differential inequalities inside the
neutral chart, and the implication from failure of uniqueness are inputs. -/
theorem project_of_gain_maximum (cycles : ℝ → ℝ → ℝ → Prop)
    (data : ∀ r : ℝ, 0 < r → r < 1 → GainCharts (cycles r))
    (compact : ∀ m r : ℝ, 1 < m → 0 < r → r < 1 → IsCompact (FailingGains (cycles r) m))
    (failure : ∀ m r : ℝ, 1 < m → 0 < r → r < 1 → ¬Reduced m r →
      ∃ s : ℝ, cycles r m s ∧ 1 ≤ s) :
    (type_of% @Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.statement) := by
  rw [project_iff_reduced]
  intro m r hm hr hr'
  by_contra hn
  exact no_failing_gain (data r hr hr') hm (compact m r hm hr hr')
    ⟨m, le_rfl, failure m r hm hr hr' hn⟩

#print axioms multiplier_slope_negative
#print axioms higher_detached
#print axioms higher_gain_of_neutral
#print axioms no_failure_of_neutral
#print axioms no_failure
#print axioms no_failing_gain
#print axioms project_of_gain_maximum

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle
