import Basins
import Mathlib.Topology.MetricSpace.Thickening

/-!
A local return in two eigenvector coordinates gives attraction under the
transverse multiplier bound. Only one step and its derivative at the
fixed point are inputs. The return time can vary on each iterate.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins

open Set Filter Function Topology Metric

abbrev Section := ℝ × ℝ

/-- At one point of the orbit, σ parameterizes the local section and F
reports the coordinates of the next hit, including from points off the
section. Only their behavior near the origin and its image matters. The
two transverse eigenvalues r and q are in decreasing order. -/
structure ReturnChart {m b : ℝ} (c : Cycle m b) (r : ℝ) where
  σ : Section → State
  F : State → Section
  center : ℝ
  at_center : σ 0 = c.state center
  fixed : F (σ 0) = 0
  section_cont : ContinuousAt σ 0
  hit_cont : ContinuousAt F (σ 0)
  τ : ℝ
  T : ℝ
  lower : 0 < τ
  upper : τ ≤ T
  hit : ∀ᶠ p in 𝓝 (σ 0), ∀ w, Forward m b w → w 0 = p →
    ∃ t ∈ Icc τ T, w t = σ (F p)
  A : Section →L[ℝ] Section
  deriv : HasFDerivAt (F ∘ σ) A 0
  q : ℝ
  hr : 0 < r
  hq : q ≤ r
  determinant : 0 < q*r
  diagonal : ∀ y : Section, A y = (r*y.1, q*y.2)

theorem unshift {m b : ℝ} {c : Cycle m b} {w : ℝ → State} {t : ℝ} (h : Tends (fun s => w (s+t)) c) : Tends w c := by
  intro U ho hu
  obtain ⟨s,hs⟩ := eventually_atTop.mp (h U ho hu)
  refine eventually_atTop.mpr ⟨s+t, fun u hu' => ?_⟩
  simpa only [sub_add_cancel] using hs (u-t) (le_sub_iff_add_le.mpr hu')

namespace ReturnChart

theorem linear_bound {m b r : ℝ} {c : Cycle m b} (H : ReturnChart c r) (y : Section) : ‖H.A y‖ ≤ r * ‖y‖ := by
  have hq : 0 < H.q := pos_of_mul_pos_left H.determinant H.hr.le
  rw [H.diagonal, Prod.norm_def]
  simp only [norm_mul, Real.norm_eq_abs, abs_of_pos H.hr, abs_of_pos hq]
  exact max_le (mul_le_mul_of_nonneg_left (norm_fst_le y) H.hr.le)
    (mul_le_mul H.hq (norm_snd_le y) (abs_nonneg y.2) H.hr.le)

/-- The derivative estimate and the one-step return guarantee both hold
on one nontrivial ball. -/
theorem ball_step {m b r : ℝ} {c : Cycle m b} (H : ReturnChart c r) (hr : r < 1) :
    ∃ k δ : ℝ, (0 < k ∧ k < 1) ∧ 0 < δ ∧
      ∀ y : Section, ‖y‖ < δ →
        ‖H.F (H.σ y)‖ ≤ k * ‖y‖ ∧
        ∀ w, Forward m b w → w 0 = H.σ y →
          ∃ t ∈ Icc H.τ H.T, w t = H.σ (H.F (H.σ y)) := by
  obtain ⟨k,hk,hk'⟩ := exists_between hr
  have he := H.deriv.isLittleO.def (sub_pos.mpr hk)
  have hit := H.section_cont.eventually H.hit
  obtain ⟨δ,hδ,ha⟩ := Metric.eventually_nhds_iff_ball.mp (he.and hit)
  refine ⟨k,δ,⟨H.hr.trans hk,hk'⟩,hδ,?_⟩
  intro y hy
  obtain ⟨herr,hhit⟩ := ha y (by simpa only [mem_ball,dist_zero_right] using hy)
  simp only [Function.comp_apply, H.fixed, sub_zero] at herr
  refine ⟨?_,hhit⟩
  have hi := norm_add_le (H.F (H.σ y) - H.A y) (H.A y)
  rw [sub_add_cancel] at hi
  exact hi.trans ((add_le_add herr (H.linear_bound y)).trans (by ring_nf; exact le_rfl))

/-- From points close enough to the section origin, any forward solution
spends the next full return in the prescribed orbit neighborhood. -/
theorem finite_time {m b r : ℝ} {c : Cycle m b} (H : ReturnChart c r) {U : Set State} (ho : IsOpen U) (hu : range c.state ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : Section, ‖y‖ < ε → ∀ w, Forward m b w →
      w 0 = H.σ y → ∀ t ∈ Icc 0 H.T, w t ∈ U := by
  obtain ⟨d,hd,hsub⟩ := c.compact.exists_thickening_subset_open ho hu
  let f := fun t => c.state (t + H.center)
  have hf : Forward m b f := fun t _ => (c.deriv _).comp_add_const _ _
  obtain ⟨δ,hδ,hclose⟩ := hf.uniform (H.lower.le.trans H.upper) hd
  obtain ⟨ε,hε,he⟩ := Metric.continuousAt_iff.mp H.section_cont δ hδ
  refine ⟨ε,hε,?_⟩
  intro y hy w hw hw0 t ht
  apply hsub
  apply mem_thickening_iff.mpr
  refine ⟨f t,mem_range_self _,hclose w hw ?_ t ht⟩
  rw [hw0,show f 0 = H.σ 0 by simp [f,H.at_center]]
  exact he (by simpa using hy)

/-- Iterating the one-step bound makes the section coordinates arbitrarily
small. Between sufficiently late hits the finite-time estimate applies. -/
theorem tends_section {m b r : ℝ} {c : Cycle m b} (H : ReturnChart c r) (hr : r < 1) :
    ∀ᶠ y in 𝓝 (0 : Section), ∀ w, Forward m b w → w 0 = H.σ y → Tends w c := by
  obtain ⟨k,δ,⟨hk,hk'⟩,hδ,step⟩ := H.ball_step hr
  filter_upwards [ball_mem_nhds (0 : Section) hδ] with y hy
  rw [mem_ball,dist_zero_right] at hy
  intro w hw hw0 U ho hu
  obtain ⟨ε,hε,small⟩ := H.finite_time ho hu
  have stay (n : ℕ) : ∀ z : Section, ‖z‖ < δ → ‖z‖ < ε →
      ∀ f, Forward m b f → f 0 = H.σ z →
      ∀ t ∈ Icc 0 (n*H.τ), f t ∈ U := by
    induction n with
    | zero =>
      intro z _ hz f hf he t ht
      exact small z hz f hf he t ⟨ht.1,ht.2.trans (by simpa using H.lower.le.trans H.upper)⟩
    | succ n ih =>
      intro z hz hz' f hf he t ht
      obtain ⟨shrink,hit⟩ := step z hz
      obtain ⟨u, ⟨hτ,hT⟩, hu⟩ := hit f hf he
      by_cases htu : t ≤ u
      · exact small z hz' f hf he t ⟨ht.1,htu.trans hT⟩
      have le := shrink.trans (mul_le_of_le_one_left (norm_nonneg _) hk'.le)
      have hb : t-u ≤ (n:ℝ)*H.τ := by
        have h := ht.2
        rw [Nat.cast_succ] at h
        linarith only [h,hτ]
      have hf' := hf.shift (H.lower.le.trans hτ)
      simpa only [sub_add_cancel] using ih _ (le.trans_lt hz) (le.trans_lt hz') _
        hf' (by simpa using hu) (t-u) ⟨sub_nonneg.mpr (le_of_not_ge htu),hb⟩
  have iter (n : ℕ) : ∃ (u : ℝ) (z : Section), 0 ≤ u ∧ w u = H.σ z ∧
      ‖z‖ < δ ∧ ‖z‖ < k^n * δ := by
    induction n with
    | zero => exact ⟨0,y,le_rfl,hw0,hy,by simpa using hy⟩
    | succ n ih =>
      obtain ⟨s,z,hs,hz,hd,hkz⟩ := ih
      obtain ⟨shrink,hit⟩ := step z hd
      obtain ⟨u, ⟨hτ,_⟩, hu⟩ := hit _ (hw.shift hs) (by simpa using hz)
      refine ⟨u+s,_,add_nonneg (H.lower.le.trans hτ) hs,hu,
        (shrink.trans (mul_le_of_le_one_left (norm_nonneg _) hk'.le)).trans_lt hd,?_⟩
      rw [pow_succ',mul_assoc]
      exact shrink.trans_lt (mul_lt_mul_of_pos_left hkz hk)
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hδ) hk'
  obtain ⟨s,z,hs,hz,hd,hkz⟩ := iter N
  have hz' := hkz.trans ((lt_div_iff₀ hδ).mp hN)
  filter_upwards [eventually_ge_atTop s] with t ht
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/H.τ)
  simpa only [sub_add_cancel] using stay n z hd hz' _ (hw.shift hs)
    (by simpa using hz) (t-s) ⟨sub_nonneg.mpr ht,((div_lt_iff₀ H.lower).mp hn).le⟩

theorem tends_center {m b r : ℝ} {c : Cycle m b} (H : ReturnChart c r) (hr : r < 1) :
    ∀ᶠ p in 𝓝 (H.σ 0), ∀ w, Forward m b w → w 0 = p → Tends w c := by
  have hs := H.tends_section hr
  rw [← H.fixed] at hs
  filter_upwards [H.hit, H.hit_cont.eventually hs] with p hp hstep
  intro w hw hw0
  obtain ⟨t,ht,h⟩ := hp w hw hw0
  exact unshift (hstep _ (hw.shift (H.lower.le.trans ht.1)) (by simpa using h))

theorem attracts {m b r : ℝ} {c : Cycle m b} (H : ReturnChart c r) (hr : r < 1) : Attracts c := by
  let A : Set State := {p | ∀ w, Forward m b w → w 0 = p → Tends w c}
  have hA : A ∈ 𝓝 (H.σ 0) := H.tends_center hr
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hA
  refine ⟨interior A,isOpen_interior,?_, fun w hw h => interior_subset h w hw rfl⟩
  rintro _ ⟨s,rfl⟩
  obtain ⟨T,hT,per⟩ := c.eqs.2.2.1
  have hp : Periodic c.state T := by
    intro t
    simp only [Cycle.state,(per t).1,(per t).2.1,(per t).2.2]
  obtain ⟨u, hu, he⟩ := hp.exists_mem_Ioc hT H.center s
  let f := fun t => c.state (t+s)
  have hf : Forward m b f := fun t _ => (c.deriv _).comp_add_const _ _
  have htime := sub_pos.mpr hu.1
  obtain ⟨δ,hδ,hclose⟩ := hf.near htime.le hε
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨δ,hδ,?_⟩
  intro p hnear w hw hw0
  have close := hclose w hw (by simpa [f,hw0] using mem_ball.mp hnear)
  have hw' : w (u-s) ∈ A := by
    apply hball
    rw [mem_ball,H.at_center,he]
    simpa [f] using close
  exact unshift (hw' _ (hw.shift htime.le) (by simp))

end ReturnChart

/-- One can use a local differentiable return map in place of an assumed
stability-to-attraction implication. No uniform estimates along the family
of cycles are required. -/
structure ReturnData (m b : ℝ) (C : ℝ → ℝ → Prop) : Prop where
  smith : ∀ p ∈ plane m b, ∃ (w : ℝ → State) (c : Cycle m b),
    Forward m b w ∧ w 0 = start p ∧ Tends w c
  charts : ∀ c : Cycle m b, ∃ r : ℝ, C m r ∧ Nonempty (ReturnChart c r)

theorem ReturnData.toData {m b : ℝ} {C : ℝ → ℝ → Prop} (h : ReturnData m b C) : Data m b C := by
  refine ⟨h.smith,?_⟩
  intro c
  obtain ⟨r,hr,⟨H⟩⟩ := h.charts c
  exact ⟨r,hr,H.attracts⟩

#print axioms ReturnChart.ball_step
#print axioms ReturnChart.finite_time
#print axioms ReturnChart.tends_section
#print axioms ReturnChart.attracts
#print axioms ReturnData.toData

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
