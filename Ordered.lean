import Reduction
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Order.Compact

/-!
The filter exchange acts on the positivity conditions as well as the equations.
This file reduces the full proposed statement to the ordered half of parameter
space. Its last theorem is conditional on uniqueness on the stated subdomains.
-/

namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle

private theorem positive_filter {w f : Path} {T b : ℝ} (ht : 0 < T) (hb : 0 < b)
    (per : Function.Periodic w T) (pos : ∀ t, 0 < f t)
    (der : ∀ t, HasDerivAt w (f t - b*w t) t) : ∀ t, 0 < w t := by
  have cont : Continuous w := continuous_iff_continuousAt.mpr fun t => (der t).continuousAt
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (le_add_of_nonneg_right ht.le : (0:ℝ) ≤ 0+T)) cont.continuousOn
  have mini : ∀ t, w s ≤ w t := by
    intro t
    have him : w t ∈ w '' Set.Icc 0 (0+T) := by
      rw [per.image_Icc ht]
      exact Set.mem_range_self t
    obtain ⟨u, hu, he⟩ := him
    exact he ▸ (isMinOn_iff.mp hs u hu)
  have localmin : IsLocalMin w s := (isMinOn_univ_iff.mpr mini).isLocalMin Filter.univ_mem
  have hz := localmin.deriv_eq_zero
  rw [(der s).deriv] at hz
  have hw : 0 < w s := by
    by_contra! hn
    linarith [pos s, mul_nonpos_of_nonneg_of_nonpos hb.le hn]
  exact fun t => hw.trans_le (mini t)

private theorem swap_filters {m r : ℝ} {x v a : Path} (hr : 0 < r) (hr' : r < 1)
    (hc : ScalarCycle m r r 1 (1-r) x v a) :
    ScalarCycle m (1-r) (1-r) 1 (1-(1-r)) x v a := by
  obtain ⟨pos, der, ⟨T, ht, per⟩, ne⟩ := hc
  let w : Path := fun t => (1-r)*(m-v t)-a t
  have pw : Function.Periodic w T := by
    intro t
    simp only [w, (per t).2.1, (per t).2.2]
  have hpos : ∀ t, 0 < w t := by
    apply positive_filter (f := fun t => r*(1-r)*x t) ht hr pw
    · exact fun t => mul_pos (mul_pos hr (sub_pos.mpr hr')) (pos t).1
    intro t
    obtain ⟨_, hv, ha⟩ := der t
    have hw := (((hv.const_sub m).const_mul (1-r)).sub ha)
    have eq : r*(1-r)*x t - r*w t = (1-r)* -(a t) -
        (r*(1-r)*(m-v t) - (r+(1-r))*a t - r*1*(1-r)*x t) := by unfold w; ring
    rw [eq]
    exact hw
  refine ⟨fun t => ⟨(pos t).1, (pos t).2.1, sub_pos.mp (hpos t)⟩, ?_, ⟨T, ht, per⟩, ne⟩
  intro t
  obtain ⟨hx, hv, ha⟩ := der t
  refine ⟨hx, hv, ?_⟩
  convert ha using 1
  ring

/-- Exchange the two positive filter rates without changing the paths in scalar coordinates. -/
theorem reduced_swap {m r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Reduced m r ↔ Reduced m (1-r) := by
  have eq : ScalarCycle m r r 1 (1-r) = ScalarCycle m (1-r) (1-r) 1 (1-(1-r)) := by
    funext x v a
    apply propext
    refine ⟨swap_filters hr hr', fun hc => ?_⟩
    simpa only [sub_sub_cancel] using swap_filters (sub_pos.mpr hr') (sub_lt_self 1 hr) hc
  exact iff_of_eq (congrArg OneOrbit eq)

/-- Unconditional equivalence with the exact type of the proposed statement. -/
theorem project_iff_ordered :
    (type_of% @Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.statement) ↔
    (∀ m r : ℝ, 1 < m → 0 < r → r ≤ 1/2 → Reduced m r) := by
  rw [project_iff_reduced]
  constructor
  · exact fun h m r hm hr hr' => h m r hm hr (by linarith)
  intro h m r hm hr hr'
  by_cases hle : r ≤ 1/2
  · exact h m r hm hr hle
  exact (reduced_swap hr hr').mpr (h m (1-r) hm (sub_pos.mpr hr') (by linarith))

/-- Ordered rate r is the slower filter rate divided by the sum.
The hypotheses cover the two ends in r, near onset, and high gain.
The proof of these hypotheses is not part of this file. -/
theorem project_iff_gap
    (ends : ∀ m r : ℝ, 1 < m → 0 < r → r ≤ 1/2 →
      (r ≤ 1/10000001 ∨ 1/8 ≤ r) → Reduced m r)
    (near : ∀ m r : ℝ, 1 < m → 0 < r → r ≤ 1/2 →
      m-1 ≤ max (1/10000) (r*(1-r)/(5+32*r*(1-r))) → Reduced m r)
    (high : ∀ m r : ℝ, 1 < m → 0 < r → r ≤ 1/2 →
      7*(1-r) ≤ m → Reduced m r) :
    (type_of% @Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.statement) ↔
    (∀ m r : ℝ, 1/10000001 < r → r < 1/8 →
      max (1/10000) (r*(1-r)/(5+32*r*(1-r))) < m-1 → m < 7*(1-r) → Reduced m r) := by
  rw [project_iff_ordered]
  constructor
  · intro h m r hl hu hn _
    exact h m r (by linarith [(le_max_left _ _).trans_lt hn]) (by linarith) (by linarith)
  intro h m r hm hr hr'
  by_cases he : r ≤ 1/10000001 ∨ 1/8 ≤ r
  · exact ends m r hm hr hr' he
  by_cases hn : m-1 ≤ max (1/10000) (r*(1-r)/(5+32*r*(1-r)))
  · exact near m r hm hr hr' hn
  by_cases hh : 7*(1-r) ≤ m
  · exact high m r hm hr hr' hh
  exact h m r (lt_of_not_ge (fun e => he (Or.inl e))) (lt_of_not_ge (fun e => he (Or.inr e)))
    (lt_of_not_ge hn) (lt_of_not_ge hh)

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle
