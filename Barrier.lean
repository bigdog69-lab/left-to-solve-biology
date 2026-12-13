import Widen
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Order.Compact

/-!
An upper bound on the derivative of the Perron slope.  The orbital
tangent equation, positivity and periodic data are explicit hypotheses.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Widen.Orbit

open Function

private theorem periodic_max {w d : ℝ → ℝ} {T : ℝ} (ht : 0 < T)
    (per : Periodic w T) (der : ∀ t, HasDerivAt w (d t) t) :
    ∃ u, d u = 0 ∧ ∀ t, w t ≤ w u := by
  have cont : Continuous w := continuous_iff_continuousAt.mpr fun t => (der t).continuousAt
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_add_of_nonneg_right ht.le : (0:ℝ) ≤ 0+T)) cont.continuousOn
  have maxi : ∀ t, w t ≤ w s := by
    intro t
    have him : w t ∈ w '' Set.Icc 0 (0+T) := by
      rw [per.image_Icc ht]
      exact Set.mem_range_self t
    obtain ⟨u, hu, he⟩ := him
    exact he ▸ (isMaxOn_iff.mp hs u hu)
  have localmax : IsLocalMax w s := Filter.Eventually.of_forall maxi
  exact ⟨s, localmax.hasDerivAt_eq_zero (der s), maxi⟩

private def L (o : Orbit) (b t : ℝ) := b + o.q t
private def z (o : Orbit) (b m t : ℝ) := b * (m - o.v t) - o.a t
private def S (o : Orbit) (b m t : ℝ) := o.z b m t - o.U t - o.L b t ^ 2 / 2

private theorem positive_S (o : Orbit) {m b : ℝ} (hb' : b ≤ 1/8) (hp : o.p = b*(1-b))
    (hq : ∀ t, -b < o.q t)
    (htan : ∀ t, o.q t * o.a t - o.U t * o.v t =
      -o.a t - o.p * o.v t - o.x t + o.p * m) (t : ℝ) :
    0 < o.S b m t := by
  let F := fun t => o.L b t ^ 2 * (o.L b t + (1 - 3*b)/2)
  have per : Periodic (fun t => -o.S b m t) o.T := by
    intro u
    simp only [S, L, z, o.perq u, o.perv u, o.pera u, o.perU u]
  have der (u : ℝ) : HasDerivAt (fun t => -o.S b m t)
      (-(F u - (1-b)*o.S b m u)) u := by
    have da := (o.ha u).congr_deriv (htan u)
    have dz := (((o.hv u).const_sub m).const_mul b).sub da
    have dL := (o.hq u).const_add b
    apply (((dz.sub (o.hU u)).sub ((dL.pow 2).div_const 2)).neg).congr_deriv
    simp only [S, z, F, L, hp]
    ring
  obtain ⟨u, hu, hmax⟩ := periodic_max o.posT per der
  have lp : 0 < o.L b u := by unfold L; linarith only [hq u]
  have fp : 0 < F u := mul_pos (pow_pos lp 2) (by linarith only [lp, hb'])
  have pos : 0 < o.S b m u := by
    by_contra! hn
    linarith only [hu, fp, mul_nonpos_of_nonneg_of_nonpos
      (by linarith only [hb'] : 0 ≤ 1-b) hn]
  linarith only [pos, hmax t]

private theorem peak_ratio {x U dx dU : ℝ → ℝ} {T : ℝ} (ht : 0 < T)
    (px : Periodic x T) (pU : Periodic U T)
    (hx : ∀ t, HasDerivAt x (dx t) t) (hU : ∀ t, HasDerivAt U (dU t) t)
    (pos : ∀ t, 0 < U t) :
    ∃ u, dx u * U u - x u * dU u = 0 ∧ ∀ t, x t / U t ≤ x u / U u := by
  have per : Periodic (fun t => x t / U t) T := by
    intro u
    simp only [px u, pU u]
  have der (u : ℝ) : HasDerivAt (fun t => x t / U t)
      ((dx u * U u - x u * dU u) / U u ^ 2) u := (hx u).div (hU u) (pos u).ne'
  obtain ⟨u, hu, hmax⟩ := periodic_max ht per der
  exact ⟨u, (div_eq_zero_iff.mp hu).resolve_right (pow_ne_zero _ (pos u).ne'), hmax⟩

private theorem ratio_x (o : Orbit) {m b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8) (hp : o.p = b*(1-b))
    (hU : ∀ t, 0 < o.U t) (hq : ∀ t, -b < o.q t)
    (htan : ∀ t, o.q t * o.a t - o.U t * o.v t =
      -o.a t - o.p * o.v t - o.x t + o.p * m) (t : ℝ) :
    o.x t / o.U t < m + 1 - b := by
  obtain ⟨u, hu, hmax⟩ := peak_ratio o.posT o.perx o.perU o.hx o.hU hU
  have hx : o.x u = (o.v u + (1 + o.q u))*o.U u := by
    apply mul_left_cancel₀ (o.posx u).ne'
    linarith only [hu]
  have hy : b * o.L b u * (m - o.v u) =
      (1 + o.q u) * (o.z b m u - o.U u) := by
    have hh := htan u
    rw [hp] at hh
    unfold L z
    linarith only [hh, hx]
  have l : 0 < o.L b u := by unfold L; linarith only [hq u]
  have hq' : 2*b < 1 + o.q u := by linarith only [hq u, hb']
  have hs : o.L b u ^ 2 / 2 < o.z b m u - o.U u :=
    sub_pos.mp (o.positive_S hb' hp hq htan u)
  have hv : o.L b u < m - o.v u := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hb l).le
    rw [hy]
    linarith only [mul_lt_mul_of_pos_right hq' (show 0 < o.L b u ^ 2 / 2 by positivity),
      mul_lt_mul_of_pos_left hs (show 0 < 1 + o.q u by linarith only [hq', hb])]
  apply lt_of_le_of_lt (hmax t)
  rw [hx, mul_div_cancel_right₀ _ (hU u).ne']
  unfold L at hv
  linarith only [hv]

/-- The growth bound on q in L9, stated for the remaining interval b ≤ 1/8. -/
theorem barrier (o : Orbit) {m b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8) (hp : o.p = b*(1-b))
    (hU : ∀ t, 0 < o.U t) (hq : ∀ t, -b < o.q t)
    (htan : ∀ t, o.q t * o.a t - o.U t * o.v t =
      -o.a t - o.p * o.v t - o.x t + o.p * m) (t : ℝ) :
    o.dq t < (b+o.q t)*(m-b-o.q t) := by
  have hl (u : ℝ) : 0 < o.L b u := by unfold L; linarith only [hq u]
  have pl : Periodic (o.L b) o.T := by intro u; unfold L; rw [o.perq u]
  have dl (u : ℝ) : HasDerivAt (o.L b) (o.dq u) u := (o.hq u).const_add b
  obtain ⟨u, hu, hmax⟩ := peak_ratio o.posT o.perU pl o.hU dl hl
  have ha : o.U u / o.L b u + b = o.x u / o.U u := by
    rw [div_add' _ _ _ (hl u).ne', div_eq_div_iff (hl u).ne' (hU u).ne']
    unfold L dq at *
    rw [hp] at hu
    linarith only [hu]
  have hh := o.ratio_x hb hb' hp hU hq htan u
  have ub : o.U t / o.L b t < m + 1 - 2*b := by linarith only [hh, ha, hmax t]
  have hu' := (div_lt_iff₀ (hl t)).mp ub
  unfold L at hu'
  unfold dq
  rw [hp]
  linarith only [hu']

#print axioms barrier

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Widen.Orbit
