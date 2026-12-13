import Phase

/-! S1. The slope barrier for both ordered filter rates, including equality.
The forced linear equation for the residual gives a uniform lower bound. -/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Widen.Orbit
open Function Bridge

private theorem ordered_periodic_max {w d : ℝ → ℝ} {T : ℝ} (ht : 0 < T)
    (per : Periodic w T) (der : ∀ t, HasDerivAt w (d t) t) :
    ∃ u, d u = 0 ∧ ∀ t, w t ≤ w u := by
  obtain ⟨_, u, _, hu, h⟩ := Phase.extrema per ht der
  exact ⟨u,hu,fun t => (h t).2⟩

private def ordered_L (o : Orbit) (b t : ℝ) := b + o.q t
private def ordered_z (o : Orbit) (b m t : ℝ) := b * (m - o.v t) - o.a t
private def ordered_S (o : Orbit) (b m t : ℝ) := o.ordered_z b m t - o.U t - o.ordered_L b t ^ 2 / 2

private theorem lower_S (o : Orbit) {m b : ℝ} (hb' : b ≤ 1/2) (hp : o.p = b*(1-b))
    (hq : ∀ t, -b < o.q t)
    (htan : ∀ t, o.q t * o.a t - o.U t * o.v t =
      -o.a t - o.p * o.v t - o.x t + o.p * m) (t : ℝ) :
    -(1/216 : ℝ) ≤ o.ordered_S b m t := by
  let F := fun t => o.ordered_L b t ^ 2 * (o.ordered_L b t + (1 - 3*b)/2)
  have per : Periodic (fun t => -o.ordered_S b m t) o.T := by
    intro u
    simp only [ordered_S, ordered_L, ordered_z, o.perq u, o.perv u, o.pera u, o.perU u]
  have der (u : ℝ) : HasDerivAt (fun t => -o.ordered_S b m t)
      (-(F u - (1-b)*o.ordered_S b m u)) u := by
    have da := (o.ha u).congr_deriv (htan u)
    have dz := (((o.hv u).const_sub m).const_mul b).sub da
    have dL := (o.hq u).const_add b
    apply (((dz.sub (o.hU u)).sub ((dL.pow 2).div_const 2)).neg).congr_deriv
    simp only [ordered_S, ordered_z, F, ordered_L, hp]
    ring
  obtain ⟨u, hu, hmax⟩ := ordered_periodic_max o.posT per der
  have lp : 0 < o.ordered_L b u := by unfold ordered_L; linarith only [hq u]
  have fp : -(1/432 : ℝ) ≤ F u := by
    unfold F
    linarith only [mul_nonneg (sq_nonneg (o.ordered_L b u - 1/6)) (by linarith only [lp] : 0 ≤ o.ordered_L b u + 1/12),
      mul_nonneg (sq_nonneg (o.ordered_L b u)) (sub_nonneg.mpr hb')]
  have bound : -(1/216 : ℝ) ≤ o.ordered_S b m u := by
    by_contra! hn
    linarith only [hu, fp, hb', mul_lt_mul_of_pos_left hn (by linarith only [hb'] : 0 < 1-b)]
  linarith only [bound, hmax t]

private theorem positive_residual (o : Orbit) {m b : ℝ} (hb' : b ≤ 1/2) (hp : o.p = b*(1-b))
    (hU : ∀ t, 0 < o.U t) (hq : ∀ t, -b < o.q t)
    (htan : Motion o m) (t : ℝ) : 0 < o.ordered_z b m t - o.U t := by
  let f := fun t => o.ordered_z b m t - o.U t
  have per : Periodic f o.T := by
    intro u
    simp only [f, ordered_z, o.perv u, o.pera u, o.perU u]
  have der (u : ℝ) : HasDerivAt f ((b + o.q u)*o.U u - (1-b)*f u) u := by
    have da := (o.ha u).congr_deriv (htan u)
    have dz := (((o.hv u).const_sub m).const_mul b).sub da
    apply (dz.sub (o.hU u)).congr_deriv
    simp only [f, ordered_z, hp]
    ring
  obtain ⟨u, _, hu, _, hmin⟩ := Phase.extrema per o.posT der
  suffices 0 < f u from this.trans_le (hmin t).1
  apply pos_of_mul_pos_right _ (show 0 ≤ 1-b by linarith only [hb'])
  rw [← sub_eq_zero.mp hu]
  exact mul_pos (by linarith only [hq u]) (hU u)

private theorem ordered_peak_ratio {x U dx dU : ℝ → ℝ} {T : ℝ} (ht : 0 < T)
    (px : Periodic x T) (pU : Periodic U T)
    (hx : ∀ t, HasDerivAt x (dx t) t) (hU : ∀ t, HasDerivAt U (dU t) t)
    (pos : ∀ t, 0 < U t) :
    ∃ u, dx u * U u - x u * dU u = 0 ∧ ∀ t, x t / U t ≤ x u / U u := by
  have per : Periodic (fun t => x t / U t) T := by
    intro u
    simp only [px u, pU u]
  have der (u : ℝ) : HasDerivAt (fun t => x t / U t)
      ((dx u * U u - x u * dU u) / U u ^ 2) u := (hx u).div (hU u) (pos u).ne'
  obtain ⟨u, hu, hmax⟩ := ordered_periodic_max ht per der
  exact ⟨u, (div_eq_zero_iff.mp hu).resolve_right (pow_ne_zero _ (pos u).ne'), hmax⟩

theorem upper_ratio (o : Orbit) {m b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2) (hp : o.p = b*(1-b))
    (hU : ∀ t, 0 < o.U t) (hq : ∀ t, -b < o.q t)
    (htan : ∀ t, o.q t * o.a t - o.U t * o.v t =
      -o.a t - o.p * o.v t - o.x t + o.p * m) (t : ℝ) :
    o.x t / o.U t < m + 1 - b + 1/8 := by
  obtain ⟨u, hu, hmax⟩ := ordered_peak_ratio o.posT o.perx o.perU o.hx o.hU hU
  have hx : o.x u = (o.v u + (1 + o.q u))*o.U u := by
    apply mul_left_cancel₀ (o.posx u).ne'
    linarith only [hu]
  have hy : b * o.ordered_L b u * (m - o.v u) =
      (1 + o.q u) * (o.ordered_z b m u - o.U u) := by
    have hh := htan u
    rw [hp] at hh
    unfold ordered_L ordered_z
    linarith only [hh, hx]
  have l : 0 < o.ordered_L b u := by unfold ordered_L; linarith only [hq u]
  have hv : o.ordered_L b u - 1/8 < m - o.v u := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hb l).le
    rw [hy]
    have he : 1/2 + o.ordered_L b u ≤ 1 + o.q u := by unfold ordered_L; linarith only [hb']
    rcases lt_or_ge (o.ordered_L b u) (1/8) with hs | hs
    · exact (mul_neg_of_pos_of_neg (mul_pos hb l) (sub_neg.mpr hs)).trans
        (mul_pos (by linarith only [he,l]) (o.positive_residual hb' hp hU hq htan u))
    have low : o.ordered_L b u ^ 2/2 - 1/216 ≤ o.ordered_z b m u - o.U u := by
      have aux := o.lower_S hb' hp hq htan u
      unfold ordered_S at aux
      linarith only [aux]
    have pos : 0 ≤ o.ordered_L b u ^ 2/2 - 1/216 := by
      nlinarith only [hs, sq_nonneg (o.ordered_L b u - 1/8)]
    calc
      _ ≤ (1/2)*o.ordered_L b u * (o.ordered_L b u - 1/8) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' l.le) (sub_nonneg.mpr hs)
      _ < (1/2+o.ordered_L b u)*(o.ordered_L b u ^ 2/2 - 1/216) := by
        linarith only [mul_nonneg l.le (sq_nonneg (o.ordered_L b u - 1/4)), hs]
      _ ≤ _ := mul_le_mul he low pos (by linarith only [l, he])
  apply lt_of_le_of_lt (hmax t)
  rw [hx, mul_div_cancel_right₀ _ (hU u).ne']
  unfold ordered_L at hv
  linarith only [hv]

theorem ordered_barrier (o : Orbit) {m b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2) (hp : o.p = b*(1-b))
    (hU : ∀ t, 0 < o.U t) (hq : ∀ t, -b < o.q t)
    (htan : ∀ t, o.q t * o.a t - o.U t * o.v t =
      -o.a t - o.p * o.v t - o.x t + o.p * m) (t : ℝ) :
    o.dq t < (b+o.q t)*(m+1/8-(b+o.q t)) := by
  have hl (u : ℝ) : 0 < o.ordered_L b u := by unfold ordered_L; linarith only [hq u]
  have pl : Periodic (o.ordered_L b) o.T := by intro u; unfold ordered_L; rw [o.perq u]
  have dl (u : ℝ) : HasDerivAt (o.ordered_L b) (o.dq u) u := (o.hq u).const_add b
  obtain ⟨u, hu, hmax⟩ := ordered_peak_ratio o.posT o.perU pl o.hU dl hl
  have ha : o.U u / o.ordered_L b u + b = o.x u / o.U u := by
    rw [div_add' _ _ _ (hl u).ne', div_eq_div_iff (hl u).ne' (hU u).ne']
    unfold ordered_L dq at *
    rw [hp] at hu
    linarith only [hu]
  have hh := o.upper_ratio hb hb' hp hU hq htan u
  have ub : o.U t / o.ordered_L b t < m + 1 - 2*b + 1/8 := by linarith only [hh, ha, hmax t]
  have hu' := (div_lt_iff₀ (hl t)).mp ub
  unfold ordered_L at hu'
  unfold dq
  rw [hp]
  linarith only [hu']

#print axioms ordered_barrier

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Widen.Orbit
