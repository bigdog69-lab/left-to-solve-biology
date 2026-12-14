import Turns14

/-!
# A negative section under the positive horizontal velocities

At the leftmost point of the orbit, P vanishes with positive y-slope.
Some point directly beneath therefore has P < 0. Scaling it outwards
along its ray preserves strict negativity. No arc with P > 0 can lie
below this ray, since it would have to end at a zero with negative slope.
-/

namespace Chemical.Nests
open FourCycles Chemical.Three Set
variable {F : FourCycles.Field} {p q : Plane}

private theorem under_turn {z : Plane} {w : ℝ}
    (hz : F.X.eval z = 0) (hy : 0 < F.X.dy z) (hc : 0 ≤ F.X.yy)
    (hw : F.X.eval (z.1,w) < 0) : w < z.2 := by
  by_contra! hn
  have hh := mul_nonneg hy.le (sub_nonneg.mpr hn)
  unfold Poly.dy at hh
  simp only [Poly.eval] at hz hw
  linarith only [hw,hz,hh,mul_nonneg hc (sq_nonneg (w-z.2))]

private theorem below_at_turn {z : Plane} (hz : F.X.eval z = 0)
    (hy : 0 < F.X.dy z) (hp : 0 < z.2) :
    ∃ w : ℝ, 0 < w ∧ F.X.eval (z.1,w) < 0 := by
  by_contra! hn
  have hm : IsLocalMin (fun w => F.X.eval (z.1,w)) z.2 := by
    filter_upwards [Ioi_mem_nhds hp] with w hw
    exact hz.trans_le (hn w hw)
  have hd : HasDerivAt (fun w => F.X.eval (z.1,w)) (F.X.dy z) z.2 := by
    have h := hasDerivAt_id' z.2
    refine ((((((h.const_mul (F.X.xy*z.1)).const_add (F.X.xx*z.1^2)).add
      ((h.pow 2).const_mul F.X.yy)).add_const (F.X.x*z.1)).add
      (h.const_mul F.X.y)).add_const F.X.c).congr_deriv ?_
    simp [Poly.dy]
    ring
  exact hy.ne' (hm.hasDerivAt_eq_zero hd)

private theorem scale_negative (h : Ordered F p q) (hx : 0 ≤ F.X.x)
    {x y a : ℝ} (hp : 0 < x) (hy : 0 < y) (ha : 1 ≤ a)
    (hn : F.X.eval (x,y) < 0) : F.X.eval (a*x,a*y) < 0 := by
  have h₁ := le_trans zero_le_one ha
  have h₂ := mul_nonneg h₁ (sub_nonneg.mpr ha)
  have h₃ := add_nonneg (mul_nonneg hx hp.le) (mul_nonneg h.signs.y hy.le)
  have h₄ := mul_neg_of_pos_of_neg (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one ha)) hn
  simp only [Poly.eval] at h₄ ⊢
  linarith only [h₄,mul_nonneg h₂ h₃,mul_nonneg h.signs.Y
    (mul_nonneg (sub_nonneg.mpr ha) (add_nonneg h₁ zero_le_one))]

theorem Ordered.negative_below (h : Ordered F p q) (L : Loop F)
    (hs : Surrounds (range L.z) p) (hp : ∀ t, Pos (L.z t)) (hx : 0 ≤ F.X.x)
    (t : ℝ) (ht : 0 < F.X.eval (L.z t)) :
    ∃ w : ℝ, 0 < w ∧ w < (L.z t).2 ∧ F.X.eval ((L.z t).1,w) ≤ 0 := by
  obtain ⟨u,hu⟩ := Frame.Loop_min L _ continuous_fst
  have hmin : IsLocalMin (fun v => (L.z v).1) u := Filter.Eventually.of_forall hu
  have hu₀ : F.X.eval (L.z u) = 0 := hmin.hasDerivAt_eq_zero (L.ode u).fst
  obtain ⟨b,hb,hn⟩ := below_at_turn hu₀ (h.turn L hs u hu₀) (hp u).2
  let w := fun s => (L.z s).1 / (L.z u).1 * b
  have hw (s : ℝ) : F.X.eval ((L.z s).1,w s) < 0 := by
    have ha := (one_le_div (hp u).1).mpr (hu s)
    have h' := scale_negative h hx (hp u).1 hb ha hn
    rw [div_mul_cancel₀ _ (hp u).1.ne'] at h'
    exact h'
  refine ⟨w t,mul_pos (div_pos (hp t).1 (hp u).1) hb,?_,(hw t).le⟩
  by_contra! hh
  let f := fun v => min (F.X.eval (L.z v)) (w v - (L.z v).2)
  have hc : Continuous f := by
    have hL := L.continuous
    unfold f w Poly.eval
    fun_prop
  have hu' : f u ≤ 0 := (min_le_left _ _).trans hu₀.le
  have ht' : 0 ≤ f t := le_min ht.le (sub_nonneg.mpr hh)
  obtain ⟨s,he⟩ := intermediate_value_univ u t hc ⟨hu',ht'⟩
  change min (F.X.eval (L.z s)) (w s - (L.z s).2) = 0 at he
  have hl := le_min_iff.mp he.ge
  rcases le_total (F.X.eval (L.z s)) (w s - (L.z s).2) with h' | h'
  · rw [min_eq_left h'] at he
    exact (under_turn he (h.turn L hs s he) h.signs.yy (hw s)).not_ge (sub_nonneg.mp hl.2)
  rw [min_eq_right h'] at he
  have hh' := hw s
  rw [sub_eq_zero.mp he] at hh'
  exact hh'.not_ge hl.1

#print axioms Chemical.Nests.Ordered.negative_below
end Chemical.Nests
