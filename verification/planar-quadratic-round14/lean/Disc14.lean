import SliceBase

/-!
# The affine coefficient in the vertical slice comparison is negative

At a positive root the quadratic discriminant controls the derivative
of the constant term because that term has nonnegative coefficients.
The affine bound then extends from the two vertical tangencies to the
whole horizontal projection of a positive periodic orbit.
-/
namespace Chemical.Nests
open FourCycles Chemical.Three

variable {F : FourCycles.Field}

/-- On the positive nullcline the estimate holds on both branches. -/
theorem Slice.disc_zero (h : Slice F) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : F.X.eval (x,y) = 0) : discCoeff F x < 0 := by
  let B := -F.X.xy*x-F.X.y
  let A := F.X.xx*x^2 + F.X.x*x + F.X.c
  have ha : 0 < A := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos h.a (pow_pos hx 2)) (mul_nonneg h.d hx.le)) h.f
  have hb : A + F.X.yy*y^2 = B*y := by
    simp only [Poly.eval] at hz
    dsimp [A,B]
    linarith only [hz]
  have hp : 0 < B :=
    pos_of_mul_pos_left (hb ▸ add_pos ha (mul_pos h.c (pow_pos hy 2))) hy.le
  have hd : 4*F.X.yy*A ≤ B^2 := by
    linarith only [congrArg (fun z : ℝ => 4*F.X.yy*z) hb, sq_nonneg (2*F.X.yy*y-B)]
  have h₁ : ((2*F.X.xx+F.Y.xy)*x+F.X.x+F.Y.y)*x < 2*A := by
    rw [h.eq]
    have he := mul_pos hp hx
    dsimp [A]
    dsimp [B] at he
    linarith only [he, mul_le_mul_of_nonneg_right h.k hx.le, mul_nonneg h.d hx.le, h.f]
  have h₂ : B^2 ≤ (-F.X.xy-2*F.Y.yy)*B*x := by
    have he : B ≤ (-F.X.xy-2*F.Y.yy)*x := by
      dsimp [B]
      linarith only [h.e, mul_nonpos_of_nonpos_of_nonneg h.i hx.le]
    linarith only [mul_le_mul_of_nonneg_right he hp.le]
  unfold discCoeff
  apply sub_neg.mpr
  apply (lt_div_iff₀ h.c).mpr
  apply lt_of_mul_lt_mul_right _ hx.le
  change _ < (-F.X.xy/2-F.Y.yy)*B*x
  linarith only [mul_lt_mul_of_pos_left h₁ h.c,hd,h₂]

/-- Extend the estimate to the entire interval of horizontal coordinates. -/
theorem Slice.disc_interval (h : Slice F) (L : Loop F) (hp : ∀ t, Pos (L.z t))
    {x : ℝ} {s t : ℝ} (hs : (L.z s).1 ≤ x) (ht : x ≤ (L.z t).1) :
    discCoeff F x < 0 := by
  obtain ⟨l,hl⟩ := Frame.Loop_min L Prod.fst continuous_fst
  obtain ⟨r,hr⟩ := Frame.Loop_max L Prod.fst continuous_fst
  have hmin : IsLocalMin (fun u => (L.z u).1) l := Filter.Eventually.of_forall hl
  have hmax : IsLocalMax (fun u => (L.z u).1) r := Filter.Eventually.of_forall hr
  have h₁ := h.disc_zero (hp l).1 (hp l).2 (hmin.hasDerivAt_eq_zero (L.ode l).fst)
  have h₂ := h.disc_zero (hp r).1 (hp r).2 (hmax.hasDerivAt_eq_zero (L.ode r).fst)
  let m := 2*F.X.xx + F.Y.xy + (-F.X.xy/2-F.Y.yy)*F.X.xy/F.X.yy
  have hdiff (u v : ℝ) : discCoeff F u - discCoeff F v = m*(u-v) := by
    dsimp [discCoeff,m]
    ring
  rcases le_total 0 m with ha | ha
  · have hm := mul_nonneg ha (sub_nonneg.mpr (ht.trans (hr t)))
    linarith only [h₂,hm,hdiff (L.z r).1 x]
  · have hm := mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr ((hl s).trans hs))
    linarith only [h₁,hm,hdiff x (L.z l).1]

theorem Slice.disc_neg (h : Slice F) (L : Loop F) (hp : ∀ t, Pos (L.z t))
    (t : ℝ) : discCoeff F (L.z t).1 < 0 :=
  h.disc_interval L hp (s := t) (t := t) le_rfl le_rfl

#print axioms Chemical.Nests.Slice.disc_neg
end Chemical.Nests
