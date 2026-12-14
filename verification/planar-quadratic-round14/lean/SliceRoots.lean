import SliceBase

/-!
# Upper root of a quadratic slice

At a positive vertical slice meeting a nonpositive level of the horizontal
velocity, the discriminant is nonnegative. To the right of this level in
the height coordinate, the sign of the velocity is the sign of the
displacement from the upper root.
-/

namespace Chemical.Nests
open FourCycles

theorem slice_roots (F : FourCycles.Field) (h : Slice F) {x y : ℝ}
    (hx : 0 < x) (_hy : 0 < y) (hp : F.X.eval (x,y) ≠ 0)
    (hw : ∃ w : ℝ, 0 < w ∧ w ≤ y ∧ F.X.eval (x,w) ≤ 0) :
    0 ≤ (F.X.xy*x + F.X.y)^2 - 4*F.X.yy*(F.X.xx*x^2 + F.X.x*x + F.X.c) ∧
    0 < -F.X.xy*x-F.X.y ∧ F.X.eval (x,rootY F x) = 0 ∧
    (0 < F.X.eval (x,y) ∧ rootY F x < y ∨ F.X.eval (x,y) < 0 ∧ y < rootY F x) := by
  obtain ⟨w, hw, hwy, hz⟩ := hw
  let a := F.X.xx*x^2 + F.X.x*x + F.X.c
  let b := F.X.xy*x + F.X.y
  let c := F.X.yy
  let D := b^2 - 4*c*a
  have hc : 0 < c := h.c
  have ha : 0 < a :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos h.a (sq_pos_of_pos hx))
      (mul_nonneg h.d hx.le)) h.f
  have he (z : ℝ) : F.X.eval (x,z) = a + b*z + c*z^2 := by
    simp only [Poly.eval, a, b, c]
    ring
  have hb : b < 0 := by
    by_contra! hh
    linarith only [he w, hz, ha, mul_nonneg hh hw.le, mul_nonneg hc.le (sq_nonneg w)]
  have ht : 0 < 2*c := mul_pos two_pos hc
  have hf : 0 < 4*c := mul_pos (by norm_num) hc
  have hid (z : ℝ) : (2*c*z+b)^2 - D = 4*c*F.X.eval (x,z) := by
    rw [he]
    unfold D
    ring
  have hl : (2*c*w+b)^2 ≤ D := by
    linarith only [hid w, mul_nonpos_of_nonneg_of_nonpos hf.le hz]
  have hd := le_trans (sq_nonneg _) hl
  have hb' : 0 < -F.X.xy*x-F.X.y := by unfold b at hb; linarith only [hb]
  have hr : 2*c*rootY F x+b = Real.sqrt D := by
    change 2*c*((-b + Real.sqrt D)/(2*c))+b = _
    rw [mul_div_cancel₀ _ ht.ne']
    ring
  have hr0 : F.X.eval (x,rootY F x) = 0 := by
    have hi := hid (rootY F x)
    rw [hr, Real.sq_sqrt hd, sub_self] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hf.ne'
  refine ⟨hd, hb', hr0, ?_⟩
  rcases lt_or_gt_of_ne hp with hn | hn
  · right
    refine ⟨hn, lt_of_mul_lt_mul_left ?_ ht.le⟩
    have hsq : (2*c*y+b)^2 < (Real.sqrt D)^2 := by
      rw [Real.sq_sqrt hd]
      linarith only [hid y, mul_neg_of_pos_of_neg hf hn]
    by_contra! hh
    have hj : Real.sqrt D ≤ 2*c*y+b := by linarith only [hr, hh]
    exact hsq.not_ge (pow_le_pow_left₀ (Real.sqrt_nonneg D) hj 2)
  · left
    refine ⟨hn, lt_of_mul_lt_mul_left ?_ ht.le⟩
    have hs : -(2*c*w+b) ≤ Real.sqrt D := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg D)
      rw [neg_sq, Real.sq_sqrt hd]
      exact hl
    have hs' : 0 ≤ Real.sqrt D + (2*c*y+b) := by
      linarith only [hs, mul_le_mul_of_nonneg_left hwy ht.le]
    by_contra! hh
    have hj : 0 ≤ Real.sqrt D - (2*c*y+b) := by linarith only [hr, hh]
    linarith only [mul_nonneg hs' hj, Real.sq_sqrt hd, hid y, mul_pos hf hn]

#print axioms slice_roots
end Chemical.Nests
