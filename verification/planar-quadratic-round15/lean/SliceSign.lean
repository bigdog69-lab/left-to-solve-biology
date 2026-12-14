import SliceRoots

/-!
# The sign of the vertical flux difference

For a polynomial with positive leading coefficient, a point below the
upper root and above the lower root has negative horizontal velocity.
Comparing the mean divergence from that point to the upper root gives
a strict sign, and the same sign persists above the upper root.
-/

namespace Chemical.Nests
open FourCycles

variable {F : FourCycles.Field}

/-- The discriminant controls the mean horizontal derivative. -/
private theorem slice_mean (h : Slice F) {x s : ℝ} (hx : 0 < x)
    (hd : 0 ≤ (F.X.xy*x + F.X.y)^2 - 4*F.X.yy*(F.X.xx*x^2 + F.X.x*x + F.X.c))
    (hb : 0 < -F.X.xy*x-F.X.y)
    (hs : -F.X.xy*x-F.X.y < F.X.yy*s) :
    (2*F.X.xx + F.Y.xy)*x + F.X.x + F.Y.y + (F.Y.yy + F.X.xy/2)*s < 0 := by
  have hbx : 0 < -F.X.xy*x := mul_pos (neg_pos.mpr h.b) hx
  have hs' : 0 < s := pos_of_mul_pos_right (hb.trans hs) h.c.le
  have hd' : 0 ≤ F.X.yy*(F.X.x*x + 2*F.X.c) :=
    mul_nonneg h.c.le (add_nonneg (mul_nonneg h.d hx.le) (by linarith only [h.f]))
  have hu : 2*F.X.yy*x*(2*F.X.xx*x+F.X.x) < F.X.yy*s*(-F.X.xy*x) := by
    calc
      _ ≤ (-F.X.xy*x-F.X.y)^2 := by linarith only [hd,hd']
      _ ≤ (-F.X.xy*x-F.X.y)*(-F.X.xy*x) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ h.e) hb.le
      _ < _ := mul_lt_mul_of_pos_right hs hbx
  have hc : 0 < F.X.yy*x := mul_pos h.c hx
  have hj : 2*F.X.xx*x+F.X.x + F.X.xy/2*s < 0 := by
    apply (mul_lt_mul_iff_right₀ hc).mp
    linarith only [hu]
  rw [h.eq]
  linarith only [hj, hb, h.k, mul_nonpos_of_nonpos_of_nonneg h.i hs'.le]

private theorem slice_sign_aux (h : Slice F) {x y r : ℝ} (hx : 0 < x)
    (hd : 0 ≤ (F.X.xy*x + F.X.y)^2 - 4*F.X.yy*(F.X.xx*x^2 + F.X.x*x + F.X.c))
    (hb : 0 < -F.X.xy*x-F.X.y)
    (hr : F.X.eval (x,r) = 0)
    (hp : 0 < F.X.eval (x,y) ∧ r < y ∨ F.X.eval (x,y) < 0 ∧ y < r) :
    F.X.eval (x,y)*(flux F x y - flux F x r) < 0 := by
  have hid : F.X.eval (x,y) = (y-r)*(F.X.yy*(y+r) - (-F.X.xy*x-F.X.y)) := by
    simp only [Poly.eval] at hr ⊢
    linear_combination hr
  have hpr : 0 < F.X.eval (x,y)*(y-r) := by
    rcases hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact mul_pos h₁ (sub_pos.mpr h₂)
    · exact mul_pos_of_neg_of_neg h₁ (sub_neg.mpr h₂)
  have hs : -F.X.xy*x-F.X.y < F.X.yy*(y+r) := by
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ (sq_nonneg (y-r))
    rw [hid] at hpr
    linarith only [hpr]
  have hm := slice_mean h hx hd hb hs
  calc
    _ = (F.X.eval (x,y)*(y-r))*
        ((2*F.X.xx+F.Y.xy)*x+F.X.x+F.Y.y+(F.Y.yy+F.X.xy/2)*(y+r)) := by
      unfold flux
      ring
    _ < 0 := mul_neg_of_pos_of_neg hpr hm

/-- A nonpositive value lower on the slice suffices to control the
divergence primitive at any point of nonzero horizontal velocity. -/
theorem Slice.sign (h : Slice F) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hn : F.X.eval (x,y) ≠ 0)
    (hw : ∃ w : ℝ, 0 < w ∧ w ≤ y ∧ F.X.eval (x,w) ≤ 0) :
    F.X.eval (x,y)*(flux F x y - flux F x (rootY F x)) < 0 := by
  obtain ⟨hd,hb,hr,hp⟩ := slice_roots F h hx hy hn hw
  exact slice_sign_aux h hx hd hb hr hp

#print axioms Chemical.Nests.Slice.sign

end Chemical.Nests
