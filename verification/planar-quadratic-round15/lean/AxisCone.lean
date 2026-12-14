import Pencil

/-!
# The cone obstruction at the coordinate axes

Use the chord and transverse directions as a basis. The two coordinate
axes in this basis have nonpositive mixed coordinates. If the chord
and transverse directions both belong to the closed positive cone up
to sign, the image directions forced by the two axis conditions are
incompatible with a positively oriented homogeneous field.
-/
namespace Chemical
open FourCycles
noncomputable section
namespace Pencil

/-- Homogeneous part in the basis of two conjugate directions. -/
theorem quad_linear (F : Field) (d v : Plane) (r s : ℝ) :
    F.quad.eval (r • d + s • v) =
      r^2 • F.quad.eval d + (r*s) • J F.quad d v + s^2 • F.quad.eval v := by
  ext <;> simp [J, Poly.tangent, Field.quad, Field.eval, Poly.quad,
    Poly.dx, Poly.dy, Poly.eval] <;> ring

theorem cone_expansion (F : Field) (d v z : Plane) {c : ℝ}
    (hvq : F.quad.eval v = c • F.quad.eval d) :
    (wedge d v)^2 • F.quad.eval z =
      ((wedge z v)^2 + c * (wedge d z)^2) • F.quad.eval d +
        (wedge z v * wedge d z) • J F.quad d v := by
  have he : wedge z v • d + wedge d z • v = wedge d v • z := by
    ext <;> simp [wedge] <;> ring
  have h := quad_linear F d v (wedge z v) (wedge d z)
  rw [he,hvq] at h
  have hom : F.quad.eval (wedge d v • z) = (wedge d v)^2 • F.quad.eval z := by
    ext <;> simp [Field.quad, Field.eval, Poly.quad, Poly.eval] <;> ring
  rw [hom] at h
  rw [h]
  ext <;> simp <;> ring

/-- A linear combination with nonpositive second coefficient lies
clockwise from the first basis vector. -/
theorem clock {g m : Plane} (hm : 0 < wedge g m)
    (r s : ℝ) (hs : s ≤ 0) :
    wedge g (r • g + s • m) ≤ 0 := by
  rw [cross_lin,show wedge g g = 0 by simp [wedge]; ring,mul_zero,zero_add]
  exact mul_nonpos_of_nonpos_of_nonneg hs hm.le

theorem order_axes {g A B : Plane}
    (gx : 0 < g.1) (gy : g.2 < 0) (ay : 0 ≤ A.2) (bx : 0 ≤ B.1)
    (hA : wedge g A ≤ 0) (hB : wedge g B ≤ 0) : 0 ≤ wedge A B := by
  have ax : A.1 ≤ 0 := by
    by_contra! ha
    exact hA.not_gt (sub_pos.mpr ((mul_neg_of_neg_of_pos gy ha).trans_le
      (mul_nonneg gx.le ay)))
  apply nonneg_of_mul_nonneg_right _ gx
  unfold wedge at *
  linarith only [mul_nonpos_of_nonneg_of_nonpos bx hA, mul_nonneg_of_nonpos_of_nonpos ax hB]

theorem orientation (d v g m : Plane) (c : ℝ) :
    wedge ((v.2^2 + c * d.2^2) • g + (-(v.2*d.2)) • m)
          ((v.1^2 + c * d.1^2) • g + (-(v.1*d.1)) • m) =
      -(wedge d v * (v.1*v.2 - c*(d.1*d.2)) * wedge g m) := by
  simp [wedge]
  ring

theorem unmix {a b c : ℝ} (h : 0 < a*c) (h' : 0 ≤ a*b) : 0 ≤ c*b := by
  have he : (a*c)*(a*b) = a^2*(c*b) := by ring
  have han := left_ne_zero_of_mul h.ne'
  exact nonneg_of_mul_nonneg_right (he ▸ mul_nonneg h.le h') (sq_pos_of_ne_zero han)

end Pencil
open Pencil

theorem axisCone {F : Field} (definite : F.positiveDefinite)
    (hx : 0 ≤ F.X.yy) (hy : 0 ≤ F.Y.xx) (d v : Plane)
    (hdv : 0 < wedge d v) {c : ℝ} (hc : c < 0)
    (hvq : F.quad.eval v = c • F.quad.eval d)
    (hd : 0 ≤ d.1*d.2) (hv : 0 ≤ v.1*v.2)
    (hgx : 0 < (F.quad.eval d).1) (hgy : (F.quad.eval d).2 < 0)
    (hor : 0 < wedge d v * (d.1*v.2)) : False := by
  have hdir : 0 < d.1*v.2 := pos_of_mul_pos_right hor hdv.le
  have d₁ := left_ne_zero_of_mul hdir.ne'
  have dn : d ≠ 0 := fun h => d₁ (congrArg Prod.fst h)
  have d₂ : d.2 ≠ 0 := by
    intro hz
    simp [Field.quad,Field.eval, Poly.eval, Poly.quad,hz] at hgy
    exact hgy.not_ge (mul_nonneg hy (sq_nonneg _))
  have hd' := lt_of_le_of_ne hd (mul_ne_zero d₁ d₂).symm
  let g := F.quad.eval d
  let m := J F.quad d v
  have hm : 0 < wedge g m := by
    have he := cross_mix F d v
    exact pos_of_mul_pos_right (he.symm ▸ mul_pos (definite d dn) hdv) (by norm_num)
  have h₂ := unmix hdir hd
  have h₁ := unmix (show 0 < v.2*d.1 by rwa [mul_comm])
    (show 0 ≤ v.2*v.1 by rwa [mul_comm])
  have ex := cone_expansion F d v (1,0) hvq
  have ey := cone_expansion F d v (0,1) hvq
  simp only [wedge, one_mul, mul_one, zero_mul, mul_zero, zero_sub, sub_zero,
    neg_sq, neg_mul, mul_neg] at ex ey
  let A := (v.2^2 + c*d.2^2) • g + (-(v.2*d.2)) • m
  let B := (v.1^2 + c*d.1^2) • g + (-(v.1*d.1)) • m
  have hA : (wedge d v)^2 • F.quad.eval (1,0) = A := ex
  have hB : (wedge d v)^2 • F.quad.eval (0,1) = B := ey
  have hAy : 0 ≤ A.2 := by
    rw [← hA, Prod.smul_snd, smul_eq_mul]
    exact mul_nonneg (sq_nonneg _) (by simpa [Field.quad, Field.eval, Poly.quad, Poly.eval] using hy)
  have hBx : 0 ≤ B.1 := by
    rw [← hB, Prod.smul_fst, smul_eq_mul]
    exact mul_nonneg (sq_nonneg _) (by simpa [Field.quad, Field.eval, Poly.quad, Poly.eval] using hx)
  have hAB := order_axes hgx hgy hAy hBx
    (clock hm _ _ (neg_nonpos.mpr h₂))
    (clock hm _ _ (neg_nonpos.mpr (show 0 ≤ v.1*d.1 by rwa [mul_comm])))
  unfold A B at hAB
  rw [orientation] at hAB
  have hp := sub_pos.mpr ((mul_neg_of_neg_of_pos hc hd').trans_le hv)
  exact hAB.not_gt (neg_lt_zero.mpr (mul_pos (mul_pos hdv hp) hm))

theorem axisConeSwap {F : Field} (definite : F.positiveDefinite)
    (hx : 0 ≤ F.X.yy) (hy : 0 ≤ F.Y.xx) (d v : Plane)
    (hdv : 0 < wedge d v) {c : ℝ} (hc : c < 0)
    (hvq : F.quad.eval v = c • F.quad.eval d)
    (hd : 0 ≤ d.1*d.2) (hv : 0 ≤ v.1*v.2)
    (hgx : (F.quad.eval d).1 < 0) (hgy : 0 < (F.quad.eval d).2)
    (hor : wedge d v * (d.2*v.1) < 0) : False := by
  have he : wedge v (-d) = wedge d v := by simp [wedge]; ring
  have hc' : c⁻¹ < 0 := by simpa using (one_div_neg.mpr hc)
  have hq' : F.quad.eval (-d) = c⁻¹ • F.quad.eval v := by
    rw [hvq,inv_smul_smul₀ hc.ne]
    ext <;> simp [Field.eval,Field.quad,Poly.eval,Poly.quad]
  refine axisCone definite hx hy v (-d) (he.symm ▸ hdv) hc' hq' hv
    (by simpa using hd) ?_ ?_ ?_
  · rw [hvq, Prod.smul_fst, smul_eq_mul]
    exact mul_pos_of_neg_of_neg hc hgx
  · rw [hvq, Prod.smul_snd, smul_eq_mul]
    exact mul_neg_of_neg_of_pos hc hgy
  · rw [he]
    simp only [Prod.snd_neg]
    linarith only [hor]

end
end Chemical
