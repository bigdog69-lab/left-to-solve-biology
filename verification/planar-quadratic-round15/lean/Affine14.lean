import Disc14
import Clockwise14
import Drop14
import Mathlib.Tactic.FieldSimp

/-!
# A polynomial obstruction to a clockwise orbit

For P = dx/dt and Q = dy/dt integrate P with respect to y. In the
derivative along the field, replace the remaining y² term by a multiple
of P. The coefficient D of y is affine and negative on the projection.
Subtract two polynomial primitives to leave a negative multiple of P²
and an angular term of strict sign.
-/
namespace Chemical.Nests
open FourCycles Chemical.Three Set
noncomputable section
variable {F : FourCycles.Field} {p : Plane}

private def r (F : FourCycles.Field) := (F.Y.yy + F.X.xy/2)/F.X.yy
private def m (F : FourCycles.Field) := 2*F.X.xx + F.Y.xy - r F*F.X.xy
private def D (F : FourCycles.Field) (x : ℝ) :=
  m F*x + (F.X.x + F.Y.y - r F*F.X.y)

private theorem D_eq (h : Slice F) (x : ℝ) : D F x = discCoeff F x := by
  unfold D m r discCoeff
  have hc := h.c.ne'
  field_simp
  ring

private def primitive (F : FourCycles.Field) (z : Plane) : ℝ :=
  (F.X.xx*z.1^2 + F.X.x*z.1 + F.X.c)*z.2 +
  (F.X.xy*z.1 + F.X.y)*z.2^2/2 + F.X.yy*z.2^3/3

private def correction (F : FourCycles.Field) (p : Plane) (x : ℝ) : ℝ :=
  (F.Y.xx - r F*F.X.xx)*x^3/3 + (F.Y.x - r F*F.X.x + p.2*m F)*x^2/2 +
    (F.Y.c - r F*F.X.c + p.2*(F.X.x + F.Y.y - r F*F.X.y))*x

private def angleTerm (F : FourCycles.Field) (p z : Plane) : ℝ :=
  (D F p.1*(z.1-p.1)/2 + m F*(z.1-p.1)^2/3)*(z.2-p.2)

private def energy (F : FourCycles.Field) (p z : Plane) : ℝ :=
  primitive F z - correction F p z.1 - angleTerm F p z

private theorem derivative (h : Slice F) (L : Loop F) (p : Plane) (t : ℝ) :
    HasDerivAt (fun s => energy F p (L.z s))
      (r F*(F.X.eval (L.z t))^2 -
       (D F p.1 + 2*D F (L.z t).1)/6 * wedge (L.z t-p) (F.eval (L.z t))) t := by
  have hx : HasDerivAt (fun s => (L.z s).1) (F.X.eval (L.z t)) t := (L.ode t).fst
  have hy : HasDerivAt (fun s => (L.z s).2) (F.Y.eval (L.z t)) t := (L.ode t).snd
  have hu := hx.sub_const p.1
  have hv := hy.sub_const p.2
  have hj := ((((((hx.pow 2).const_mul F.X.xx).add
    (hx.const_mul F.X.x)).add_const F.X.c).mul hy).add
    ((((hx.const_mul F.X.xy).add_const F.X.y).mul (hy.pow 2)).div_const 2)).add
      (((hy.pow 3).const_mul F.X.yy).div_const 3)
  have hk := ((((hx.pow 3).const_mul (F.Y.xx - r F*F.X.xx)).div_const 3).add
    (((hx.pow 2).const_mul (F.Y.x - r F*F.X.x + p.2*m F)).div_const 2)).add
    (hx.const_mul (F.Y.c - r F*F.X.c + p.2*(F.X.x + F.Y.y - r F*F.X.y)))
  have ha := (((hu.const_mul (D F p.1)).div_const 2).add
    (((hu.pow 2).const_mul (m F)).div_const 3)).mul hv
  refine ((hj.sub hk).sub ha).congr_deriv ?_
  have hh : r F*F.X.yy = F.Y.yy + F.X.xy/2 := div_mul_cancel₀ _ h.c.ne'
  simp only [wedge, Prod.fst_sub, Prod.snd_sub, Field.eval, D, m, Poly.eval, Pi.add_apply, Pi.pow_apply]
  have aux := congrArg (fun w => F.X.eval (L.z t)*(L.z t).2^2*w) hh
  simp only [Poly.eval] at aux
  linear_combination -aux

theorem affine_exclusion (h : Slice F) (L : Loop F) (hp : p ∈ F.marks)
    (hx : F.Y.dx p < 0) (hs : Surrounds (range L.z) p)
    (he : F.X.eval p = 0) (hp' : Pos p) (hz : ∀ t, Pos (L.z t)) : False := by
  have h0 : D F p.1 < 0 := (D_eq h _).trans_lt (h.disc_zero hp'.1 hp'.2 he)
  have hr : r F < 0 := div_neg_of_neg_of_pos
    (add_neg_of_nonpos_of_neg h.i (div_neg_of_neg_of_pos h.b (by norm_num))) h.c
  apply no_drop L (energy F p)
  intro t
  have ht : D F (L.z t).1 < 0 := (D_eq h _).trans_lt (h.disc_neg L hz t)
  have hd := div_neg_of_neg_of_pos (add_neg h0 (mul_neg_of_pos_of_neg
    (show (0 : ℝ) < 2 by norm_num) ht)) (show (0 : ℝ) < 6 by norm_num)
  have hs' := mul_pos_of_neg_of_neg hd (strict_clockwise L hp hx hs t)
  have hneg := sub_neg.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonpos_of_nonneg hr.le (sq_nonneg (F.X.eval (L.z t)))) hs')
  exact ⟨_, derivative h L p t, hneg.le, fun _ => hneg⟩

#print axioms Chemical.Nests.affine_exclusion
end
end Chemical.Nests
