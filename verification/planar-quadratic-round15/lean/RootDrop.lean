import SliceBase
import Drop14
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A monotone quantity from the vertical flux

For P = x' and Q = y' take the primitive of P in y and subtract a
primitive in x of Q(x,0) plus the reference flux. Along the solution
the derivative becomes P times the difference between the actual
and reference fluxes. Only continuity of the reference is required.
-/

namespace Chemical.Nests
open FourCycles
variable {F : FourCycles.Field}

theorem flux_drop (L : Loop F) (g : ℝ → ℝ) (hg : Continuous g)
    (hneg : ∀ t, F.X.eval (L.z t) ≠ 0 →
      F.X.eval (L.z t)*(flux F (L.z t).1 (L.z t).2 - g (L.z t).1) < 0) : False := by
  let R := fun s : ℝ => g s + F.Y.xx*s^2 + F.Y.x*s + F.Y.c
  have hR : Continuous R := by unfold R; fun_prop
  let J := fun z : Plane => (F.X.xx*z.1^2 + F.X.x*z.1 + F.X.c)*z.2 +
    (F.X.xy*z.1 + F.X.y)*z.2^2/2 + F.X.yy*z.2^3/3
  apply no_drop L (fun z => J z - ∫ s in (0:ℝ)..z.1, R s)
  intro t
  refine ⟨_,?_,?_,hneg t⟩
  · have hx : HasDerivAt (fun s => (L.z s).1) (F.X.eval (L.z t)) t := (L.ode t).fst
    have hy : HasDerivAt (fun s => (L.z s).2) (F.Y.eval (L.z t)) t := (L.ode t).snd
    have ha := ((((hx.pow 2).const_mul F.X.xx).add (hx.const_mul F.X.x)).add_const F.X.c).mul hy
    have hb := ((((hx.const_mul F.X.xy).add_const F.X.y).mul (hy.pow 2))).div_const 2
    have hc := ((hy.pow 3).const_mul F.X.yy).div_const 3
    have hu := (hR.integral_hasStrictDerivAt 0 (L.z t).1).hasDerivAt.comp t hx
    refine ((((ha.add hb).add hc).sub hu)).congr_deriv ?_
    dsimp [R,flux,Poly.eval]
    ring
  · by_cases hz : F.X.eval (L.z t) = 0
    · rw [hz,zero_mul]
    exact (hneg t hz).le

theorem root_drop (L : Loop F)
    (hneg : ∀ t, F.X.eval (L.z t) ≠ 0 →
      F.X.eval (L.z t) * (flux F (L.z t).1 (L.z t).2 -
        flux F (L.z t).1 (rootY F (L.z t).1)) < 0) : False := by
  apply flux_drop L (fun s => flux F s (rootY F s)) _ hneg
  unfold flux rootY
  fun_prop

#print axioms Chemical.Nests.root_drop
end Chemical.Nests
