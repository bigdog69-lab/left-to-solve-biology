import Clockwise14
import OrderedBase
import FourCycles.Curvature
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Centroid identities from polynomial line integrals

The period integral of R(z) times the normal velocity in direction v
is the signed area times the derivative of R in direction v at the
area centroid. We prove it for every quadratic R by differentiating a
cubic primitive along the loop. No area integration theorem is needed.
-/
namespace Chemical.Nests.Moments
open FourCycles Set intervalIntegral
noncomputable section
variable {F : FourCycles.Field}

def avg (L : Loop F) (p : Plane) (t : ℝ) : Plane :=
  ((p.1 + 2*(L.z t).1)/3,(p.2+2*(L.z t).2)/3)

def weight (L : Loop F) (p : Plane) (t : ℝ) : ℝ :=
  wedge (L.z t-p) (F.eval (L.z t))/2

def area (L : Loop F) (p : Plane) : ℝ := ∫ t in (0:ℝ)..L.T, weight L p t

def center (L : Loop F) (p : Plane) : Plane :=
  ((∫ t in (0:ℝ)..L.T, weight L p t * (avg L p t).1) / area L p,
   (∫ t in (0:ℝ)..L.T, weight L p t * (avg L p t).2) / area L p)

def normal (F : FourCycles.Field) (v z : Plane) := wedge v (F.eval z)

theorem wt_cont (L : Loop F) (p : Plane) : Continuous (weight L p) := by
  unfold weight wedge Field.eval Poly.eval
  have := L.continuous
  fun_prop

theorem moment (L : Loop F) (p : Plane) (ha : area L p ≠ 0) (A B C : ℝ) :
    (∫ t in (0:ℝ)..L.T, weight L p t * (A*(avg L p t).1 + B*(avg L p t).2 + C)) =
    area L p * (A*(center L p).1 + B*(center L p).2 + C) := by
  have hc := wt_cont L p
  have hd : Continuous (avg L p) := by have := L.continuous; unfold avg; fun_prop
  have hx := hc.mul hd.fst
  have hy := hc.mul hd.snd
  calc
    _ = ∫ t in (0:ℝ)..L.T, A * (weight L p t * (avg L p t).1) +
        B * (weight L p t * (avg L p t).2) + C * weight L p t :=
      integral_congr fun t _ => by ring
    _ = _ := by
      erw [integral_add (((hx.const_mul A).add (hy.const_mul B)).intervalIntegrable _ _)
        ((hc.const_mul C).intervalIntegrable _ _),
        integral_add ((hx.const_mul A).intervalIntegrable _ _) ((hy.const_mul B).intervalIntegrable _ _),
        integral_const_mul,integral_const_mul,integral_const_mul]
      simp only [center,area,Pi.mul_apply] at ha ⊢
      field_simp

private def primitive (R : Poly) (p v z : Plane) : ℝ :=
  (R.eval z / 3 + 2 * R.eval p / 3 + R.tangent p (z-p) / 6) * wedge v (z-p)

private theorem derivative (L : Loop F) (p v : Plane) (R : Poly) (t : ℝ) :
    HasDerivAt (fun s => primitive R p v (L.z s))
      (R.eval (L.z t)*normal F v (L.z t) - weight L p t*R.tangent (avg L p t) v) t := by
  have hx0 : HasDerivAt (fun s => (L.z s).1) (F.eval (L.z t)).1 t := (L.ode t).fst
  have hy0 : HasDerivAt (fun s => (L.z s).2) (F.eval (L.z t)).2 t := (L.ode t).snd
  have hx := hx0.sub_const p.1
  have hy := hy0.sub_const p.2
  have hp := ((hx.const_mul (R.dx p)).add (hy.const_mul (R.dy p))).div_const 6
  have hw := (hy.const_mul v.1).sub (hx.const_mul v.2)
  have h := ((((R.loop_deriv L t).div_const 3).add_const (2*R.eval p/3)).add hp).mul hw
  refine h.congr_deriv ?_
  simp only [normal,avg,weight,Poly.tangent,Poly.dx,Poly.dy,Poly.eval,wedge,Prod.fst_sub,
    Prod.snd_sub,Pi.add_apply,Pi.sub_apply]
  ring

theorem green (L : Loop F) (p v : Plane) (ha : area L p ≠ 0) (R : Poly) :
    (∫ t in (0:ℝ)..L.T, R.eval (L.z t)*normal F v (L.z t)) =
      area L p * R.tangent (center L p) v := by
  have hz := L.continuous
  have hA : Continuous (fun t => R.eval (L.z t)*normal F v (L.z t)) := by
    unfold normal wedge Field.eval Poly.eval
    fun_prop
  have hB : Continuous (fun t => weight L p t*R.tangent (avg L p t) v) := by
    have h := wt_cont L p
    unfold Poly.tangent avg Poly.dx Poly.dy
    fun_prop
  have hde := integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := L.T)
    (fun t _ => derivative L p v R t) ((hA.sub hB).intervalIntegrable _ _)
  have h0 := L.per 0
  rw [zero_add] at h0
  rw [h0,sub_self,integral_sub (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)] at hde
  have H (z : Plane) : R.tangent z v =
      (2*R.xx*v.1+R.xy*v.2)*z.1 + (R.xy*v.1+2*R.yy*v.2)*z.2 + (R.x*v.1+R.y*v.2) := by
    unfold Poly.tangent Poly.dx Poly.dy
    ring
  rw [sub_eq_zero.mp hde]
  simp only [H]
  exact moment L p ha _ _ _

end
end Chemical.Nests.Moments
