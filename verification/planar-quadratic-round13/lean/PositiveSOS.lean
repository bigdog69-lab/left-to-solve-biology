import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
A closed-form certificate for the exceptional comparison in three quadratic reactions.
Here t = 1-y, w = 2y-1 and U = 1-c. The substitution is homogeneous, so it works
also on the faces. No root finding, approximation or computed tables are required.
-/

namespace Chemical.Positive
noncomputable section

set_option maxHeartbeats 3500000 in
private theorem homogeneous (c t w : ℝ) (ht : 0 ≤ t) (hw : 0 ≤ w) :
    4*(5+3*c)*(c*(w+2*t)+(w+t))^3*t^2*w^2 ≤
    27*(w+t)^3*((w+t)^2-t*w)*(t+2*c^2*(w+2*t))^2 := by
  apply sub_nonneg.mp
  have id :
    27*(w+t)^3*((w+t)^2-t*w)*(t+2*c^2*(w+2*t))^2 -
      4*(5+3*c)*(c*(w+2*t)+(w+t))^3*t^2*w^2 =
    36*t*w^4*(c*w-t)^2 + 69*t^2*w^3*(2*c*w-t)^2 +
    168*t^3*w^2*(c*w-t)^2 + 66*t^4*w*(c*w-t)^2 +
    (28*t^2*w^5 + 150*t^3*w^4 + 264*t^4*w^3 + 152*t^5*w^2)*c^2*(c-1)^2 +
    c^4*(432*t^7 + 2160*t^6*w + 4612*t^5*w^2 + 6072*t^4*w^3 +
      5286*t^3*w^4 + 2876*t^2*w^5 + 864*t*w^6 + 108*w^7) +
    c^2*(216*t^7 + 972*t^6*w + 1480*t^5*w^2 + 1278*t^4*w^3 +
      858*t^3*w^4 + 248*t^2*w^5 + 72*t*w^6) +
    27*t^7 + 42*t^6*w + t^5*w^2 + 60*t^4*w^3 + 12*t^3*w^4 + 7*t^2*w^5 := by ring
  rw [id]
  positivity

theorem squareBound {c y : ℝ} (hy : y ≤ 1) (hw : 0 ≤ 2*y-1) :
    4*(5+3*c)*(c+y)^3*(1-y)^2*(2*y-1)^2 ≤
    27*y^3*(y^2-(1-y)*(2*y-1))*((1-y)+2*c^2)^2 := by
  have h := homogeneous c (1-y) (2*y-1) (by linarith) hw
  rw [show 2*y-1+2*(1-y)=1 by ring, show 2*y-1+(1-y)=y by ring, mul_one, mul_one] at h
  exact h

private theorem cubicBound {W Z : ℝ} (hz : 0 ≤ Z) (hm : Z ≤ W) :
    27*Z*(W-Z)^2 ≤ 4*W^3 := by
  have h : 0 ≤ (W-3*Z)^2*(4*W-3*Z) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith only [h]

/-- An arithmetic mean bound followed by the cubic bound. -/
private theorem mixed {v G b D H U : ℝ}
    (hv : 0 ≤ v) (hg : 0 < G) (hb : 0 < b) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (hm : b*D+H ≤ 2*(U*b*(1-v)-G*v)) :
    27*G*v*D*H ≤ 4*U^3*b^2*(1-v)^3 := by
  have hs : 0 ≤ b*D+H := by positivity
  have h0 : G*v ≤ U*b*(1-v) := by linarith only [hm,hs]
  have h1 : b*D*H ≤ (U*b*(1-v)-G*v)^2 := by
    have h := pow_le_pow_left₀ hs hm 2
    linarith only [sq_nonneg (b*D-H),h]
  apply le_of_mul_le_mul_left _ hb
  calc
    b*(27*G*v*D*H) = 27*(G*v)*(b*D*H) := by ring
    _ ≤ 27*(G*v)*(U*b*(1-v)-G*v)^2 := by gcongr
    _ ≤ 4*(U*b*(1-v))^3 := cubicBound (by positivity) h0
    _ = b*(4*U^3*b^2*(1-v)^3) := by ring

/-- Replaces the eight-box sign certificate, with a weaker set of hypotheses.
In particular no upper bound of 1/2 on c or v is required. -/
theorem exceptionalPolynomial {c y v : ℝ}
    (hc : 0 ≤ c) (hc' : c < 1) (hy : 0 < y) (hy' : y < 1) (hv : 0 < v) (hv' : v < 1)
    (D N : ℝ) (defD : D = 1-c-2*y*v) (defN : N = (1-c)*(1-y+c*v)+2*c^2)
    (hh : 0 < y*D-N) :
    (5+3*c)*v*(c+y)^3*(1-y)^2*D*(y*D-N) ≤
      (1-c)*y^3*(1-v)^3*(1+c*v)^2*N^2 := by
  have hu : 0 < 1-c := by linarith
  have ht : 0 < 1-y := by linarith
  have hz : 0 < 1-v := by linarith
  have hN : 0 < N := by rw [defN]; positivity
  have hd : 0 < D := pos_of_mul_pos_right (by linarith only [hh,hN] : 0 < y*D) hy.le
  have hb : 0 < 2*y-1 := by
    apply pos_of_mul_pos_right _ hu.le
    rw [defD, defN] at hh
    linarith only [hh, show 0 ≤ 2*y^2*v+(1-c)*c*v+2*c^2 by positivity]
  let G := y^2-(1-y)*(2*y-1)
  have hg : 0 < G := by
    dsimp [G]
    linarith only [sq_nonneg (2*y-1)]
  have hm : (2*y-1)*D+(y*D-N) ≤ 2*((1-c)*(2*y-1)*(1-v)-G*v) := by
    rw [defD,defN]
    dsimp [G]
    linarith only [show 0 ≤ 2*c*(2*y-1)*v+(1-c)*c*v+2*c^2 by positivity]
  have h1 := mixed hv.le hg hb hd.le hh.le hm
  have h2 := squareBound (c := c) hy'.le hb.le
  have h3 : (1-c)*(1-y+2*c^2) ≤ (1+c*v)*N := by
    calc
      _ ≤ N := by rw [defN]; linarith only [show 0 ≤ (1-c)*c*v+2*c^3 by positivity]
      _ ≤ _ := le_mul_of_one_le_left hN.le (by linarith only [show 0 ≤ c*v by positivity])
  apply le_of_mul_le_mul_left _ (show 0 < 27*G by positivity)
  calc
    _ = ((5+3*c)*(c+y)^3*(1-y)^2) * (27*G*v*D*(y*D-N)) := by ring
    _ ≤ ((5+3*c)*(c+y)^3*(1-y)^2) * (4*(1-c)^3*(2*y-1)^2*(1-v)^3) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((1-c)^3*(1-v)^3)*(4*(5+3*c)*(c+y)^3*(1-y)^2*(2*y-1)^2) := by ring
    _ ≤ ((1-c)^3*(1-v)^3)*(27*y^3*G*(1-y+2*c^2)^2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (27*G*(1-c)*y^3*(1-v)^3)*((1-c)*(1-y+2*c^2))^2 := by ring
    _ ≤ (27*G*(1-c)*y^3*(1-v)^3)*((1+c*v)*N)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 2) (by positivity)
    _ = _ := by ring
end
end Chemical.Positive
