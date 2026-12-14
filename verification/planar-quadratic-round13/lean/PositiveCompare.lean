import PositiveSOS

/-! Direct comparison of the two slopes in the exceptional case. -/
namespace Chemical.Positive
noncomputable section

private theorem weightedComparison {c y m v : ℝ}
    (hc : 0 < c) (hc' : c < 1) (hy : 0 < y) (hy' : y < 1)
    (hv : 0 < v) (hv' : v < 1) (hm : 0 < m)
    (hD : m*(1-c-2*y*v) = (1-c)*(1-y+c*v)+2*c^2)
    (hL : v*(1-c)*y*m < c*(5+3*c)) :
    v^2*(c+y)^3*(1-y)^2*(y-m) <
      c*y^2*(1-v)^3*(1+c*v)^2*(m+c*v) := by
  have ht : 0 < 1-y := by linarith
  have hz : 0 < 1-v := by linarith
  have hu : 0 < 1-c := by linarith
  by_cases hl : y ≤ m
  · apply lt_of_le_of_lt _ (show 0 < c*y^2*(1-v)^3*(1+c*v)^2*(m+c*v) by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hl)
  have hmy : 0 < y-m := by linarith
  let D := 1-c-2*y*v
  have hd : 0 < D := pos_of_mul_pos_right
    (show 0 < m*(1-c-2*y*v) by rw [hD]; positivity) hm.le
  have hh : 0 < y*D-m*D := by rw [← sub_mul]; positivity
  have hp := exceptionalPolynomial hc.le hc' hy hy' hv hv' D (m*D) rfl hD hh
  let R := y^2*(1-v)^3*(1+c*v)^2*m
  have hr : 0 < R := by unfold R; positivity
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (5+3*c)*D^2 by positivity)
  calc
    _ = v * ((5+3*c)*v*(c+y)^3*(1-y)^2*D*(y*D-m*D)) := by ring
    _ ≤ v * ((1-c)*y^3*(1-v)^3*(1+c*v)^2*(m*D)^2) :=
      mul_le_mul_of_nonneg_left hp hv.le
    _ = (v*(1-c)*y*m)*(R*D^2) := by unfold R; ring
    _ < (c*(5+3*c))*(R*D^2) := mul_lt_mul_of_pos_right hL (by positivity)
    _ = (5+3*c)*D^2 * (c*y^2*(1-v)^3*(1+c*v)^2*m) := by unfold R; ring
    _ ≤ _ := by gcongr; linarith only [show 0 < c*v by positivity]

/-- The focus condition enters through a single bound on τ/d.
The variables u,v represent 1/a - 1 and 1 - 1/b. -/
theorem exceptionalComparison {c d u v m : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (hr : c*u < 1) (hv' : v < 1) (hτ : 0 < 1-c-d)
    (hfocus : (1-c-d)^2 < 4*(1+c)*d)
    (hm : d*u*v*m = 1-c-d) (hp : d*m = 2*c+d-2*c*d+c*d*(v-u)) :
    v^2*(1+u)^3*(1-c*u)^2*(c*u-m) <
      u^2*(1-v)^3*(1+c*v)^2*(m+c*v) := by
  have hmp : 0 < m := pos_of_mul_pos_right (show 0 < d*u*v*m by rw [hm]; exact hτ)
    (by positivity)
  have hL : v*(1-c)*(c*u)*m < c*(5+3*c) := by
    apply lt_of_mul_lt_mul_left _ hd.le
    have h : (1-c)*(d*u*v*m) < d*(5+3*c) := by
      rw [hm]
      linarith only [hfocus,sq_nonneg d]
    convert mul_lt_mul_of_pos_left h hc using 1 <;> ring
  have hD : m*(1-c-2*(c*u)*v) = (1-c)*(1-c*u+c*v)+2*c^2 := by
    apply mul_left_cancel₀ hd.ne'
    linear_combination (1-c)*hp - (2*c)*hm
  have hb := weightedComparison hc (by linarith) (by positivity : 0 < c*u)
    hr hv hv' hmp hD hL
  apply lt_of_mul_lt_mul_left _ (pow_nonneg hc.le 3)
  convert hb using 1 <;> ring

end
end Chemical.Positive
