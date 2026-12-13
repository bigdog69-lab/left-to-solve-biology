import Fast

/-!
U3. Contact inequalities for the quadratic lower barrier on the way
from w = 1/20 to w = 1 in fast time.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain

/-- The auxiliary polynomial is nondecreasing as long as velocity r is
above the barrier. Split according to the sign of the final factor. -/
theorem step1 {e j r : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/121)
    (hj : 0 ≤ j) (hj' : j ≤ 95/100)
    (hr : 95/100*j-274/1000*j^2 ≤ r) :
    0 ≤ r*(r-(95/100*j-274/1000*j^2)) + e*(95/100-j)*(5/100+j-r/(95/100)) := by
  have hr0 : 0 ≤ r := by
    linarith only [hr,hj,mul_le_mul_of_nonneg_right hj' hj]
  have hd : 0 ≤ e*(95/100-j) := mul_nonneg he (sub_nonneg.mpr hj')
  by_cases h : 0 ≤ 5/100+j-r/(95/100)
  · exact add_nonneg (mul_nonneg hr0 (sub_nonneg.mpr hr)) (mul_nonneg hd h)
  have high : e ≤ r-(95/100*j-274/1000*j^2) := by
    linarith only [h,he',sq_nonneg j]
  linarith only [mul_le_mul_of_nonneg_left high hr0,
    mul_nonneg hd (show 0 ≤ 5/100+j by positivity),
    mul_nonneg (mul_nonneg he hj) hr0]

/-- A first contact with the barrier forces a strictly larger derivative. -/
theorem step2 {d e j r u : ℝ} (hd : d ≤ 2/11) (he : e ≤ 1/121)
    (hj : 0 ≤ j) (hr : r = 95/100*j-274/1000*j^2)
    (hu : 0 < u-(95/100-j)*r-e*(5/100)-d*(95/100*j-j^2/2)
      -(95/100*j^2/2-274/1000*j^3/3)-e*(j-j^2/(2*(95/100)))) :
    0 < u-d*r-e*(5/100+j)-(95/100-2*(274/1000)*j)*r := by
  rw [hr] at hu ⊢
  norm_num at hu ⊢
  linarith only [hu, sq_nonneg j, pow_nonneg hj 3,
    mul_le_mul_of_nonneg_right hd (sq_nonneg j),
    mul_le_mul_of_nonneg_right he (sq_nonneg j)]

#print axioms step1
#print axioms step2

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
