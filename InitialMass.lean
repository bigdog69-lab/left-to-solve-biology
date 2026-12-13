import PostMass
import Height
import Gap

/-!
One-step depth estimate, initial mass and the conservation law through
the gap. Times are in the fast scaling. -/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
open Real Set MeasureTheory High

private theorem line0 : 913/1000 ≤ exp (-(431/4800)) := by
  have h : 2483/1000 ≤ exp (4369/4800) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 7)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  rw [show -(431/4800:ℝ) = 4369/4800-1 by norm_num, exp_sub, le_div_iff₀ (exp_pos _)]
  linarith only [h,exp_one_lt_d9]

private theorem line1 : 494/1000 ≤ exp (-(5623/8000)) := by
  have h : 1344/1000 ≤ exp (2377/8000) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 5)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  rw [show -(5623/8000:ℝ) = 2377/8000-1 by norm_num, exp_sub, le_div_iff₀ (exp_pos _)]
  linarith only [h,exp_one_lt_d9]

private theorem line2 : 118/1000 ≤ exp (-(51203/24000)) := by
  have h : 2375/1000 ≤ exp (20797/24000) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 7)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  rw [show -(51203/24000:ℝ) = 20797/24000 - (3:ℕ)*(1:ℝ) by norm_num,
    exp_sub, exp_nat_mul, le_div_iff₀ (by positivity)]
  linarith only [h,pow_le_pow_left₀ (exp_nonneg 1) exp_one_lt_d9.le 3]

private theorem initial_tangent {u : ℝ → ℝ} {r C : ℝ}
    (hu : Continuous u) (hr : 483/1000 ≤ r) (hr' : r ≤ 1)
    (hc : 223/1000 ≤ C) (hc' : C ≤ 12/10)
    (low : ∀ t ∈ Icc (0:ℝ) 3, C*exp (-(r*t^2/2+C*t^3/6)) ≤ u t) :
    823/1000 < r + ∫ t in (0:ℝ)..3, u t := by
  have hc0 : 0 ≤ C := by linarith only [hc]
  have p0 := post_piece (s := 0) hu hc0 (by norm_num) (by norm_num) (by norm_num) line0 low
  have p1 := post_piece (s := 1) hu hc0 (by norm_num) (by norm_num) (by norm_num) line1 low
  have p2 := post_piece (s := 2) hu hc0 (by norm_num) (by norm_num) (by norm_num) line2 low
  rw [zero_add] at p0
  rw [show (1:ℝ)+1=2 by norm_num] at p1
  rw [show (2:ℝ)+1=3 by norm_num] at p2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hu.intervalIntegrable 0 2) (hu.intervalIntegrable 2 3),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hu.intervalIntegrable 0 1) (hu.intervalIntegrable 1 2)]
  unfold post_prim at p0 p1 p2
  linarith only [p0,p1,p2,hr,hc,
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hr'),
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hc')]

theorem initial_mass {a h T s : ℝ} {u v w : Path} (z : FastCycle a h T u v w) (hh : 0 < h) (ha : h ≤ a) (hal : a ≤ 1/11) (hs : 3 ≤ s)
    (hr : 483/1000 ≤ v 0 - h) (hc : 223/1000 ≤ u 0)
    (after : ∀ t ∈ Icc (0:ℝ) 3, 1 ≤ w t) :
    u 0 ≤ 12/10 ∧ 10 ≤ 1+(v 0+(∫ x in (0:ℝ)..s, u x))/a := by
  have pa := hh.trans_le ha
  have uv := filter_bound z.posT pa z.pu z.pv z.du z.dv
    (fun t => mul_le_of_le_one_left (z.pos t).1.le (sub_le_self 1 (z.pos t).2.2.le))
  have vw := filter_bound z.posT hh z.pv z.pw z.dv z.dw
    (fun t => by linarith only [uv t]) 0
  rw [z.w0,mul_one] at vw
  have hr' : v 0-h ≤ 1 := by linarith only [vw]
  have hv : v 0 ≤ 12/11 := by linarith only [vw,ha,hal]
  have hc' : u 0 ≤ 12/10 := by
    linarith only [uv 0,hv,mul_le_mul_of_nonneg_right hal (z.pos 0).2.1.le]
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (z.du x).continuousAt
  have low := initial_tangent cu hr hr' hc hc' (post_lower z hh ha after)
  refine ⟨hc',?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cu.intervalIntegrable 0 3) (cu.intervalIntegrable 3 s),← sub_le_iff_le_add',
    le_div_iff₀ pa]
  linarith only [hal,hh,low,intervalIntegral.integral_nonneg (μ := volume)
    (f := u) hs (fun x _ => (z.pos x).1.le)]

#print axioms initial_mass

/-- Total initial mass equals the final filter state plus the amount
lost through the slow filter. -/
theorem initial_balance {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w) (pa : 0 < a) (s : ℝ) :
    w s + v s/a + h*(∫ x in (0:ℝ)..s, w x) =
      1+(v 0+(∫ x in (0:ℝ)..s, u x))/a := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (z.du x).continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x => (z.dw x).continuousAt
  have der (t : ℝ) : HasDerivAt (fun t => w t+v t/a) (u t/a - h*w t) t := by
    apply ((z.dw t).add ((z.dv t).div_const a)).congr_deriv
    field_simp
    ring
  have c : Continuous (fun t => h*w t) := continuous_const.mul cw
  have cf : Continuous (fun t => u t/a - h*w t) := (cu.div_const a).sub c
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => der t) (cf.intervalIntegrable 0 s)
  rw [intervalIntegral.integral_sub ((cu.div_const a).intervalIntegrable 0 s)
    (c.intervalIntegrable 0 s),intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul,z.w0] at eq
  rw [add_div]
  linarith only [eq]

theorem final_balance {a h T s t : ℝ} {u v w : Path} (z : FastCycle a h T u v w) {M : ℝ} (g : Gap a h s t u v w)
    (ht : t = (M-9/10)/h) (hh : 0 < h)
    (eq : w s + v s/a + h*(∫ x in (0:ℝ)..s, w x) = M) :
    864/1000 ≤ h*((∫ x in (0:ℝ)..s, w x - 1) + ∫ x in s..t, g.W x - 1) := by
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x => (z.dw x).continuousAt
  have cW : Continuous g.W := continuous_iff_continuousAt.mpr fun x => (g.dW x).continuousAt
  have c : Continuous (fun x => -h*g.W x) := continuous_const.mul cW
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => g.dN x) (c.intervalIntegrable s t)
  rw [intervalIntegral.integral_const_mul,g.n0] at d
  rw [intervalIntegral.integral_sub (cw.intervalIntegrable 0 s) intervalIntegrable_const,
    intervalIntegral.integral_sub (cW.intervalIntegrable s t) intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul]
  linarith only [d,g.right,eq,(eq_div_iff hh.ne').mp ht]

#print axioms initial_balance
#print axioms final_balance

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
