import Fast
import Phase

/-! U4. Integrate the filter identity from a minimum. Use a translate
ending before the crest, so the first three units after it are counted
only once. The full-period mass does not depend on the starting time. -/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
open Set Function Filter MeasureTheory

theorem portion {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w) {s r : ℝ} (hs : s ≤ r) (hr : r ≤ s+T) :
    (∫ t in s..r, u t) ≤ h*T*a := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (z.du t).continuousAt
  rw [← z.area s]
  exact intervalIntegral.integral_mono_interval le_rfl hs hr
    (Eventually.of_forall fun t => (z.pos t).1.le) (cu.intervalIntegrable _ _)

theorem total {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w) (hh : 0 < h) (hha : h ≤ a) (low : ∃ t, w t ≤ 5/100)
    (after : ∀ t ∈ Icc (0:ℝ) 3, 1 ≤ w t)
    (post : 111/100 < v 0 - h + ∫ t in (0:ℝ)..3, u t) :
    111/100 + 95/100*(h+a) ≤ h*T*a := by
  have ha := hh.trans_le hha
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (z.du t).continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (z.dw t).continuousAt
  obtain ⟨x,_,_,_,lev⟩ := Phase.extrema z.pw z.posT z.dw
  obtain ⟨s,hs,e⟩ := z.pw.exists_mem_Ioc z.posT x (3-T)
  have minw : IsLocalMin w s := Eventually.of_forall fun t => e.symm.trans_le (lev t).1
  have zero : v s - h*w s = 0 := minw.hasDerivAt_eq_zero (z.dw s)
  obtain ⟨t,ht⟩ := low
  have small : w s ≤ 5/100 := e.symm.trans_le ((lev t).1.trans ht)
  have left : s ≤ 0 := by
    by_contra! h
    linarith only [small,after s ⟨h.le,by linarith only [hs.2]⟩]
  have big := z.portion (s := s) (r := 3) (by linarith only [left]) (by linarith only [hs.1])
  rw [← intervalIntegral.integral_add_adjacent_intervals (cu.intervalIntegrable s 0)
    (cu.intervalIntegrable 0 3)] at big
  let f := fun t => u t - a*h*w t
  have cf : Continuous f := cu.sub (continuous_const.mul cw)
  have der (t : ℝ) : HasDerivAt (fun t => v t + a*w t) (f t) t := by
    apply ((z.dv t).add ((z.dw t).const_mul a)).congr_deriv
    unfold f
    ring
  have bound := intervalIntegral.integral_mono_on (μ := volume) left (cf.intervalIntegrable s 0)
    (cu.intervalIntegrable s 0) fun t _ =>
      sub_le_self _ (mul_nonneg (mul_pos ha hh).le (z.pos t).2.2.le)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    (cf.intervalIntegrable _ _),z.w0] at bound
  linarith only [post,big,bound,zero,mul_le_mul_of_nonneg_left small (add_pos ha hh).le]

#print axioms total
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
