import Fast
import BarrierAlgebra

/-!
The final rising barrier of U3. Work directly in fast time. The
polynomial correction has nonnegative derivative up to a putative
first contact, where it forces the derivative to point strictly up.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
open Real Set Filter Topology

private theorem stay_above {f d : ℝ → ℝ} {p : ℝ}
    (df : ∀ x, HasDerivAt f (d x) x) (pos : 0 < f p)
    (up : ∀ t ∈ Icc p 0, f t = 0 → (∀ s ∈ Icc p t, 0 ≤ f s) → 0 < d t) :
    ∀ t ∈ Icc p 0, 0 < f t := by
  intro y hy
  by_contra! bad
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have hc := (isCompact_Icc (a := p) (b := (0:ℝ))).inter_right
    (isClosed_le cf (continuous_const (y := (0:ℝ))))
  obtain ⟨t,⟨ht,ht'⟩,hm⟩ := hc.exists_isMinOn ⟨y,hy,bad⟩ continuous_id.continuousOn
  have first (s : ℝ) (hs : s ∈ Ico p t) : 0 < f s := by
    by_contra! neg
    exact hs.2.not_ge (isMinOn_iff.mp hm s ⟨⟨hs.1,hs.2.le.trans ht.2⟩,neg⟩)
  have zero : f t = 0 := by
    apply le_antisymm ht'
    by_contra! lt
    obtain ⟨s,hs,eq⟩ := intermediate_value_Ico' ht.1 cf.continuousOn
      (show (0:ℝ) ∈ Ioc (f t) (f p) from ⟨lt,pos.le⟩)
    exact (first s hs).ne' eq
  have pre (s : ℝ) (hs : s ∈ Icc p t) : 0 ≤ f s := by
    rcases hs.2.eq_or_lt with h|h
    · exact (congrArg f h |>.trans zero).ge
    exact (first s ⟨hs.1,h⟩).le
  have hpt : p < t := ht.1.lt_of_ne fun h => pos.ne' ((congrArg f h).trans zero)
  have hd := up t ht zero pre
  obtain ⟨x,hx,hs⟩ := (((df t).tendsto_slope_zero_left.eventually (lt_mem_nhds hd)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT (sub_neg.mpr hpt)))).exists
  have hpos := first (t+x) ⟨by linarith only [hs.1],add_lt_of_neg_right _ hs.2⟩
  simp only [smul_eq_mul,zero,sub_zero] at hx
  exact hx.not_ge (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hs.2.le) hpos.le)

/-- The bound at the level 1/20 follows from a nonnegative residual
at the minimum and strict increase along the intervening arc. -/
private theorem enter {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w) (hh : 0 < h) (ha : h ≤ a) (hal : a ≤ 1/11)
    {l p : ℝ} (hp : p ∈ Ioo l 0) (hlr : v l-h*w l = 0)
    (hr : ∀ t ∈ Ioo l 0, 0 < v t-h*w t)
    (low : ∀ t ∈ Icc l p, w t ≤ 5/100) :
    0 < u p-(1-w p)*(v p-h*w p)-a*h*w p := by
  let r := fun t => v t-h*w t
  let X := fun t => u t-(1-w t)*r t-a*h*w t
  let DX := fun t => r t^2+((a+h)*(1-w t)-a*h)*r t+a*h*w t*(1-w t)
  have dr (t : ℝ) : HasDerivAt r (u t-(a+h)*r t-a*h*w t) t := by
    apply ((z.dv t).sub ((z.dw t).const_mul h)).congr_deriv
    unfold r
    ring
  have hrl : r l = 0 := hlr
  have base : 0 ≤ X l := by
    have hd : 0 ≤ u l-(a+h)*r l-a*h*w l := by
      by_contra! lt
      obtain ⟨x,hx,hs⟩ := (((dr l).tendsto_slope_zero_right.eventually (gt_mem_nhds lt)).and
        (eventually_mem_set.mpr (Ioo_mem_nhdsGT (sub_pos.mpr (hp.1.trans hp.2))))).exists
      have hpos : 0 < r (l+x) := hr _ ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
      simp only [smul_eq_mul,hrl,sub_zero] at hx
      exact hx.not_ge (mul_nonneg (inv_nonneg.mpr hs.1.le) hpos.le)
    dsimp only [X]
    rw [hrl] at hd ⊢
    linarith only [hd]
  have dX (t : ℝ) : HasDerivAt X (DX t) t := by
    apply (((z.du t).sub (((z.dw t).const_sub 1).mul (dr t))).sub
      ((z.dw t).const_mul (a*h))).congr_deriv
    unfold DX r
    ring
  have st : StrictMonoOn X (Icc l p) := by
    have cx := continuous_iff_continuousAt.mpr fun t => (dX t).continuousAt
    apply strictMonoOn_of_deriv_pos (convex_Icc l p) cx.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(dX t).deriv]
    have cl := low t (Ioo_subset_Icc_self ht)
    have pw := (z.pos t).2.2
    have pa := hh.trans_le ha
    have pr : 0 < r t := hr _ ⟨ht.1,ht.2.trans hp.2⟩
    have pw' : 0 < 1-w t := by linarith only [cl]
    have hs : 0 < (a+h)*(1-w t)-a*h := by
      linarith only [mul_le_mul_of_nonneg_right cl (add_pos pa hh).le,
        mul_le_mul_of_nonneg_right hal hh.le,pa,hh]
    exact add_pos (add_pos (pow_pos pr 2) (mul_pos hs pr)) (by positivity)
  exact base.trans_lt (st ⟨le_rfl,hp.1.le⟩ ⟨hp.1.le,le_rfl⟩ hp.1)

/-- Upper-end rising arc. Neither a lower bound on the speed nor
a lower bound on the input at the trough is assumed here. -/
theorem barrier_of_rise {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w) (hh : 0 < h) (ha : h ≤ a) (hal : a ≤ 1/11)
    {l : ℝ} (hl : l ≤ 0) (hlw : w l < 5/100) (hlr : v l-h*w l = 0)
    (hr : ∀ t ∈ Ioo l 0, 0 < v t-h*w t) :
    ∀ t ∈ Icc l 0, 5/100 ≤ w t →
      95/100*(w t-5/100)-274/1000*(w t-5/100)^2 ≤ v t-h*w t := by
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (z.dw t).continuousAt
  have monoW : StrictMonoOn w (Icc l 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l 0) cw.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(z.dw t).deriv]
    exact hr t ht
  obtain ⟨p,hp,hwp⟩ := intermediate_value_Ioo hl cw.continuousOn
    (show (5:ℝ)/100 ∈ Ioo (w l) (w 0) from ⟨hlw,by rw [z.w0]; norm_num⟩)
  have hp' := Ioo_subset_Icc_self hp
  have small (t : ℝ) (ht : t ∈ Icc l p) : w t ≤ 5/100 :=
    (monoW.monotoneOn ⟨ht.1,ht.2.trans hp'.2⟩ hp' ht.2).trans_eq hwp
  have hbase := z.enter hh ha hal hp hlr hr small
  let r := fun t => v t-h*w t
  let J := fun t => w t-5/100
  let W := fun t => 95/100*J t-274/1000*J t^2
  let f := fun t => r t-W t
  let F := fun t => u t-(95/100-J t)*r t-a*h*(5/100)
    -(a+h)*(95/100*J t-J t^2/2)-(95/100*J t^2/2-274/1000*J t^3/3)
    -a*h*(J t-J t^2/(2*(95/100)))
  let D := fun t => r t*(r t-W t)+a*h*(95/100-J t)*(5/100+J t-r t/(95/100))
  have dr (t : ℝ) : HasDerivAt r (u t-(a+h)*r t-a*h*w t) t := by
    apply ((z.dv t).sub ((z.dw t).const_mul h)).congr_deriv
    unfold r
    ring
  have dJ (t : ℝ) : HasDerivAt J (r t) t := (z.dw t).sub_const (5/100)
  have df (t : ℝ) : HasDerivAt f
      (u t-(a+h)*r t-a*h*(5/100+J t)-(95/100-2*(274/1000)*J t)*r t) t := by
    apply ((dr t).sub (((dJ t).const_mul (95/100)).sub
      (((dJ t).pow 2).const_mul (274/1000)))).congr_deriv
    unfold J
    ring
  have dF (t : ℝ) : HasDerivAt F (D t) t := by
    have Q := ((dJ t).pow 2)
    have d₁ := ((z.du t).sub (((dJ t).const_sub (95/100)).mul (dr t))).sub_const (a*h*(5/100))
    have d₂ := (((dJ t).const_mul (95/100)).sub (Q.div_const 2)).const_mul (a+h)
    have d₃ := ((Q.const_mul (95/100)).div_const 2).sub
      ((((dJ t).pow 3).const_mul (274/1000)).div_const 3)
    have d₄ := ((dJ t).sub (Q.div_const (2*(95/100)))).const_mul (a*h)
    apply (((d₁.sub d₂).sub d₃).sub d₄).congr_deriv
    unfold D W J
    ring
  have start : 0 < F p := by
    dsimp only [F,J,r]
    rw [hwp] at hbase ⊢
    linarith only [hbase]
  have pos : 0 < f p := by
    dsimp only [f,W,J,r]
    have x := hr p hp
    rw [hwp] at x ⊢
    linarith only [x]
  have he : a*h ≤ 1/121 := by
    have h' := mul_le_mul hal (ha.trans hal) hh.le (by norm_num)
    linarith only [h']
  have bounds (t : ℝ) (ht : t ∈ Icc p 0) : 0 ≤ J t ∧ J t ≤ 95/100 := by
    have ht' : t ∈ Icc l 0 := ⟨hp'.1.trans ht.1,ht.2⟩
    have low := monoW.monotoneOn hp' ht' ht.1
    have high := monoW.monotoneOn ht' ⟨hl,le_rfl⟩ ht.2
    unfold J
    constructor
    · linarith only [hwp,low]
    linarith only [z.w0,high]
  have keep : ∀ t ∈ Icc p 0, 0 < f t := by
    apply stay_above df pos
    intro t ht ht0 prev
    have hm : MonotoneOn F (Icc p t) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p t)
        (fun s _ => (dF s).continuousAt.continuousWithinAt) (fun s _ => (dF s).hasDerivWithinAt)
      intro s hs
      have hy : s ∈ Icc p t := interior_subset hs
      obtain ⟨lo,hi⟩ := bounds s ⟨hy.1,hy.2.trans ht.2⟩
      exact step1 (mul_nonneg (hh.trans_le ha).le hh.le) he lo hi (sub_nonneg.mp (prev s hy))
    have low := start.trans_le (hm ⟨le_rfl,ht.1⟩ ⟨ht.1,le_rfl⟩ ht.1)
    exact step2 (by linarith only [ha,hal]) he (bounds t ht).1 (sub_eq_zero.mp ht0) low
  intro t ht hwt
  have lo : p ≤ t := by
    by_contra! neg
    exact (monoW ht hp' neg).not_ge (hwp.le.trans hwt)
  exact sub_nonneg.mp (keep t ⟨lo,ht.2⟩).le

theorem barrier {a h T : ℝ} {u v w : Path} (z : FastCycle a h T u v w) (hh : 0 < h) (ha : h ≤ a) (hal : a ≤ 1/11)
    {l : ℝ} (hl : l ≤ 0) (hlw : w l < 5/100) (hlr : v l-h*w l = 0)
    (hr : ∀ t ∈ Ioo l 0, 0 < v t-h*w t) (_force : a*h*w l < u l) :
    ∀ t ∈ Icc l 0, 5/100 ≤ w t →
      95/100*(w t-5/100)-274/1000*(w t-5/100)^2 ≤ v t-h*w t :=
  z.barrier_of_rise hh ha hal hl hlw hlr hr

#print axioms barrier_of_rise
#print axioms barrier
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain.FastCycle
