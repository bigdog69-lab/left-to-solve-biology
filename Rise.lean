import Bridge

/-! Control of the rising arc via a supersolution and a first contact
argument for the determinant. The estimate holds up to m = 11(1-b). -/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Rise
open Widen Bridge Set Filter Function Topology MeasureTheory

private def L (o : Orbit) (b t : ℝ) := b + o.q t
private def M (o : Orbit) (b t : ℝ) := 1 + o.q t - b
private def H (o : Orbit) (b m t : ℝ) := b*(m-o.v t)-o.a t-o.U t

private theorem posL {o : Orbit} {b : ℝ} (hb' : b ≤ 1/2) (hp : o.p = b*(1-b)) (t : ℝ) :
    0 < L o b t := by
  unfold L
  linarith only [slope_lower o (b:=b) (by linarith) hp t]

private theorem posM {o : Orbit} {b : ℝ} (hb' : b ≤ 1/2) (hp : o.p = b*(1-b)) (t : ℝ) :
    0 < M o b t := by
  have h := posL hb' hp t
  unfold L at h
  unfold M
  linarith

private theorem up {o : Orbit} {b : ℝ} (hp : o.p = b*(1-b)) (t : ℝ) :
    o.U t = o.dq t + L o b t * M o b t := by
  unfold Orbit.dq L M
  rw [hp]
  ring

private theorem eqv {o : Orbit} {m b : ℝ} (hp : o.p = b*(1-b)) (motion : Motion o m) (t : ℝ) :
    ((1+o.q t)*L o b t+o.dq t)*o.v t =
    b*m*L o b t + o.x t - (1+o.q t)*o.U t - (1+o.q t)*H o b m t := by
  unfold H L Orbit.dq
  have h := motion t
  rw [hp] at h ⊢
  linear_combination -h

private theorem vstart {o : Orbit} {mid : ℝ} (arcs : Arcs o mid) {t : ℝ} (ht : 0 < t)
    (rise : ∀ r ∈ Ioc 0 t, 0 < o.dq r) : 0 < o.v 0 := by
  apply pos_of_mul_pos_right (o.critical arcs.start)
  by_contra! hn
  obtain ⟨r,hr,hs⟩ := (((o.hdq 0).tendsto_slope_zero_right.eventually
    (gt_mem_nhds hn)).and (eventually_mem_set.mpr (Ioo_mem_nhdsGT ht))).exists
  simp only [smul_eq_mul,zero_add,arcs.start,sub_zero] at hr
  exact (mul_pos (inv_pos.mpr hs.1) (rise r ⟨hs.1, hs.2.le⟩)).not_ge hr.le

private theorem ascending {o : Orbit} {mid : ℝ} (arcs : Arcs o mid) {t : ℝ} (ht : t ∈ Ioc 0 o.T)
    (hw : 0 < o.dq t) : ∀ r ∈ Ioc 0 t, 0 < o.dq r := by
  have ht' : t < o.T := ht.2.lt_of_ne fun e => by
    have per : Periodic o.dq o.T := by
      intro u
      simp only [Orbit.dq,o.perU u,o.perq u]
    rw [e, ← zero_add o.T, per, arcs.start] at hw
    exact (lt_irrefl _ hw)
  have cq : Continuous o.q := continuous_iff_continuousAt.mpr fun u => (o.hq u).continuousAt
  have cw : Continuous o.dq := continuous_iff_continuousAt.mpr fun u => (o.hdq u).continuousAt
  have step (r : ℝ) (hr : r ∈ Ioc 0 t) (hn : o.dq r ≤ 0) : r ≤ mid ∧ mid < t := by
    obtain ⟨u, hu, hz⟩ := intermediate_value_Ico hr.2 cw.continuousOn
      (show (0:ℝ) ∈ Ico (o.dq r) (o.dq t) from ⟨hn,hw⟩)
    have hu' : u = mid := by
      by_contra ne
      exact (arcs.regular u ⟨hr.1.trans_le hu.1,hu.2.trans ht'⟩ ne).1 hz
    exact hu' ▸ hu
  intro r hr
  by_contra! hn
  obtain ⟨hl,hu⟩ := step r hr hn
  have hmono : StrictMonoOn o.q (Icc mid t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cq.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    rw [show deriv o.q y = o.dq y from (o.hq y).deriv]
    by_contra! bad
    exact hy.1.not_ge (step y ⟨(hr.1.trans_le hl).trans hy.1,hy.2.le⟩ bad).1
  exact (arcs.levels t).2.not_gt (hmono ⟨le_rfl,hu.le⟩ ⟨hu.le,le_rfl⟩ hu)

private theorem avoid {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (h0 : f 0 < 0)
    (cf : Continuous f)
    (hn : ∀ r ∈ Ioc 0 t, 0 ≤ f r → ∃ d, HasDerivAt f d r ∧ d < 0) :
    f t < 0 := by
  by_contra! bad
  have hc := (isCompact_Icc (a := (0:ℝ)) (b:=t)).inter_right
    (isClosed_le (continuous_const (y:=(0:ℝ))) cf)
  obtain ⟨u,⟨hu,hu'⟩,hmin⟩ := hc.exists_isMinOn ⟨t,⟨ht.le,le_rfl⟩,bad⟩
    continuous_id.continuousOn
  have hu0 : 0 < u := hu.1.lt_of_ne fun e => h0.not_ge ((show 0 ≤ f u from hu').trans_eq (congrArg f e).symm)
  obtain ⟨d,hd,hd'⟩ := hn u ⟨hu0,hu.2⟩ hu'
  obtain ⟨r,hr,hs⟩ := ((hd.tendsto_slope_zero_left.eventually (gt_mem_nhds hd')).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT (neg_lt_zero.mpr hu0)))).exists
  simp only [smul_eq_mul] at hr
  have hy : u+r < u := add_lt_of_neg_right _ hs.2
  have hbad : f (u+r) < 0 := by
    by_contra! hh
    exact hy.not_ge (isMinOn_iff.mp hmin (u+r)
      ⟨⟨by linarith only [hs.1],hy.le.trans hu.2⟩,hh⟩)
  exact hr.not_ge (mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hs.2.le)
    (sub_nonpos.mpr (hbad.le.trans hu')))

private theorem hH {o : Orbit} {m b : ℝ} (hp : o.p = b*(1-b)) (motion : Motion o m) (C r : ℝ) :
    HasDerivAt (fun u => H o b m u - L o b u*C)
      (L o b r * o.U r - (1-b)*H o b m r - o.dq r*C) r := by
  have h := ((((o.hv r).const_sub m).const_mul b).sub (o.ha r)).sub (o.hU r)
  apply (h.sub (((o.hq r).const_add b).mul_const C)).congr_deriv
  simp only [H,L,Orbit.dq]
  rw [motion r, hp]
  ring

private theorem Hstart {o : Orbit} {m b mid : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2)
    (hp : o.p = b*(1-b)) (motion : Motion o m) (arcs : Arcs o mid)
    (hhi : ∀ t, o.x t / o.U t < m + 1 - b + 1/8) (hv : 0 < o.v 0) :
    H o b m 0 < L o b 0 * (m+1/8) := by
  have hs : 0 < 1+o.q 0 := by linarith only [slope_lower o (b:=b) (by linarith) hp 0,hb']
  have hl := posL hb' hp 0
  have hu := positive_U o 0
  have h0 := up hp 0
  have he := eqv hp motion 0
  rw [arcs.start,zero_add] at h0
  rw [arcs.start,add_zero] at he
  have hh := (div_lt_iff₀ hu).mp (hhi 0)
  have hh' : m+1-b+1/8 < m+1/8+(1+o.q 0) := by
    unfold L at hl
    linarith
  have h := hh.trans (mul_lt_mul_of_pos_right hh' hu)
  apply lt_of_mul_lt_mul_left _ hs.le
  unfold M at h0
  linarith only [he, h, mul_pos (mul_pos hs hl) hv, mul_pos hb hl,
    congrArg (fun x : ℝ => (m+1/8)*x) h0]

private theorem Hbound {o : Orbit} {m b mid : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2)
    (hp : o.p = b*(1-b)) (upper : m ≤ 11*(1-b))
    (motion : Motion o m) (arcs : Arcs o mid)
    (hhi : ∀ t, o.x t / o.U t < m + 1 - b + 1/8)
    (s1 : ∀ t, o.dq t < (b+o.q t)*(m+1/8-(b+o.q t)))
    {t : ℝ} (ht : 0 < t) (rise : ∀ r ∈ Ioc 0 t, 0 < o.dq r) :
    H o b m t < L o b t * max (m+1/8) (45/4 * M o b t) := by
  let C := max (m+1/8) (45/4 * M o b t)
  have hmono : StrictMonoOn o.q (Icc 0 t) := by
    have cq : Continuous o.q := continuous_iff_continuousAt.mpr fun u => (o.hq u).continuousAt
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cq.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    rw [show deriv o.q y = o.dq y from (o.hq y).deriv]
    exact rise y ⟨hy.1,hy.2.le⟩
  have hc : m+1/8 ≤ C := le_max_left _ _
  have h0 := Hstart hb hb' hp motion arcs hhi (vstart arcs ht rise)
  apply sub_neg.mp
  apply avoid (f := fun u => H o b m u - L o b u*C) ht
    (sub_neg.mpr (h0.trans_le (mul_le_mul_of_nonneg_left hc (posL hb' hp 0).le)))
    (continuous_iff_continuousAt.mpr fun u => (hH hp motion C u).continuousAt)
  intro r hr hn
  refine ⟨_,hH hp motion C r,?_⟩
  have hl := posL hb' hp r
  have hm := posM hb' hp r
  have hcl : 0 < 1-b := by linarith only [hb']
  have hw := rise r hr
  have hL : L o b r < m+1/8 :=
    sub_pos.mp (pos_of_mul_pos_right (hw.trans (s1 r)) hl.le)
  have hM : M o b r ≤ M o b t := by
    unfold M
    linarith only [hmono.monotoneOn ⟨hr.1.le,hr.2⟩ ⟨ht.le,le_rfl⟩ hr.2]
  have htC : 45/4 * M o b r ≤ C :=
    (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 45/4)).trans (le_max_right _ _)
  have hlt : L o b r < (1-b)*(45/4) := by linarith only [hL,upper,hb']
  have hCM : L o b r * M o b r < (1-b)*C := by
    linarith only [mul_lt_mul_of_pos_right hlt hm, mul_le_mul_of_nonneg_left htC hcl.le]
  rw [up hp r]
  linarith only [mul_lt_mul_of_pos_left hCM hl,
    mul_lt_mul_of_pos_right (hL.trans_le hc) hw, mul_le_mul_of_nonneg_left (sub_nonneg.mp hn) hcl.le]

/-- Clearing denominators reduces the estimate for v to one square. -/
private theorem algebra {s l a w v : ℝ} (hs : 1/2 < s) (hl : 0 < l)
    (ha : 0 < a) (has : a < s) (hw : 0 < w)
    (hv : (s*l+w)*(-v) < s*(s*l+w)+s*l*(45/4*a+1/8)) :
    0 < (3*(4*s-1)+2*v)*w + 9*s*l*a := by
  have hs' := ha.trans has
  have h1 : 0 < s*l+w := by positivity
  have h2 : 0 < 6*s-3 := by linarith
  have h3 : 0 < 4*s-3/2*a-1/4 := by linarith
  apply pos_of_mul_pos_right _ h1.le
  have he :
      (s*l+w)*((3*(4*s-1)+2*v)*w + 9*s*l*a) =
      2*w*(s*(s*l+w)+s*l*(45/4*a+1/8)-(s*l+w)*(-v)) +
      (6*s-3)*(s*l+w)*w +
      s*((2*w-3*l*a)^2+9*(s-a)*l^2*a+w*l*(4*s-3/2*a-1/4)) := by ring
  rw [he]
  have hz := sub_pos.mpr hv
  have hsa := sub_pos.mpr has
  positivity

private theorem velocity {o : Orbit} {m b mid : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2) (hp : o.p = b*(1-b))
    (hm : 1 < m) (upper : m ≤ 11*(1-b)) (motion : Motion o m) (arcs : Arcs o mid)
    (hhi : ∀ t, o.x t / o.U t < m + 1 - b + 1/8)
    (s1 : ∀ t, o.dq t < (b+o.q t)*(m+1/8-(b+o.q t)))
    {t : ℝ} (ht : 0 < t) (rise : ∀ r ∈ Ioc 0 t, 0 < o.dq r) :
    0 < (3*(4*(1+o.q t)-1)+2*o.v t)*o.dq t + 9*(1+o.q t)*L o b t*M o b t := by
  have hs : 1/2 < 1+o.q t := by
    linarith only [slope_lower o (b:=b) (by linarith) hp t,hb']
  have hs' : 0 < 1+o.q t := by linarith
  have hl := posL hb' hp t
  have ha := posM hb' hp t
  have has : M o b t < 1+o.q t := sub_lt_self _ hb
  apply algebra hs hl ha has (rise t ⟨ht,le_rfl⟩)
  have hm' : m ≤ 45/4*(1+o.q t) := by
    unfold L at hl
    linarith only [hs,hl,upper]
  have hc : (1+o.q t)*max (m+1/8) (45/4*M o b t) ≤
      b*m + (1+o.q t)*(45/4*M o b t+1/8) := by
    rw [mul_max_of_nonneg _ _ hs'.le]
    apply max_le
    · have h := mul_le_mul_of_nonneg_right hm' ha.le
      unfold M at h ⊢
      linarith only [h]
    · linarith only [mul_pos hb (zero_lt_one.trans hm),hs']
  have hu : o.U t < (1+o.q t)*L o b t + o.dq t := by
    linarith only [up hp t, mul_lt_mul_of_pos_left has hl]
  have hv := Hbound hb hb' hp upper motion arcs hhi s1 ht rise
  linarith only [eqv hp motion t, o.posx t, mul_lt_mul_of_pos_left hu hs',
    mul_lt_mul_of_pos_left hv hs', mul_le_mul_of_nonneg_right hc hl.le]

private theorem hP {o : Orbit} (z : Variation o) (jet : PeriodicJet z) (t : ℝ) :
    HasDerivAt (fun u => o.dq u*z.R u-3*z.D u)
      ((-3*(1+o.q t)*o.U t-2*(1+2*o.q t)*o.dq t)*z.R t +
        (3*(2+3*o.q t)-2*o.v t)*z.D t) t := by
  apply (((o.hdq t).mul (Period.hR z jet.dy t)).sub ((z.hD t).const_mul 3)).congr_deriv
  have he : o.dq t * (o.dq t * z.vI t - o.a t * z.qI t) =
      o.dU t*z.R t - o.v t*z.D t := by
    unfold Variation.D Variation.R
    linear_combination o.dq t * z.lin t
  simp only [Orbit.ddq, Period.Rdot, Orbit.dU] at *
  linear_combination 2 * he

private theorem nonnegR {o : Orbit} (z : Variation o) (t : ℝ) : 0 ≤ z.R t := by
  apply nonneg_of_mul_nonneg_right _ (o.posE t)
  rw [z.cofactor]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (o.posW t).le)
    (mul_nonneg (sq_nonneg _) (z.posD t).le)

private theorem on_rise {o : Orbit} {m b mid : ℝ} (z : Variation o) (hb : 0 < b) (hb' : b ≤ 1/2) (hp : o.p = b*(1-b))
    (hm : 1 < m) (upper : m ≤ 11*(1-b)) (motion : Motion o m)
    (jet : PeriodicJet z) (arcs : Arcs o mid)
    (hhi : ∀ t, o.x t / o.U t < m + 1 - b + 1/8)
    (s1 : ∀ t, o.dq t < (b+o.q t)*(m+1/8-(b+o.q t)))
    {t : ℝ} (ht : t ∈ Ioc 0 o.T) (hw : 0 < o.dq t) :
    o.dq t*z.R t < 3*z.D t := by
  have rise := ascending arcs ht hw
  apply sub_neg.mp
  apply avoid (f := fun u => o.dq u*z.R u-3*z.D u) ht.1 _
    (continuous_iff_continuousAt.mpr fun u => (hP z jet u).continuousAt)
  · intro r hr hn
    refine ⟨_,hP z jet r,?_⟩
    have hv := velocity hb hb' hp hm upper motion arcs hhi s1 hr.1
      (fun u hu => rise u ⟨hu.1,hu.2.trans hr.2⟩)
    have hs : 0 < 1+o.q r := by
      linarith only [slope_lower o (b:=b) (by linarith) hp r,hb']
    have hq : 0 < 1+2*o.q r := by
      linarith only [slope_lower o (b:=b) (by linarith) hp r,hb']
    have hd := z.posD r
    have hu := positive_U o r
    have hr' := rise r hr
    have hc : -3*(1+o.q r)*o.U r-2*(1+2*o.q r)*o.dq r < 0 := by
      linarith only [mul_pos hs hu, mul_pos hq hr']
    have hA := mul_le_mul_of_nonpos_left (sub_nonneg.mp hn) hc.le
    by_contra! bad
    have hx := mul_nonneg hr'.le bad
    rw [up hp r] at hA hx
    linarith only [hx,hA,mul_pos hv hd]
  · rw [arcs.start,zero_mul]
    exact sub_neg.mpr (mul_pos (by norm_num) (z.posD 0))

/-- U1. The determinant ratio q'R/D stays below three for the entire period. -/
theorem three {o : Orbit} {m b mid : ℝ} (z : Variation o) (hb : 0 < b) (hb' : b ≤ 1/2) (hp : o.p = b*(1-b))
    (hm : 1 < m) (upper : m ≤ 11*(1-b)) (motion : Motion o m)
    (jet : PeriodicJet z) (arcs : Arcs o mid)
    (hhi : ∀ t, o.x t / o.U t < m + 1 - b + 1/8)
    (s1 : ∀ t, o.dq t < (b+o.q t)*(m+1/8-(b+o.q t)))
    (t : ℝ) : o.dq t*z.R t < 3*z.D t := by
  have per : Periodic (fun u => (o.dq u,z.R u,z.D u)) o.T := by
    intro u
    simp only [Variation.D,Variation.R,Orbit.dq,Orbit.dU,o.perv u,o.perU u,
      o.perx u,o.perq u,z.perUI u,z.perqI u,jet.cy u]
  obtain ⟨u,hu,he⟩ := per.exists_mem_Ioc o.posT t 0
  rw [zero_add] at hu
  simp only [Prod.mk.injEq] at he
  rw [he.1,he.2.1,he.2.2]
  rcases le_or_gt (o.dq u) 0 with h | h
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h (nonnegR z u))
      (mul_pos (by norm_num) (z.posD u))
  exact on_rise z hb hb' hp hm upper motion jet arcs hhi s1 hu h

/-- U1 in the form used by the shifted-weight period estimate. -/
theorem bound {o : Orbit} {m b mid : ℝ} (z : Variation o) (hb : 0 < b) (hb' : b ≤ 1/2) (hp : o.p = b*(1-b))
    (hm : 1 < m) (upper : m ≤ 11*(1-b)) (motion : Motion o m)
    (jet : PeriodicJet z) (arcs : Arcs o mid)
    (hhi : ∀ t, o.x t / o.U t < m + 1 - b + 1/8)
    (s1 : ∀ t, o.dq t < (b+o.q t)*(m+1/8-(b+o.q t)))
    (t : ℝ) : o.dq t*z.R t < max 3 (1+o.q t+1/4)*z.D t :=
  (three z hb hb' hp hm upper motion jet arcs hhi s1 t).trans_le
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (z.posD t).le)

#print axioms three
#print axioms bound
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Rise
