import NewWeight
import Bridge

/-!
The sign of the first variation of the Perron multiplier for the full
ordered filter range, up to eleven times the larger filter rate.
The slope and cofactor bounds S1 and U1 are inputs.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.NewWeight
open Chord Widen Bridge Set Function MeasureTheory

private theorem cubic {L : ℝ} (h : L < 5/4) :
    0 < -4*L^3+67*L^2/2-153*L/8+3 := by
  by_cases h' : L ≤ 1/2
  · linarith only [sq_nonneg (56*L-17),mul_le_mul_of_nonneg_right h' (sq_nonneg L)]
  have hd : 0 < L-1/2 := sub_pos.mpr (lt_of_not_ge h')
  linarith only [hd,sq_nonneg (L-1/2),mul_le_mul_of_nonneg_right h.le (sq_nonneg L)]

private theorem lower_range {s c L m w : ℝ}
    (hc : 1/2 ≤ c) (hl : 0 < L) (hs : s = c + L) (hm : m ≤ 11*c)
    (hw : w < L*(m+1/8-L)) (hu : s < 7/4) :
    3*w/(2*s+1)-2*w/3 < s := by
  have hs0 : 0 < s := by linarith only [hs,hc,hl]
  have h1 : L < 5/4 := by linarith only [hu,hs,hc]
  have h2 : 0 < 40*L^2-41*L/2+9 := by linarith only [sq_nonneg (160*L-41)]
  have h3 : 0 < 7-4*s := by linarith only [hu]
  have h4 : w < L*(11*c+1/8-L) := by
    linarith only [hw,mul_le_mul_of_nonneg_left hm hl.le]
  have h5 : 0 < 3*s*(2*s+1)-L*(11*c+1/8-L)*(7-4*s) := by
    rw [hs]
    linarith only [cubic h1, mul_nonneg (sub_nonneg.mpr hc) h2.le,
      mul_nonneg (sq_nonneg (c-1/2)) (by positivity : 0 ≤ 44*L+6)]
  field_simp
  linarith only [h5,mul_lt_mul_of_pos_right h4 h3]

theorem upper_bracket {c L m s w B D x : ℝ}
    (hc : 1/2 ≤ c) (hl : 0 < L) (hs : s = c + L) (hm : m ≤ 11*c)
    (hw : w < L*(m+1/8-L)) (hb : 0 ≤ B) (hd : 0 < D)
    (hg : w*B < max 3 (s+1/4)*D) (hx : 0 < x) (hx' : x ≤ 1/2) :
    0 < D + (s - 3*x*w/(s+x))*B/2 := by
  have hs0 : 0 < s := by linarith only [hs,hc,hl]
  by_cases h : w ≤ 0
  · have h1 : 3*x*w/(s+x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) (by positivity)
    linarith only [hd,mul_nonneg (sub_nonneg.mpr (h1.trans hs0.le)) hb]
  have h1 : 3*x*w/(s+x) ≤ 3*w/(2*s+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hx' (mul_pos hs0 (lt_of_not_ge h)).le]
  have h2 := mul_le_mul_of_nonneg_right h1 hb
  by_cases hu : s < 7/4
  · rw [max_eq_left (by linarith only [hu] : s+1/4 ≤ 3)] at hg
    linarith only [hg,h2,mul_le_mul_of_nonneg_right (lower_range hc hl hs hm hw hu).le hb]
  have h3 : 3*max 3 (s+1/4) ≤ 2*(2*s+1) := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
    exact max_le (by linarith only [le_of_not_gt hu]) (by linarith only [hs0])
  have h4 : 3*w/(2*s+1)*B < 2*D := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [hg,mul_le_mul_of_nonneg_right h3 hd.le]
  linarith only [h4,h2,mul_nonneg hs0.le hb]

private def weight (x k q : ℝ) := 1/(1+q+x)^2+k
private def weightD (x q : ℝ) := -(2/(1+q+x)^3)
private def adjust (x q : ℝ) := -(1+q)/(1+q+x)^3
private def adjustD (x q : ℝ) := (2*(1+q)-x)/(1+q+x)^4

private theorem weight_rule (x k q : ℝ) (h : 0 < 1+q+x) :
    HasDerivAt (weight x k) (weightD x q) q := by
  apply (((hasDerivAt_const q (1:ℝ)).div ((((hasDerivAt_id' q).const_add 1).add_const x).pow 2)
    (sq_pos_of_pos h).ne').add_const k).congr_deriv
  unfold weightD
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem adjust_rule (x q : ℝ) (h : 0 < 1+q+x) :
    HasDerivAt (adjust x) (adjustD x q) q := by
  have hq := (hasDerivAt_id' q).const_add 1
  apply (hq.neg.div ((hq.add_const x).pow 3) (pow_ne_zero 3 h.ne')).congr_deriv
  unfold adjustD
  simp only [Pi.neg_apply,Pi.pow_apply]
  field_simp
  ring

private def deficitD (p m x k K q : ℝ) :=
  K - (weightD x q*(P p q-p*m)+weight x k q*P' p q)

private theorem deficit_rule {q : ℝ → ℝ} {t v : ℝ} (p m x k K : ℝ)
    (h : HasDerivAt q v t) (ht : 0 < 1+q t+x) :
    HasDerivAt (fun t => deficit p m x k K (q t)) (deficitD p m x k K (q t)*v) t := by
  have hp : HasDerivAt (fun t => P p (q t)) (P' p (q t)*v) t := by
    apply ((h.const_add 1).mul (((h.pow 2).add h).add_const p)).congr_deriv
    simp only [P', Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  apply ((h.const_mul K).sub (((weight_rule x k (q t) ht).comp t h).mul
      (hp.sub_const (p*m)))).congr_deriv
  simp only [deficitD,comp_apply]
  ring

private def prim {o : Orbit} (z : Variation o) (x k t : ℝ) :=
  weight x k (o.q t) * Period.A z t + adjust x (o.q t)*z.R t

private theorem algebra {s q x k K p m D R R' A Q e u : ℝ} (ht : 0 < 1+q+x)
    (hs : s = 1+q)
    (split : (P p q-p*m)*Q-u*A = D+((1+q)/2-u)*R+(1+q)/2*R') :
    weightD x q*u*A + weight x k q*(P' p q*Q+(P p q-p*m)*e) +
        (adjustD x q*u*R + adjust x q*R') =
    K*(Q+q*e)-(deficitD p m x k K q*Q + deficit p m x k K q*e)+
        (-weightD x q)*(D+(s-3*x*u/(s+x))*R/2) := by
  rw [hs]
  have h1 : adjust x q = (1+q)*weightD x q/2 := by
    unfold adjust weightD
    ring
  have h2 : adjustD x q*u = weightD x q * (3*x*u/(1+q+x)/2-u) := by
    unfold adjustD weightD
    field_simp
    ring
  rw [h1,h2]
  unfold deficitD deficit weight
  linear_combination -weightD x q * split

private theorem prim_rule {o : Orbit} (z : Variation o) {m x k K t : ℝ} (jet : PeriodicJet z) (motion : Motion o m)
    (h : 0 < 1+o.q t+x) :
    HasDerivAt (prim z x k) (K*(z.qI t+o.q t*z.rate t)-
       (deficitD o.p m x k K (o.q t)*z.qI t+deficit o.p m x k K (o.q t)*z.rate t)+
      (-weightD x (o.q t))*(z.D t+(1+o.q t-3*x*o.dq t/(1+o.q t+x))*z.R t/2)) t := by
  have dh := (weight_rule x k (o.q t) h).comp t (o.hq t)
  have dj := (adjust_rule x (o.q t) h).comp t (o.hq t)
  apply ((dh.mul (Period.hA z motion jet.dy jet.dv t)).add
    (dj.mul (Period.hR z jet.dy t))).congr_deriv
  simp only [Function.comp_apply]
  exact algebra h rfl (Period.split z motion t)

private theorem cofactor_nonneg {o : Orbit} (z : Variation o) (t : ℝ) : 0 ≤ z.R t := by
  have hp := z.posD t
  have hw := o.posW t
  apply nonneg_of_mul_nonneg_right _ (o.posE t)
  rw [z.cofactor]
  positivity

private theorem variation {o : Orbit} (z : Variation o) {m x k K b : ℝ} (hb : b ≤ 1/2) (hx : 0 < x) (hxb : x < b)
    (upper : m ≤ 11*(1-b)) (motion : Motion o m) (jet : PeriodicJet z)
    (hq : ∀ t, -b < o.q t)
    (s1 : ∀ t, o.dq t < (b+o.q t)*(m+1/8-(b+o.q t)))
    (s2 : ∀ t, o.dq t*z.R t < max 3 (1+o.q t+1/4)*z.D t)
    (hK : 0 < K)
    (neg : (∫ t in (0:ℝ)..o.T, deficitD o.p m x k K (o.q t)*z.qI t+
          deficit o.p m x k K (o.q t)*z.rate t) < 0) :
    (∫ t in (0:ℝ)..o.T, z.qI t+o.q t*z.rate t) < 0 := by
  let f := fun t => deficit o.p m x k K (o.q t)
  let g := fun t => deficitD o.p m x k K (o.q t)
  let L := fun t => z.qI t+o.q t*z.rate t
  let J := fun t => g t*z.qI t+f t*z.rate t
  let F := fun t => ∫ y in (0:ℝ)..t, K*L y-J y
  have ht (t : ℝ) : 0 < 1+o.q t+x := by linarith only [hx,hq t,hb]
  have cq : Continuous o.q := continuous_iff_continuousAt.mpr fun t => (o.hq t).continuousAt
  have cQ : Continuous z.qI := continuous_iff_continuousAt.mpr fun t => (z.hqI t).continuousAt
  have ce := jet.ce
  have cf : Continuous f := by
    unfold f deficit P
    fun_prop (disch := intro t; exact pow_ne_zero _ (ht t).ne')
  have cg : Continuous g := by
    unfold g deficitD weight weightD P P'
    fun_prop (disch := intro t; exact pow_ne_zero _ (ht t).ne')
  have cJ : Continuous J := (cg.mul cQ).add (cf.mul ce)
  have cL : Continuous (fun t => K*L t) := continuous_const.mul (cQ.add (cq.mul ce))
  have cj := cL.sub cJ
  have dF (t : ℝ) : HasDerivAt F (K*L t-J t) t :=
    intervalIntegral.integral_hasDerivAt_right (cj.intervalIntegrable 0 t)
      cj.aestronglyMeasurable.stronglyMeasurableAtFilter cj.continuousAt
  have inc : StrictMono (fun t => prim z x k t - F t) := by
    apply strictMono_of_deriv_pos
    intro t
    have hs := upper_bracket (by linarith only [hb] : 1/2 ≤ 1-b)
      (by linarith only [hq t] : 0 < b+o.q t) (by ring : 1+o.q t = 1-b+(b+o.q t))
      upper (s1 t) (cofactor_nonneg z t) (z.posD t) (s2 t) hx (hxb.le.trans hb)
    have hw : 0 < -weightD x (o.q t) := by
      unfold weightD
      rw [neg_neg]
      exact div_pos (by norm_num) (pow_pos (ht t) _)
    have hd := (prim_rule z (k := k) (K := K) jet motion (ht t)).sub (dF t)
    change 0 < deriv (prim z x k - F) t
    rw [hd.deriv]
    unfold J L f g
    linarith only [mul_pos hw hs]
  have he : prim z x k o.T = prim z x k 0 := by
    have h : Periodic (prim z x k) o.T := by
      intro t
      simp only [prim, Period.A, Variation.R, Orbit.dq, o.perU t, o.perq t, o.perv t,
        z.perqI t, z.perUI t, jet.cy t, jet.cv t]
    simpa using h 0
  have cmp := inc o.posT
  simp only [he,F,intervalIntegral.integral_same,sub_zero] at cmp
  rw [intervalIntegral.integral_sub (cL.intervalIntegrable _ _) (cJ.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at cmp
  change (∫ t in (0:ℝ)..o.T, J t) < 0 at neg
  apply neg_of_mul_neg_right _ hK.le
  change K*(∫ t in (0:ℝ)..o.T, L t) < 0
  linarith only [cmp,neg]

private theorem high {o : Orbit} (z : Variation o) {m b mid : ℝ}
    (hb : b ≤ 1/2) (hp : o.p = b*(1-b)) (hm : 3/2 ≤ m) (upper : m ≤ 11*(1-b))
    (motion : Motion o m) (jet : PeriodicJet z) (arcs : Arcs o mid)
    (hq : ∀ t, -b < o.q t)
    (s1 : ∀ t, o.dq t < (b+o.q t)*(m+1/8-(b+o.q t)))
    (s2 : ∀ t, o.dq t*z.R t < max 3 (1+o.q t+1/4)*z.D t)
    (hD : 0 < intercept o.p (o.q 0) (o.q mid)-o.p*m) :
    (∫ t in (0:ℝ)..o.T, z.qI t+o.q t*z.rate t) < 0 := by
  have hm0 := arcs.ascent.2.trans arcs.descent.1
  have hm' : mid < o.T := arcs.descent.2.trans (add_lt_of_neg_left _ arcs.ascent.1)
  have hr := peak_positive arcs
  have cq : Continuous o.q := continuous_iff_continuousAt.mpr fun t => (o.hq t).continuousAt
  have cQ : Continuous z.qI := continuous_iff_continuousAt.mpr fun t => (z.hqI t).continuousAt
  have hx : 0 < -o.q 0 := by
    by_contra! h
    have pos : 0 < ∫ t in (0:ℝ)..o.T, o.q t := by
      apply intervalIntegral.integral_pos o.posT cq.continuousOn
      · intro t _
        linarith only [(arcs.levels t).1,h]
      exact ⟨mid, ⟨hm0.le,hm'.le⟩,hr⟩
    rw [slope_mean] at pos
    exact (lt_irrefl _ pos)
  have hu : o.q mid < m+1/8-b := by
    have h := s1 mid
    rw [arcs.peak] at h
    linarith only [pos_of_mul_pos_right h (by linarith only [hq mid])]
  let x := -o.q 0
  have hxb : x < b := by unfold x; linarith only [hq 0]
  have hl : -x = o.q 0 := neg_neg _
  obtain ⟨k,K,_,hK,left,right,interior⟩ :=
    shifted_chord hx hxb hb hp hm hr hu (by rw [hl]; exact hD)
  rw [hl] at left interior
  apply variation z (k := k) hb hx hxb upper motion jet hq s1 s2 hK
  let f := fun t => deficit o.p m x k K (o.q t)
  let g := fun t => deficitD o.p m x k K (o.q t)
  let V := fun t => z.UI t-(1+2*o.q t)*z.qI t
  have ht (t : ℝ) : 0 < 1+o.q t+x := by linarith only [hx,hq t,hb]
  have df (t : ℝ) : HasDerivAt f (g t*o.dq t) t :=
    deficit_rule o.p m x k K (o.hq t) (ht t)
  have cg : Continuous g := by
    unfold g deficitD weight weightD P P'
    fun_prop (disch := intro t; exact pow_ne_zero _ (ht t).ne')
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  have turn (t : ℝ) (h : o.dq t = 0) : f t = 0 ∧ o.ddq t ≠ 0 := by
    refine ⟨?_,left_ne_zero_of_mul (o.critical h).ne'⟩
    unfold f
    rcases arcs.all_turns t h with a | a
    · rwa [a]
    · rwa [a]
  have last : o.dq o.T = 0 := by
    have per : Periodic o.dq o.T := by
      intro t
      simp only [Orbit.dq,o.perq t,o.perU t]
    simpa only [zero_add,arcs.start] using per 0
  have reg (t : ℝ) (h : t ∈ Ioo 0 o.T) (hne : t ≠ mid) :
      o.dq t ≠ 0 ∧ 0 < f t := by
    obtain ⟨hn,ha,hb'⟩ := arcs.regular t h hne
    exact ⟨hn,interior _ ha hb'⟩
  have h₁ := arc (V := V) hm0 df o.hdq z.hqI cg jet.ce turn ⟨arcs.start,arcs.peak⟩
    (fun t h => reg t ⟨h.1,h.2.trans hm'⟩ h.2.ne) z.widening
  have h₂ := arc (V := V) hm' df o.hdq z.hqI cg jet.ce turn ⟨arcs.peak,last⟩
    (fun t h => reg t ⟨hm0.trans h.1,h.2⟩ h.1.ne') z.widening
  have cj : Continuous (fun t => g t*z.qI t+f t*z.rate t) := (cg.mul cQ).add (cf.mul jet.ce)
  have hn := add_neg h₁ h₂
  rw [intervalIntegral.integral_add_adjacent_intervals (cj.intervalIntegrable 0 mid)
      (cj.intervalIntegrable mid o.T)] at hn
  exact hn

private theorem low {o : Orbit} (z : Variation o) {m b d : ℝ}
    (hb : b ≤ 1/2) (hp : o.p = b*(1-b)) (hm : m ≤ 3/2)
    (motion : Motion o m) (jet : PeriodicJet z)
    (hq : ∀ t, -b < o.q t) (hp0 : 0 < o.p)
    (s1 : ∀ t, o.dq t < (b+o.q t)*(m+1/8-(b+o.q t)))
    (hd : 0 < d) (root : P o.p d = o.p*m) :
    (∫ t in (0:ℝ)..o.T, z.qI t+o.q t*z.rate t) < d*(∫ t in (0:ℝ)..o.T, z.rate t) := by
  have hp' : o.p ≤ 1/4 := by rw [hp]; linarith only [sq_nonneg (b-1/2)]
  have hs (t : ℝ) : 0 < 1+o.q t := by linarith only [hq t,hb]
  refine Period.estimate_of_weight z hp0 hd root hs ?_ motion jet.cy jet.cv jet.dy jet.dv jet.ce
  intro t
  have hL : 0 < b+o.q t := by linarith only [hq t]
  have h := SecondWeight.low_coefficient hp0 hp' hm hd root rfl hL
    (by linarith only [hb] : 1/2+(b+o.q t) ≤ 1+o.q t) (s1 t)
  have hden : 0 < Coefficient.denom d (d^2+d+o.p) (1+o.q t) := by
    have hs0 := hs t
    unfold Coefficient.denom
    positivity
  rw [(Coefficient.psi_deriv hden).deriv, (Coefficient.theta_deriv hden).deriv, neg_mul_neg,
    mul_neg, ← sub_eq_add_neg]
  generalize d^2+d+o.p = k at h hden ⊢
  field_simp
  linarith only [h]

/-- The multiplier derivative is strictly negative throughout the larger
region, provided the slope and cofactor bounds hold. -/
theorem negative {o : Orbit} (z : Variation o) {b m mid : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2) (hp : o.p = b*(1-b))
    (hm : 1 < m) (upper : m ≤ 11*(1-b)) (motion : Motion o m) (jet : PeriodicJet z)
    (arcs : Arcs o mid)
    (s1 : ∀ t, o.dq t < (b+o.q t)*(m+1/8-(b+o.q t)))
    (s2 : ∀ t, o.dq t*z.R t < max 3 (1+o.q t+1/4)*z.D t) :
    (∫ t in (0:ℝ)..o.T, z.qI t+o.q t*z.rate t) < 0 := by
  have hb1 : b < 1 := by linarith only [hb']
  have hp0 : 0 < o.p := hp.symm ▸ mul_pos hb (sub_pos.mpr hb1)
  have hq := slope_lower o hb1 hp
  have hl : -(1/2:ℝ) < o.q 0 := by linarith only [hq 0,hb']
  have hm0 : 0 < mid := arcs.ascent.2.trans arcs.descent.1
  have hm' : mid < o.T :=
    arcs.descent.2.trans (add_lt_of_neg_left _ arcs.ascent.1)
  have turn (t : ℝ) (h : o.dq t = 0) :
      (o.q t = o.q 0 ∨ o.q t = o.q mid) ∧ o.ddq t ≠ 0 :=
    ⟨arcs.all_turns t h, left_ne_zero_of_mul (o.critical h).ne'⟩
  have ht : o.dq o.T = 0 := by
    have per : Periodic o.dq o.T := by
      intro t
      simp only [Orbit.dq, o.perq t, o.perU t]
    simpa only [zero_add, arcs.start] using per 0
  obtain ⟨ha, hB, hi⟩ := chord_inequality
    (V := fun t => z.UI t - (1 + 2*o.q t) * z.qI t)
    hp0 hl (peak_positive arcs) hm0 hm' o.hq o.hdq z.hqI jet.ce turn
    ⟨arcs.start,arcs.peak,ht⟩ (fun t _ => arcs.levels t) arcs.regular
    z.widening (slope_mean o) (cubic_mean motion) rfl rfl (cubic_variation motion jet)
  rcases le_total m (3/2) with h | h
  · obtain ⟨d, hd, root⟩ := positive_root hm hp0
    have he := low z hb' hp h motion jet hq hp0 s1 hd root
    exact multiplier_slope_negative ⟨_, _, _, _, ha, hB, hd, hi, he⟩
  exact high z hb' hp h upper motion jet arcs hq s1 s2 ha

#print axioms upper_bracket
#print axioms negative

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.NewWeight
