import HighGain

/-! The weighted norm in U6. Positive linear trajectory and pulse
information are supplied separately. This lemma estimates one full return. -/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
open Set MeasureTheory

/-- Data about the pulse in fast time. No stability bound on ρ is an input.
The time origin may be translated. The weights refer to the crest at zero. -/
structure PulseData (L μ ρ : ℝ) where
  A : ℝ
  a : ℝ
  h : ℝ
  d : ℝ
  s : ℝ
  r : ℝ
  T : ℝ
  u : ℝ → ℝ
  l : ℝ → ℝ
  n : ℝ → ℝ
  p : ℝ → ℝ
  ha : a = 1/L
  hh : h = μ*a
  hd : d = a-9/10*h
  time : h*T = L*A
  hsr : s ≤ r
  hrs : r ≤ s+T
  hu : Continuous u
  pos : ∀ t, 0 ≤ u t ∧ 0 < l t ∧ 0 ≤ n t ∧ 0 ≤ p t
  eqs : ∀ t, HasDerivAt l (n t - h/10*l t) t ∧ HasDerivAt n (p t-d*n t) t ∧
    HasDerivAt p (u t*l t-(a+h/10)*p t) t
  init : mass a d l n p s = 1
  back : mass a d l n p (s+T) = ρ*Real.exp (9/10*h*T)
  lower : 111/100 + 95/100*(1+μ)/L ≤ A
  area : (∫ t in s..r, u t) ≤ A
  wm : (∫ t in s..r, Real.exp (-(3/5)*t)*u t) ≤ 111/10
  wp : (∫ t in s..r, Real.exp ((3/5)*t)*u t) ≤ 6
  tail : ∀ t ∈ Icc r (s+T), u t ≤ h^3/100

namespace PulseData

theorem rates {L μ ρ : ℝ} (z : PulseData L μ ρ) (hL : 11 ≤ L) (hl : 0 < μ) (hu : μ ≤ 1) :
    0 < z.h ∧ z.h ≤ z.a ∧ z.h/10 ≤ z.d ∧ z.d < z.a := by
  have ha : 0 < z.a := z.ha.symm ▸ one_div_pos.mpr (by linarith)
  have hh : 0 < z.h := z.hh.symm ▸ mul_pos hl ha
  have hha : z.h ≤ z.a := by rw [z.hh]; exact mul_le_of_le_one_left ha.le hu
  exact ⟨hh,hha,by linarith [z.hd],by linarith [z.hd]⟩

theorem growth {L μ ρ : ℝ} (z : PulseData L μ ρ) (hL : 11 ≤ L) (hl : 0 < μ) (hu : μ ≤ 1)
    (weighted : (∫ t in z.s..z.r, z.u t*z.l t) < z.A+51*Real.exp ((76/100)*z.A)) :
    ρ*Real.exp (9/10*L*z.A) ≤
      1 + (z.A + 51*Real.exp (76/100*z.A))/(z.a*z.d) := by
  obtain ⟨hh,hha,hhd,_⟩ := z.rates hL hl hu
  have ha := hh.trans_le hha
  have hd : 0 < z.d := by linarith
  have ad := mul_pos ha hd
  let f := fun t => z.u t * z.l t / (z.a*z.d) - z.h/10 * (z.l t + z.p t / (z.a*z.d))
  have der (t : ℝ) : HasDerivAt (mass z.a z.d z.l z.n z.p) (f t) t := by
    obtain ⟨dl,dn,dp⟩ := z.eqs t
    apply ((dl.add (dn.div_const z.d)).add (dp.div_const (z.a*z.d))).congr_deriv
    unfold f
    field_simp
    ring
  have lc : Continuous z.l := continuous_iff_continuousAt.mpr fun x => (z.eqs x).1.continuousAt
  have pc : Continuous z.p := continuous_iff_continuousAt.mpr fun x => (z.eqs x).2.2.continuousAt
  have cf : Continuous f := ((z.hu.mul lc).div_const _).sub
    (continuous_const.mul (lc.add (pc.div_const _)))
  have mf (t : ℝ) : 0 ≤ z.h/10 * (z.p t / (z.a*z.d)) :=
    mul_nonneg (by positivity) (div_nonneg (z.pos t).2.2.2 ad.le)
  have mid := intervalIntegral.integral_mono_on (μ := volume) z.hsr
    (cf.intervalIntegrable _ _) (((z.hu.mul lc).div_const (z.a*z.d)).intervalIntegrable _ _)
    (fun t _ => by
      change f t ≤ z.u t * z.l t / (z.a*z.d)
      exact sub_le_self _ (mul_nonneg (by positivity)
        (add_nonneg (z.pos t).2.1.le (div_nonneg (z.pos t).2.2.2 ad.le))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    (cf.intervalIntegrable _ _),z.init,intervalIntegral.integral_div] at mid
  have side := intervalIntegral.integral_mono_on (μ := volume) z.hrs
    (cf.intervalIntegrable _ _) (intervalIntegrable_const (c := (0:ℝ)))
    (fun t ht => by
      have bound : z.u t ≤ z.h/10*(z.a*z.d) := by
        apply (z.tail t ht).trans
        have temp := mul_le_mul_of_nonneg_left (mul_le_mul hha hhd (by positivity) ha.le)
          (show 0 ≤ z.h/10 by positivity)
        linarith only [temp]
      have low : z.u t*z.l t/(z.a*z.d) ≤ z.h/10*z.l t := by
        rw [div_le_iff₀ ad]
        linarith only [mul_le_mul_of_nonneg_right bound (z.pos t).2.1.le]
      change f t ≤ 0
      unfold f
      linarith only [low, mf t])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    (cf.intervalIntegrable _ _),z.back,intervalIntegral.integral_const,smul_zero,
    mul_assoc (9/10:ℝ),z.time,← mul_assoc] at side
  simp only [Pi.mul_apply] at mid
  linarith only [mid,side,div_le_div_of_nonneg_right weighted.le ad.le]

#print axioms growth
end PulseData
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
