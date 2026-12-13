import Widen
import Chord
import Maximum
import Period
import Barrier
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Combining the widening determinant, the chord inequality and the maximum
argument. The construction of the local charts and the orbit data remain
hypotheses. The mean of q and the two identities for
the cubic moment follow here from the equations and periodicity.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Bridge

open Set Filter Topology Function MeasureTheory Widen Chord

private theorem zero_integral {T : ℝ} {f g : ℝ → ℝ} (pf : Periodic f T)
    (df : ∀ t, HasDerivAt f (g t) t) (cg : Continuous g) :
    (∫ t in (0:ℝ)..T, g t) = 0 := by
  have e : f T = f 0 := by simpa using pf 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => df t)
    (cg.intervalIntegrable 0 T), e, sub_self]

theorem positive_U (o : Orbit) (t : ℝ) : 0 < o.U t := by
  let f := fun t => o.U t * o.W t
  let g := fun t => o.x t * o.W t
  have pf : Periodic f o.T := by
    intro t
    simp only [f, o.perU t, o.perW t]
  have df (x : ℝ) : HasDerivAt f (g x - f x) x := by
    apply ((o.hU x).mul (o.hW x)).congr_deriv
    unfold g f
    ring
  have pos (x : ℝ) : 0 < g x := mul_pos (o.posx x) (o.posW x)
  exact (mul_pos_iff_of_pos_right (o.posW t)).mp
    (filter_pos o.posT pf df (fun x => (pos x).le) ⟨0, pos 0⟩ t)

/-- The logarithmic slope has a strict lower bound from the periodic
filter for W times q+b. -/
theorem slope_lower (o : Orbit) {b : ℝ} (hb : b < 1) (hp : o.p = b*(1-b)) (t : ℝ) :
    -b < o.q t := by
  let f := fun x => (b + o.q x) * o.W x
  have pf : Periodic f o.T := by
    intro x
    simp only [f, o.perq x, o.perW x]
  have df (x : ℝ) : HasDerivAt f (o.U x * o.W x - (1-b)*f x) x := by
    apply (((o.hq x).const_add b).mul (o.hW x)).congr_deriv
    simp only [f, hp]
    ring
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  obtain ⟨u, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (le_add_of_nonneg_right o.posT.le : (0:ℝ) ≤ 0+o.T))
    cf.continuousOn
  have least (x : ℝ) : f u ≤ f x := by
    obtain ⟨y, hy, he⟩ := pf.exists_mem_Ioc o.posT x 0
    rw [he]
    exact isMinOn_iff.mp hmin y ⟨hy.1.le,hy.2⟩
  have h : IsLocalMin f u := Filter.Eventually.of_forall least
  have he := sub_eq_zero.mp (h.hasDerivAt_eq_zero (df u))
  have hpos := mul_pos (positive_U o u) (o.posW u)
  rw [he] at hpos
  have hu := pos_of_mul_pos_right hpos (sub_pos.mpr hb).le
  have ht : 0 < (b + o.q t)*o.W t := hu.trans_le (least t)
  linarith only [pos_of_mul_pos_left ht (o.posW t).le]

theorem positive_root {m p : ℝ} (hm : 1 < m) (hp : 0 < p) :
    ∃ d : ℝ, 0 < d ∧ P p d = p*m := by
  have h0 : 0 < m := zero_lt_one.trans hm
  have hc : Continuous (P p) := by unfold P; fun_prop
  have hlo : P p 0 < p*m := by
    simp only [P, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add, one_mul]
    exact lt_mul_of_one_lt_right hp hm
  have hi : p*m < P p m := by
    unfold P
    rw [← sub_pos]
    ring_nf
    positivity
  obtain ⟨d, hd, he⟩ := intermediate_value_Ioo h0.le hc.continuousOn
    (show p*m ∈ Ioo (P p 0) (P p m) from ⟨hlo, hi⟩)
  exact ⟨d, hd.1, he⟩

/-- The ratio is strictly increasing throughout any interval avoiding the
zeros of the physical velocity v. -/
def ratio (o : Orbit) (t : ℝ) := Real.exp t * o.W t ^ 2 * o.dq t / o.v t

theorem ratio_derivative (o : Orbit) {t : ℝ} (ht : o.v t ≠ 0) :
    HasDerivAt (ratio o) (Real.exp t * o.W t ^ 2 * o.E t / o.v t ^ 2) t := by
  apply ((((Real.hasDerivAt_exp t).mul ((o.hW t).pow 2)).mul (o.hdq t)).div
    (o.hv t) ht).congr_deriv
  simp only [Orbit.E, Orbit.ddq, Pi.pow_apply, Pi.mul_apply]
  ring

theorem ratio_strictMonoOn (o : Orbit) {s : Set ℝ} (hs : Convex ℝ s)
    (hv : ∀ t ∈ s, o.v t ≠ 0) : StrictMonoOn (ratio o) s := by
  apply strictMonoOn_of_deriv_pos hs
  · exact fun t ht => (ratio_derivative o (hv t ht)).continuousAt.continuousWithinAt
  intro t ht
  have hn := hv t (interior_subset ht)
  rw [(ratio_derivative o hn).deriv]
  exact div_pos (mul_pos (mul_pos (Real.exp_pos _) (pow_pos (o.posW t) _)) (o.posE t))
    (sq_pos_of_ne_zero hn)

theorem one_turn (o : Orbit) {l r a b : ℝ}
    (hv : ∀ t ∈ Ioo l r, o.v t ≠ 0) (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r)
    (za : o.dq a = 0) (zb : o.dq b = 0) : a = b := by
  apply (ratio_strictMonoOn o (convex_Ioo l r) hv).injOn ha hb
  simp [ratio, za, zb]

/-- With the two arcs of v given, choose the origin at the minimum of q
and mid at its maximum. The phase data require stationarity there, but do
not require that these are the only turns. -/
structure Arcs (o : Orbit) (mid : ℝ) where
  l : ℝ
  r : ℝ
  ascent : (0:ℝ) ∈ Ioo l r
  descent : mid ∈ Ioo r (l+o.T)
  vl : o.v l = 0
  vr : o.v r = 0
  first : ∀ t ∈ Ioo l r, o.v t ≠ 0
  second : ∀ t ∈ Ioo r (l+o.T), o.v t ≠ 0
  start : o.dq 0 = 0
  peak : o.dq mid = 0
  levels : ∀ t, o.q 0 ≤ o.q t ∧ o.q t ≤ o.q mid

namespace Arcs

theorem local_turn {o : Orbit} {mid : ℝ} (a : Arcs o mid) (t : ℝ) (ht : t ∈ Icc a.l (a.l+o.T)) (hz : o.dq t = 0) :
    t = 0 ∨ t = mid := by
  have hn : o.v t ≠ 0 := right_ne_zero_of_mul (o.critical hz).ne'
  have left : a.l < t := ht.1.lt_of_ne (fun e => hn (e ▸ a.vl))
  have right : t < a.l + o.T := ht.2.lt_of_ne (fun e => hn (by rw [e, o.perv, a.vl]))
  rcases lt_trichotomy t a.r with h | h | h
  · exact .inl (one_turn o a.first ⟨left,h⟩ a.ascent hz a.start)
  · exact False.elim (hn (by rw [h, a.vr]))
  · exact .inr (one_turn o a.second ⟨h,right⟩ a.descent hz a.peak)

theorem all_turns {o : Orbit} {mid : ℝ} (a : Arcs o mid) (t : ℝ) (hz : o.dq t = 0) :
    o.q t = o.q 0 ∨ o.q t = o.q mid := by
  have per : Periodic (fun x => (o.q x, o.dq x)) o.T := by
    intro x
    simp only [Orbit.dq, o.perq x, o.perU x]
  obtain ⟨x, hx, he⟩ := per.exists_mem_Ioc o.posT t a.l
  have hp : o.q t = o.q x := congrArg Prod.fst he
  have hq : o.dq t = o.dq x := congrArg Prod.snd he
  rw [hp]
  exact (a.local_turn x ⟨hx.1.le, hx.2⟩ (hq.symm.trans hz)).imp
    (congrArg o.q) (congrArg o.q)

theorem regular {o : Orbit} {mid : ℝ} (a : Arcs o mid) (t : ℝ) (ht : t ∈ Ioo 0 o.T) (hne : t ≠ mid) :
    o.dq t ≠ 0 ∧ o.q 0 < o.q t ∧ o.q t < o.q mid := by
  have hz : o.dq t ≠ 0 := by
    intro eq
    by_cases h : t ≤ a.l + o.T
    · exact (a.local_turn t ⟨(a.ascent.1.trans ht.1).le,h⟩ eq).elim ht.1.ne' hne
    have hs : t-o.T ∈ Icc a.l (a.l+o.T) :=
      ⟨(le_sub_iff_add_le.mpr (le_of_not_ge h)), (sub_neg.mpr ht.2).le.trans
        ((a.ascent.2.trans a.descent.1).trans a.descent.2).le⟩
    have e : o.dq (t-o.T) = 0 := by
      have per : Periodic o.dq o.T := by
        intro x
        simp only [Orbit.dq, o.perq x, o.perU x]
      rw [← per (t-o.T), sub_add_cancel, eq]
    have hn := sub_neg.mpr ht.2
    exact (a.local_turn _ hs e).elim hn.ne (hn.trans (a.ascent.2.trans a.descent.1)).ne
  refine ⟨hz, (a.levels t).1.lt_of_ne ?_, (a.levels t).2.lt_of_ne ?_⟩
  · intro eq
    have h : IsLocalMin o.q t := Filter.Eventually.of_forall fun x =>
      eq.ge.trans (a.levels x).1
    exact hz (h.hasDerivAt_eq_zero (o.hq t))
  · intro eq
    have h : IsLocalMax o.q t := Filter.Eventually.of_forall fun x =>
      (a.levels x).2.trans eq.ge
    exact hz (h.hasDerivAt_eq_zero (o.hq t))

end Arcs

theorem slope_mean (o : Orbit) : (∫ t in (0:ℝ)..o.T, o.q t) = 0 := by
  apply zero_integral (f := fun t => Real.log (o.W t))
  · intro t
    simp only [o.perW t]
  · intro t
    apply ((o.hW t).log (o.posW t).ne').congr_deriv
    exact mul_div_cancel_right₀ _ (o.posW t).ne'
  · exact continuous_iff_continuousAt.mpr fun t => (o.hq t).continuousAt

theorem peak_positive {o : Orbit} {mid : ℝ} (a : Arcs o mid) : 0 < o.q mid := by
  have cq : Continuous o.q := continuous_iff_continuousAt.mpr fun t => (o.hq t).continuousAt
  have hm := a.ascent.2.trans a.descent.1
  have hm' : mid < o.T := a.descent.2.trans (add_lt_of_neg_left _ a.ascent.1)
  by_contra! hn
  have hp : 0 < ∫ t in (0:ℝ)..o.T, -o.q t := by
    apply intervalIntegral.integral_pos o.posT cq.neg.continuousOn
    · intro t _
      exact neg_nonneg.mpr ((a.levels t).2.trans hn)
    obtain ⟨y, hy, hy'⟩ := exists_between hm
    have lt := (a.regular y ⟨hy, hy'.trans hm'⟩ hy'.ne).2.2
    exact ⟨y, ⟨hy.le, (hy'.trans hm').le⟩, neg_pos.mpr (lt.trans_le hn)⟩
  rw [intervalIntegral.integral_neg, slope_mean, neg_zero] at hp
  exact (lt_irrefl _ hp)

/-- The equation of motion for x = pX in addition to the factorization
in Widen.Orbit. -/
def Motion (o : Orbit) (m : ℝ) : Prop :=
  ∀ t, o.q t * o.a t - o.U t * o.v t = -o.a t - o.p * o.v t - o.x t + o.p * m

theorem cubic_mean {o : Orbit} {m : ℝ} (motion : Motion o m) :
    (∫ t in (0:ℝ)..o.T, P o.p (o.q t)) = o.p*m*o.T := by
  let f := fun t => o.a t + o.v t + o.p * Real.log (o.x t) +
    o.U t + o.q t + o.q t ^ 2 / 2
  have pf : Periodic f o.T := by
    intro t
    simp only [f, o.pera t, o.perv t, o.perx t, o.perU t, o.perq t]
  have df (t : ℝ) : HasDerivAt f (o.p*m - P o.p (o.q t)) t := by
    have dx : HasDerivAt (fun t => Real.log (o.x t)) (o.v t) t := by
      apply ((o.hx t).log (o.posx t).ne').congr_deriv
      exact mul_div_cancel_left₀ _ (o.posx t).ne'
    apply ((((((o.ha t).add (o.hv t)).add (dx.const_mul o.p)).add (o.hU t)).add
      (o.hq t)).add (((o.hq t).pow 2).div_const 2)).congr_deriv
    rw [motion t]
    unfold P
    ring
  have cq : Continuous o.q := continuous_iff_continuousAt.mpr fun t => (o.hq t).continuousAt
  have cp : Continuous (fun t => P o.p (o.q t)) := by unfold P; fun_prop
  have z := zero_integral pf df (continuous_const.sub cp)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (cp.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at z
  linarith only [z]

/-- The time element has variation z.rate. yI varies the log concentration,
and vI and aI vary its physical derivatives. -/
structure PeriodicJet {o : Orbit} (z : Variation o) : Prop where
  cy : Periodic z.yI o.T
  cv : Periodic z.vI o.T
  ca : Periodic z.aI o.T
  dy : ∀ t, HasDerivAt z.yI (z.vI t + z.rate t * o.v t) t
  dv : ∀ t, HasDerivAt z.vI (z.aI t + z.rate t * o.a t) t
  ce : Continuous z.rate

theorem cubic_variation {o : Orbit} {z : Variation o} {m : ℝ}
    (motion : Motion o m) (jet : PeriodicJet z) :
    (∫ t in (0:ℝ)..o.T, (P' o.p (o.q t)*z.qI t + P o.p (o.q t)*z.rate t)) =
      o.p*m*(∫ t in (0:ℝ)..o.T, z.rate t) := by
  let f := fun t => z.aI t + z.vI t + o.p * z.yI t + z.UI t + (1 + o.q t)*z.qI t
  have pf : Periodic f o.T := by
    intro t
    simp only [f, jet.ca t, jet.cv t, jet.cy t, o.perq t, z.perUI t, z.perqI t]
  have df (t : ℝ) : HasDerivAt f (o.p*m*z.rate t -
      (P' o.p (o.q t)*z.qI t + P o.p (o.q t)*z.rate t)) t := by
    apply (((((z.orig t).add (jet.dv t)).add ((jet.dy t).const_mul o.p)).add
      (z.hUI t)).add (((o.hq t).const_add 1).mul (z.hqI t))).congr_deriv
    rw [motion t]
    unfold Orbit.dU Orbit.dq P' P
    ring
  have cq : Continuous o.q := continuous_iff_continuousAt.mpr fun t => (o.hq t).continuousAt
  have cQ : Continuous z.qI := continuous_iff_continuousAt.mpr fun t => (z.hqI t).continuousAt
  have ce := jet.ce
  have cv : Continuous (fun t => P' o.p (o.q t)*z.qI t + P o.p (o.q t)*z.rate t) := by
    unfold P' P
    fun_prop
  have cc : Continuous (fun t => o.p*m*z.rate t) := continuous_const.mul ce
  have h := zero_integral pf df (cc.sub cv)
  rw [intervalIntegral.integral_sub (cc.intervalIntegrable _ _) (cv.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at h
  exact (sub_eq_zero.mp h).symm

/-- Orbital data at a neutral cycle of gain m and normalized filter rate b.
The parameter u denotes the multiplier derivative. The phase origin is a
turn of q. The upper bounds are the restrictions from the earlier regions. -/
structure NeutralOrbit (b m u : ℝ) where
  o : Orbit
  z : Variation o
  product : o.p = b*(1-b)
  motion : Motion o m
  jet : PeriodicJet z
  mid : ℝ
  arcs : Arcs o mid
  multiplier : (∫ t in (0:ℝ)..o.T, (z.qI t + o.q t * z.rate t)) = u
  small : b ≤ 1/8
  upper : m ≤ 3

theorem inequalities {b m u : ℝ} (hb : 0 < b) (hb' : b < 1) (hm0 : 1 < m)
    (n : NeutralOrbit b m u) :
    NeutralInequalities u := by
  have hp : 0 < n.o.p := n.product.symm ▸ mul_pos hb (sub_pos.mpr hb')
  have hq := slope_lower n.o hb' n.product
  obtain ⟨d, hd, root⟩ := positive_root hm0 hp
  have hl : -(1/2:ℝ) < n.o.q 0 := by linarith only [hq 0,n.small]
  have hm : 0 < n.mid := n.arcs.ascent.2.trans n.arcs.descent.1
  have hm' : n.mid < n.o.T :=
    n.arcs.descent.2.trans (add_lt_of_neg_left _ n.arcs.ascent.1)
  have turn (t : ℝ) (h : n.o.dq t = 0) :
      (n.o.q t = n.o.q 0 ∨ n.o.q t = n.o.q n.mid) ∧ n.o.ddq t ≠ 0 :=
    ⟨n.arcs.all_turns t h, left_ne_zero_of_mul (n.o.critical h).ne'⟩
  have ht : n.o.dq n.o.T = 0 := by
    have per : Periodic n.o.dq n.o.T := by
      intro t
      simp only [Orbit.dq, n.o.perq t, n.o.perU t]
    simpa only [zero_add, n.arcs.start] using per 0
  obtain ⟨ha, hB, hi⟩ := chord_inequality
    (V := fun t => n.z.UI t - (1 + 2*n.o.q t) * n.z.qI t)
    hp hl (peak_positive n.arcs) hm hm' n.o.hq n.o.hdq n.z.hqI n.jet.ce turn
    ⟨n.arcs.start,n.arcs.peak,ht⟩ (fun t _ => n.arcs.levels t) n.arcs.regular
    n.z.widening (slope_mean n.o) (cubic_mean n.motion) rfl
    n.multiplier (cubic_variation n.motion n.jet)
  have hv := n.o.barrier hb n.small n.product (positive_U n.o) hq n.motion
  have he := Period.estimate n.z hb n.small n.product n.upper hd root
    hq hv n.motion n.jet.cy n.jet.cv n.jet.dy n.jet.dv n.jet.ce
  rw [n.multiplier] at he
  exact ⟨_, _, _, _, ha, hB, hd, hi, he⟩

/-- Local charts in a fixed slice, before inferring the sign of the
multiplier derivative. The smaller of the two normalized filter rates
is used in the orbit bounds. -/
structure OrbitCharts (b : ℝ) (C : ℝ → ℝ → Prop) : Prop where
  unstable : ∀ m r : ℝ, 1 < m → C m r → 1 < r →
    ∃ R : ℝ → ℝ, R m = r ∧ ContinuousAt R m ∧ ∀ᶠ x in 𝓝 m, C x (R x)
  neutral : ∀ m : ℝ, 1 < m → C m 1 →
    ∃ (M R θ : ℝ → ℝ) (u : ℝ), M 0 = m ∧ R 0 = 1 ∧
      HasDerivAt R u 0 ∧ Nonempty (NeutralOrbit (min b (1-b)) m u) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), C (M t) (R t) ∧ 0 < θ t ∧
        HasDerivAt M (θ t * (1 - R t)) t

theorem gain_charts {b : ℝ} {C : ℝ → ℝ → Prop}
    (hb : 0 < b) (hb' : b < 1) (data : OrbitCharts b C) : GainCharts C := by
  refine ⟨data.unstable, ?_⟩
  intro m hm hc
  obtain ⟨M, R, θ, u, hM, hR, hd, ⟨n⟩, he⟩ := data.neutral m hm hc
  exact ⟨M, R, θ, u, hM, hR, hd, multiplier_slope_negative (inequalities (lt_min hb (sub_pos.mpr hb'))
    ((min_le_left _ _).trans_lt hb') hm n), he⟩

/-- A conditional reduction to the exact proposed type. The oscillator's
chart and orbit construction, the region bounds, the compactness of each
upper portion, and the link from failure to the cycle relation are inputs. -/
theorem project_of_orbit_charts (cycles : ℝ → ℝ → ℝ → Prop)
    (data : ∀ b : ℝ, 0 < b → b < 1 → OrbitCharts b (cycles b))
    (compact : ∀ m b : ℝ, 1 < m → 0 < b → b < 1 → IsCompact (FailingGains (cycles b) m))
    (failure : ∀ m b : ℝ, 1 < m → 0 < b → b < 1 → ¬Reduced m b →
      ∃ s : ℝ, cycles b m s ∧ 1 ≤ s) :
    (type_of% @Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.statement) :=
  project_of_gain_maximum cycles (fun b hb hb' => gain_charts hb hb' (data b hb hb')) compact failure

#print axioms ratio_strictMonoOn
#print axioms one_turn
#print axioms positive_U
#print axioms slope_lower
#print axioms positive_root
#print axioms slope_mean
#print axioms cubic_mean
#print axioms cubic_variation
#print axioms inequalities
#print axioms project_of_orbit_charts

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Bridge
