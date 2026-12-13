import Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
Variation of a chord deficit on a periodic curve. The horizontal
coordinate is q and the vertical coordinate is the physical speed u.
Q and V are their respective variations in a moving time coordinate.
The time element has variation e. The proof uses ordinary derivatives
on each open arc and establishes continuity at both turning points.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Chord
open Set Filter Topology MeasureTheory

private lemma ratio_at_turn {f u : ℝ → ℝ} {x a : ℝ} (hf : HasDerivAt f 0 x)
    (hu : HasDerivAt u a x) (ha : a ≠ 0) (fz : f x = 0) (uz : u x = 0) :
    ContinuousAt (fun t => f t / u t) x := by
  rw [continuousAt_iff_punctured_nhds]
  simp only [fz, uz, zero_div]
  have hh := hf.tendsto_slope.div hu.tendsto_slope ha
  rw [zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t-x ≠ 0 := sub_ne_zero.mpr ht
  change slope f x t / slope u x t = f t / u t
  simp only [slope_def_field, fz, uz, sub_zero]
  exact div_div_div_cancel_right₀ hn _ _

private lemma arc {f g u a Q V e : ℝ → ℝ} {l r : ℝ}
    (hlr : l < r)
    (df : ∀ t, HasDerivAt f (g t * u t) t)
    (du : ∀ t, HasDerivAt u (a t) t)
    (dQ : ∀ t, HasDerivAt Q (V t + e t * u t) t)
    (cg : Continuous g) (ce : Continuous e)
    (turn : ∀ t, u t = 0 → f t = 0 ∧ a t ≠ 0)
    (ends : u l = 0 ∧ u r = 0)
    (regular : ∀ t ∈ Ioo l r, u t ≠ 0 ∧ 0 < f t)
    (wide : ∀ t, 0 < u t * V t - a t * Q t) :
    (∫ t in l..r, g t * Q t + f t * e t) < 0 := by
  let j := fun t => g t * Q t + f t * e t
  let H := fun t => ∫ x in l..t, j x
  let K := fun t => H t - f t / u t * Q t
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  have cQ : Continuous Q := continuous_iff_continuousAt.mpr fun t => (dQ t).continuousAt
  have cj : Continuous j := (cg.mul cQ).add (cf.mul ce)
  have dH (t : ℝ) : HasDerivAt H (j t) t :=
    intervalIntegral.integral_hasDerivAt_right (cj.intervalIntegrable l t)
      cj.aestronglyMeasurable.stronglyMeasurableAtFilter cj.continuousAt
  have cc : Continuous K := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (dH t).continuousAt.sub
    refine ContinuousAt.mul ?_ (dQ t).continuousAt
    by_cases h : u t = 0
    · obtain ⟨hz, ha⟩ := turn t h
      exact ratio_at_turn (by simpa only [h, mul_zero] using df t) (du t) ha hz h
    exact (df t).continuousAt.div (du t).continuousAt h
  have anti : StrictAntiOn K (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc l r) cc.continuousOn
    rw [interior_Icc]
    intro t ht
    obtain ⟨hu,hf⟩ := regular t ht
    have hd : HasDerivAt K (-(f t * (u t * V t - a t * Q t) / u t ^ 2)) t := by
      apply ((dH t).sub (((df t).div (du t) hu).mul (dQ t))).congr_deriv
      dsimp [j]
      field_simp
      ring
    rw [hd.deriv]
    exact neg_lt_zero.mpr (div_pos (mul_pos hf (wide t)) (sq_pos_of_ne_zero hu))
  have hm := anti (left_mem_Icc.mpr hlr.le) (right_mem_Icc.mpr hlr.le) hlr
  simpa [K, H, j, ends.1, ends.2] using hm

def P (p x : ℝ) : ℝ := (1+x)*(x^2+x+p)
def P' (p x : ℝ) : ℝ := 3*x^2 + 4*x + 1+p
def slopeP (p l r : ℝ) : ℝ := 1+p + 2*(l+r) + l^2+l*r+r^2
def intercept (p l r : ℝ) : ℝ := p - l*r*(2+l+r)
def gap (p l r x : ℝ) : ℝ := intercept p l r + slopeP p l r * x - P p x

theorem gap_eq (p l r x : ℝ) :
    gap p l r x = (x-l)*(r-x)*(2+l+r+x) := by
  unfold gap intercept slopeP P
  ring

theorem slope_pos {p l r : ℝ} (hp : 0 < p) (hl : -(1/2:ℝ) < l) (hr : 0 < r) :
    0 < slopeP p l r := by
  unfold slopeP
  nlinarith [sq_nonneg l, sq_nonneg r, mul_pos (show 0 < l + 1/2 by linarith) hr]

private theorem gap_deriv {q : ℝ → ℝ} {p l r x v : ℝ}
    (h : HasDerivAt q v x) :
    HasDerivAt (fun t => gap p l r (q t)) ((slopeP p l r - P' p (q x))*v) x := by
  apply (((h.const_mul (slopeP p l r)).const_add (intercept p l r)).sub
    ((h.const_add 1).mul (((h.pow 2).add h).add_const p))).congr_deriv
  simp only [P', Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- The moment assumptions use the pullback to one reference period.
The two differentiated moments are supplied as integral identities.
The new inequality is obtained by splitting at the two simple extrema. -/
theorem chord_inequality {p m l r z T tI rI : ℝ} {q u a Q V e : ℝ → ℝ}
    (hp : 0 < p) (hl : -(1/2:ℝ) < l) (hr : 0 < r)
    (hz : 0 < z) (ht : z < T)
    (dq : ∀ t, HasDerivAt q (u t) t)
    (du : ∀ t, HasDerivAt u (a t) t)
    (dQ : ∀ t, HasDerivAt Q (V t + e t * u t) t)
    (ce : Continuous e)
    (turn : ∀ t, u t = 0 → (q t = l ∨ q t = r) ∧ a t ≠ 0)
    (ends : u 0 = 0 ∧ u z = 0 ∧ u T = 0)
    (levels : ∀ t ∈ Icc 0 T, l ≤ q t ∧ q t ≤ r)
    (reg : ∀ t ∈ Ioo 0 T, t ≠ z → u t ≠ 0 ∧ l < q t ∧ q t < r)
    (wide : ∀ t, 0 < u t * V t - a t * Q t)
    (qmean : (∫ t in (0:ℝ)..T, q t) = 0)
    (pmean : (∫ t in (0:ℝ)..T, P p (q t)) = p*m*T)
    (tvar : (∫ t in (0:ℝ)..T, e t) = tI)
    (qvar : (∫ t in (0:ℝ)..T, (Q t + q t * e t)) = rI)
    (pvar : (∫ t in (0:ℝ)..T, (P' p (q t) * Q t + P p (q t) * e t)) = p*m*tI) :
    0 < intercept p l r - p*m ∧ 0 < slopeP p l r ∧
      (intercept p l r - p*m)*tI + slopeP p l r * rI < 0 := by
  let A := intercept p l r
  let B := slopeP p l r
  let f := fun t => gap p l r (q t)
  let g := fun t => B - P' p (q t)
  have hT := hz.trans ht
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (dq t).continuousAt
  have cQ : Continuous Q := continuous_iff_continuousAt.mpr fun t => (dQ t).continuousAt
  have cf : Continuous f := by unfold f gap P; fun_prop
  have cg : Continuous g := by unfold g P'; fun_prop
  have cp : Continuous (fun t => P p (q t)) := by unfold P; fun_prop
  have df : ∀ t, HasDerivAt f (g t * u t) t := fun t => gap_deriv (dq t)
  have tr (t : ℝ) (eq : u t = 0) : f t = 0 ∧ a t ≠ 0 := by
    obtain ⟨ho,ha⟩ := turn t eq
    refine ⟨?_,ha⟩
    unfold f
    rw [gap_eq]
    rcases ho with h | h <;> simp [h]
  have hreg (t : ℝ) (ht' : t ∈ Ioo 0 T) (hn : t ≠ z) : u t ≠ 0 ∧ 0 < f t := by
    obtain ⟨hu,h₁,h₂⟩ := reg t ht' hn
    refine ⟨hu, ?_⟩
    unfold f
    rw [gap_eq]
    exact mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)) (by linarith only [hl,hr,h₁])
  have hpos : 0 < ∫ t in (0:ℝ)..T, f t := by
    apply intervalIntegral.integral_pos hT cf.continuousOn
    · intro t ht'
      obtain ⟨h₁,h₂⟩ := levels t ⟨ht'.1.le,ht'.2⟩
      unfold f
      rw [gap_eq]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂))
        (by linarith only [hl,hr,h₁])
    obtain ⟨y,hy,hy'⟩ := exists_between hz
    exact ⟨y, ⟨hy.le,(hy'.trans ht).le⟩,(hreg y ⟨hy,hy'.trans ht⟩ hy'.ne).2⟩
  have hf : (∫ t in (0:ℝ)..T, f t) = (A-p*m)*T := by
    change (∫ t in (0:ℝ)..T, (A + B*q t - P p (q t))) = _
    have cB : Continuous (fun t => B * q t) := continuous_const.mul cq
    have cA : Continuous (fun t => A + B * q t) := continuous_const.add cB
    rw [intervalIntegral.integral_sub (cA.intervalIntegrable 0 T)
      (cp.intervalIntegrable 0 T), intervalIntegral.integral_add
      (intervalIntegrable_const) (cB.intervalIntegrable 0 T),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, qmean, pmean, smul_eq_mul]
    ring
  rw [hf] at hpos
  refine ⟨pos_of_mul_pos_left hpos hT.le, slope_pos hp hl hr, ?_⟩
  have h₁ := arc hz df du dQ cg ce tr ⟨ends.1,ends.2.1⟩
    (fun t h => hreg t ⟨h.1,h.2.trans ht⟩ h.2.ne) wide
  have h₂ := arc ht df du dQ cg ce tr ⟨ends.2.1,ends.2.2⟩
    (fun t h => hreg t ⟨hz.trans h.1,h.2⟩ h.1.ne') wide
  have cj : Continuous (fun t => g t * Q t + f t * e t) := (cg.mul cQ).add (cf.mul ce)
  have hneg := add_neg h₁ h₂
  rw [intervalIntegral.integral_add_adjacent_intervals (cj.intervalIntegrable 0 z)
      (cj.intervalIntegrable z T)] at hneg
  have rewriteJ : (fun t => g t * Q t + f t * e t) =
      (fun t => A*e t + B*(Q t + q t * e t) - (P' p (q t)*Q t + P p (q t)*e t)) := by
    funext t
    dsimp [g,f,gap,A,B]
    ring
  have c₁ : Continuous (fun t => A*e t) := continuous_const.mul ce
  have c₂ : Continuous (fun t => B*(Q t + q t * e t)) := continuous_const.mul (cQ.add (cq.mul ce))
  have c₀ : Continuous (fun t => A*e t + B*(Q t + q t * e t)) := c₁.add c₂
  have c₃ : Continuous (fun t => P' p (q t)*Q t + P p (q t)*e t) := by
    unfold P P'
    fun_prop
  rw [rewriteJ, intervalIntegral.integral_sub (c₀.intervalIntegrable 0 T)
        (c₃.intervalIntegrable 0 T), intervalIntegral.integral_add (c₁.intervalIntegrable 0 T)
        (c₂.intervalIntegrable 0 T), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, tvar, qvar, pvar] at hneg
  change (A - p*m)*tI + B*rI < 0
  linarith only [hneg]

#print axioms chord_inequality
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Chord
