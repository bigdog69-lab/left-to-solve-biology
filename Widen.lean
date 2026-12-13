import Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The widening determinant of the Perron slope along a neutral periodic orbit.
The assumptions specify orbital and first variation data. No sign of the
determinant or of a period derivative is assumed.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Widen

open Function

/-- Strict positivity for a periodic solution of f' + f = g. -/
theorem filter_pos {T : ℝ} {f g : ℝ → ℝ} (hT : 0 < T) (hper : Periodic f T)
    (hd : ∀ t, HasDerivAt f (g t - f t) t) (hgn : ∀ t, 0 ≤ g t)
    (hgp : ∃ u, 0 < g u) : ∀ t, 0 < f t := by
  have hinc : Monotone (fun t => Real.exp t * f t) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun t => Real.exp t * g t)
    · intro t
      apply ((Real.hasDerivAt_exp t).mul (hd t)).congr_deriv
      ring
    · exact fun t => mul_nonneg (Real.exp_pos t).le (hgn t)
  have hn (t : ℝ) : 0 ≤ f t := by
    have cmp := hinc (show t ≤ t + T by linarith)
    simp only [hper t] at cmp
    have e : Real.exp t < Real.exp (t + T) := Real.exp_lt_exp.mpr (by linarith)
    by_contra! bad
    exact (mul_lt_mul_of_neg_right e bad).not_ge cmp
  obtain ⟨u, hu⟩ := hgp
  have hp : 0 < f u := by
    by_contra! bad
    have hm : IsLocalMin f u := Filter.Eventually.of_forall fun x => bad.trans (hn x)
    linarith only [hm.hasDerivAt_eq_zero (hd u), hu, bad]
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt ((u - t) / T)
  have ht : u ≤ t + n * T := by linarith only [(div_lt_iff₀ hT).mp hn]
  have cmp := hinc ht
  simp only [hper.nat_mul n t] at cmp
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp ((mul_pos (Real.exp_pos u) hp).trans_le cmp)

/-- Here x denotes pX. d denotes a physical time derivative. -/
structure Orbit where
  T : ℝ
  p : ℝ
  x : ℝ → ℝ
  v : ℝ → ℝ
  a : ℝ → ℝ
  q : ℝ → ℝ
  U : ℝ → ℝ
  W : ℝ → ℝ
  posT : 0 < T
  posx : ∀ t, 0 < x t
  posW : ∀ t, 0 < W t
  perx : Periodic x T
  perv : Periodic v T
  pera : Periodic a T
  perq : Periodic q T
  perU : Periodic U T
  perW : Periodic W T
  trough : ∃ t, v t = 0
  moves : ∃ t, v t ≠ 0
  hx : ∀ t, HasDerivAt x (x t * v t) t
  hv : ∀ t, HasDerivAt v (a t) t
  ha : ∀ t, HasDerivAt a (q t * a t - U t * v t) t
  hq : ∀ t, HasDerivAt q (U t - p - q t - q t ^ 2) t
  hU : ∀ t, HasDerivAt U (x t - (1 + q t) * U t) t
  hW : ∀ t, HasDerivAt W (q t * W t) t

namespace Orbit

def dq (o : Orbit) (t : ℝ) := o.U t - o.p - o.q t - o.q t ^ 2
def dU (o : Orbit) (t : ℝ) := o.x t - (1 + o.q t) * o.U t
def ddq (o : Orbit) (t : ℝ) := o.dU t - (1 + 2 * o.q t) * o.dq t
def ddU (o : Orbit) (t : ℝ) := o.x t * o.v t - (1 + o.q t) * o.dU t - o.U t * o.dq t
def E (o : Orbit) (t : ℝ) := o.dU t * o.v t - o.dq t * o.a t

theorem hdq (o : Orbit) (t : ℝ) : HasDerivAt o.dq (o.ddq t) t := by
  apply ((((o.hU t).sub_const o.p).sub (o.hq t)).sub ((o.hq t).pow 2)).congr_deriv
  simp only [ddq, dq, dU]
  ring

theorem hdU (o : Orbit) (t : ℝ) : HasDerivAt o.dU (o.ddU t) t := by
  apply ((o.hx t).sub (((o.hq t).const_add 1).mul (o.hU t))).congr_deriv
  simp only [ddU, dq, dU]
  ring

theorem hE (o : Orbit) (t : ℝ) :
    HasDerivAt o.E (o.x t * o.v t ^ 2 - (1 + o.q t) * o.E t) t := by
  apply (((o.hdU t).mul (o.hv t)).sub ((o.hdq t).mul (o.ha t))).congr_deriv
  simp only [E, ddq, ddU]
  ring

theorem perE (o : Orbit) : Periodic o.E o.T := by
  intro t
  simp only [E, dq, dU, o.perx t, o.perv t, o.pera t, o.perq t, o.perU t]

theorem posE (o : Orbit) (t : ℝ) : 0 < o.E t := by
  let f := fun t => o.E t * o.W t
  let g := fun t => o.x t * o.v t ^ 2 * o.W t
  have hf : ∀ u, HasDerivAt f (g u - f u) u := by
    intro u
    apply ((o.hE u).mul (o.hW u)).congr_deriv
    simp only [g, f]
    ring
  have hg : ∀ u, 0 ≤ g u :=
    fun u => mul_nonneg (mul_nonneg (o.posx u).le (sq_nonneg _)) (o.posW u).le
  obtain ⟨u, hu⟩ := o.moves
  have gp : 0 < g u := mul_pos (mul_pos (o.posx u) (sq_pos_of_ne_zero hu)) (o.posW u)
  have pf : Periodic f o.T := by
    intro u
    simp only [f, o.perE u, o.perW u]
  exact (mul_pos_iff_of_pos_right (o.posW t)).mp (filter_pos o.posT pf hf hg ⟨u, gp⟩ t)

theorem critical (o : Orbit) {t : ℝ} (h : o.dq t = 0) : 0 < o.ddq t * o.v t := by
  simpa only [ddq, E, h, mul_zero, zero_mul, sub_zero] using o.posE t

theorem moving_slope (o : Orbit) : ∃ t, o.dq t ≠ 0 := by
  obtain ⟨t, ht⟩ := o.trough
  refine ⟨t, ?_⟩
  intro hz
  have h := o.critical hz
  rw [ht, mul_zero] at h
  exact (lt_irrefl _ h)
end Orbit

/-- yI,vI,aI are the variations of y,v,a, and qI,UI those of q,U.
rate is the time derivative of the first variation of the time change.
The last two equations linearize a' in the original and factored forms,
with p fixed and mI zero. -/
structure Variation (o : Orbit) where
  yI : ℝ → ℝ
  vI : ℝ → ℝ
  aI : ℝ → ℝ
  qI : ℝ → ℝ
  UI : ℝ → ℝ
  rate : ℝ → ℝ
  perqI : Periodic qI o.T
  perUI : Periodic UI o.T
  orient : ∀ t, o.v t * vI t - o.a t * yI t = o.W t
  fact : ∀ t, aI t = o.q t * vI t - o.U t * yI t
  hqI : ∀ t, HasDerivAt qI
    (UI t - (1 + 2 * o.q t) * qI t + rate t * o.dq t) t
  hUI : ∀ t, HasDerivAt UI
    (o.x t * yI t - (1 + o.q t) * UI t - o.U t * qI t + rate t * o.dU t) t
  orig : ∀ t, HasDerivAt aI
    (-aI t - o.p * vI t - o.x t * yI t + rate t * (o.q t * o.a t - o.U t * o.v t)) t
  prod : ∀ t, HasDerivAt aI
    (o.q t * aI t - o.U t * vI t + o.a t * qI t - o.v t * UI t +
      rate t * (o.q t * o.a t - o.U t * o.v t)) t

namespace Variation

def D {o : Orbit} (z : Variation o) (t : ℝ) := o.dq t * z.UI t - o.dU t * z.qI t
def R {o : Orbit} (z : Variation o) (t : ℝ) := o.dq t * z.yI t - o.v t * z.qI t
def F {o : Orbit} (z : Variation o) (t : ℝ) := z.D t * o.W t ^ 2 / o.E t
def forcing (o : Orbit) (t : ℝ) := o.x t * o.dq t ^ 2 * o.W t ^ 3 / o.E t ^ 2

theorem lin {o : Orbit} (z : Variation o) (t : ℝ) :
    o.v t * z.UI t - o.a t * z.qI t + o.dq t * z.vI t - o.dU t * z.yI t = 0 := by
  have h := (z.orig t).unique (z.prod t)
  rw [z.fact t] at h
  unfold Orbit.dq Orbit.dU
  linear_combination h

theorem cofactor {o : Orbit} (z : Variation o) (t : ℝ) :
    o.E t * z.R t = o.dq t ^ 2 * o.W t + o.v t ^ 2 * z.D t := by
  unfold Orbit.E R D
  rw [← z.orient t]
  linear_combination -(o.v t * o.dq t) * z.lin t

theorem hD {o : Orbit} (z : Variation o) (t : ℝ) :
    HasDerivAt z.D (o.x t * z.R t - (2 + 3 * o.q t) * z.D t) t := by
  apply (((o.hdq t).mul (z.hUI t)).sub ((o.hdU t).mul (z.hqI t))).congr_deriv
  simp only [Orbit.ddq, Orbit.ddU, D, R]
  ring

theorem hF {o : Orbit} (z : Variation o) (t : ℝ) :
    HasDerivAt z.F (forcing o t - z.F t) t := by
  have he := o.posE t
  apply (((z.hD t).mul ((o.hW t).pow 2)).div (o.hE t) he.ne').congr_deriv
  simp only [forcing, F, Pi.mul_apply, Pi.pow_apply]
  field_simp
  linear_combination (o.x t * o.W t ^ 2) * z.cofactor t

theorem perF {o : Orbit} (z : Variation o) : Periodic z.F o.T := by
  intro t
  simp only [F, D, Orbit.dq, Orbit.dU, o.perE t, o.perW t, o.perx t, o.perq t,
    o.perU t, z.perqI t, z.perUI t]

theorem posD {o : Orbit} (z : Variation o) (t : ℝ) : 0 < z.D t := by
  have hn (u : ℝ) : 0 ≤ forcing o u := by
    unfold forcing
    have hx := o.posx u
    have hw := o.posW u
    positivity
  obtain ⟨u, hq⟩ := o.moving_slope
  have hp : 0 < forcing o u := by
    unfold forcing
    have hx := o.posx u
    have hw := o.posW u
    have he := o.posE u
    positivity
  have hf := filter_pos o.posT z.perF z.hF hn ⟨u, hp⟩ t
  exact (mul_pos_iff_of_pos_right (pow_pos (o.posW t) 2)).mp
    ((div_pos_iff_of_pos_right (o.posE t)).mp hf)

/-- The determinant q' δ(q') − q'' δq is strictly positive. The rate
of the time shift cancels, since δ(q') means variation of the physical
derivative evaluated at the shifted time. -/
theorem widening {o : Orbit} (z : Variation o) (t : ℝ) :
    0 < o.dq t * (z.UI t - (1 + 2 * o.q t) * z.qI t) - o.ddq t * z.qI t := by
  have h := z.posD t
  unfold D at h
  unfold Orbit.ddq
  linarith only [h]

#print axioms Orbit.critical
#print axioms cofactor
#print axioms hF
#print axioms widening

end Variation
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Widen
