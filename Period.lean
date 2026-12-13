import Widen
import Coefficient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The period estimate in a general moving time coordinate, using the
two cofactors in Widen. The pointwise bound on q' is an input.
No differentiated moment identity is assumed.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Period
open Widen Coefficient Function MeasureTheory

def A {o : Orbit} (z : Variation o) (t : ℝ) := (o.U t - o.p) * z.yI t - (1 + o.q t) * z.qI t -
  z.UI t - (1 + o.q t)*z.vI t
def Rdot {o : Orbit} (z : Variation o) (t : ℝ) := 2*(o.dq t * z.vI t - o.a t * z.qI t) - (1+2*o.q t)*z.R t
def P (p q : ℝ) := (1+q)*(q^2+q+p)
def P' (p q : ℝ) := 3*q^2+4*q+1+p

theorem hR {o : Orbit} (z : Variation o) (hy : ∀ t, HasDerivAt z.yI (z.vI t + z.rate t * o.v t) t) (t : ℝ) :
    HasDerivAt z.R (Rdot z t) t := by
  apply (((o.hdq t).mul (hy t)).sub ((o.hv t).mul (z.hqI t))).congr_deriv
  simp only [Orbit.ddq, Rdot, Variation.R]
  linear_combination -z.lin t

theorem hA {o : Orbit} (z : Variation o) {m : ℝ}
    (motion : ∀ t, o.q t * o.a t - o.U t * o.v t = -o.a t - o.p * o.v t - o.x t + o.p * m)
    (hy : ∀ t, HasDerivAt z.yI (z.vI t + z.rate t * o.v t) t)
    (hvI : ∀ t, HasDerivAt z.vI (z.aI t + z.rate t * o.a t) t) (t : ℝ) :
    HasDerivAt (A z) (P' o.p (o.q t)*z.qI t + (P o.p (o.q t)-o.p*m)*z.rate t) t := by
  have hs := (o.hq t).const_add 1
  apply ((((((o.hU t).sub_const o.p).mul (hy t)).sub
    (hs.mul (z.hqI t))).sub (z.hUI t)).sub (hs.mul (hvI t))).congr_deriv
  simp only [Orbit.dq, Orbit.dU, P, P', z.fact t]
  linear_combination -z.rate t * motion t

theorem split {o : Orbit} (z : Variation o) {m : ℝ}
    (motion : ∀ t, o.q t * o.a t - o.U t * o.v t = -o.a t - o.p * o.v t - o.x t + o.p * m)
    (t : ℝ) :
    (P o.p (o.q t)-o.p*m)*z.qI t - o.dq t*A z t =
      z.D t + ((1+o.q t)/2-o.dq t)*z.R t + (1+o.q t)/2*Rdot z t := by
  simp only [P, A, Variation.D, Variation.R, Rdot, Orbit.dq, Orbit.dU]
  linear_combination z.qI t * motion t

private theorem weighted_algebra {p m d q Q e u A₀ R R' D w w' h h' : ℝ}
    (he : w*(P p q-p*m) = q-d) (hd : w'*(P p q-p*m)+w*P' p q = 1)
    (hh : h = (1+q)*w'+2*w)
    (hs : (P p q-p*m)*Q-u*A₀ = D+((1+q)/2-u)*R+(1+q)/2*R') :
    w'*u*A₀ + w*(P' p q*Q + (P p q-p*m)*e) +
      ((h'*u/2 - w'*u)*R + (h/2-w)*R') =
      Q+(q-d)*e + (-w')*D + (-(1+q)*w'+u*h')*R/2 := by
  rw [hh]
  linear_combination e*he + Q*hd - w'*hs

def prim {o : Orbit} (z : Variation o) (d k t : ℝ) := psi d k (o.q t)*A z t +
  (theta d k (o.q t)/2 - psi d k (o.q t))*z.R t

private theorem prim_derivative {o : Orbit} (z : Variation o) {m d k : ℝ}
    (he : (1+d)*(d^2+d+o.p) = o.p*m) (hk : k = d^2+d+o.p)
    (motion : ∀ t, o.q t * o.a t - o.U t * o.v t = -o.a t - o.p * o.v t - o.x t + o.p * m)
    (hy : ∀ t, HasDerivAt z.yI (z.vI t + z.rate t * o.v t) t)
    (hvI : ∀ t, HasDerivAt z.vI (z.aI t + z.rate t * o.a t) t)
    (t : ℝ) (hden : 0 < denom d k (1+o.q t)) :
    HasDerivAt (prim z d k) (z.qI t + (o.q t-d)*z.rate t +
      (-deriv (psi d k) (o.q t))*z.D t +
      (-(1+o.q t)*deriv (psi d k) (o.q t) + o.dq t*deriv (theta d k) (o.q t))*z.R t/2) t := by
  have hw : HasDerivAt (psi d k) (deriv (psi d k) (o.q t)) (o.q t) :=
    (psi_deriv hden).differentiableAt.hasDerivAt
  have ht : HasDerivAt (theta d k) (deriv (theta d k) (o.q t)) (o.q t) :=
    (theta_deriv hden).differentiableAt.hasDerivAt
  have e1 : P o.p (o.q t) - o.p*m = (o.q t-d)*denom d k (1+o.q t) := by
    rw [← he,hk]
    unfold P denom
    ring
  have e2 : psi d k (o.q t)*(P o.p (o.q t)-o.p*m) = o.q t-d := by
    rw [e1]
    unfold psi
    field_simp
  have e3 : deriv (psi d k) (o.q t)*(P o.p (o.q t)-o.p*m)+psi d k (o.q t)*P' o.p (o.q t) = 1 := by
    rw [e1, (psi_deriv hden).deriv]
    unfold psi
    field_simp
    rw [hk]
    unfold denom P'
    ring
  have dw := hw.comp t (o.hq t)
  have dh := ht.comp t (o.hq t)
  apply ((dw.mul (hA z motion hy hvI t)).add
    (((dh.div_const 2).sub dw).mul (hR z hy t))).congr_deriv
  simp only [Function.comp_apply, Pi.sub_apply]
  exact weighted_algebra e2 e3 (theta_eq hden) (split z motion t)

theorem estimate_of_weight {o : Orbit} (z : Variation o) {m d : ℝ} (hp0 : 0 < o.p) (hd : 0 < d) (he : (1+d)*(d^2+d+o.p) = o.p*m)
    (hs0 : ∀ t, 0 < 1+o.q t)
    (weight : ∀ t, 0 < -(1+o.q t)*deriv (psi d (d^2+d+o.p)) (o.q t) +
      o.dq t*deriv (theta d (d^2+d+o.p)) (o.q t))
    (motion : ∀ t, o.q t * o.a t - o.U t * o.v t = -o.a t - o.p * o.v t - o.x t + o.p * m)
    (py : Periodic z.yI o.T) (pv : Periodic z.vI o.T)
    (hy : ∀ t, HasDerivAt z.yI (z.vI t + z.rate t * o.v t) t)
    (hvI : ∀ t, HasDerivAt z.vI (z.aI t + z.rate t * o.a t) t)
    (ce : Continuous z.rate) :
    (∫ t in (0:ℝ)..o.T, (z.qI t + o.q t * z.rate t)) < d*(∫ t in (0:ℝ)..o.T, z.rate t) := by
  let k := d^2+d+o.p
  have per : Periodic (prim z d k) o.T := by
    intro t
    simp only [prim, A, Variation.R, Orbit.dq, o.perU t, o.perq t, o.perv t, z.perqI t,
      z.perUI t, py t, pv t]
  let f := fun t => z.qI t + o.q t * z.rate t
  let j := fun t => f t - d*z.rate t
  have cf : Continuous f := by
    have cq : Continuous o.q := continuous_iff_continuousAt.mpr fun t => (o.hq t).continuousAt
    exact (continuous_iff_continuousAt.mpr fun t => (z.hqI t).continuousAt).add (cq.mul ce)
  have cj : Continuous j := cf.sub (continuous_const.mul ce)
  let F := fun t => ∫ s in (0:ℝ)..t, j s
  have dF (t : ℝ) : HasDerivAt F (j t) t :=
    intervalIntegral.integral_hasDerivAt_right (cj.intervalIntegrable 0 t)
      cj.aestronglyMeasurable.stronglyMeasurableAtFilter cj.continuousAt
  have inc : StrictMono (fun t => prim z d k t - F t) := by
    apply strictMono_of_deriv_pos
    intro t
    have hs : 0 < 1+o.q t := hs0 t
    have den : 0 < denom d k (1+o.q t) := by unfold denom k; positivity
    have hw : 0 < -deriv (psi d k) (o.q t) := by
      rw [(psi_deriv den).deriv, neg_neg]
      positivity
    have hw' := weight t
    have hr : 0 ≤ z.R t := by
      have pos := z.posD t
      have pos' := o.posW t
      apply nonneg_of_mul_nonneg_right _ (o.posE t)
      rw [z.cofactor]
      positivity
    have hd' := (prim_derivative z he (show k = d^2+d+o.p from rfl) motion hy hvI t den).sub (dF t)
    change 0 < deriv (prim z d k - F) t
    rw [hd'.deriv]
    unfold j f
    linarith only [mul_pos hw (z.posD t), mul_nonneg hw'.le hr]
  have hm' := inc o.posT
  have eq : prim z d k o.T = prim z d k 0 := by simpa using per 0
  simp only [eq, F, intervalIntegral.integral_same, sub_zero, lt_sub_iff_add_lt] at hm'
  change (∫ t in (0:ℝ)..o.T, f t) < _
  have hn : (∫ t in (0:ℝ)..o.T, j t) < 0 := by linarith only [hm']
  unfold j at hn
  have cd : Continuous (fun t => d*z.rate t) := continuous_const.mul ce
  rw [intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cd.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hn
  exact sub_neg.mp hn

theorem estimate {o : Orbit} (z : Variation o) {b m d : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8) (hp : o.p = b*(1-b))
    (hm : m ≤ 3) (hd : 0 < d) (he : (1+d)*(d^2+d+o.p) = o.p*m)
    (hq : ∀ t, -b < o.q t) (hv : ∀ t, o.dq t < (b+o.q t)*(m-b-o.q t))
    (motion : ∀ t, o.q t * o.a t - o.U t * o.v t = -o.a t - o.p * o.v t - o.x t + o.p * m)
    (py : Periodic z.yI o.T) (pv : Periodic z.vI o.T)
    (hy : ∀ t, HasDerivAt z.yI (z.vI t + z.rate t * o.v t) t)
    (hvI : ∀ t, HasDerivAt z.vI (z.aI t + z.rate t * o.a t) t)
    (ce : Continuous z.rate) :
    (∫ t in (0:ℝ)..o.T, (z.qI t + o.q t * z.rate t)) < d*(∫ t in (0:ℝ)..o.T, z.rate t) := by
  have hp0 : 0 < o.p := by rw [hp]; exact mul_pos hb (by linarith only [hb'])
  exact estimate_of_weight z hp0 hd he (fun t => by linarith only [hq t,hb'])
    (fun t => weight_positive hb hb' hp hm hd he rfl (hq t) (hv t))
    motion py pv hy hvI ce

#print axioms estimate
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Period
