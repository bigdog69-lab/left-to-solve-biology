import Widen
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
K1–K3 for a fixed ordered pair of rates b, c = 1-b.  Use the three minors
of the tangent and the physical-time variation. Their positive factorization
is taken in order 1, c, b, so the adjoint entries are A, B, G with
B = (b - ∂)G and A = (c - ∂)B.  At a neutral cycle a maximum principle
for three weighted minors determines their orientation from a single value.

This file assumes differentiable local shooting data and a positive adjoint.
It derives the sign relation for the gain derivative. In particular the
vanishing of this derivative at neutrality is not an input.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Orientation

open Set Filter Function Topology MeasureTheory

/-- Trajectory, adjoint and variation jet at one parameter value. Here x = pX.
h, i, j are variations at fixed physical time of log(X), v, a.
The time origin is a trough. -/
structure Sample where
  T : ℝ
  shift : ℝ
  x : ℝ → ℝ
  v : ℝ → ℝ
  a : ℝ → ℝ
  A : ℝ → ℝ
  B : ℝ → ℝ
  G : ℝ → ℝ
  h : ℝ → ℝ
  i : ℝ → ℝ
  j : ℝ → ℝ

namespace Sample

def p (b : ℝ) := b * (1 - b)
def g (s : Sample) (m b t : ℝ) := -s.a t - p b * s.v t - s.x t + p b * m

/-- Equations at gain m, Perron multiplier ρ, gain derivative μ.
The common shift in the jet boundary conditions is minus the period derivative. -/
structure Equations (s : Sample) (m b ρ μ : ℝ) : Prop where
  hb : 0 < b
  hb' : b ≤ 1/2
  hm : 1 < m
  hr : 0 < ρ
  hT : 0 < s.T
  trough : s.v 0 = 0
  up : 0 < s.a 0
  posx : ∀ t, 0 < s.x t
  posA : ∀ t, 0 < s.A t
  posB : ∀ t, 0 < s.B t
  posG : ∀ t, 0 < s.G t
  px : Periodic s.x s.T
  pv : Periodic s.v s.T
  pa : Periodic s.a s.T
  eA : ∀ t, s.A (t+s.T) = ρ⁻¹ * s.A t
  eB : ∀ t, s.B (t+s.T) = ρ⁻¹ * s.B t
  eG : ∀ t, s.G (t+s.T) = ρ⁻¹ * s.G t
  eh : ∀ t, s.h (t+s.T) = s.h t + s.shift * s.v t
  ei : ∀ t, s.i (t+s.T) = s.i t + s.shift * s.a t
  ej : ∀ t, s.j (t+s.T) = s.j t + s.shift * s.g m b t
  dx : ∀ t, HasDerivAt s.x (s.x t * s.v t) t
  dv : ∀ t, HasDerivAt s.v (s.a t) t
  da : ∀ t, HasDerivAt s.a (s.g m b t) t
  dA : ∀ t, HasDerivAt s.A (s.A t - s.x t * s.G t) t
  dB : ∀ t, HasDerivAt s.B ((1-b) * s.B t - s.A t) t
  dG : ∀ t, HasDerivAt s.G (b * s.G t - s.B t) t
  dh : ∀ t, HasDerivAt s.h (s.i t) t
  di : ∀ t, HasDerivAt s.i (s.j t) t
  dj : ∀ t, HasDerivAt s.j (p b * μ - s.j t - p b * s.i t - s.x t * s.h t) t

def W (s : Sample) (t : ℝ) := s.v t * s.i t - s.a t * s.h t
def U (s : Sample) (m b t : ℝ) := s.v t * s.j t - s.g m b t * s.h t
def V (s : Sample) (m b t : ℝ) := s.a t * s.j t - s.g m b t * s.i t
def C (s : Sample) (m b t : ℝ) := s.U m b t + s.W t
def D (s : Sample) (m b t : ℝ) := s.V m b t + (1-b)*s.U m b t + (1-b)^2*s.W t
def H (s : Sample) (b t : ℝ) := s.B t * s.v t + s.G t * (s.a t + (1-b)*s.v t)
def L (s : Sample) (m b t : ℝ) :=
  s.A t * s.W t + s.B t * s.C m b t + s.G t * s.D m b t

def w (s : Sample) (b t : ℝ) :=
  s.G t * s.a t ^ 2 +
    (s.A t/2 + 3*p b*(s.B t + (1/2-b)*s.G t))*s.v t ^ 2

/-- The three minors for 3 + tv, with the terms linear in t cancelled. -/
def W₀ (s : Sample) (t : ℝ) := s.v t ^ 2 - 3*s.a t
def U₀ (s : Sample) (m b t : ℝ) := 2*s.v t*s.a t - 3*s.g m b t
def V₀ (s : Sample) (m b t : ℝ) := 2*s.a t ^ 2 - s.g m b t * s.v t
def C₀ (s : Sample) (m b t : ℝ) := s.U₀ m b t + s.W₀ t
def D₀ (s : Sample) (m b t : ℝ) := s.V₀ m b t + (1-b)*s.U₀ m b t + (1-b)^2*s.W₀ t
def P (s : Sample) (m b t : ℝ) :=
  s.A t * s.W₀ t + s.B t * s.C₀ m b t + s.G t * s.D₀ m b t +
    (((1-b)*s.G t+s.B t)/2 + p b*s.G t)*s.v t ^ 2

def J (s : Sample) (m b μ t : ℝ) := 3*m*s.L m b t - μ*s.P m b t

namespace Equations

theorem dg {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) :
    HasDerivAt (s.g m b) (-s.g m b t - p b * s.a t - s.x t * s.v t) t := by
  apply ((((e.da t).neg.sub ((e.dv t).const_mul (p b))).sub (e.dx t)).add_const
    (p b*m)).congr_deriv
  ring

theorem dW {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : HasDerivAt s.W (s.C m b t - s.W t) t := by
  apply (((e.dv t).mul (e.di t)).sub ((e.da t).mul (e.dh t))).congr_deriv
  unfold C W U
  ring

theorem dU {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : HasDerivAt (s.U m b)
    (s.V m b t - s.U m b t - p b*s.W t + p b*μ*s.v t) t := by
  apply (((e.dv t).mul (e.dj t)).sub ((e.dg t).mul (e.dh t))).congr_deriv
  unfold U V W
  ring

theorem dV {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : HasDerivAt (s.V m b)
    (-s.V m b t + s.x t*s.W t + p b*μ*s.a t) t := by
  apply (((e.da t).mul (e.dj t)).sub ((e.dg t).mul (e.di t))).congr_deriv
  unfold V W
  ring

theorem dC {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : HasDerivAt (s.C m b)
    (s.D m b t - (1-b)*s.C m b t + p b*μ*s.v t) t := by
  apply ((e.dU t).add (e.dW t)).congr_deriv
  unfold C D p
  ring

theorem dD {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : HasDerivAt (s.D m b)
    (s.x t*s.W t - b*s.D m b t + p b*μ*(s.a t + (1-b)*s.v t)) t := by
  apply (((e.dV t).add ((e.dU t).const_mul (1-b))).add
    ((e.dW t).const_mul ((1-b)^2))).congr_deriv
  unfold D C p
  ring

theorem dL {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : HasDerivAt (s.L m b) (p b*μ*s.H b t) t := by
  apply ((((e.dA t).mul (e.dW t)).add ((e.dB t).mul (e.dC t))).add
    ((e.dG t).mul (e.dD t))).congr_deriv
  unfold H
  ring

theorem dW₀ {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : HasDerivAt s.W₀ (s.C₀ m b t - s.W₀ t) t := by
  apply (((e.dv t).pow 2).sub ((e.da t).const_mul 3)).congr_deriv
  unfold C₀ W₀ U₀
  ring

def forcing (s : Sample) (m b t : ℝ) := 3*p b*m - s.a t - 2*p b*s.v t

theorem dU₀ {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : HasDerivAt (s.U₀ m b)
    (s.V₀ m b t - s.U₀ m b t - p b*s.W₀ t + forcing s m b t*s.v t) t := by
  apply ((((e.dv t).const_mul 2).mul (e.da t)).sub
    ((e.dg t).const_mul 3)).congr_deriv
  unfold U₀ V₀ W₀ forcing g
  ring

theorem dV₀ {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : HasDerivAt (s.V₀ m b)
    (-s.V₀ m b t + s.x t*s.W₀ t + forcing s m b t*s.a t) t := by
  apply ((((e.da t).pow 2).const_mul 2).sub ((e.dg t).mul (e.dv t))).congr_deriv
  unfold V₀ W₀ forcing g
  ring

theorem dC₀ {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : HasDerivAt (s.C₀ m b)
    (s.D₀ m b t - (1-b)*s.C₀ m b t + forcing s m b t*s.v t) t := by
  apply ((e.dU₀ t).add (e.dW₀ t)).congr_deriv
  unfold C₀ D₀ p
  ring

theorem dD₀ {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : HasDerivAt (s.D₀ m b)
    (s.x t*s.W₀ t - b*s.D₀ m b t + forcing s m b t*(s.a t + (1-b)*s.v t)) t := by
  apply (((e.dV₀ t).add ((e.dU₀ t).const_mul (1-b))).add
    ((e.dW₀ t).const_mul ((1-b)^2))).congr_deriv
  unfold D₀ C₀ p
  ring

theorem dP {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : HasDerivAt (s.P m b) (3*p b*m*s.H b t - s.w b t) t := by
  have dR := ((((e.dG t).const_mul (1-b)).add (e.dB t)).div_const 2).add
    ((e.dG t).const_mul (p b))
  apply (((((e.dA t).mul (e.dW₀ t)).add ((e.dB t).mul (e.dC₀ t))).add
    ((e.dG t).mul (e.dD₀ t))).add (dR.mul ((e.dv t).pow 2))).congr_deriv
  unfold H w forcing p
  simp only [Pi.add_apply, Pi.pow_apply]
  ring

theorem dJ {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : HasDerivAt (s.J m b μ) (μ*s.w b t) t := by
  apply (((e.dL t).const_mul (3*m)).sub ((e.dP t).const_mul μ)).congr_deriv
  ring

theorem pg {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) : Periodic (s.g m b) s.T := by
  intro t
  simp only [g, e.pa t, e.pv t, e.px t]

theorem pW {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) : Periodic s.W s.T := by
  intro t
  simp only [W, e.pv t, e.pa t, e.eh t, e.ei t]
  ring

theorem pU {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) : Periodic (s.U m b) s.T := by
  intro t
  simp only [U, e.pv t, e.pg t, e.eh t, e.ej t]
  ring

theorem pV {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) : Periodic (s.V m b) s.T := by
  intro t
  simp only [V, e.pa t, e.pg t, e.ei t, e.ej t]
  ring

theorem pC {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) : Periodic (s.C m b) s.T := by
  intro t
  simp only [C, e.pU t, e.pW t]

theorem pD {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) : Periodic (s.D m b) s.T := by
  intro t
  simp only [D, e.pV t, e.pU t, e.pW t]

theorem eL {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : s.L m b (t+s.T) = ρ⁻¹ * s.L m b t := by
  simp only [L, e.eA t, e.eB t, e.eG t, e.pW t, e.pC t, e.pD t]
  ring

theorem eP {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : s.P m b (t+s.T) = ρ⁻¹ * s.P m b t := by
  simp only [P, C₀, D₀, W₀, U₀, V₀, e.eA t, e.eB t, e.eG t, e.pg t, e.pv t, e.pa t]
  ring

theorem eJ {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (t : ℝ) : s.J m b μ (t+s.T) = ρ⁻¹ * s.J m b μ t := by
  simp only [J, e.eL t, e.eP t]
  ring

theorem continuous_w {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) : Continuous (s.w b) := by
  have cG := continuous_iff_continuousAt.mpr fun t => (e.dG t).continuousAt
  have cA := continuous_iff_continuousAt.mpr fun t => (e.dA t).continuousAt
  have cB := continuous_iff_continuousAt.mpr fun t => (e.dB t).continuousAt
  have ca := continuous_iff_continuousAt.mpr fun t => (e.da t).continuousAt
  have cv := continuous_iff_continuousAt.mpr fun t => (e.dv t).continuousAt
  unfold w
  fun_prop

theorem integral_pos {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) : 0 < ∫ t in (0:ℝ)..s.T, s.w b t := by
  apply intervalIntegral.integral_pos e.hT e.continuous_w.continuousOn
  · intro t _
    have hp : 0 < p b := mul_pos e.hb (by linarith only [e.hb'])
    have hb : 0 ≤ 1/2-b := sub_nonneg.mpr e.hb'
    have hA := e.posA t
    have hB := e.posB t
    have hG := e.posG t
    unfold w
    positivity
  · refine ⟨0, ⟨le_rfl, e.hT.le⟩, ?_⟩
    simp only [w, e.trough, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact mul_pos (e.posG 0) (pow_pos e.up _)

/-- The gain derivative identity at neutral and nonneutral points. -/
theorem K3 {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) : (ρ⁻¹ - 1)*s.J m b μ 0 = μ * (∫ t in (0:ℝ)..s.T, s.w b t) := by
  have hj := e.eJ 0
  rw [zero_add] at hj
  have cw : Continuous (fun t => μ * s.w b t) := continuous_const.mul e.continuous_w
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := s.J m b μ) (f' := fun t => μ * s.w b t)
    (fun t _ => e.dJ t) (cw.intervalIntegrable 0 s.T)
  rw [hj, intervalIntegral.integral_const_mul] at hi
  rw [hi]
  ring

/-- No unit gain column solves the neutral shooting equations, even
with a free period variation. -/
theorem neutral {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (hr : ρ = 1) : μ = 0 := by
  have h := e.K3
  rw [hr, inv_one, sub_self, zero_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_right e.integral_pos.ne'

theorem factor_at {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (h : 0 < s.J m b μ 0) :
    ∃ θ : ℝ, 0 < θ ∧ μ = θ * (1-ρ) := by
  let I := ∫ t in (0:ℝ)..s.T, s.w b t
  have hI : 0 < I := e.integral_pos
  have hr := e.hr
  refine ⟨s.J m b μ 0 / (ρ * I), by positivity, ?_⟩
  have he : (ρ⁻¹ - 1)*s.J m b μ 0 = μ * I := e.K3
  field_simp at he ⊢
  linarith only [he]

end Equations

/-! A maximum principle for three conservative, directed fluxes. At a
positive global maximum its predecessor is positive as well. If the global
minimum is negative, the analogous statement there has the opposite sign.
This would force the common total to be both above and below max + min. -/

private def Upper (f g h : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ t, f t ≤ M ∧ g t ≤ M ∧ h t ≤ M

private theorem peak {T S : ℝ} {f g h u v w : ℝ → ℝ} (hT : 0 < T)
    (pf : Periodic f T) (pg : Periodic g T) (ph : Periodic h T)
    (df : ∀ t, HasDerivAt f (u t) t) (dg : ∀ t, HasDerivAt g (v t) t)
    (dh : ∀ t, HasDerivAt h (w t) t)
    (sf : ∀ t, u t = 0 → 0 < f t → 0 < g t)
    (sg : ∀ t, v t = 0 → 0 < g t → 0 < h t)
    (sh : ∀ t, w t = 0 → 0 < h t → 0 < f t)
    (sum : ∀ t, f t + g t + h t = S) :
    ∃ M : ℝ, Upper f g h M ∧ (0 < M → ∀ N, Upper (-f) (-g) (-h) N → M-N < S) := by
  let r := fun t => max (f t) (max (g t) (h t))
  have cf := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  have cg := continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt
  have ch := continuous_iff_continuousAt.mpr fun t => (dh t).continuousAt
  have cr : Continuous r := cf.max (cg.max ch)
  have pr : Periodic r T := by intro t; simp only [r, pf t, pg t, ph t]
  obtain ⟨x, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_add_of_nonneg_right hT.le : (0:ℝ) ≤ 0+T)) cr.continuousOn
  have ub : Upper f g h (r x) := by
    intro t
    obtain ⟨z,hz,he⟩ := pr.exists_mem_Ioc hT t 0
    have ht : r t ≤ r x := he.trans_le (isMaxOn_iff.mp hmax z ⟨hz.1.le,hz.2⟩)
    exact ⟨(le_max_left _ _).trans ht, (le_max_left _ _).trans ((le_max_right _ _).trans ht),
      (le_max_right _ _).trans ((le_max_right _ _).trans ht)⟩
  refine ⟨r x, ub, ?_⟩
  intro pos N lb
  obtain ⟨lf,lg,lh⟩ := lb x
  simp only [Pi.neg_apply] at lf lg lh
  rcases max_choice (f x) (max (g x) (h x)) with a|a
  · have eq : r x = f x := a
    have loc : IsLocalMax f x := Eventually.of_forall fun t => (ub t).1.trans_eq eq
    have sig := sf x (loc.hasDerivAt_eq_zero (df x)) (pos.trans_eq eq)
    linarith only [eq,sig,lh,sum x]
  · rcases max_choice (g x) (h x) with k|k
    · have eq : r x = g x := a.trans k
      have loc : IsLocalMax g x := Eventually.of_forall fun t => (ub t).2.1.trans_eq eq
      have sig := sg x (loc.hasDerivAt_eq_zero (dg x)) (pos.trans_eq eq)
      linarith only [eq,sig,lf,sum x]
    · have eq : r x = h x := a.trans k
      have loc : IsLocalMax h x := Eventually.of_forall fun t => (ub t).2.2.trans_eq eq
      have sig := sh x (loc.hasDerivAt_eq_zero (dh x)) (pos.trans_eq eq)
      linarith only [eq,sig,lg,sum x]

private theorem conservative {T S : ℝ} {f g h u v w : ℝ → ℝ} (hT : 0 < T)
    (pf : Periodic f T) (pg : Periodic g T) (ph : Periodic h T)
    (df : ∀ t, HasDerivAt f (u t) t) (dg : ∀ t, HasDerivAt g (v t) t)
    (dh : ∀ t, HasDerivAt h (w t) t)
    (sf : ∀ t, u t = 0 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * f t = b * g t)
    (sg : ∀ t, v t = 0 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * g t = b * h t)
    (sh : ∀ t, w t = 0 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * h t = b * f t)
    (sum : ∀ t, f t + g t + h t = S) :
    (∀ t, 0 ≤ f t ∧ 0 ≤ g t ∧ 0 ≤ h t) ∨ (∀ t, f t ≤ 0 ∧ g t ≤ 0 ∧ h t ≤ 0) := by
  have pos {a b : ℝ} (eq : ∃ i j : ℝ, 0 < i ∧ 0 < j ∧ i*a = j*b) (ha : 0 < a) :
      0 < b := by
    obtain ⟨i,j,hi,hj,he⟩ := eq
    exact pos_of_mul_pos_right ((mul_pos hi ha).trans_eq he) hj.le
  have neg {a b d : ℝ} (eq : d = 0 → ∃ i j : ℝ, 0 < i ∧ 0 < j ∧ i*a = j*b)
      (hz : -d = 0) (ha : 0 < -a) : 0 < -b := by
    obtain ⟨i,j,hi,hj,he⟩ := eq (neg_eq_zero.mp hz)
    exact pos ⟨i,j,hi,hj,by rw [mul_neg, mul_neg, he]⟩ ha
  obtain ⟨M,up,top⟩ := peak hT pf pg ph df dg dh (fun t y => pos (sf t y))
    (fun t y => pos (sg t y)) (fun t y => pos (sh t y)) sum
  have negsum (t : ℝ) : (-f) t + (-g) t + (-h) t = -S := by
    simp only [Pi.neg_apply]
    linarith only [sum t]
  have pn {k : ℝ → ℝ} (pk : Periodic k T) : Periodic (-k) T := by
    intro t
    simp only [Pi.neg_apply, pk t]
  obtain ⟨N,lo,bot⟩ := peak hT (pn pf) (pn pg) (pn ph)
    (fun t => (df t).neg) (fun t => (dg t).neg) (fun t => (dh t).neg)
    (fun t => neg (sf t)) (fun t => neg (sg t)) (fun t => neg (sh t)) negsum
  by_cases un : M ≤ 0
  · right
    intro t
    obtain ⟨a,b,c⟩ := up t
    exact ⟨a.trans un,b.trans un,c.trans un⟩
  left
  have hn : N ≤ 0 := by
    by_contra! hn
    have h₁ := top (lt_of_not_ge un) N lo
    have h₂ := bot hn M (by simpa only [neg_neg] using up)
    linarith only [h₁,h₂]
  intro t
  obtain ⟨a,b,c⟩ := lo t
  exact ⟨neg_nonpos.mp (a.trans hn), neg_nonpos.mp (b.trans hn), neg_nonpos.mp (c.trans hn)⟩

namespace Equations

theorem conserved {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (hr : ρ = 1) (t : ℝ) : s.L m b t = s.L m b 0 := by
  have d (x : ℝ) : HasDerivAt (s.L m b) 0 x := by
    simpa only [e.neutral hr, mul_zero, zero_mul] using e.dL x
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := s.L m b) (f' := fun _ => (0:ℝ)) (fun u _ => d u)
    (intervalIntegrable_const (a := (0:ℝ)) (b := t) (μ := volume))
  rw [intervalIntegral.integral_zero] at hi
  exact sub_eq_zero.mp hi.symm

theorem sign {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (hr : ρ = 1) :
    (∀ t, 0 ≤ s.A t * s.W t ∧ 0 ≤ s.B t * s.C m b t ∧ 0 ≤ s.G t * s.D m b t) ∨
    (∀ t, s.A t * s.W t ≤ 0 ∧ s.B t * s.C m b t ≤ 0 ∧ s.G t * s.D m b t ≤ 0) := by
  let α := fun t => s.A t * s.W t
  let β := fun t => s.B t * s.C m b t
  let γ := fun t => s.G t * s.D m b t
  have pf : Periodic α s.T := by
    intro t
    simp only [α, e.eA t, e.pW t, hr, inv_one, one_mul]
  have pg : Periodic β s.T := by
    intro t
    simp only [β, e.eB t, e.pC t, hr, inv_one, one_mul]
  have ph : Periodic γ s.T := by
    intro t
    simp only [γ, e.eG t, e.pD t, hr, inv_one, one_mul]
  have df (t : ℝ) : HasDerivAt α (s.A t*s.C m b t - s.x t*s.G t*s.W t) t := by
    apply ((e.dA t).mul (e.dW t)).congr_deriv
    ring
  have dg (t : ℝ) : HasDerivAt β (s.B t*s.D m b t - s.A t*s.C m b t) t := by
    apply ((e.dB t).mul (e.dC t)).congr_deriv
    rw [e.neutral hr]
    ring
  have dh (t : ℝ) : HasDerivAt γ (s.x t*s.G t*s.W t - s.B t*s.D m b t) t := by
    apply ((e.dG t).mul (e.dD t)).congr_deriv
    rw [e.neutral hr]
    ring
  refine conservative e.hT pf pg ph df dg dh ?_ ?_ ?_ (e.conserved hr)
  · intro t hz
    refine ⟨s.x t*s.G t*s.B t, s.A t^2,
      mul_pos (mul_pos (e.posx t) (e.posG t)) (e.posB t), pow_pos (e.posA t) _, ?_⟩
    linear_combination -(s.A t*s.B t)*hz
  · intro t hz
    refine ⟨s.A t*s.G t, s.B t^2, mul_pos (e.posA t) (e.posG t), pow_pos (e.posB t) _, ?_⟩
    linear_combination -(s.B t*s.G t)*hz
  · intro t hz
    refine ⟨s.B t*s.A t, s.x t*s.G t^2, mul_pos (e.posB t) (e.posA t),
      mul_pos (e.posx t) (pow_pos (e.posG t) _), ?_⟩
    linear_combination -(s.A t*s.G t)*hz

theorem oriented {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (hr : ρ = 1) (hh : s.h 0 < 0) :
    0 < s.A 0 * s.W 0 ∧
      ∀ t, 0 ≤ s.A t * s.W t ∧ 0 ≤ s.B t * s.C m b t ∧ 0 ≤ s.G t * s.D m b t := by
  have h : 0 < s.A 0 * s.W 0 := by
    rw [W, e.trough, zero_mul, zero_sub]
    exact mul_pos (e.posA 0) (neg_pos.mpr (mul_neg_of_pos_of_neg e.up hh))
  exact ⟨h, (e.sign hr).resolve_right (fun z => h.not_ge (z 0).1)⟩

theorem J_pos {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (hr : ρ = 1) (hh : s.h 0 < 0) : 0 < s.J m b μ 0 := by
  obtain ⟨h,hp⟩ := e.oriented hr hh
  have hL : 0 < s.L m b 0 :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h (hp 0).2.1) (hp 0).2.2
  rw [J, e.neutral hr, zero_mul, sub_zero]
  exact mul_pos (mul_pos (by norm_num) (zero_lt_one.trans e.hm)) hL

theorem kernel {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (hr : ρ = 1) (hh : s.h 0 = 0) (hi : s.i 0 = 0) : s.j 0 = 0 := by
  have h : s.C m b 0 = 0 := by simp only [C, U, W, e.trough, hh, hi, mul_zero, zero_mul, sub_zero, add_zero]
  have hz : s.D m b 0 - (1-b)*s.C m b 0 + p b*μ*s.v 0 = 0 := by
    rcases e.sign hr with pos|neg
    · have hm : IsLocalMin (s.C m b) 0 := Eventually.of_forall fun t =>
        h.trans_le ((mul_nonneg_iff_of_pos_left (e.posB t)).mp (pos t).2.1)
      exact hm.hasDerivAt_eq_zero (e.dC 0)
    · have hm : IsLocalMax (s.C m b) 0 := Eventually.of_forall fun t =>
        le_trans (le_of_not_gt (fun hp => (neg t).2.1.not_gt (mul_pos (e.posB t) hp))) h.ge
      exact hm.hasDerivAt_eq_zero (e.dC 0)
  simp only [h, D, V, U, W, e.trough, hh, hi, mul_zero, zero_mul, sub_zero, add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left e.up.ne'

theorem xmax {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) : ∃ K, ∀ t, s.x t ≤ K := by
  have cx := continuous_iff_continuousAt.mpr fun t => (e.dx t).continuousAt
  obtain ⟨r, _, hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_add_of_nonneg_right e.hT.le : (0:ℝ) ≤ 0+s.T)) cx.continuousOn
  refine ⟨s.x r, fun t => ?_⟩
  obtain ⟨y,hy,he⟩ := e.px.exists_mem_Ioc e.hT t 0
  exact he.trans_le (isMaxOn_iff.mp hm y ⟨hy.1.le,hy.2⟩)

/-- An elementary weighted energy estimate gives uniqueness of the
homogeneous variational equation from the zero initial jet. -/
theorem energy {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (hμ : μ = 0) (hh : s.h 0 = 0) (hi : s.i 0 = 0) (hj : s.j 0 = 0)
    {u : ℝ} (hu : 0 ≤ u) : s.i u = 0 := by
  obtain ⟨K,hK⟩ := e.xmax
  let R := fun t => s.h t ^ 2 + s.i t ^ 2 + s.j t ^ 2
  let F := fun t => 2*s.h t*s.i t + 2*s.i t*s.j t +
    2*s.j t*(-s.j t - p b*s.i t - s.x t*s.h t)
  have dR (t : ℝ) : HasDerivAt R (F t) t := by
    apply ((((e.dh t).pow 2).add ((e.di t).pow 2)).add ((e.dj t).pow 2)).congr_deriv
    rw [hμ]
    unfold F
    ring
  let k := 2+p b+K
  have bound (t : ℝ) : F t ≤ k * R t := by
    have hp : 0 < p b := mul_pos e.hb (by linarith only [e.hb'])
    have hx := e.posx t
    have kp := hx.trans_le (hK t)
    unfold F k R
    linarith only [sq_nonneg (s.h t - s.i t), sq_nonneg (s.i t - s.j t),
      mul_nonneg hp.le (sq_nonneg (s.i t + s.j t)),
      mul_nonneg hx.le (sq_nonneg (s.h t + s.j t)),
      mul_nonneg (sub_nonneg.mpr (hK t)) (add_nonneg (sq_nonneg (s.h t)) (sq_nonneg (s.j t))),
      sq_nonneg (s.h t), sq_nonneg (s.j t), mul_nonneg hp.le (sq_nonneg (s.h t)),
      mul_nonneg kp.le (sq_nonneg (s.i t))]
  have mon : Antitone (fun t => Real.exp (-k*t) * R t) := by
    apply antitone_of_hasDerivAt_nonpos (f' := fun t => Real.exp (-k*t) * (F t - k * R t))
    · intro t
      apply ((((hasDerivAt_id' t).const_mul (-k)).exp).mul (dR t)).congr_deriv
      ring
    · exact fun t => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (bound t))
  have hm := mon hu
  simp only [R, hh, hi, hj, zero_pow (by decide : 2 ≠ 0), zero_add, mul_zero] at hm
  by_contra hn
  exact hm.not_gt (mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)) (sq_nonneg _)))

/-- Fix the initial log trough and the transverse section. A neutral
shooting variation in the remaining three columns has trivial kernel. -/
theorem injective {m b ρ μ : ℝ} {s : Sample} (e : s.Equations m b ρ μ) (hr : ρ = 1) (hh : s.h 0 = 0) (hi : s.i 0 = 0) :
    s.j 0 = 0 ∧ s.shift = 0 ∧ μ = 0 := by
  have hj := e.kernel hr hh hi
  have hμ := e.neutral hr
  have ht := e.energy hμ hh hi hj e.hT.le
  have hf := e.ei 0
  rw [zero_add, ht, hi, zero_add] at hf
  exact ⟨hj, (mul_eq_zero.mp hf.symm).resolve_right e.up.ne', hμ⟩

end Equations
end Sample

/-- Local shooting data. The scalar parameter points toward decreasing log
trough. Only endpoint continuity is needed for the sign. -/
structure Chart (b : ℝ) (M R : ℝ → ℝ) where
  dm : ℝ → ℝ
  samples : ℝ → Sample
  hM : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt M (dm t) t
  eqs : ∀ᶠ t in 𝓝 (0:ℝ), (samples t).Equations (M t) b (R t) (dm t)
  neutral : R 0 = 1
  orient : (samples 0).h 0 < 0
  cm : ContinuousAt dm 0
  cx : ContinuousAt (fun t => (samples t).x 0) 0
  cv : ContinuousAt (fun t => (samples t).v 0) 0
  ca : ContinuousAt (fun t => (samples t).a 0) 0
  cA : ContinuousAt (fun t => (samples t).A 0) 0
  cB : ContinuousAt (fun t => (samples t).B 0) 0
  cG : ContinuousAt (fun t => (samples t).G 0) 0
  ch : ContinuousAt (fun t => (samples t).h 0) 0
  ci : ContinuousAt (fun t => (samples t).i 0) 0
  cj : ContinuousAt (fun t => (samples t).j 0) 0

namespace Chart
open Sample

theorem contJ {b : ℝ} {M R : ℝ → ℝ} (data : Chart b M R) : ContinuousAt (fun t => (data.samples t).J (M t) b (data.dm t) 0) 0 := by
  have hm := data.hM.self_of_nhds.continuousAt
  have cm := data.cm
  have cx := data.cx
  have cv := data.cv
  have ca := data.ca
  have cA := data.cA
  have cB := data.cB
  have cG := data.cG
  have ch := data.ch
  have ci := data.ci
  have cj := data.cj
  unfold J P L D₀ C₀ D C W₀ U₀ V₀ W U V g
  fun_prop

theorem factor {b : ℝ} {M R : ℝ → ℝ} (data : Chart b M R) : ∃ θ : ℝ → ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
    0 < θ t ∧ HasDerivAt M (θ t * (1-R t)) t := by
  have h₀ := data.eqs.self_of_nhds.J_pos data.neutral data.orient
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), 0 < (data.samples t).J (M t) b (data.dm t) 0 :=
    data.contJ.eventually (lt_mem_nhds h₀)
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∃ a : ℝ, 0 < a ∧ HasDerivAt M (a * (1-R t)) t := by
    filter_upwards [data.eqs, hp, data.hM] with t e p d
    obtain ⟨a,ha,eq⟩ := e.factor_at p
    exact ⟨a, ha, d.congr_deriv eq⟩
  classical
  let Q := fun t a => 0 < a ∧ HasDerivAt M (a * (1-R t)) t
  refine ⟨fun t => if h : ∃ a, Q t a then Classical.choose h else 0, ?_⟩
  filter_upwards [h] with t ht
  rw [dif_pos ht]
  exact Classical.choose_spec ht

end Chart

#print axioms Sample.Equations.K3
#print axioms Sample.Equations.neutral
#print axioms Sample.Equations.J_pos
#print axioms Sample.Equations.injective
#print axioms Chart.factor

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Orientation
