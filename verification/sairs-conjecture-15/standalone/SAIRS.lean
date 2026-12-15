import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Order.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Ottaviano, Sensi and Sottile, Conjecture 15 (arXiv:2109.05122), system (1).
https://lefttosolve.com/biology/p/sairs-global-stability-conjecture

We use the relative interior of the four-compartment unit simplex. Only the
initial condition is required to be interior. A forward solution is continuous
from time zero and obeys all four differential equations for positive time.
The stability condition uses the maximum of the four absolute errors.

Only μ and α must be strictly positive. The other six rates are nonnegative.
The threshold implies that at least one transmission rate is positive.
The endemic state has positive S, A and I. Its R coordinate
is positive whenever there is a positive flow into R, and may be zero in
the degenerate case of no recovery and no vaccination.
-/
open Filter Topology Set
noncomputable section
namespace Bio.sairs_global_stability_conjecture

structure Rates where
  μ : ℝ
  ν : ℝ
  γ : ℝ
  α : ℝ
  δA : ℝ
  δI : ℝ
  βA : ℝ
  βI : ℝ
  hμ : 0 < μ
  hν : 0 ≤ ν
  hγ : 0 ≤ γ
  hα : 0 < α
  hδA : 0 ≤ δA
  hδI : 0 ≤ δI
  hβA : 0 ≤ βA
  hβI : 0 ≤ βI

namespace Rates

def R0 (q : Rates) : ℝ :=
  (q.βA + q.α*q.βI/(q.δI+q.μ)) * (q.γ+q.μ) /
    ((q.α+q.δA+q.μ)*(q.ν+q.γ+q.μ))

def dS (q : Rates) (S A I R : ℝ) : ℝ := q.μ - (q.βA*A+q.βI*I)*S - (q.μ+q.ν)*S + q.γ*R
def dA (q : Rates) (S A I : ℝ) : ℝ := (q.βA*A+q.βI*I)*S - (q.α+q.δA+q.μ)*A
def dI (q : Rates) (A I : ℝ) : ℝ := q.α*A - (q.δI+q.μ)*I
def dR (q : Rates) (S A I R : ℝ) : ℝ := q.δA*A+q.δI*I+q.ν*S - (q.γ+q.μ)*R

def Interior (s a i r : ℝ) : Prop :=
  0 < s ∧ 0 < a ∧ 0 < i ∧ 0 < r ∧ s+a+i+r = 1

def Endemic (q : Rates) (s a i r : ℝ) : Prop :=
  0 < s ∧ 0 < a ∧ 0 < i ∧ 0 ≤ r ∧ s+a+i+r = 1 ∧
  q.dS s a i r = 0 ∧ q.dA s a i = 0 ∧ q.dI a i = 0 ∧ q.dR s a i r = 0

structure Forward (q : Rates) (S A I R : ℝ → ℝ) : Prop where
  init : Interior (S 0) (A 0) (I 0) (R 0)
  cS : ContinuousOn S (Ici 0)
  cA : ContinuousOn A (Ici 0)
  cI : ContinuousOn I (Ici 0)
  cR : ContinuousOn R (Ici 0)
  s' : ∀ t : ℝ, 0 < t → HasDerivAt S (q.dS (S t) (A t) (I t) (R t)) t
  a' : ∀ t : ℝ, 0 < t → HasDerivAt A (q.dA (S t) (A t) (I t)) t
  i' : ∀ t : ℝ, 0 < t → HasDerivAt I (q.dI (A t) (I t)) t
  r' : ∀ t : ℝ, 0 < t → HasDerivAt R (q.dR (S t) (A t) (I t) (R t)) t

def Stable (q : Rates) (s a i r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ S A I R : ℝ → ℝ, q.Forward S A I R →
    |S 0-s| < δ ∧ |A 0-a| < δ ∧ |I 0-i| < δ ∧ |R 0-r| < δ →
    ∀ t : ℝ, 0 ≤ t → |S t-s| < ε ∧ |A t-a| < ε ∧ |I t-i| < ε ∧ |R t-r| < ε

def Attracts (q : Rates) (s a i r : ℝ) : Prop :=
  ∀ S A I R : ℝ → ℝ, q.Forward S A I R →
    Tendsto S atTop (𝓝 s) ∧ Tendsto A atTop (𝓝 a) ∧
    Tendsto I atTop (𝓝 i) ∧ Tendsto R atTop (𝓝 r)

end Rates
end Bio.sairs_global_stability_conjecture
end

/-!
# Global asymptotic stability of the endemic SAIRS equilibrium

Ottaviano, Sensi and Sottile, arXiv:2109.05122, Conjecture 15.
https://lefttosolve.com/biology/p/sairs-global-stability-conjecture

This formalization builds on CaseyRDolan's general argument in
https://github.com/lefttosolve-bio/left-to-solve-biology/pull/769
and earlier contributions by dhirabhishek (#389), mrcoven94 (#442 and #563)
and keiichisince1986-bot (desk notes 6902 and 7274).

The variables are X = P S − a b, Z = P I / α and v = Z′. We write e = βA / P,
l = a + b − a b e, and L for the endemic value of Z. In this convention
the disease-free value of X is D L / m. The last parameter case uses a
scalar tangent inequality and a quadratic form in X + v and Z − L.
This bypasses the numerical certificate of Sections 6 and 7 of #769.
All bounds, entry arguments and limits are proved below in Lean.
-/

/-! ## Normalized equations and parameter constraints -/

open Filter Topology Set
noncomputable section
namespace Bio.sairs_global_stability_conjecture

structure Model where
  M : ℝ
  n : ℝ
  k : ℝ
  g : ℝ
  m : ℝ
  e : ℝ
  L : ℝ
  hn : 0 < n
  hnM : n ≤ M
  hk : n < k
  hkM : k ≤ M+n
  hg : 0 ≤ g
  hgm : g < m
  he : 0 ≤ e
  hen : n*e ≤ 1
  hL : 0 < L

namespace Model
def C (p : Model) : ℝ := p.M+p.n+p.g
def D (p : Model) : ℝ := p.M*p.n+p.g*p.k
def l (p : Model) : ℝ := p.M+p.n-p.M*p.n*p.e
def J (p : Model) : ℝ := p.g*(1-p.k*p.e)
theorem hM (p : Model) : 0 < p.M := p.hn.trans_le p.hnM
theorem hm (p : Model) : 0 < p.m := p.hg.trans_lt p.hgm
theorem hC (p : Model) : 0 < p.C := by unfold C; linarith [p.hM,p.hn,p.hg]
theorem hD (p : Model) : 0 < p.D := by
  unfold D
  exact add_pos_of_pos_of_nonneg (mul_pos p.hM p.hn) (mul_nonneg p.hg (p.hn.trans p.hk).le)
theorem hnl (p : Model) : p.n ≤ p.l := by
  unfold l
  linarith only [mul_nonneg p.hM.le (sub_nonneg.mpr p.hen)]
theorem strict_e (p : Model) (he : p.M*p.e < 1) : p.n*p.e < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right p.hnM p.he) he
theorem strict_l (p : Model) (he : p.M*p.e < 1) : p.n < p.l := by
  unfold l
  linarith only [mul_pos p.hM (sub_pos.mpr (p.strict_e he))]
theorem hl (p : Model) : 0 < p.l := p.hn.trans_le p.hnl
theorem growth_pos (p : Model) {r : ℝ} (hr : -p.n < r) : 0 < 1+r*p.e := by
  rcases p.he.eq_or_lt with h|h
  · rw [← h,mul_zero,add_zero]
    exact zero_lt_one
  linarith only [p.hen,mul_lt_mul_of_pos_right hr h]
def dv (p : Model) (X v Z : ℝ) : ℝ := (Z+p.e*v)*X-p.l*v
def dx (p : Model) (X v Z : ℝ) : ℝ := -p.m*X-p.dv X v Z-p.C*v-p.D*(Z-p.L)
end Model

structure Path (p : Model) where
  X : ℝ → ℝ
  v : ℝ → ℝ
  Z : ℝ → ℝ
  Xb : ∃ B : ℝ, ∀ᶠ t in atTop, |X t| ≤ B
  vb : ∃ B : ℝ, ∀ᶠ t in atTop, |v t| ≤ B
  Zb : ∃ B : ℝ, ∀ᶠ t in atTop, |Z t| ≤ B
  Xpos : ∀ᶠ t in atTop, -(p.M*p.n) < X t
  Zpos : ∀ᶠ t in atTop, 0 < Z t
  fpos : ∀ᶠ t in atTop, 0 < Z t + p.e*v t
  hdX : ∀ᶠ t in atTop, HasDerivAt X (p.dx (X t) (v t) (Z t)) t
  hdv : ∀ᶠ t in atTop, HasDerivAt v (p.dv (X t) (v t) (Z t)) t
  hdZ : ∀ᶠ t in atTop, HasDerivAt Z (v t) t

end Bio.sairs_global_stability_conjecture
end

/-! ## Change of variables from SAIRS to the normalized model -/

open Filter Topology Set
noncomputable section
namespace Bio.sairs_global_stability_conjecture

namespace Rates
def a (q : Rates) : ℝ := q.α+q.δA+q.μ
def b (q : Rates) : ℝ := q.δI+q.μ
def P (q : Rates) : ℝ := q.b*q.βA+q.α*q.βI
def c (q : Rates) : ℝ := q.P/q.α
def m (q : Rates) : ℝ := q.ν+q.γ+q.μ
theorem ha (q : Rates) : 0 < q.a := by unfold a; linarith [q.hα,q.hμ,q.hδA]
theorem hb (q : Rates) : 0 < q.b := by unfold b; linarith [q.hδI,q.hμ]
theorem hca (q : Rates) : q.c*q.α = q.P := div_mul_cancel₀ _ q.hα.ne'
theorem hm (q : Rates) : 0 < q.m := by unfold m; linarith [q.hν,q.hγ,q.hμ]
theorem above (q : Rates) (h : 1 < q.R0) :
    0 < q.P*(q.γ+q.μ)-q.m*(q.a*q.b) := by
  have eq : q.R0 = q.P*(q.γ+q.μ)/(q.a*q.b*q.m) := by
    change (q.βA + q.α*q.βI/q.b)*(q.γ+q.μ)/(q.a*q.m) = _
    have := q.ha
    have := q.hb
    have := q.hm
    unfold P
    field_simp
  rw [eq, lt_div_iff₀ (mul_pos (mul_pos q.ha q.hb) q.hm)] at h
  linarith only [h]
end Rates

/-- Algebraic identities for the change of variables. L here is the endemic
force of infection, while the susceptible displacement at the disease-free
state is D L / m. -/
structure Bridge (q : Rates) (p : Model) : Prop where
  hP : 0 < q.P
  prod : p.M*p.n = q.a*q.b
  hMb : q.b ≤ p.M
  hm : p.m = q.m
  he : p.e = q.βA/q.P
  hC : p.C = q.a+q.b+q.γ
  hD : p.D = q.a*q.b+q.γ*(q.b+q.α)
  hl : p.l = q.a+q.b-q.a*q.b*p.e
  hL : p.D*p.L = q.P*(q.γ+q.μ)-q.m*(q.a*q.b)

theorem build_model (q : Rates) (h : 1 < q.R0) : ∃ p : Model, Bridge q p := by
  let M := max q.a q.b
  let n := min q.a q.b
  have hsum : M+n = q.a+q.b := by
    rcases le_total q.a q.b with u | u <;> simp [M,n,u,add_comm]
  have hprod : M*n = q.a*q.b := by
    rcases le_total q.a q.b with u | u <;> simp [M,n,u,mul_comm]
  have hnm : n ≤ M := (min_le_left _ _).trans (le_max_left _ _)
  have hnb : n ≤ q.b := min_le_right _ _
  have hn : 0 < n := lt_min q.ha q.hb
  have hk : n < q.b+q.α := by linarith [q.hα]
  have hkm : q.b+q.α ≤ M+n := by rw [hsum]; unfold Rates.a; linarith [q.hμ,q.hδA]
  have hp : 0 < q.P := by
    apply pos_of_mul_pos_left _ (add_nonneg q.hγ q.hμ.le)
    linarith only [q.above h,mul_pos q.hm (mul_pos q.ha q.hb)]
  have hen : n*(q.βA/q.P) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    unfold Rates.P
    linarith only [mul_le_mul_of_nonneg_right hnb q.hβA, mul_nonneg q.hα.le q.hβI]
  let D := q.a*q.b+q.γ*(q.b+q.α)
  have hD : 0 < D := add_pos_of_pos_of_nonneg (mul_pos q.ha q.hb)
    (mul_nonneg q.hγ (add_pos q.hb q.hα).le)
  have hgm : q.γ < q.m := by unfold Rates.m; linarith [q.hν,q.hμ]
  let p : Model := ⟨M,n,q.b+q.α,q.γ,q.m,q.βA/q.P,(q.P*(q.γ+q.μ)-q.m*(q.a*q.b))/D,
    hn,hnm,hk,hkm,q.hγ,hgm,div_nonneg q.hβA hp.le,hen,div_pos (q.above h) hD⟩
  have hd : p.D = D := by change M*n+q.γ*(q.b+q.α) = _; rw [hprod]
  refine ⟨p,hp,hprod,le_max_right _ _,rfl,rfl,?_,hd,?_,?_⟩
  · exact congrArg (· + q.γ) hsum
  · change M+n-M*n*p.e = _
    rw [hsum,hprod]
  · rw [hd]
    exact mul_div_cancel₀ _ hD.ne'

namespace Bridge

theorem hc {q : Rates} {p : Model} (b : Bridge q p) : 0 < q.c := div_pos b.hP q.hα

theorem force {q : Rates} {p : Model} (b : Bridge q p) (A I : ℝ) :
    q.c*I+p.e*(q.P*A-q.b*(q.c*I)) = q.βA*A+q.βI*I := by
  rw [b.he]
  unfold Rates.c
  have hp := b.hP
  have hα := q.hα
  field_simp
  unfold Rates.P
  ring

theorem velocity (q : Rates) (A I : ℝ) :
    q.c*q.dI A I = q.P*A-q.b*(q.c*I) := by
  unfold Rates.dI
  change q.c*(q.α*A-q.b*I) = _
  rw [mul_sub,← mul_assoc,q.hca]
  ring

theorem accel {q : Rates} {p : Model} (b : Bridge q p) (S A I : ℝ) :
    p.dv (q.P*S-p.M*p.n) (q.P*A-q.b*(q.c*I)) (q.c*I) =
    q.P*q.dA S A I-q.b*(q.c*q.dI A I) := by
  unfold Model.dv
  rw [b.prod,b.hl,velocity]
  change _ = q.P*((q.βA*A+q.βI*I)*S-q.a*A)-_
  rw [← b.force]
  ring

theorem drift {q : Rates} {p : Model} (b : Bridge q p) (S A I R : ℝ)
    (hsum : S+A+I+R=1) :
    p.dx (q.P*S-p.M*p.n) (q.P*A-q.b*(q.c*I)) (q.c*I) = q.P*q.dS S A I R := by
  unfold Model.dx
  rw [b.accel,b.prod,b.hm,b.hC,mul_sub p.D,b.hL,b.hD,velocity]
  change _ = q.P*(q.μ-(q.βA*A+q.βI*I)*S-(q.μ+q.ν)*S+q.γ*R)
  rw [show R = 1-S-A-I by linarith only [hsum]]
  change -q.m * _ - (q.P*((q.βA*A+q.βI*I)*S-q.a*A)-_) - _ - _ = _
  unfold Rates.m
  linear_combination -q.γ*I*q.hca

end Bridge
end Bio.sairs_global_stability_conjecture
end

/-! ## Existence and uniqueness of the endemic equilibrium -/

noncomputable section
namespace Bio.sairs_global_stability_conjecture
namespace Bridge

theorem coord_of_endemic {q : Rates} {p : Model} (b : Bridge q p) (x y z u : ℝ)
    (h : q.Endemic x y z u) :
    q.P*x = p.M*p.n ∧ q.P*y = q.b*p.L ∧ q.c*z = p.L := by
  obtain ⟨_,_,hz,_,hsum,hs,ha,hi,_⟩ := h
  have vv := velocity q y z
  rw [hi, mul_zero] at vv
  have hv : q.P*y-q.b*(q.c*z) = 0 := vv.symm
  have hx := b.accel x y z
  rw [hv,ha,hi,Model.dv] at hx
  have hh : q.P*x-p.M*p.n = 0 := by
    apply (mul_eq_zero.mp (show q.c*z*(q.P*x-p.M*p.n) = 0 by simpa using hx)).resolve_left
    exact (mul_pos b.hc hz).ne'
  have hd := b.drift x y z u hsum
  rw [hv,hh,hs,Model.dx,Model.dv] at hd
  have he : q.c*z-p.L = 0 :=
    (mul_eq_zero.mp (show p.D*(q.c*z-p.L) = 0 by linarith only [hd])).resolve_left p.hD.ne'
  have hi' := sub_eq_zero.mp he
  rw [hi'] at hv
  exact ⟨sub_eq_zero.mp hh, sub_eq_zero.mp hv, hi'⟩

theorem equilibrium {q : Rates} {p : Model} (b : Bridge q p) :
    ∃ s a i r : ℝ, q.P*s = p.M*p.n ∧ q.P*a = q.b*p.L ∧ q.c*i = p.L ∧
      s+a+i+r = 1 ∧ q.Endemic s a i r ∧
      (∀ x y z u : ℝ, q.Endemic x y z u → x=s ∧ y=a ∧ z=i ∧ u=r) ∧
      (0 < q.δA + q.δI + q.ν → 0 < r) := by
  let s := p.M*p.n/q.P
  let a := q.b*p.L/q.P
  let i := p.L/q.c
  let r := 1-(s+a+i)
  have hs : q.P*s = p.M*p.n := mul_div_cancel₀ _ b.hP.ne'
  have ha : q.P*a = q.b*p.L := mul_div_cancel₀ _ b.hP.ne'
  have hi : q.c*i = p.L := mul_div_cancel₀ _ b.hc.ne'
  have hsum : s+a+i+r = 1 := by unfold r; ring
  have hsp : 0 < s := div_pos (mul_pos p.hM p.hn) b.hP
  have hap : 0 < a := div_pos (mul_pos q.hb p.hL) b.hP
  have hip : 0 < i := div_pos p.hL b.hc
  have hI : q.dI a i = 0 := by
    apply mul_left_cancel₀ b.hc.ne'
    rw [velocity,ha,hi,sub_self,mul_zero]
  have hA : q.dA s a i = 0 := by
    have h := b.accel s a i
    rw [hs,ha,hi,hI,Model.dv] at h
    exact (mul_eq_zero.mp (show q.P*q.dA s a i = 0 by simpa using h.symm)).resolve_left b.hP.ne'
  have hS : q.dS s a i r = 0 := by
    have h := b.drift s a i r hsum
    rw [hs,ha,hi,Model.dx,Model.dv] at h
    exact (mul_eq_zero.mp (show q.P*q.dS s a i r = 0 by simpa using h.symm)).resolve_left b.hP.ne'
  have hR : q.dR s a i r = 0 := by
    unfold Rates.dS at hS
    unfold Rates.dA at hA
    unfold Rates.dI at hI
    unfold Rates.dR
    linear_combination -hS - hA - hI - q.μ*hsum
  have hge : 0 < q.γ+q.μ := add_pos_of_nonneg_of_pos q.hγ q.hμ
  have h11 := mul_nonneg q.hδA hap.le
  have h22 := mul_nonneg q.hδI hip.le
  have h33 := mul_nonneg q.hν hsp.le
  have hR' := hR
  unfold Rates.dR at hR'
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_right (by linarith only [hR',h11,h22,h33]) hge
  refine ⟨s,a,i,r,hs,ha,hi,hsum,⟨hsp,hap,hip,hr,hsum,hS,hA,hI,hR⟩,?_,?_⟩
  · intro x y z u hu
    obtain ⟨hx,hy,hz⟩ := b.coord_of_endemic x y z u hu
    have ex := mul_left_cancel₀ b.hP.ne' (hx.trans hs.symm)
    have ey := mul_left_cancel₀ b.hP.ne' (hy.trans ha.symm)
    have ez := mul_left_cancel₀ b.hc.ne' (hz.trans hi.symm)
    exact ⟨ex,ey,ez,by linarith only [ex,ey,ez,hu.2.2.2.2.1,hsum]⟩
  · intro hpos
    apply pos_of_mul_pos_right _ hge.le
    rcases lt_or_ge 0 q.δA with h|h
    · linarith only [mul_pos h hap,h22,h33,hR']
    rcases lt_or_ge 0 q.δI with h'|h'
    · linarith only [mul_pos h' hip,h11,h33,hR']
    have hν : 0 < q.ν := by linarith only [h,h',hpos]
    linarith only [mul_pos hν hsp,h11,h22,hR']

end Bridge
end Bio.sairs_global_stability_conjecture
end

/-! ## Comparison lemmas for scalar equations -/

open Filter Topology Set

namespace Bio.sairs_global_stability_conjecture

/-- A positive derivative below a threshold prevents a trajectory from crossing down. -/
theorem stays_above {f d : ℝ → ℝ} {a T t : ℝ}
    (hd : ∀ x ≥ T, HasDerivAt f (d x) x)
    (h : ∀ x ≥ T, f x ≤ a → 0 < d x)
    (hi : a < f T) (ht : T ≤ t) : a < f t := by
  by_contra! hta
  have hc : ContinuousOn f (Icc T t) :=
    fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht) hc
  have hx' : f x ≤ a := (hmin (right_mem_Icc.mpr ht)).trans hta
  have hxT : T < x := hx.1.lt_of_ne (by
    intro heq
    exact (not_lt.mpr hx') (heq ▸ hi))
  have hleft := (hasDerivAt_iff_tendsto_slope_left_right.mp (hd x hx.1)).1
  have hnear : ∀ᶠ y in 𝓝[<] x, 0 < slope f x y :=
    hleft.eventually (lt_mem_nhds (h x hx.1 hx'))
  have harr : ∀ᶠ y in 𝓝[<] x, T < y := eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds hxT)
  obtain ⟨y,hy,hyT,hyx⟩ := (hnear.and (harr.and self_mem_nhdsWithin)).exists
  rw [slope_def_field] at hy
  exact (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hmin ⟨hyT.le,(mem_Iio.mp hyx).le.trans hx.2⟩))
    (sub_nonpos.mpr (mem_Iio.mp hyx).le))) hy

/-- With a uniform upward speed below the threshold, entry occurs in finite time. -/
theorem eventual_above {f d : ℝ → ℝ} {a b : ℝ} (hb : 0 < b)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (d t) t)
    (h : ∀ᶠ t in atTop, f t ≤ a → b ≤ d t) : ∀ᶠ t in atTop, a < f t := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hd.and h)
  have entry : ∃ t ≥ T, a < f t := by
    by_contra! hno
    obtain ⟨u,hu,hu'⟩ := exists_gt (max T (T+(a-f T)/b)) |>.imp
      (fun _ hu => (max_lt_iff.mp hu))
    obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope f hu
      (fun y hy => (hT y hy.1).1.continuousAt.continuousWithinAt)
      (fun y hy => (hT y hy.1.le).1.differentiableAt.differentiableWithinAt)
    rw [(hT x hx.1.le).1.deriv] at he
    have hx' := ((hT x hx.1.le).2 (hno x hx.1.le)).trans_eq he
    have hlow := (le_div_iff₀ (sub_pos.mpr hu)).mp hx'
    have hu'' := (div_lt_iff₀ hb).mp (show (a-f T)/b < u-T by linarith only [hu'])
    linarith only [hno u hu.le, hlow, hu'']
  obtain ⟨s,hs,ha⟩ := entry
  filter_upwards [eventually_ge_atTop s] with t ht
  exact stays_above (d := d) (fun x hx => (hT x (hs.trans hx)).1)
    (fun x hx ha' => hb.trans_le ((hT x (hs.trans hx)).2 ha')) ha ht

theorem eventual_below {f d : ℝ → ℝ} {a b : ℝ} (hb : 0 < b)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (d t) t)
    (h : ∀ᶠ t in atTop, a ≤ f t → d t ≤ -b) : ∀ᶠ t in atTop, f t < a := by
  have hn : ∀ᶠ t in atTop, HasDerivAt (fun x => -f x) (-d t) t :=
    hd.mono (fun _ ht => ht.neg)
  have he : ∀ᶠ t in atTop, -f t ≤ -a → b ≤ -d t :=
    h.mono (fun _ ht hm => le_neg.mpr (ht (neg_le_neg_iff.mp hm)))
  exact (eventual_above hb hn he).mono (fun _ ht => neg_lt_neg_iff.mp ht)

end Bio.sairs_global_stability_conjecture

/-! ## Conservation, strict positivity and an eventual lower bound for S -/

open Filter Topology Set

namespace Bio.sairs_global_stability_conjecture.Rates

/-- A scalar comparison on a closed interval. Only the derivatives in its
    interior are used. -/
private theorem factor_bound {T : ℝ} (hT : 0 ≤ T) (k : ℝ) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ x ∈ Ioo 0 T, ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d+k*f x) :
    f 0 ≤ Real.exp (k*T)*f T := by
  rcases hT.eq_or_lt with hT|hT
  · simp [← hT]
  let g := fun x => Real.exp (k*x)*f x
  have cg : ContinuousOn g (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn.mul hc
  have dg : ∀ x ∈ Ioo 0 T, ∃ d : ℝ, HasDerivAt g d x ∧ 0 ≤ d := by
    intro x hx
    obtain ⟨d,h,h'⟩ := hd x hx
    have e : HasDerivAt (fun y => Real.exp (k*y)) (Real.exp (k*x)*k) x := by
      simpa using ((hasDerivAt_id' x).const_mul k).exp
    refine ⟨_,e.mul h,?_⟩
    linarith only [mul_nonneg (Real.exp_pos (k*x)).le h']
  obtain ⟨x,hx,hs⟩ := exists_deriv_eq_slope g hT cg (fun y hy => by
    obtain ⟨_,hy',_⟩ := dg y hy
    exact hy'.differentiableAt.differentiableWithinAt)
  obtain ⟨d,h,h'⟩ := dg x hx
  rw [h.deriv,sub_zero] at hs
  have hj := (le_div_iff₀ hT).mp (h'.trans_eq hs)
  rw [zero_mul] at hj
  simpa [g] using (sub_nonneg.mp hj)

private theorem positive_of_factor {T : ℝ} (hT : 0 ≤ T) (k : ℝ) {f : ℝ → ℝ}
    (hi : 0 < f 0) (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ x ∈ Ioo 0 T, ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d+k*f x) :
    0 < f T :=
  pos_of_mul_pos_right (hi.trans_le (factor_bound hT k hc hd)) (Real.exp_pos _).le

private theorem zero_of_factor {T : ℝ} (hT : 0 ≤ T) (k : ℝ) {f : ℝ → ℝ}
    (hi : f 0 = 0) (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ x ∈ Ioo 0 T, HasDerivAt f (-k*f x) x) :
    f T = 0 := by
  have hl := factor_bound hT k hc (fun x hx => ⟨_,hd x hx,by linarith⟩)
  have hu := factor_bound hT k hc.neg (fun x hx => ⟨_,(hd x hx).neg,by rw [Pi.neg_apply]; linarith⟩)
  rw [Pi.neg_apply,Pi.neg_apply,mul_neg,neg_le_neg_iff] at hu
  rw [hi] at hu hl
  exact (mul_eq_zero.mp (le_antisymm hu hl)).resolve_left (Real.exp_pos _).ne'

private theorem first_zero {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (cg : ContinuousOn g (Icc 0 T)) (he : g T ≤ 0) :
    ∃ s ∈ Icc 0 T, g s ≤ 0 ∧ ∀ x ∈ Ioo 0 s, 0 < g x := by
  let K := Icc 0 T ∩ g ⁻¹' Iic 0
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (cg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨s,⟨hs,hg⟩,hmin⟩ := hk.exists_isLeast ⟨T,⟨hT,le_rfl⟩,he⟩
  refine ⟨s,hs,hg,?_⟩
  intro x hx
  exact lt_of_not_ge fun h => hx.2.not_ge
    (hmin (show x ∈ K from ⟨⟨hx.1.le,hx.2.le.trans hs.2⟩,h⟩))

private theorem susceptible_input (q : Rates) {s a i r : ℝ} (h : Interior s a i r) :
    q.μ ≤ q.dS s a i r + (q.μ+q.ν+q.βA+q.βI)*s := by
  obtain ⟨hs,ha,hi,hr,hsum⟩ := h
  have h₁ := mul_nonneg (mul_nonneg q.hβA (show 0 ≤ 1-a by
    linarith only [hsum,hs,hi,hr])) hs.le
  have h₂ := mul_nonneg (mul_nonneg q.hβI (show 0 ≤ 1-i by
    linarith only [hsum,hs,ha,hr])) hs.le
  unfold dS
  linarith only [h₁,h₂,mul_nonneg q.hγ hr.le]

/-- Simplex invariance holds already for solutions on a finite closed interval. -/
theorem interior_Icc {q : Rates} {S A I R : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hi : Interior (S 0) (A 0) (I 0) (R 0))
    (cS : ContinuousOn S (Icc 0 T)) (cA : ContinuousOn A (Icc 0 T))
    (cI : ContinuousOn I (Icc 0 T)) (cR : ContinuousOn R (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T,
      HasDerivAt S (q.dS (S t) (A t) (I t) (R t)) t ∧
      HasDerivAt A (q.dA (S t) (A t) (I t)) t ∧
      HasDerivAt I (q.dI (A t) (I t)) t ∧
      HasDerivAt R (q.dR (S t) (A t) (I t) (R t)) t) :
    Interior (S T) (A T) (I T) (R T) := by
  obtain ⟨hs,ha,hi,hr,h0⟩ := hi
  have total : ∀ u ∈ Icc 0 T, S u+A u+I u+R u = 1 := by
    intro u hu
    let f := fun x => S x + A x + I x + R x - 1
    have cf : ContinuousOn f (Icc 0 T) :=
      (((cS.add cA).add cI).add cR).sub continuousOn_const
    apply sub_eq_zero.mp
    apply zero_of_factor (f := f) hu.1 q.μ (sub_eq_zero.mpr h0)
      (cf.mono (Icc_subset_Icc_right hu.2))
    intro x hx
    obtain ⟨ds,da,di,dr⟩ := hd x ⟨hx.1,hx.2.trans_le hu.2⟩
    have h := (((ds.add da).add di).add dr).sub_const 1
    rw [show -q.μ*f x = q.dS (S x) (A x) (I x) (R x) +
        q.dA (S x) (A x) (I x) + q.dI (A x) (I x) + q.dR (S x) (A x) (I x) (R x) by
          unfold f dS dA dI dR
          ring]
    exact h
  let g := fun x => min (min (S x) (A x)) (min (I x) (R x))
  have cg : ContinuousOn g (Icc 0 T) := (cS.inf cA).inf (cI.inf cR)
  suffices 0 < g T by
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp this
    exact ⟨(lt_min_iff.mp h₁).1,(lt_min_iff.mp h₁).2,
      (lt_min_iff.mp h₂).1,(lt_min_iff.mp h₂).2,total T ⟨hT,le_rfl⟩⟩
  by_contra! he
  obtain ⟨s,hst,hg,hpos⟩ := first_zero hT cg he
  have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hst.2
  have sub' : Ioo 0 s ⊆ Ioo 0 T := Ioo_subset_Ioo_right hst.2
  have hp : ∀ x ∈ Ioo 0 s, 0 < S x ∧ 0 < A x ∧ 0 < I x ∧ 0 < R x := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (hpos x hx)
    exact ⟨(lt_min_iff.mp h₁).1,(lt_min_iff.mp h₁).2,lt_min_iff.mp h₂⟩
  apply not_lt.mpr hg
  refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)
  · apply positive_of_factor hst.1 (q.μ+q.ν+q.βA+q.βI) hs (cS.mono sub)
    intro x hx
    obtain ⟨hS,hA,hI,hR⟩ := hp x hx
    have ht := total x (Ioo_subset_Icc_self (sub' hx))
    exact ⟨_,(hd x (sub' hx)).1,q.hμ.le.trans
      (susceptible_input q ⟨hS,hA,hI,hR,ht⟩)⟩
  · apply positive_of_factor hst.1 (q.α+q.δA+q.μ) ha (cA.mono sub)
    intro x hx
    obtain ⟨hS,hA,hI,_⟩ := hp x hx
    refine ⟨_,(hd x (sub' hx)).2.1,?_⟩
    rw [dA, sub_add_cancel]
    exact mul_nonneg (add_nonneg (mul_nonneg q.hβA hA.le)
      (mul_nonneg q.hβI hI.le)) hS.le
  · apply positive_of_factor hst.1 (q.δI+q.μ) hi (cI.mono sub)
    intro x hx
    refine ⟨_,(hd x (sub' hx)).2.2.1,?_⟩
    rw [dI,sub_add_cancel]
    exact mul_nonneg q.hα.le (hp x hx).2.1.le
  · apply positive_of_factor hst.1 (q.γ+q.μ) hr (cR.mono sub)
    intro x hx
    obtain ⟨hS,hA,hI,_⟩ := hp x hx
    refine ⟨_,(hd x (sub' hx)).2.2.2,?_⟩
    rw [dR,sub_add_cancel]
    exact add_nonneg (add_nonneg (mul_nonneg q.hδA hA.le) (mul_nonneg q.hδI hI.le))
      (mul_nonneg q.hν hS.le)

theorem Forward.interior {q : Rates} {S A I R : ℝ → ℝ} (h : q.Forward S A I R)
    (t : ℝ) (ht : 0 ≤ t) : Interior (S t) (A t) (I t) (R t) :=
  interior_Icc (q := q) ht h.init (h.cS.mono Icc_subset_Ici_self)
    (h.cA.mono Icc_subset_Ici_self) (h.cI.mono Icc_subset_Ici_self)
    (h.cR.mono Icc_subset_Ici_self)
    (fun x hx => ⟨h.s' x hx.1, h.a' x hx.1, h.i' x hx.1, h.r' x hx.1⟩)

/-- Recruitment forces the susceptible component away from zero. -/
theorem Forward.lowerS {q : Rates} {S A I R : ℝ → ℝ} (h : q.Forward S A I R) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in atTop, a ≤ S t := by
  let K := q.μ+q.ν+q.βA+q.βI
  have hK : 0 < K := by
    unfold K
    linarith only [q.hμ,q.hν,q.hβA,q.hβI]
  let a := q.μ/2/K
  have hS : ∀ᶠ t in atTop, a < S t := by
    have hd : ∀ᶠ t in atTop, HasDerivAt S (q.dS (S t) (A t) (I t) (R t)) t :=
      (eventually_gt_atTop 0).mono h.s'
    apply eventual_above (half_pos q.hμ) hd
    filter_upwards [eventually_ge_atTop 0] with t ht
    intro hs
    have h₁ := susceptible_input q (h.interior t ht)
    have h₂ := (le_div_iff₀ hK).mp hs
    unfold K at h₂
    linarith only [h₁,h₂]
  exact ⟨a,div_pos (half_pos q.hμ) hK,hS.mono (fun _ ht => ht.le)⟩

end Bio.sairs_global_stability_conjecture.Rates

/-! ## Global continuation of trajectories in a compact set -/

open Filter Topology Set

namespace Bio.sairs_global_stability_conjecture

/-- Local Picard–Lindelöf times can be made uniform over a compact set
    of starting points. The vector field need not be globally Lipschitz. -/
private theorem uniform_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : E → E) (hF : ContDiff ℝ 1 F) (K : Set E) (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∃ f : ℝ → E, f 0 = x ∧
      ∀ t ∈ Icc 0 δ, HasDerivAt f (F (f t)) t := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1,zero_lt_one,fun _ hx => False.elim hx⟩
  · rintro _ _ hsub ⟨δ,hδ,h⟩
    exact ⟨δ,hδ,fun x hx => h x (hsub hx)⟩
  · rintro U V ⟨δ,hδ,hu⟩ ⟨ε,hε,hv⟩
    refine ⟨min δ ε,lt_min hδ hε,?_⟩
    rintro x (hx|hx)
    · obtain ⟨f,hf,h⟩ := hu x hx
      exact ⟨f,hf,fun t ht => h t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩
    · obtain ⟨f,hf,h⟩ := hv x hx
      exact ⟨f,hf,fun t ht => h t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩⟩
  · intro x _
    obtain ⟨r,hr,ε,hε,h⟩ :=
      (hF.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨Metric.closedBall x r,mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hr),
      ε/2,half_pos hε,?_⟩
    intro y hy
    obtain ⟨f,hf,hd⟩ := h y hy
    exact ⟨f,hf,fun t ht => hd t ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩

/-- Concatenate equal-length solution segments. At a joint the two derivatives
    both equal the vector field at the shared endpoint. -/
private theorem join_steps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) {δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ → E)
    (hd : ∀ n, ∀ t ∈ Icc 0 δ, HasDerivAt (g n) (F (g n t)) t)
    (hg : ∀ n, g (n+1) 0 = g n δ) :
    ∃ f : ℝ → E, f 0 = g 0 0 ∧ ContinuousOn f (Ici 0) ∧
      ∀ t : ℝ, 0 < t → HasDerivAt f (F (f t)) t := by
  let u : ℕ → ℝ := fun n => (n : ℝ) * δ
  have u0 : u 0 = 0 := by simp [u]
  have us : ∀ n : ℕ, u (n+1) = u n + δ := by
    intro n
    simp [u,add_mul]
  have ult (n : ℕ) : u n < u (n+1) := by rw [us]; exact lt_add_of_pos_right _ hδ
  let f : ℝ → E := fun t => g ⌊t/δ⌋₊ (t - u ⌊t/δ⌋₊)
  have hf : ∀ n : ℕ, ∀ t ∈ Ico (u n) (u (n+1)), f t = g n (t - u n) := by
    intro n t ht
    have ht0 : 0 ≤ t := (show 0 ≤ u n by unfold u; positivity).trans ht.1
    have hn : ⌊t/δ⌋₊ = n := by
      rw [Nat.floor_eq_iff (div_nonneg ht0 hδ.le), le_div_iff₀ hδ, div_lt_iff₀ hδ]
      exact ⟨ht.1,by simpa only [u,Nat.cast_add,Nat.cast_one] using ht.2⟩
    unfold f
    rw [hn]
  have heq : ∀ n : ℕ, ∀ t ∈ Icc (u n) (u (n+1)), f t = g n (t - u n) := by
    intro n t ht
    rcases ht.2.eq_or_lt with rfl|hlt
    · rw [hf (n+1) _ ⟨le_rfl,ult _⟩, sub_self, hg n, us n, add_sub_cancel_left]
    exact hf n _ ⟨ht.1,hlt⟩
  have hseg : ∀ n : ℕ, ∀ t ∈ Icc (u n) (u (n+1)),
      HasDerivWithinAt f (F (f t)) (Icc (u n) (u (n+1))) t := by
    intro n t ht
    have hh : t - u n ∈ Icc 0 δ :=
      ⟨sub_nonneg.mpr ht.1, by linarith only [ht.2,us n]⟩
    have hder := (hd n _ hh).scomp t ((hasDerivAt_id' t).sub_const (u n))
    rw [one_smul] at hder
    rw [heq n t ht]
    exact hder.hasDerivWithinAt.congr_of_mem (heq n) ht
  have hpos : ∀ t : ℝ, 0 < t → HasDerivAt f (F (f t)) t := by
    intro t ht
    let n := ⌊t/δ⌋₊
    have h₁ : u n ≤ t := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht.le hδ.le))
    have h₂ : t < u (n+1) := by
      simpa only [u,n,Nat.cast_add,Nat.cast_one] using
        (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (t/δ))
    have hright := hseg n t ⟨h₁,h₂.le⟩
    rcases h₁.lt_or_eq with hlt|he
    · exact hright.hasDerivAt (Icc_mem_nhds hlt h₂)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by
      intro hzero
      rw [hzero,u0] at he
      exact ht.ne he)
    change n = k + 1 at hk
    have hk' : u k < t := (ult k).trans_eq (by rw [← hk,he])
    have hleft := hseg k t ⟨hk'.le, by rw [← hk,he]⟩
    rw [← hk] at hleft
    have hall := hleft.union hright
    rw [Icc_union_Icc_eq_Icc (hk'.le.trans he.ge) (ult n).le] at hall
    exact hall.hasDerivAt (Icc_mem_nhds hk' h₂)
  have hz : 0 ∈ Icc (u 0) (u (0+1)) := ⟨u0.le, u0.ge.trans (ult 0).le⟩
  refine ⟨f, by rw [heq 0 0 hz,u0,sub_zero], ?_, hpos⟩
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with rfl|hlt
  · have hc := (hseg 0 0 hz).continuousWithinAt
    rw [u0] at hc
    exact hc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (u0.ge.trans_lt (ult 0)))
  exact (hpos t hlt).continuousAt.continuousWithinAt

/-- Forward existence for a continuously differentiable, autonomous vector field
    on an invariant set contained in a compact set. -/
theorem global_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (hF : ContDiff ℝ 1 F) (s K : Set E) (hK : IsCompact K) (hsub : s ⊆ K)
    (hinv : ∀ (f : ℝ → E) (T : ℝ), 0 ≤ T → f 0 ∈ s → ContinuousOn f (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt f (F (f t)) t) → f T ∈ s)
    (x : E) (hx : x ∈ s) :
    ∃ f : ℝ → E, f 0 = x ∧ ContinuousOn f (Ici 0) ∧
      ∀ t : ℝ, 0 < t → HasDerivAt f (F (f t)) t := by
  obtain ⟨δ,hδ,h⟩ := uniform_time F hF K hK
  choose φ hφ hd using fun y : s => h y (hsub y.property)
  have hm : ∀ y : s, φ y δ ∈ s := by
    intro y
    exact hinv (φ y) δ hδ.le (by rw [hφ]; exact y.property)
      (fun t ht => (hd y t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd y t (Ioo_subset_Icc_self ht))
  let step : s → s := fun y => ⟨φ y δ,hm y⟩
  let state : ℕ → s := fun n => step^[n] ⟨x,hx⟩
  have hj : ∀ n, φ (state (n+1)) 0 = φ (state n) δ := by
    intro n
    rw [hφ]
    unfold state
    rw [Function.iterate_succ_apply']
  obtain ⟨f,hf,hc,hder⟩ := join_steps F hδ (fun n => φ (state n)) (fun n => hd (state n)) hj
  exact ⟨f,hf.trans (hφ (state 0)),hc,hder⟩

end Bio.sairs_global_stability_conjecture

/-! ## Existence from every interior initial state -/

open Filter Topology Set

namespace Bio.sairs_global_stability_conjecture

noncomputable section

private def Rates.flow (q : Rates) (x : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (q.dS x.1 x.2.1 x.2.2.1 x.2.2.2, q.dA x.1 x.2.1 x.2.2.1,
    q.dI x.2.1 x.2.2.1, q.dR x.1 x.2.1 x.2.2.1 x.2.2.2)

private theorem Rates.flow_deriv (q : Rates) {f : ℝ → ℝ × ℝ × ℝ × ℝ} {t : ℝ}
    (hd : HasDerivAt f (q.flow (f t)) t) :
    HasDerivAt (fun u => (f u).1) (q.dS (f t).1 (f t).2.1 (f t).2.2.1 (f t).2.2.2) t ∧
    HasDerivAt (fun u => (f u).2.1) (q.dA (f t).1 (f t).2.1 (f t).2.2.1) t ∧
    HasDerivAt (fun u => (f u).2.2.1) (q.dI (f t).2.1 (f t).2.2.1) t ∧
    HasDerivAt (fun u => (f u).2.2.2) (q.dR (f t).1 (f t).2.1 (f t).2.2.1 (f t).2.2.2) t := by
  have h2 := hasFDerivAt_snd.comp_hasDerivAt t hd
  have h3 := hasFDerivAt_snd.comp_hasDerivAt t h2
  have ds := hasFDerivAt_fst.comp_hasDerivAt t hd
  have da := hasFDerivAt_fst.comp_hasDerivAt t h2
  have di := hasFDerivAt_fst.comp_hasDerivAt t h3
  have dr := hasFDerivAt_snd.comp_hasDerivAt t h3
  exact ⟨ds,da,di,dr⟩

set_option maxHeartbeats 600000 in
theorem Rates.start (q : Rates) (s a i r : ℝ) (hi : Rates.Interior s a i r) :
    ∃ S A I R : ℝ → ℝ, S 0 = s ∧ A 0 = a ∧ I 0 = i ∧ R 0 = r ∧ q.Forward S A I R := by
  let U := {x : ℝ × ℝ × ℝ × ℝ | Rates.Interior x.1 x.2.1 x.2.2.1 x.2.2.2}
  let K : Set (ℝ × ℝ × ℝ × ℝ) := Icc (0,0,0,0) (1,1,1,1)
  have hsub : U ⊆ K := by
    rintro ⟨S,A,I,R⟩ ⟨hS,hA,hI,hR,ht⟩
    change 0 < S at hS
    change 0 < A at hA
    change 0 < I at hI
    change 0 < R at hR
    change S+A+I+R=1 at ht
    simp only [K,mem_Icc,Prod.mk_le_mk]
    exact ⟨⟨hS.le,hA.le,hI.le,hR.le⟩,by linarith,by linarith,by linarith,by linarith⟩
  have smooth : ContDiff ℝ 1 q.flow := by
    unfold Rates.flow Rates.dS Rates.dA Rates.dI Rates.dR
    fun_prop
  have inv : ∀ (f : ℝ → ℝ × ℝ × ℝ × ℝ) (T : ℝ), 0 ≤ T → f 0 ∈ U →
      ContinuousOn f (Icc 0 T) → (∀ t ∈ Ioo 0 T, HasDerivAt f (q.flow (f t)) t) →
      f T ∈ U := by
    intro f T hT init hc hd
    exact Rates.interior_Icc (q := q) (S := fun t => (f t).1) (A := fun t => (f t).2.1)
      (I := fun t => (f t).2.2.1) (R := fun t => (f t).2.2.2)
      hT init hc.fst hc.snd.fst hc.snd.snd.fst hc.snd.snd.snd
      (fun t ht => q.flow_deriv (hd t ht))
  obtain ⟨f,hf,hc,hd⟩ := global_exists q.flow smooth U K isCompact_Icc hsub inv (s,a,i,r) hi
  refine ⟨fun t => (f t).1,fun t => (f t).2.1,fun t => (f t).2.2.1,fun t => (f t).2.2.2,
    by simp only [hf],by simp only [hf],by simp only [hf],by simp only [hf],?_⟩
  exact ⟨by rw [hf]; exact hi, hc.fst,hc.snd.fst,hc.snd.snd.fst,hc.snd.snd.snd,
    fun t ht => (q.flow_deriv (hd t ht)).1,
    fun t ht => (q.flow_deriv (hd t ht)).2.1,
    fun t ht => (q.flow_deriv (hd t ht)).2.2.1,
    fun t ht => (q.flow_deriv (hd t ht)).2.2.2⟩

end
end Bio.sairs_global_stability_conjecture

/-! ## Transformation of a forward solution -/

open Filter Topology Set
noncomputable section
namespace Bio.sairs_global_stability_conjecture

theorem Bridge.lift {q : Rates} {p : Model} (b : Bridge q p)
    {S A I R : ℝ → ℝ} (h : q.Forward S A I R) :
    ∃ w : Path p,
      w.X = (fun t => q.P*S t-p.M*p.n) ∧ w.v = (fun t => q.P*A t-q.b*(q.c*I t)) ∧
      w.Z = (fun t => q.c*I t) ∧
      ContinuousOn w.X (Ici 0) ∧ ContinuousOn w.v (Ici 0) ∧ ContinuousOn w.Z (Ici 0) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt w.X (p.dx (w.X t) (w.v t) (w.Z t)) t ∧
        HasDerivAt w.v (p.dv (w.X t) (w.v t) (w.Z t)) t ∧ HasDerivAt w.Z (w.v t) t) ∧
      (∀ᶠ t in atTop, -p.M*w.Z t < w.v t) ∧
      (∃ a : ℝ, -(p.M*p.n) < a ∧ ∀ᶠ t in atTop, a ≤ w.X t) := by
  let X : ℝ → ℝ := fun t => q.P*S t-p.M*p.n
  let Z : ℝ → ℝ := fun t => q.c*I t
  let v : ℝ → ℝ := fun t => q.P*A t-q.b*(q.c*I t)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt X (p.dx (X t) (v t) (Z t)) t ∧
      HasDerivAt v (p.dv (X t) (v t) (Z t)) t ∧ HasDerivAt Z (v t) t := by
    have hsum := (h.interior t ht.le).2.2.2.2
    dsimp only [X,v,Z]
    rw [b.drift _ _ _ _ hsum, b.accel]
    refine ⟨((h.s' t ht).const_mul q.P).sub_const _,
      ((h.a' t ht).const_mul q.P).sub (((h.i' t ht).const_mul q.c).const_mul q.b),?_⟩
    rw [← Bridge.velocity]
    exact (h.i' t ht).const_mul q.c
  have ht : ∀ᶠ t : ℝ in atTop, 0 < t := eventually_gt_atTop 0
  have hu : ∀ᶠ t : ℝ in atTop, 0 < q.P*S t ∧ q.P*S t ≤ q.P ∧ 0 < q.P*A t ∧
      q.P*A t ≤ q.P ∧ 0 < q.c*I t ∧ q.c*I t ≤ q.c := by
    filter_upwards [ht] with t hpos
    obtain ⟨hs,ha,hi,hr,hm⟩ := h.interior t hpos.le
    exact ⟨mul_pos b.hP hs,mul_le_of_le_one_right b.hP.le (by linarith),
        mul_pos b.hP ha,mul_le_of_le_one_right b.hP.le (by linarith),
        mul_pos b.hc hi,mul_le_of_le_one_right b.hc.le (by linarith)⟩
  have hx : ∃ B : ℝ, ∀ᶠ t in atTop, |X t| ≤ B := by
    refine ⟨q.P+p.M*p.n, ?_⟩
    filter_upwards [hu] with t hh
    unfold X
    rw [abs_le]
    constructor <;> linarith only [hh.1,hh.2.1,b.hP,mul_pos p.hM p.hn]
  have hv : ∃ B : ℝ, ∀ᶠ t in atTop, |v t| ≤ B := by
    refine ⟨q.P+q.b*q.c, ?_⟩
    filter_upwards [hu] with t hh
    obtain ⟨_,_,ha,ha',hi,hi'⟩ := hh
    unfold v
    rw [abs_le]
    constructor <;> linarith only [ha,ha',b.hP,mul_pos q.hb b.hc,mul_pos q.hb hi,
        mul_le_mul_of_nonneg_left hi' q.hb.le]
  have hz : ∃ B : ℝ, ∀ᶠ t in atTop, |Z t| ≤ B := by
    refine ⟨q.c, ?_⟩
    filter_upwards [hu] with t hh
    unfold Z
    rw [abs_of_pos hh.2.2.2.2.1]
    exact hh.2.2.2.2.2
  have hxp : ∀ᶠ t in atTop, -(p.M*p.n) < X t := by
    filter_upwards [hu] with t hh
    unfold X
    linarith only [hh.1]
  have hzp : ∀ᶠ t in atTop, 0 < Z t := hu.mono fun _ hh => hh.2.2.2.2.1
  have hf : ∀ᶠ t in atTop, 0 < Z t + p.e*v t := by
    filter_upwards [ht] with t hpos
    obtain ⟨_,ha,hi,_,_⟩ := h.interior t hpos.le
    unfold Z v
    rw [b.force]
    rcases q.hβI.eq_or_lt with hz|hz
    · have hβ : 0 < q.βA := by
        have hp := b.hP
        unfold Rates.P at hp
        rw [← hz,mul_zero,add_zero] at hp
        exact pos_of_mul_pos_right hp q.hb.le
      exact add_pos_of_pos_of_nonneg (mul_pos hβ ha) (mul_nonneg q.hβI hi.le)
    exact add_pos_of_nonneg_of_pos (mul_nonneg q.hβA ha.le) (mul_pos hz hi)
  let w : Path p := ⟨X,v,Z,hx,hv,hz,hxp,hzp,hf,
    ht.mono (fun t h' => (hd t h').1),ht.mono (fun t h' => (hd t h').2.1),
    ht.mono (fun t h' => (hd t h').2.2)⟩
  refine ⟨w,rfl,rfl,rfl,(continuousOn_const.mul h.cS).sub continuousOn_const,
    (continuousOn_const.mul h.cA).sub (continuousOn_const.mul (continuousOn_const.mul h.cI)),
    continuousOn_const.mul h.cI,hd,?_,?_⟩
  · filter_upwards [hu] with t hh
    change -p.M*(q.c*I t) < q.P*A t-q.b*(q.c*I t)
    linarith only [hh.2.2.1,mul_le_mul_of_nonneg_right b.hMb hh.2.2.2.2.1.le]
  · obtain ⟨a,ha,hS⟩ := h.lowerS
    refine ⟨q.P*a-p.M*p.n,by linarith only [mul_pos b.hP ha],?_⟩
    filter_upwards [hS] with t ht'
    exact sub_le_sub (mul_le_mul_of_nonneg_left ht' b.hP.le) le_rfl

end Bio.sairs_global_stability_conjecture
end

/-! ## Lyapunov stability of the normalized equilibrium -/

namespace Bio.sairs_global_stability_conjecture

open Filter Topology Set

noncomputable section

namespace LocalEnergy

/- The open set where the rescaled dissipation is positive contains the
   compact unit sphere at scale zero.  Thus a cubic perturbation cannot
   reverse the sign of a strictly negative quadratic form near the origin. -/
private theorem cubic_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (d h : E → ℝ) (dc : Continuous d) (hc : Continuous h)
    (ds : ∀ (r : ℝ) (x : E), d (r • x) = r^2 * d x)
    (hs : ∀ (r : ℝ) (x : E), h (r • x) = r^3 * h x)
    (dp : ∀ x, x ≠ 0 → 0 < d x) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : E, ‖x‖ < R → h x ≤ d x := by
  let U : Set (ℝ × E) := {p | p.1 * h p.2 < d p.2}
  have ho : IsOpen U :=
    isOpen_lt (continuous_fst.mul (hc.comp continuous_snd)) (dc.comp continuous_snd)
  have sub : ({0} : Set ℝ) ×ˢ (Metric.sphere (0 : E) 1) ⊆ U := by
    rintro ⟨r,x⟩ ⟨(hr : r = 0),hx⟩
    have hne : x ≠ 0 := by
      rintro rfl
      simp at hx
    change r * h x < d x
    simpa [hr] using dp x hne
  obtain ⟨a,b,oa,_,ha,hb,hab⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) ho sub
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (oa.mem_nhds (ha (mem_singleton 0)))
  refine ⟨R,hR,?_⟩
  intro x hx
  by_cases ht : x = 0
  · have hd0 := ds 0 0
    have hh0 := hs 0 0
    simp at hd0 hh0
    simp [ht,hd0,hh0]
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr ht
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ Metric.sphere (0 : E) 1 := by
    simp [y, norm_smul, inv_mul_cancel₀ hp.ne']
  have hr : ‖x‖ ∈ a := hball (by simpa using hx)
  have hsmall : ‖x‖ * h y < d y := hab (show (‖x‖,y) ∈ a ×ˢ b from ⟨hr,hb hy⟩)
  have heq : ‖x‖ • y = x := smul_inv_smul₀ hp.ne' x
  calc
    h x = h (‖x‖ • y) := congrArg h heq.symm
    _ = ‖x‖^2 * (‖x‖ * h y) := by rw [hs]; ring
    _ ≤ ‖x‖^2 * d y := mul_le_mul_of_nonneg_left hsmall.le (sq_nonneg _)
    _ = d x := (ds ‖x‖ y).symm.trans (congrArg d heq)

private theorem trapping {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (Q : E → ℝ) (hQ : Continuous Q) (hQ0 : Q 0 = 0) (hp : ∀ x, x ≠ 0 → 0 < Q x)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ → E, ContinuousOn x (Ici 0) →
      (∀ t : ℝ, 0 < t → ‖x t‖ < R →
        ∃ r : ℝ, HasDerivAt (fun u => Q (x u)) r t ∧ r ≤ 0) →
      ‖x 0‖ < δ → ∀ t : ℝ, 0 ≤ t → ‖x t‖ < ε := by
  let r := min ε R
  have hr : 0 < r := lt_min hε hR
  obtain ⟨b,hb,hbound⟩ := (isCompact_sphere (0 : E) r).exists_forall_le'
    hQ.continuousOn (a := 0) fun x hx => hp x (by
      rintro rfl
      have : (0 : ℝ) = r := by simpa using hx
      exact hr.ne this)
  have hu : ∀ᶠ x in 𝓝 (0 : E), Q x < b :=
    hQ.continuousAt.eventually (gt_mem_nhds (hQ0 ▸ hb : Q 0 < b))
  obtain ⟨δ,hδ,hδu⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨min r δ,lt_min hr hδ,?_⟩
  intro x xc xd h0 t ht
  have h0b : Q (x 0) < b := hδu (by simpa using (lt_min_iff.mp h0).2)
  have h0r : ‖x 0‖ < r := (lt_min_iff.mp h0).1
  have reach : ∀ u : ℝ, 0 ≤ u → r ≤ ‖x u‖ → ∃ s ∈ Icc 0 u, ‖x s‖ = r := by
    intro u hu' hur
    exact intermediate_value_Icc hu' (xc.norm.mono Icc_subset_Ici_self) ⟨h0r.le,hur⟩
  by_contra! ht'
  obtain ⟨s,hs,hsr⟩ := reach t ht ((min_le_left _ _).trans ht')
  let K := Icc 0 t ∩ (fun u => ‖x u‖) ⁻¹' ({r} : Set ℝ)
  have hc : IsCompact K := isCompact_Icc.of_isClosed_subset
    ((xc.norm.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨T,⟨⟨hT,hTt⟩,hTe⟩,hmin⟩ := hc.exists_isLeast ⟨s,hs,hsr⟩
  change ‖x T‖ = r at hTe
  have hder : ∀ u ∈ interior (Icc 0 T),
      ∃ q : ℝ, HasDerivAt (fun v => Q (x v)) q u ∧ q ≤ 0 := by
    rw [interior_Icc]
    intro u hu'
    apply xd u hu'.1
    suffices ‖x u‖ < r from this.trans_le (min_le_right _ _)
    by_contra! huv
    obtain ⟨v,hv,hve⟩ := reach u hu'.1.le huv
    have hvk : v ∈ K := ⟨⟨hv.1,hv.2.trans (hu'.2.le.trans hTt)⟩,hve⟩
    exact (hu'.2.not_ge ((hmin hvk).trans hv.2))
  have hanti : AntitoneOn (fun u => Q (x u)) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hQ.comp_continuousOn (xc.mono Icc_subset_Ici_self))
    · intro u hu'
      obtain ⟨q,hq,_⟩ := hder u hu'
      exact hq.differentiableAt.differentiableWithinAt
    · intro u hu'
      obtain ⟨q,hq,hql⟩ := hder u hu'
      exact hq.deriv.le.trans hql
  exact h0b.not_ge ((hbound (x T) (by simpa using hTe)).trans
    (hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT))

/- For the companion form w' = -a w - c v - d z, v' = w, z' = v,
   use the multiplier F = w + (a-e) v + e z.  At e = 0 the strict
   cubic Hurwitz condition gives a positive definite energy.
   A small e > 0 makes all three dissipation coefficients positive. -/
private def av (a c e : ℝ) := c - e + (a-e)*e
private def bz (d e : ℝ) := d + e^2
private def cz (a c d e : ℝ) := (a-e)*d + e*(c-e)
private def dv (a c d e : ℝ) := (a-e)*(c-e) - d - e^2

private theorem coef {a c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hh : d < a*c) :
    ∃ e : ℝ, 0 < e ∧ 0 < av a c e ∧ 0 < av a c e * cz a c d e - (bz d e)^2 ∧
      0 < dv a c d e := by
  have h1 : 0 < av a c 0 := by simpa [av] using hc
  have h2 : 0 < av a c 0 * cz a c d 0 - (bz d 0)^2 := by
    rw [show av a c 0 * cz a c d 0 - (bz d 0)^2 = d * (a*c-d) by unfold av bz cz; ring]
    exact mul_pos hd (sub_pos.mpr hh)
  have h3 : 0 < dv a c d 0 := by simpa [dv] using sub_pos.mpr hh
  have f1 : Continuous (fun e => av a c e) := by unfold av; fun_prop
  have f2 : Continuous (fun e => av a c e * cz a c d e - (bz d e)^2) := by
    unfold av bz cz
    fun_prop
  have f3 : Continuous (fun e => dv a c d e) := by unfold dv; fun_prop
  have hr : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have hf1 : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < av a c e :=
    f1.continuousWithinAt.eventually (lt_mem_nhds h1)
  have hf2 : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < av a c e * cz a c d e - (bz d e)^2 :=
    f2.continuousWithinAt.eventually (lt_mem_nhds h2)
  have hf3 : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < dv a c d e :=
    f3.continuousWithinAt.eventually (lt_mem_nhds h3)
  exact (hr.and (hf1.and (hf2.and hf3))).exists

private def energy (L ell a c d e : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  let w := L*x.1 - ell*x.2.1
  let v := x.2.1
  let z := x.2.2
  (w + (a-e)*v + e*z)^2 + av a c e * v^2 + 2*bz d e*z*v + cz a c d e*z^2

private def diss (L ell a c d e : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  2 * (e * (L*x.1 - ell*x.2.1)^2 + dv a c d e * x.2.1^2 + e*d * x.2.2^2)

private def rem (L ell a c d e b u : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  let w := L*x.1 - ell*x.2.1
  let v := x.2.1
  let z := x.2.2
  2 * ((a-e-L-ell)*(w+(a-e)*v+e*z) + av a c e*v + bz d e*z) * ((b*z+u*v)*x.1)

private theorem energy_pos {L ell a c d e : ℝ} (hL : 0 < L)
    (h1 : 0 < av a c e) (h2 : 0 < av a c e * cz a c d e - (bz d e)^2)
    (x : ℝ × ℝ × ℝ) (hx : x ≠ 0) :
    0 < energy L ell a c d e x := by
  rcases x with ⟨s,v,z⟩
  let f := L*s - ell*v + (a-e)*v + e*z
  have eq : av a c e * energy L ell a c d e (s,v,z) =
      av a c e * f^2 + (av a c e*v + bz d e*z)^2 +
      (av a c e * cz a c d e - (bz d e)^2)*z^2 := by
    simp only [energy,f]
    ring
  apply pos_of_mul_pos_right _ h1.le
  rw [eq]
  by_cases hz : z = 0
  · subst z
    by_cases hv : v = 0
    · subst v
      have hsn : s ≠ 0 := fun hs => hx (by rw [hs]; rfl)
      simp only [f,mul_zero,sub_zero,add_zero]
      positivity
    · simp only [mul_zero,add_zero]
      positivity
  · positivity

private theorem diss_pos {L ell a c d e : ℝ} (hL : 0 < L) (hd : 0 < d)
    (he : 0 < e) (h3 : 0 < dv a c d e)
    (x : ℝ × ℝ × ℝ) (hx : x ≠ 0) :
    0 < diss L ell a c d e x := by
  rcases x with ⟨s,v,z⟩
  simp only [diss]
  by_cases hz : z = 0
  · subst z
    by_cases hv : v = 0
    · subst v
      have hsn : s ≠ 0 := fun hs => hx (by rw [hs]; rfl)
      simp only [mul_zero,sub_zero]
      positivity
    · positivity
  · positivity

set_option maxHeartbeats 750000 in
private theorem energy_d {m C D L ell b u a c d e : ℝ}
    (ha : a = m+L+ell) (hc : c = m*ell+L*C) (hd : d = L*D)
    {s v z : ℝ → ℝ} {t : ℝ}
    (hs : HasDerivAt s (-m*s t - (L*s t - ell*v t + (b*z t+u*v t)*s t) - C*v t - D*z t) t)
    (hv : HasDerivAt v (L*s t - ell*v t + (b*z t+u*v t)*s t) t)
    (hz : HasDerivAt z (v t) t) :
    HasDerivAt (fun r => energy L ell a c d e (s r,v r,z r))
      (rem L ell a c d e b u (s t,v t,z t) - diss L ell a c d e (s t,v t,z t)) t := by
  let w : ℝ → ℝ := fun r => L*s r - ell*v r
  let R := (b*z t+u*v t)*s t
  have hw : HasDerivAt w (-a*w t - c*v t - d*z t - (L+ell)*R) t := by
    unfold w
    convert (hs.const_mul L).sub (hv.const_mul ell) using 1 <;> try rfl
    rw [ha,hc,hd]
    unfold R
    ring
  change HasDerivAt v (w t + R) t at hv
  have hf := (hw.add (hv.const_mul (a-e))).add (hz.const_mul e)
  have hq := ((((hf.pow 2).add ((hv.pow 2).const_mul (av a c e))).add
    ((hz.const_mul (2 * bz d e)).mul hv)).add ((hz.pow 2).const_mul (cz a c d e)))
  convert hq using 1 <;> try rfl
  simp only [rem,diss,w,R,av,bz,cz,dv,Pi.add_apply]
  ring

end LocalEnergy

open LocalEnergy in
set_option maxHeartbeats 800000 in
theorem sairs_local_stability {m C D L ell b u : ℝ}
    (hm : 0 < m) (hC : 0 < C) (hD : 0 < D) (hL : 0 < L) (he : 0 < ell)
    (hh : L*D < (m+L+ell)*(m*ell+L*C)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s v z : ℝ → ℝ),
      ContinuousOn s (Ici 0) → ContinuousOn v (Ici 0) → ContinuousOn z (Ici 0) →
      (∀ t : ℝ, 0 < t →
        HasDerivAt s (-m*s t - (L*s t - ell*v t + (b*z t+u*v t)*s t) - C*v t - D*z t) t ∧
        HasDerivAt v (L*s t - ell*v t + (b*z t+u*v t)*s t) t ∧ HasDerivAt z (v t) t) →
      |s 0| < δ → |v 0| < δ → |z 0| < δ →
      ∀ t : ℝ, 0 ≤ t → |s t| < ε ∧ |v t| < ε ∧ |z t| < ε := by
  let a := m+L+ell
  let c := m*ell+L*C
  let d := L*D
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := mul_pos hL hD
  change d < a*c at hh
  obtain ⟨e,he',h1,h2,h3⟩ := coef hc hd hh
  have dcont : Continuous (diss L ell a c d e) := by unfold diss; fun_prop
  have rcont : Continuous (rem L ell a c d e b u) := by unfold rem; fun_prop
  have dhom : ∀ (r : ℝ) (x : ℝ × ℝ × ℝ),
      diss L ell a c d e (r • x) = r^2 * diss L ell a c d e x := by
    intro r x
    simp only [diss,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have rhom : ∀ (r : ℝ) (x : ℝ × ℝ × ℝ),
      rem L ell a c d e b u (r • x) = r^3 * rem L ell a c d e b u x := by
    intro r x
    simp only [rem,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  obtain ⟨R,hR,hsmall⟩ := cubic_small _ _ dcont rcont dhom rhom (diss_pos hL hd he' h3)
  have qcont : Continuous (energy L ell a c d e) := by unfold energy; fun_prop
  have qzero : energy L ell a c d e 0 = 0 := by simp [energy]
  obtain ⟨δ,hδ,htrap⟩ := trapping _ qcont qzero (energy_pos hL h1 h2) hR hε
  refine ⟨δ,hδ,?_⟩
  intro s v z sc vc zc diff hs hv hz t ht
  have init : ‖(s 0,v 0,z 0)‖ < δ := by
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff] using And.intro hs (And.intro hv hz)
  have ht' := htrap (fun r => (s r,v r,z r)) (sc.prodMk (vc.prodMk zc)) (by
    intro r hr hr'
    obtain ⟨hs',hv',hz'⟩ := diff r hr
    exact ⟨_,energy_d (e := e) (a := a) (c := c) (d := d) rfl rfl rfl hs' hv' hz',
      sub_nonpos.mpr (hsmall _ hr')⟩) init t ht
  simpa only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff] using ht'

theorem Model.stable (p : Model) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (X v Z : ℝ → ℝ),
      ContinuousOn X (Ici 0) → ContinuousOn v (Ici 0) → ContinuousOn Z (Ici 0) →
      (∀ t : ℝ, 0 < t →
        HasDerivAt X (p.dx (X t) (v t) (Z t)) t ∧
        HasDerivAt v (p.dv (X t) (v t) (Z t)) t ∧ HasDerivAt Z (v t) t) →
      |X 0| < δ → |v 0| < δ → |Z 0 - p.L| < δ →
      ∀ t : ℝ, 0 ≤ t → |X t| < ε ∧ |v t| < ε ∧ |Z t - p.L| < ε := by
  have hdc : p.D < (p.g+p.n)*p.C := by
    unfold Model.C Model.D
    nlinarith only [mul_le_mul_of_nonneg_left p.hkM p.hg,
      sq_nonneg p.g, mul_nonneg p.hg p.hn.le, sq_pos_of_pos p.hn]
  have hmc : p.D < (p.m+p.L+p.l)*p.C :=
    hdc.trans (mul_lt_mul_of_pos_right (by linarith [p.hgm,p.hL,p.hnl]) p.hC)
  have hhur : p.L*p.D < (p.m+p.L+p.l)*(p.m*p.l+p.L*p.C) := by
    have hpos : 0 < p.m+p.L+p.l := add_pos (add_pos p.hm p.hL) p.hl
    linarith only [mul_lt_mul_of_pos_left hmc p.hL, mul_pos hpos (mul_pos p.hm p.hl)]
  obtain ⟨δ,hδ,hstab⟩ := sairs_local_stability (b := 1) (u := p.e)
    p.hm p.hC p.hD p.hL p.hl hhur ε hε
  refine ⟨δ,hδ,?_⟩
  intro X v Z hX hv hZ hd hXi hvi hZi
  refine hstab X v (fun t => Z t - p.L) hX hv (hZ.sub continuousOn_const) ?_ hXi hvi hZi
  intro t ht
  obtain ⟨hx,hv',hz⟩ := hd t ht
  have heq : p.L*X t - p.l*v t + (1*(Z t-p.L)+p.e*v t)*X t = p.dv (X t) (v t) (Z t) := by
    unfold Model.dv
    ring
  rw [heq]
  exact ⟨hx,hv',hz.sub_const p.L⟩

end
end Bio.sairs_global_stability_conjecture

/-! ## Stability and convergence in the four original coordinates -/

namespace Bio.sairs_global_stability_conjecture

open Filter Topology Set

noncomputable section

/- The changes of coordinates are continuous in both directions. The inverse
   reconstructs the fourth coordinate by conservation of the total mass. -/
private def reduceCoords (p : Model) (P b c : ℝ) (x : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (P*x.1-p.M*p.n, P*x.2.1-b*(c*x.2.2.1), c*x.2.2.1)

private def restoreCoords (p : Model) (P b c : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let S := (x.1+p.M*p.n)/P
  let A := (x.2.1+b*x.2.2)/P
  let I := x.2.2/c
  (S,A,I,1-S-A-I)

private theorem restore_cont (p : Model) (P b c : ℝ) :
    Continuous (restoreCoords p P b c) := by
  unfold restoreCoords
  fun_prop

private theorem reduce_eq {p : Model} {P b c s a i r : ℝ}
    (hs : P*s = p.M*p.n) (ha : P*a = b*p.L) (hi : c*i = p.L) :
    reduceCoords p P b c (s,a,i,r) = (0,0,p.L) := by
  simp [reduceCoords,hs,ha,hi]

private theorem restore_eq (p : Model) {P b c s a i r : ℝ}
    (hP : 0 < P) (hc : 0 < c) (hr : s+a+i+r = 1) :
    restoreCoords p P b c (reduceCoords p P b c (s,a,i,r)) = (s,a,i,r) := by
  have hs : (P*s-p.M*p.n+p.M*p.n)/P = s := by rw [sub_add_cancel,mul_div_cancel_left₀ _ hP.ne']
  have ha : (P*a-b*(c*i)+b*(c*i))/P = a := by rw [sub_add_cancel,mul_div_cancel_left₀ _ hP.ne']
  have hi : c*i/c = i := mul_div_cancel_left₀ _ hc.ne'
  simp only [restoreCoords,reduceCoords,hs,ha,hi,show 1-s-a-i = r by linarith only [hr]]

theorem transfer_stable (p : Model) (P b c s a i r : ℝ)
    (hP : 0 < P) (_hb : 0 < b) (hc : 0 < c)
    (hs : P*s = p.M*p.n) (ha : P*a = b*p.L) (hi : c*i = p.L) (hr : s+a+i+r = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S A I R : ℝ → ℝ) (w : Path p),
      (∀ t : ℝ, 0 ≤ t → S t+A t+I t+R t=1) →
      w.X = (fun t => P*S t-p.M*p.n) → w.v = (fun t => P*A t-b*(c*I t)) →
      w.Z = (fun t => c*I t) →
      ContinuousOn w.X (Ici 0) → ContinuousOn w.v (Ici 0) → ContinuousOn w.Z (Ici 0) →
      (∀ t : ℝ, 0 < t →
        HasDerivAt w.X (p.dx (w.X t) (w.v t) (w.Z t)) t ∧
        HasDerivAt w.v (p.dv (w.X t) (w.v t) (w.Z t)) t ∧ HasDerivAt w.Z (w.v t) t) →
      |S 0-s| < δ ∧ |A 0-a| < δ ∧ |I 0-i| < δ ∧ |R 0-r| < δ →
      ∀ t : ℝ, 0 ≤ t → |S t-s| < ε ∧ |A t-a| < ε ∧ |I t-i| < ε ∧ |R t-r| < ε := by
  have fcont : Continuous (reduceCoords p P b c) := by unfold reduceCoords; fun_prop
  obtain ⟨η,hη,hout⟩ := Metric.continuousAt_iff.mp
    ((restore_cont p P b c).continuousAt (x := reduceCoords p P b c (s,a,i,r))) ε hε
  obtain ⟨ρ,hρ,hstab⟩ := p.stable η hη
  obtain ⟨δ,hδ,hin⟩ := Metric.continuousAt_iff.mp (fcont.continuousAt (x := (s,a,i,r))) ρ hρ
  refine ⟨δ,hδ,?_⟩
  intro S A I R w hsum hX hv hZ cX cv cZ hd hinit t ht
  have hpath : ∀ u, reduceCoords p P b c (S u,A u,I u,R u) = (w.X u,w.v u,w.Z u) := by
    intro u
    rw [hX,hv,hZ]
    rfl
  have h0 := hin (x := (S 0,A 0,I 0,R 0)) (by
    simpa only [Prod.dist_eq,Real.dist_eq,max_lt_iff] using hinit)
  rw [hpath,reduce_eq hs ha hi] at h0
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] at h0
  have h1 := hstab w.X w.v w.Z cX cv cZ hd h0.1 h0.2.1 h0.2.2 t ht
  have h2 := hout (x := reduceCoords p P b c (S t,A t,I t,R t)) (by
    rw [hpath,reduce_eq hs ha hi]
    simpa only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] using h1)
  rw [restore_eq p hP hc (hsum t ht),restore_eq p hP hc hr] at h2
  simpa only [Prod.dist_eq,Real.dist_eq,max_lt_iff] using h2

theorem transfer_limit (p : Model) (P b c s a i r : ℝ)
    (hP : 0 < P) (_hb : 0 < b) (hc : 0 < c)
    (hs : P*s = p.M*p.n) (ha : P*a = b*p.L) (hi : c*i = p.L) (hr : s+a+i+r = 1)
    (S A I R : ℝ → ℝ) (w : Path p) :
    (∀ t : ℝ, 0 ≤ t → S t+A t+I t+R t=1) →
    w.X = (fun t => P*S t-p.M*p.n) → w.v = (fun t => P*A t-b*(c*I t)) →
    w.Z = (fun t => c*I t) →
    Tendsto w.X atTop (𝓝 0) → Tendsto w.v atTop (𝓝 0) → Tendsto w.Z atTop (𝓝 p.L) →
    Tendsto S atTop (𝓝 s) ∧ Tendsto A atTop (𝓝 a) ∧
    Tendsto I atTop (𝓝 i) ∧ Tendsto R atTop (𝓝 r) := by
  intro hsum hX hv hZ lX lv lZ
  have lim : Tendsto (fun t => reduceCoords p P b c (S t,A t,I t,R t)) atTop
      (𝓝 (reduceCoords p P b c (s,a,i,r))) := by
    rw [reduce_eq hs ha hi]
    rw [hX] at lX
    rw [hv] at lv
    rw [hZ] at lZ
    exact lX.prodMk_nhds (lv.prodMk_nhds lZ)
  have out := ((restore_cont p P b c).continuousAt.tendsto).comp lim
  rw [restore_eq p hP hc hr] at out
  have h : Tendsto (fun t => (S t,A t,I t,R t)) atTop (𝓝 (s,a,i,r)) := by
    apply out.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact restore_eq p (b := b) hP hc (hsum t ht)
  exact ⟨h.fst_nhds,h.snd_nhds.fst_nhds,h.snd_nhds.snd_nhds.fst_nhds,h.snd_nhds.snd_nhds.snd_nhds⟩

end
end Bio.sairs_global_stability_conjecture

/-! ## Uniform continuity and decay -/

namespace Bio.sairs_global_stability_conjecture

open Filter Topology Set

/-- On a tail where the derivative has a sign, the lower bound forces a finite limit. -/
theorem energy_tendsto {E : ℝ → ℝ} {b : ℝ}
    (hb : ∀ᶠ t in atTop, b ≤ E t)
    (hd : ∀ᶠ t in atTop, ∃ d : ℝ, HasDerivAt E d t ∧ d ≤ 0) :
    ∃ c, Tendsto E atTop (𝓝 c) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hb.and hd)
  have hm : AntitoneOn E (Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
    · intro t ht
      obtain ⟨d, h, _⟩ := (hT t ht).2
      exact h.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨d, h, _⟩ := (hT t (interior_subset ht)).2
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, h, hn⟩ := (hT t (interior_subset ht)).2
      exact h.deriv.trans_le hn
  let F : ℝ → ℝ := fun t => E (max T t)
  have hF : Antitone F := fun _ _ h =>
    hm (mem_Ici.mpr (le_max_left T _)) (mem_Ici.mpr (le_max_left T _)) (max_le_max le_rfl h)
  have hB : BddBelow (range F) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (hT (max T t) (le_max_left _ _)).1
  refine ⟨_, (tendsto_atTop_ciInf hF hB).congr' ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  exact congrArg E (max_eq_right ht)

/-- Mean-value estimate on a fixed short interval far along a convergent trajectory. -/
theorem small_of_deriv_bound {f g : ℝ → ℝ} {c T : ℝ}
    (hf : Tendsto f atTop (𝓝 c)) (hu : UniformContinuousOn g (Ici T))
    (hd : ∀ᶠ t in atTop, ∃ d : ℝ, HasDerivAt f d t ∧ |g t| ≤ |d|) :
    Tendsto g atTop (𝓝 0) := by
  obtain ⟨U, hU⟩ := eventually_atTop.1 hd
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hpc⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 2) (half_pos hε)
  have hshift : Tendsto (fun t => f (t + δ)) atTop (𝓝 c) :=
    hf.comp (tendsto_atTop_add_const_right _ δ tendsto_id)
  have hlim : Tendsto (fun t => (f (t + δ) - f t) / δ) atTop (𝓝 0) := by
    simpa only [sub_self, zero_div] using (hshift.sub hf).div_const δ
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop U,
    (Metric.tendsto_nhds.1 hlim) (ε / 2) (half_pos hε)] with t ht hu' hs
  have diff : ∀ x, t ≤ x → DifferentiableAt ℝ f x := by
    intro x hx
    obtain ⟨d,h,_⟩ := hU x (hu'.trans hx)
    exact h.differentiableAt
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope f (show t < t + δ by linarith)
    (fun y hy => (diff y hy.1).continuousAt.continuousWithinAt)
    (fun y hy => (diff y hy.1.le).differentiableWithinAt)
  obtain ⟨d,h,hg⟩ := hU x (hu'.trans hx.1.le)
  rw [h.deriv, add_sub_cancel_left] at he
  have hs' : dist (g x) 0 < ε / 2 := by
    rw [Real.dist_eq, sub_zero] at hs ⊢
    exact lt_of_le_of_lt (hg.trans_eq (congrArg abs he)) hs
  have hh := hpc t ht x (ht.trans hx.1.le) (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.1)]
    linarith [hx.2])
  linarith [dist_triangle (g t) (g x) 0]

theorem barbalat {E f : ℝ → ℝ} {b T : ℝ}
    (hb : ∀ᶠ t in atTop, b ≤ E t) (hn : ∀ᶠ t in atTop, 0 ≤ f t)
    (hu : UniformContinuousOn f (Ici T))
    (hd : ∀ᶠ t in atTop, ∃ d : ℝ, HasDerivAt E d t ∧ d ≤ -f t) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨c, h⟩ := energy_tendsto hb (by
    filter_upwards [hn,hd] with t ht hd'
    obtain ⟨d,hD,hd''⟩ := hd'
    exact ⟨d,hD,hd''.trans (neg_nonpos.mpr ht)⟩)
  apply small_of_deriv_bound h hu
  filter_upwards [hn,hd] with t ht hd'
  obtain ⟨d,hD,hd''⟩ := hd'
  refine ⟨d,hD,?_⟩
  rw [abs_of_nonneg ht, abs_of_nonpos (hd''.trans (neg_nonpos.mpr ht))]
  linarith

theorem barbalat_deriv {f g : ℝ → ℝ} {c T : ℝ}
    (hf : Tendsto f atTop (𝓝 c)) (hu : UniformContinuousOn g (Ici T))
    (hd : ∀ᶠ t in atTop, HasDerivAt f (g t) t) : Tendsto g atTop (𝓝 0) := by
  apply small_of_deriv_bound hf hu
  filter_upwards [hd] with t h
  exact ⟨g t,h,le_rfl⟩

/-- Boundedness and uniform continuity on a common tail. -/
def BUC (f : ℝ → ℝ) : Prop :=
  ∃ T M : ℝ, UniformContinuousOn f (Ici T) ∧ ∀ t ≥ T, |f t| ≤ M

namespace BUC


theorem const (c : ℝ) : BUC (fun _ => c) :=
  ⟨0, |c|, uniformContinuous_const.uniformContinuousOn, fun _ _ => le_rfl⟩

theorem of_deriv {f g : ℝ → ℝ} {M B : ℝ} (hb : ∀ᶠ t in atTop, |f t| ≤ M)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (g t) t)
    (hg : ∀ᶠ t in atTop, |g t| ≤ B) : BUC f := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hb.and (hd.and hg))
  refine ⟨T, M, ?_, fun t ht => (hT t ht).1⟩
  have h : LipschitzOnWith B.toNNReal f (Ici T) := by
    refine (convex_Ici T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := g)
      (fun x hx => (hT x hx).2.1.hasDerivWithinAt) (fun x hx => ?_)
    change ‖g x‖ ≤ (B.toNNReal : ℝ)
    rw [Real.norm_eq_abs]
    exact (hT x hx).2.2.trans (Real.le_coe_toNNReal B)
  exact h.uniformContinuousOn

theorem comp₂ {f g : ℝ → ℝ} (hf : BUC f) (hg : BUC g) {p : ℝ × ℝ → ℝ} (hp : Continuous p) :
    BUC (fun t => p (f t, g t)) := by
  obtain ⟨T,M,uf,bf⟩ := hf
  obtain ⟨U,N,ug,bg⟩ := hg
  let s := (Icc (-M) M) ×ˢ (Icc (-N) N)
  have hs : IsCompact s := isCompact_Icc.prod isCompact_Icc
  have hmap : MapsTo (fun t => (f t, g t)) (Ici (max T U)) s := by
    intro t ht
    obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp (mem_Ici.mp ht)
    exact ⟨abs_le.mp (bf t ht₁),abs_le.mp (bg t ht₂)⟩
  obtain ⟨C,hC⟩ := hs.bddAbove_image hp.abs.continuousOn
  refine ⟨max T U, C, ?_, fun t ht => hC (mem_image_of_mem _ (hmap ht))⟩
  apply (hs.uniformContinuousOn_of_continuous hp.continuousOn).comp _ hmap
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  obtain ⟨δ,d,h⟩ := Metric.uniformContinuousOn_iff.mp uf ε hε
  obtain ⟨η,e,k⟩ := Metric.uniformContinuousOn_iff.mp ug ε hε
  refine ⟨min δ η,lt_min d e,?_⟩
  intro x hx y hy hxy
  obtain ⟨ax,bx⟩ := max_le_iff.mp (mem_Ici.mp hx)
  obtain ⟨ay,by'⟩ := max_le_iff.mp (mem_Ici.mp hy)
  rw [Prod.dist_eq]
  exact max_lt (h x ax y ay (lt_min_iff.mp hxy).1) (k x bx y by' (lt_min_iff.mp hxy).2)

theorem add {f g : ℝ → ℝ} (hf : BUC f) (hg : BUC g) : BUC (fun t => f t + g t) :=
  hf.comp₂ hg (continuous_fst.add continuous_snd)

theorem sub {f g : ℝ → ℝ} (hf : BUC f) (hg : BUC g) : BUC (fun t => f t - g t) :=
  hf.comp₂ hg (continuous_fst.sub continuous_snd)

theorem mul {f g : ℝ → ℝ} (hf : BUC f) (hg : BUC g) : BUC (fun t => f t * g t) :=
  hf.comp₂ hg (continuous_fst.mul continuous_snd)

theorem sq {f : ℝ → ℝ} (hf : BUC f) : BUC (fun t => f t ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem smul {f : ℝ → ℝ} (hf : BUC f) (a : ℝ) : BUC (fun t => a * f t) :=
  (const a).mul hf

theorem inv_of_eventually_ge {f : ℝ → ℝ} (hf : BUC f) {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ t in atTop, a ≤ f t) : BUC (fun t => (f t)⁻¹) := by
  obtain ⟨T,M,uf,bf⟩ := hf
  obtain ⟨U,hU⟩ := eventually_atTop.1 h
  have hmap : MapsTo f (Ici (max T U)) (Icc a M) := by
    intro t ht
    obtain ⟨a',b'⟩ := max_le_iff.mp (mem_Ici.mp ht)
    exact ⟨hU t b', (le_abs_self _).trans (bf t a')⟩
  have cont : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a M) :=
    continuousOn_id.inv₀ (fun x hx => (ha.trans_le hx.1).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image cont.abs
  refine ⟨max T U,C,?_,fun t ht => hC (mem_image_of_mem _ (hmap ht))⟩
  exact (isCompact_Icc.uniformContinuousOn_of_continuous cont).comp
    (uf.mono (Ici_subset_Ici.mpr (le_max_left T U))) hmap

theorem barbalat {f : ℝ → ℝ} {E : ℝ → ℝ} {b : ℝ} (hf : BUC f)
    (hb : ∀ᶠ t in atTop, b ≤ E t) (hn : ∀ᶠ t in atTop, 0 ≤ f t)
    (hd : ∀ᶠ t in atTop, ∃ d : ℝ, HasDerivAt E d t ∧ d ≤ -f t) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨_,_,hu,_⟩ := hf
  exact Bio.sairs_global_stability_conjecture.barbalat hb hn hu hd

theorem barbalat_deriv {f g : ℝ → ℝ} {c : ℝ} (hg : BUC g)
    (hf : Tendsto f atTop (𝓝 c)) (hd : ∀ᶠ t in atTop, HasDerivAt f (g t) t) :
    Tendsto g atTop (𝓝 0) := by
  obtain ⟨_,_,hu,_⟩ := hg
  exact Bio.sairs_global_stability_conjecture.barbalat_deriv hf hu hd

theorem barbalat_sq {f : ℝ → ℝ} {E : ℝ → ℝ} {b a : ℝ} (hf : BUC f)
    (ha : 0 < a) (hb : ∀ᶠ t in atTop, b ≤ E t)
    (hd : ∀ᶠ t in atTop, ∃ d : ℝ, HasDerivAt E d t ∧ d ≤ -(a * f t ^ 2)) :
    Tendsto f atTop (𝓝 0) := by
  have hlim := (hf.sq.smul a).barbalat hb
    (Eventually.of_forall (fun t => mul_nonneg ha.le (sq_nonneg (f t)))) hd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds (mul_pos ha (pow_pos hε 2)))] with t ht
  rw [Real.dist_eq, sub_zero]
  exact abs_lt_of_sq_lt_sq ((mul_lt_mul_iff_right₀ ha).mp ht) hε.le

end BUC

end Bio.sairs_global_stability_conjecture

/-! ## Regularity of the normalized trajectories -/

open Filter Topology Set

namespace Bio.sairs_global_stability_conjecture

/-- The derivative bounds on the transformed orbit need only hold eventually. -/
def TailBound (f : ℝ → ℝ) : Prop := ∃ B : ℝ, ∀ᶠ t in atTop, |f t| ≤ B

namespace TailBound


theorem const (c : ℝ) : TailBound (fun _ => c) :=
  ⟨|c|, Eventually.of_forall (fun _ => le_rfl)⟩

theorem add {f g : ℝ → ℝ} (hf : TailBound f) (hg : TailBound g) : TailBound (fun t => f t + g t) := by
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := hg
  refine ⟨M+N,?_⟩
  filter_upwards [hM,hN] with t ht ht'
  exact (abs_add_le _ _).trans (add_le_add ht ht')

theorem sub {f g : ℝ → ℝ} (hf : TailBound f) (hg : TailBound g) : TailBound (fun t => f t - g t) := by
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := hg
  refine ⟨M+N,?_⟩
  filter_upwards [hM,hN] with t ht ht'
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add ht ((abs_neg _).trans_le ht'))

theorem mul {f g : ℝ → ℝ} (hf : TailBound f) (hg : TailBound g) : TailBound (fun t => f t * g t) := by
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := hg
  refine ⟨M*N,?_⟩
  filter_upwards [hM,hN] with t ht ht'
  rw [abs_mul]
  exact mul_le_mul ht ht' (abs_nonneg _) ((abs_nonneg _).trans ht)

theorem buc {f g : ℝ → ℝ} (hf : TailBound f) (hg : TailBound g)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (g t) t) : BUC f := by
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := hg
  exact BUC.of_deriv hM hd hN

end TailBound

namespace Path

theorem bound_dv {p : Model} (q : Path p) : TailBound (fun t => p.dv (q.X t) (q.v t) (q.Z t)) := by
  have hX : TailBound q.X := q.Xb
  have hv : TailBound q.v := q.vb
  have hZ : TailBound q.Z := q.Zb
  exact ((hZ.add ((TailBound.const p.e).mul hv)).mul hX).sub ((TailBound.const p.l).mul hv)

theorem bound_dx {p : Model} (q : Path p) : TailBound (fun t => p.dx (q.X t) (q.v t) (q.Z t)) := by
  have hX : TailBound q.X := q.Xb
  have hv : TailBound q.v := q.vb
  have hZ : TailBound q.Z := q.Zb
  exact ((((TailBound.const (-p.m)).mul hX).sub q.bound_dv).sub ((TailBound.const p.C).mul hv)).sub
    ((TailBound.const p.D).mul (hZ.sub (TailBound.const p.L)))

theorem bucX {p : Model} (q : Path p) : BUC q.X := TailBound.buc q.Xb q.bound_dx q.hdX
theorem bucv {p : Model} (q : Path p) : BUC q.v := TailBound.buc q.vb q.bound_dv q.hdv
theorem bucZ {p : Model} (q : Path p) : BUC q.Z := TailBound.buc q.Zb q.vb q.hdZ

theorem bucdv {p : Model} (q : Path p) : BUC (fun t => p.dv (q.X t) (q.v t) (q.Z t)) :=
  ((q.bucZ.add (q.bucv.smul p.e)).mul q.bucX).sub (q.bucv.smul p.l)

theorem bucdx {p : Model} (q : Path p) : BUC (fun t => p.dx (q.X t) (q.v t) (q.Z t)) :=
  (((q.bucX.smul (-p.m)).sub q.bucdv).sub (q.bucv.smul p.C)).sub
    ((q.bucZ.sub (BUC.const p.L)).smul p.D)

end Path

end Bio.sairs_global_stability_conjecture

/-! ## Recovering the remaining limits from X or v -/

open Filter Topology Set

namespace Bio.sairs_global_stability_conjecture

/-- A scalar linear equation with positive damping and forcing tending to zero. -/
theorem damped_zero {f g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : Tendsto g atTop (𝓝 0))
    (hd : ∀ᶠ t in atTop, HasDerivAt f (g t - a * f t) t) :
    Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hb := mul_pos ha (half_pos hε)
  have hu : ∀ᶠ t in atTop, f t < ε := by
    apply eventual_below hb hd
    filter_upwards [hg.eventually (gt_mem_nhds hb)] with t ht
    intro ht'
    change g t < _ at ht
    linarith only [ht, mul_le_mul_of_nonneg_left ht' ha.le]
  have hl : ∀ᶠ t in atTop, -ε < f t := by
    apply eventual_above hb hd
    filter_upwards [hg.eventually (lt_mem_nhds (neg_neg_of_pos hb))] with t ht
    intro ht'
    change _ < g t at ht
    linarith only [ht, mul_le_mul_of_nonneg_left ht' ha.le]
  filter_upwards [hl,hu] with t ht ht'
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨ht,ht'⟩

namespace Path

theorem converges_of_X {p : Model} (q : Path p) (hx : Tendsto q.X atTop (𝓝 0)) :
    Tendsto q.v atTop (𝓝 0) ∧ Tendsto q.Z atTop (𝓝 p.L) := by
  have hs : Tendsto (fun t => (q.Z t + p.e * q.v t) * q.X t) atTop (𝓝 0) := by
    apply isBoundedUnder_le_mul_tendsto_zero _ hx
    obtain ⟨T,M,_,hM⟩ := q.bucZ.add (q.bucv.smul p.e)
    refine ⟨M, ?_⟩
    change ∀ᶠ t in atTop, ‖q.Z t + p.e * q.v t‖ ≤ M
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [Real.norm_eq_abs]
    exact hM t ht
  have hv := damped_zero p.hl hs q.hdv
  have hdx := q.bucdx.barbalat_deriv hx q.hdX
  have hdv := q.bucdv.barbalat_deriv hv q.hdv
  refine ⟨hv,?_⟩
  have hz := (((((hx.const_mul (-p.m)).sub hdv).sub (hv.const_mul p.C)).sub hdx).div_const
    p.D).add_const p.L
  simp only [mul_zero, sub_zero, zero_div, zero_add] at hz
  apply hz.congr'
  filter_upwards with t
  unfold Model.dx
  have hD := p.hD
  field_simp
  ring

/-- The second scalar equation linearly tracks the velocity. -/
theorem tracking {p : Model} (q : Path p) (hv : Tendsto q.v atTop (𝓝 0)) :
    Tendsto (fun t => q.X t + p.D / p.m * (q.Z t - p.L)) atTop (𝓝 0) := by
  let y := fun t => q.X t + q.v t + p.D / p.m * (q.Z t - p.L)
  let a := p.m - p.C + p.D / p.m
  have hsource : Tendsto (fun t => a * q.v t) atTop (𝓝 0) := by
    simpa only [mul_zero] using hv.const_mul a
  have hy : Tendsto y atTop (𝓝 0) := by
    apply damped_zero p.hm hsource
    filter_upwards [q.hdX,q.hdv,q.hdZ] with t hx hd hz
    have he : a * q.v t - p.m * y t =
        p.dx (q.X t) (q.v t) (q.Z t) + p.dv (q.X t) (q.v t) (q.Z t) +
        p.D / p.m * q.v t := by
      unfold a y Model.dx
      have hm := p.hm
      field_simp
      ring
    rw [he]
    exact (hx.add hd).add ((hz.sub_const p.L).const_mul (p.D / p.m))
  have hs := hy.sub hv
  rw [sub_zero] at hs
  apply hs.congr'
  filter_upwards with t
  dsimp [y]
  ring

/-- When velocity tends to zero, the positive quantity v + ℓZ increases
    whenever small. This excludes approach to the disease-free equilibrium. -/
theorem separated {p : Model} (q : Path p) (hv : Tendsto q.v atTop (𝓝 0))
    (hr : ∀ᶠ t in atTop, -p.n * q.Z t < q.v t) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in atTop, b ≤ q.Z t + p.e * q.v t := by
  let j := fun t => q.v t + p.l * q.Z t
  let d := fun t => (q.Z t + p.e * q.v t) * q.X t
  let A := p.l * p.L / 4
  have Apos : 0 < A := div_pos (mul_pos p.hl p.hL) (by norm_num)
  have hd : ∀ᶠ t in atTop, HasDerivAt j (d t) t := by
    filter_upwards [q.hdv,q.hdZ] with t hd hz
    have hj := hd.add (hz.const_mul p.l)
    rw [Model.dv, sub_add_cancel] at hj
    exact hj
  have hj : ∀ᶠ t in atTop, 0 < j t := by
    filter_upwards [hr,q.Zpos] with t ht hz
    unfold j
    linarith only [ht,mul_le_mul_of_nonneg_right p.hnl hz.le]
  have hk := div_pos p.hD p.hm
  have h : ∀ᶠ t in atTop, j t ≤ A → 0 < d t := by
    filter_upwards [q.fpos, hv.eventually (lt_mem_nhds (neg_neg_of_pos Apos)),
      (q.tracking hv).eventually (lt_mem_nhds (neg_neg_of_pos (mul_pos hk (half_pos p.hL))))]
      with t hpos ha hx
    intro ht
    apply mul_pos hpos
    change -A < q.v t at ha
    change -(p.D/p.m * (p.L/2)) < q.X t + p.D/p.m * (q.Z t - p.L) at hx
    have hz : q.Z t < p.L / 2 := by
      apply lt_of_mul_lt_mul_left _ p.hl.le
      dsimp [j,A] at ht ha
      linarith only [ht,ha]
    linarith only [hx,mul_lt_mul_of_pos_left hz hk]
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hd.and (hj.and h))
  let B := min A (j T / 2)
  have hB : 0 < B := lt_min Apos (half_pos (hT T le_rfl).2.1)
  have hbt : ∀ᶠ t in atTop, B < j t := by
    filter_upwards [eventually_ge_atTop T] with t ht
    apply stays_above (f := j) (d := d) (T := T) (fun x hx => (hT x hx).1)
      (fun x hx hxa => (hT x hx).2.2 (hxa.trans (min_le_left _ _))) _ ht
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self (hT T le_rfl).2.1)
  have hlim := hv.const_mul (1 - p.l * p.e)
  rw [mul_zero] at hlim
  refine ⟨B/2/p.l,div_pos (half_pos hB) p.hl,?_⟩
  filter_upwards [hbt, hlim.eventually (gt_mem_nhds (half_pos hB))] with t ht hv'
  apply (div_le_iff₀ p.hl).mpr
  change (1 - p.l * p.e)*q.v t < B/2 at hv'
  unfold j at ht
  linarith only [ht,hv']

theorem converges_of_v {p : Model} (q : Path p) (hv : Tendsto q.v atTop (𝓝 0))
    (hr : ∀ᶠ t in atTop, -p.n * q.Z t < q.v t) :
    Tendsto q.X atTop (𝓝 0) ∧ Tendsto q.Z atTop (𝓝 p.L) := by
  obtain ⟨b,hb,hf⟩ := q.separated hv hr
  have hdv := q.bucdv.barbalat_deriv hv q.hdv
  have hs := hdv.add (hv.const_mul p.l)
  rw [mul_zero,add_zero] at hs
  obtain ⟨T,M,_,hM⟩ := (q.bucZ.add (q.bucv.smul p.e)).inv_of_eventually_ge hb hf
  have hi : IsBoundedUnder (· ≤ ·) atTop (norm ∘ (fun t => (q.Z t + p.e * q.v t)⁻¹)) := by
    refine ⟨M,?_⟩
    change ∀ᶠ t in atTop, ‖(q.Z t + p.e * q.v t)⁻¹‖ ≤ M
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [Real.norm_eq_abs]
    exact hM t ht
  have hx : Tendsto q.X atTop (𝓝 0) := by
    apply (hs.zero_mul_isBoundedUnder_le hi).congr'
    filter_upwards [q.fpos] with t ht
    change (p.dv (q.X t) (q.v t) (q.Z t) + p.l * q.v t) *
      (q.Z t + p.e * q.v t)⁻¹ = q.X t
    rw [Model.dv, sub_add_cancel, ← div_eq_mul_inv, mul_div_cancel_left₀ _ ht.ne']
  exact ⟨hx,(q.converges_of_X hx).2⟩

end Path
end Bio.sairs_global_stability_conjecture

/-! ## Bounded primitives on compact intervals -/

open Set Filter Topology
namespace Bio.sairs_global_stability_conjecture

/-- Extend the integrand by constants outside its compact interval, so derivatives
at either endpoint are genuine two-sided derivatives. -/
theorem bounded_primitive (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) :
    ∃ (F : ℝ → ℝ) (K : ℝ), ∀ x ∈ Icc a b, HasDerivAt F (f x) x ∧ |F x| ≤ K := by
  let g : ℝ → ℝ := fun x => f (min (max a x) b)
  have hgc : Continuous g := by
    apply hc.comp_continuous (f := fun x => min (max a x) b) (by fun_prop)
    intro x
    exact ⟨le_min (le_max_left _ _) hab, min_le_right _ _⟩
  let F : ℝ → ℝ := fun x => ∫ t in a..x, g t
  have hF (x : ℝ) : HasDerivAt F (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      hgc.aestronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hFc.abs.continuousOn
  refine ⟨F, |F z|, fun x hx => ⟨?_, hz hx⟩⟩
  simpa only [g, max_eq_right hx.1, min_eq_left hx.2] using hF x

end Bio.sairs_global_stability_conjecture

/-! ## Entry and bounds for r = v / Z -/

open Filter Topology Set

namespace Bio.sairs_global_stability_conjecture

/-- Differential equation for the logarithmic growth rate of Z. -/
theorem growth_deriv (p : Model) (w : Path p) :
    ∀ᶠ t in atTop, HasDerivAt (fun u => w.v u/w.Z u)
      ((1+w.v t/w.Z t*p.e)*w.X t - w.v t/w.Z t*(w.v t/w.Z t+p.l)) t := by
  filter_upwards [w.Zpos,w.hdv,w.hdZ] with t hZ dv dZ
  rw [show (1+w.v t/w.Z t*p.e)*w.X t - w.v t/w.Z t*(w.v t/w.Z t+p.l) =
      (p.dv (w.X t) (w.v t) (w.Z t)*w.Z t-w.v t*w.v t)/(w.Z t)^2 by
        unfold Model.dv
        field_simp
        ring]
  exact dv.div dZ hZ.ne'

/-- With positive susceptible input, the polynomial drift at -n
    is strictly positive. A slightly larger threshold is still inward. -/
private theorem growth_lower (p : Model) (he : p.M*p.e < 1)
    {A : ℝ} (hA : -(p.M*p.n) < A) :
    ∃ a b : ℝ, -p.n < a ∧ 0 < b ∧
      ∀ r X : ℝ, -p.M < r → r ≤ a → A ≤ X → b ≤ (1+r*p.e)*X-r*(r+p.l) := by
  let c := (1-p.M*p.e)*(A+p.M*p.n)
  have hc : 0 < c := mul_pos (sub_pos.mpr he) (by linarith only [hA])
  have hm : 0 < p.M+1 := by linarith only [p.hM]
  let ε := min 1 (c/2/(p.M+1))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos (half_pos hc) hm)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hε₂ : ε*(p.M+1) ≤ c/2 := (le_div_iff₀ hm).mp (min_le_right _ _)
  refine ⟨-p.n+ε,c/2,lt_add_of_pos_right _ hε,half_pos hc,?_⟩
  intro r X hr hr' hx
  have h₁ : c ≤ (1+r*p.e)*(X+p.M*p.n) := by
    apply mul_le_mul _ _ (by linarith only [hA]) _
    · linarith only [mul_le_mul_of_nonneg_right hr.le p.he]
    · linarith only [hx]
    · linarith only [he,mul_le_mul_of_nonneg_right hr.le p.he]
  have h₂ : (r+p.n)*(r+p.M) ≤ c/2 := by
    apply le_trans _ hε₂
    exact mul_le_mul (by linarith only [hr']) (by linarith only [hr',p.hn,hε₁])
      (by linarith only [hr]) hε.le
  unfold Model.l
  linarith only [h₁,h₂]

/-- The negative quadratic term dominates at large positive growth rates. -/
private theorem growth_upper (p : Model) {B r X : ℝ} (hB : |X| ≤ B)
    (hr : p.e*B+B+1 ≤ r) :
    (1+r*p.e)*X-r*(r+p.l) ≤ -1 := by
  have hb := (abs_nonneg _).trans hB
  have hr₁ : 1 ≤ r := by linarith only [hb,hr,mul_nonneg p.he hb]
  have hr₀ := zero_le_one.trans hr₁
  have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hB)
    (add_nonneg zero_le_one (mul_nonneg hr₀ p.he))
  linarith only [hh,hr₁,mul_le_mul_of_nonneg_left hr hr₀,
    mul_le_mul_of_nonneg_right hr₁ hb, mul_nonneg hr₀ p.hl.le]

theorem growth_bounds (p : Model) (w : Path p) (he : p.M*p.e < 1)
    (hrM : ∀ᶠ t in atTop, -p.M*w.Z t < w.v t)
    (hS : ∃ a : ℝ, -(p.M*p.n) < a ∧ ∀ᶠ t in atTop, a ≤ w.X t) :
    ∃ a b : ℝ, -p.n < a ∧ a ≤ b ∧ ∀ᶠ t in atTop, w.v t / w.Z t ∈ Icc a b := by
  obtain ⟨A,hA,ha⟩ := hS
  obtain ⟨a,δ,han,hδ,hlo⟩ := growth_lower p he hA
  obtain ⟨B,hB⟩ := w.Xb
  let b := p.e*B+B+1
  have hl : ∀ᶠ t in atTop, a < w.v t/w.Z t := by
    apply eventual_above hδ (growth_deriv p w)
    filter_upwards [w.Zpos,hrM,ha] with t hz hr hx hr'
    exact hlo _ _ ((lt_div_iff₀ hz).mpr hr) hr' hx
  have hu : ∀ᶠ t in atTop, w.v t/w.Z t < b := by
    apply eventual_below zero_lt_one (growth_deriv p w)
    filter_upwards [hB] with t ht
    exact growth_upper p ht
  obtain ⟨_,hl',hu'⟩ := (hl.and hu).exists
  refine ⟨a,b,han,hl'.le.trans hu'.le,?_⟩
  filter_upwards [hl,hu] with t h₁ h₂
  exact ⟨h₁.le,h₂.le⟩

end Bio.sairs_global_stability_conjecture

/-! ## Upper bound for the transformed growth rate -/

open Filter Topology Set
namespace Bio.sairs_global_stability_conjecture

namespace UpperGrowth

/-- If a curve cannot cross the threshold upwards and remaining above it
    forever leads to a contradiction, then it eventually lies below it. -/
theorem entry {f d : ℝ → ℝ} {b : ℝ}
    (hd : ∀ᶠ t in atTop, HasDerivAt f (d t) t)
    (hs : ∀ᶠ t in atTop, b ≤ f t → d t < 0)
    (h : ¬ (∀ᶠ t in atTop, b ≤ f t)) :
    ∀ᶠ t in atTop, f t < b := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hd.and hs)
  have hstart : ∃ t ≥ T, f t < b := by
    by_contra! hno
    exact h (eventually_atTop.2 ⟨T,hno⟩)
  obtain ⟨s,hs',hfs⟩ := hstart
  filter_upwards [eventually_ge_atTop s] with t ht
  apply neg_lt_neg_iff.mp
  exact stays_above (f := fun x => -f x) (d := fun x => -d x)
    (fun x hx => (hT x (hs'.trans hx)).1.neg)
    (fun x hx hh => neg_pos.mpr ((hT x (hs'.trans hx)).2 (neg_le_neg_iff.mp hh)))
    (neg_lt_neg hfs) ht

theorem lower_tail {f d : ℝ → ℝ}
    (hd : ∀ᶠ t in atTop, HasDerivAt f (d t) t)
    (hf : ∀ᶠ t in atTop, 0 < f t)
    (hs : ∀ᶠ t in atTop, 0 < d t) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in atTop, a < f t := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hd.and (hf.and hs))
  have h := (hT T le_rfl).2.1
  refine ⟨f T / 2, half_pos h, ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  exact stays_above (d := d) (fun x hx => (hT x hx).1) (fun x hx _ => (hT x hx).2.2)
    (half_lt_self h) ht

theorem x_bound (p : Model) (w : Path p) (hem : p.M*p.e < 1) (hr : ∀ᶠ t in atTop, -p.n < w.v t / w.Z t) :
    ∀ᶠ t in atTop, w.X t < p.D*p.L/p.m := by
  let B := p.D*p.L/p.m
  let A := p.D-(p.C-p.l)*p.n
  have hB : 0 < B := div_pos (mul_pos p.hD p.hL) p.hm
  have hA : 0 < A := by
    have h : A = p.M*p.n*(1-p.n*p.e)+p.g*(p.k-p.n) := by
      unfold A Model.D Model.C Model.l
      ring
    rw [h]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos p.hM p.hn) (sub_pos.mpr (p.strict_e hem)))
      (mul_nonneg p.hg (sub_nonneg.mpr p.hk.le))
  have hc : 0 ≤ p.C-p.l := by
    unfold Model.C Model.l
    linarith only [p.hg,mul_nonneg (mul_pos p.hM p.hn).le p.he]
  have hdx : ∀ᶠ t in atTop, B ≤ w.X t →
      p.dx (w.X t) (w.v t) (w.Z t) ≤ -(A * w.Z t) := by
    filter_upwards [hr, w.Zpos, w.fpos] with t ht hz hf
    intro hx
    have hm := (div_le_iff₀ p.hm).mp hx
    have hs := mul_nonneg hf.le (hB.trans_le hx).le
    have hv := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hz).mp ht).le hc
    unfold A Model.dx Model.dv
    linarith only [hm,hs,hv]
  apply entry w.hdX
  · filter_upwards [hdx,w.Zpos] with t ht hz
    exact fun hx => (ht hx).trans_lt (neg_neg_of_pos (mul_pos hA hz))
  intro hx
  have hu : ∀ᶠ t in atTop, HasDerivAt (fun x => w.v x + p.l * w.Z x)
      ((w.Z t + p.e*w.v t)*w.X t) t := by
    filter_upwards [w.hdv,w.hdZ] with t hv hz
    have h := hv.add (hz.const_mul p.l)
    rw [Model.dv, sub_add_cancel] at h
    exact h
  obtain ⟨a,ha,hU⟩ := lower_tail hu (by
    filter_upwards [hr,w.Zpos] with t ht hz
    linarith only [(lt_div_iff₀ hz).mp ht,mul_le_mul_of_nonneg_right p.hnl hz.le])
    (by
      filter_upwards [w.fpos,hx] with t hf ht
      exact mul_pos hf (hB.trans_le ht))
  have hh : 0 < a/2/p.l := div_pos (half_pos ha) p.hl
  have hZ : ∀ᶠ t in atTop, a/2/p.l < w.Z t := by
    apply eventual_above (half_pos ha) w.hdZ
    filter_upwards [hU] with t ht
    intro hz
    linarith only [ht,(le_div_iff₀ p.hl).mp hz]
  have he : ∀ᶠ t in atTop, w.X t < B := by
    apply eventual_below (mul_pos hA hh) w.hdX
    filter_upwards [hZ,hdx] with t ht hu'
    exact fun hxt => (hu' hxt).trans (neg_le_neg (mul_le_mul_of_nonneg_left ht.le hA.le))
  obtain ⟨_,h,h'⟩ := (he.and hx).exists
  exact not_lt.mpr h' h

/-- The positive root of the scalar growth comparison polynomial. -/
theorem root (p : Model) {B : ℝ} (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ 0 < c+p.l-B*p.e ∧ c*(c+p.l-B*p.e) = B := by
  let u := B*p.e+B+1
  let F : ℝ → ℝ := fun x => x*(x+p.l-B*p.e)
  have hu : B ≤ u := by
    unfold u
    linarith only [mul_nonneg hB.le p.he]
  have hm : 1 ≤ u+p.l-B*p.e := by
    unfold u
    linarith only [p.hl,hB]
  have hh : B ∈ Icc (F 0) (F u) := by
    constructor
    · simpa [F] using hB.le
    · exact hu.trans (le_mul_of_one_le_right (hB.le.trans hu) hm)
  have hcont : Continuous F := by unfold F; fun_prop
  obtain ⟨c,hc,hc'⟩ := intermediate_value_Icc (hB.le.trans hu) hcont.continuousOn hh
  have hp : 0 < c*(c+p.l-B*p.e) := hB.trans_eq hc'.symm
  have h1 := pos_of_mul_pos_right hp hc.1
  exact ⟨c,pos_of_mul_pos_left hp h1.le,h1,hc'⟩

theorem ratio_bound (p : Model) (w : Path p) {B c : ℝ}
    (hX : ∀ᶠ t in atTop, w.X t < B)
    (hc : 0 < c) (hc' : 0 < c+p.l-B*p.e) (heq : c*(c+p.l-B*p.e) = B) :
    ∀ᶠ t in atTop, w.v t / w.Z t < c := by
  let r := fun t => w.v t / w.Z t
  let dr := fun t => (1+r t*p.e)*w.X t-r t*(r t+p.l)
  have hd : ∀ᶠ t in atTop, HasDerivAt r (dr t) t := growth_deriv p w
  apply entry hd
  · filter_upwards [hX] with t hx
    intro ht
    have hg := mul_lt_mul_of_pos_left hx
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hc.le.trans ht) p.he))
    have hh := mul_nonneg (sub_nonneg.mpr ht) (add_pos (hc.trans_le ht) hc').le
    unfold dr
    linarith only [hg,hh,heq]
  intro hr
  have hv : ∀ᶠ t in atTop, c*w.Z t ≤ w.v t := by
    filter_upwards [hr,w.Zpos] with t ht hz
    exact (le_div_iff₀ hz).mp ht
  obtain ⟨a,ha,ha'⟩ := lower_tail w.hdZ w.Zpos (by
    filter_upwards [hv,w.Zpos] with t ht hz
    exact (mul_pos hc hz).trans_le ht)
  obtain ⟨K,hK⟩ := w.Zb
  have hbig : ∀ᶠ t in atTop, K < w.Z t := by
    apply eventual_above (mul_pos hc ha) w.hdZ
    filter_upwards [ha',hv] with t ht h
    exact fun _ => (mul_le_mul_of_nonneg_left ht.le hc.le).trans h
  obtain ⟨_,h,h'⟩ := (hbig.and hK).exists
  exact not_lt.mpr ((le_abs_self _).trans h') h

end UpperGrowth

theorem top_bound (p : Model) (w : Path p) (he : p.M*p.e < 1) (_hk : p.k*p.e ≤ 1)
    (hr : ∀ᶠ t in atTop, -p.n < w.v t / w.Z t) :
    ∀ᶠ t in atTop, (w.v t / w.Z t)*(w.v t / w.Z t+p.l)/(1+w.v t / w.Z t*p.e) ≤
      p.D*p.L/p.m := by
  let B := p.D*p.L/p.m
  have hB : 0 < B := div_pos (mul_pos p.hD p.hL) p.hm
  obtain ⟨c,hc,hc',heq⟩ := UpperGrowth.root p hB
  have hu := UpperGrowth.ratio_bound p w (UpperGrowth.x_bound p w he hr) hc hc' heq
  filter_upwards [hr,hu] with t ht hh
  let r := w.v t / w.Z t
  have hH : 0 < 1 + r*p.e := by
    exact p.growth_pos ht
  change r*(r+p.l)/(1+r*p.e) ≤ B
  rw [div_le_iff₀ hH]
  by_cases hp : 0 ≤ r
  · have hpos := mul_nonneg (sub_nonneg.mpr hh.le) (add_nonneg hp hc'.le)
    linarith only [heq,hpos]
  · have hrl : 0 < r+p.l := by linarith only [p.hnl,ht]
    exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hp).le hrl.le).trans (mul_pos hB hH).le

end Bio.sairs_global_stability_conjecture

/-! ## Case 1. Force entropy when 1 ≤ M e -/

namespace Bio.sairs_global_stability_conjecture

open Filter Topology Set

noncomputable section

namespace Low

private theorem parameters (p : Model) (he : 1 ≤ p.M * p.e) :
    0 < p.e ∧ 0 ≤ p.e*p.l-1 ∧ 0 < p.C*(1+p.e*p.m)-p.m-p.e*p.D := by
  have ep : 0 < p.e := by
    exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one he) p.hM.le
  refine ⟨ep,?_,?_⟩
  · unfold Model.l
    linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr p.hen)]
  have hce : 0 ≤ p.C*p.e-1 := by
    have hmc : p.M ≤ p.C := by unfold Model.C; linarith [p.hn,p.hg]
    linarith only [he,mul_le_mul_of_nonneg_right hmc ep.le]
  have hkc : 0 ≤ p.C-p.k := by unfold Model.C; linarith only [p.hkM,p.hg]
  have h := mul_nonneg (sub_pos.mpr p.hgm).le hce
  have h' := mul_nonneg (mul_nonneg ep.le p.hg) hkc
  unfold Model.C Model.D at *
  linarith only [p.hn, mul_nonneg p.hM.le (sub_nonneg.mpr p.hen), h, h']

private def entropy (L x : ℝ) : ℝ := x - L - L*Real.log (x/L)

private theorem entropy_nonneg {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    0 ≤ entropy L x := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hL)) hL.le
  rw [mul_sub, mul_div_cancel₀ x hL.ne', mul_one] at h
  exact sub_nonneg.mpr h

private theorem entropy_deriv {L t x' : ℝ} {x : ℝ → ℝ} (hL : 0 < L)
    (hx : 0 < x t) (hd : HasDerivAt x x' t) :
    HasDerivAt (fun u => entropy L (x u)) (x'-L*(x' / x t)) t := by
  have h := ((hd.div_const L).log (div_pos hx hL).ne').const_mul L
  rw [div_div_div_cancel_right₀ hL.ne'] at h
  exact (hd.sub_const L).sub h

private theorem entropy_estimate {e l Z F v X L : ℝ}
    (he : 0 < e) (hl : 0 ≤ e*l-1) (hL : 0 < L) (hZ : 0 < Z)
    (hF : 0 < F) (hf : F = Z+e*v) :
    ((v+e*(F*X-l*v)-L*((v+e*(F*X-l*v))/F))+(e*l-1)*(v-L*(v/Z)))/e ≤
      X*(Z-L+e*v) := by
  apply sub_nonneg.mp
  rw [show X*(Z-L+e*v) -
      ((v+e*(F*X-l*v)-L*((v+e*(F*X-l*v))/F))+(e*l-1)*(v-L*(v/Z)))/e =
      (e*l-1)*L*v^2/(Z*F) by
        field_simp
        rw [hf]
        ring]
  positivity

/-- The sum of the two entropy terms controls the product of the
    susceptible error and the force error in the range e*l ≥ 1. -/
private theorem entropy_bound (p : Model) (w : Path p)
    (he : 0 < p.e) (hl : 0 ≤ p.e*p.l-1) :
    ∃ E : ℝ → ℝ, (∀ᶠ t in atTop, 0 ≤ E t) ∧
      ∀ᶠ t in atTop, ∃ d, HasDerivAt E d t ∧ d ≤ w.X t*(w.Z t-p.L+p.e*w.v t) := by
  let F := fun t => w.Z t + p.e*w.v t
  refine ⟨fun t => (entropy p.L (F t)+(p.e*p.l-1)*entropy p.L (w.Z t))/p.e,?_,?_⟩
  · filter_upwards [w.Zpos, w.fpos] with t hz hf
    exact div_nonneg (add_nonneg (entropy_nonneg p.hL hf)
      (mul_nonneg hl (entropy_nonneg p.hL hz))) he.le
  filter_upwards [w.Zpos, w.fpos, w.hdZ, w.hdv] with t hz hf dz dv
  have df : HasDerivAt F (w.v t+p.e*p.dv (w.X t) (w.v t) (w.Z t)) t :=
    dz.add (dv.const_mul p.e)
  have h₁ := entropy_deriv (x := F) p.hL hf df
  have h₂ := entropy_deriv p.hL hz dz
  exact ⟨_,(h₁.add (h₂.const_mul (p.e*p.l-1))).div_const p.e,
    entropy_estimate he hl p.hL hz hf rfl⟩

private def qd (a b c x y x' y' : ℝ) : ℝ :=
  a*(2*x*x')+b*(x'*y+x*y')+c*(2*y*y')

/-- A bounded quadratic correction can have either sign. -/
private theorem decay (p : Model) (w : Path p) (he : 0 < p.e) (hl : 0 ≤ p.e*p.l-1)
    {f x y : ℝ → ℝ} (hf : BUC f) (hx : BUC x) (hy : BUC y)
    (a b c : ℝ) {k : ℝ} (hk : 0 < k)
    (hd : ∀ᶠ t in atTop, ∃ x' y', HasDerivAt x x' t ∧ HasDerivAt y y' t ∧
      w.X t*(w.Z t-p.L+p.e*w.v t) + qd a b c (x t) (y t) x' y' ≤ -(k*f t^2)) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨E,hE,dE⟩ := entropy_bound p w he hl
  let Q := fun t => a*x t^2+b*(x t*y t)+c*y t^2
  have hQ : BUC Q := ((hx.sq.smul a).add ((hx.mul hy).smul b)).add (hy.sq.smul c)
  obtain ⟨T,B,_,hB⟩ := hQ
  apply hf.barbalat_sq (E := E+Q) (b := -B) hk
  · filter_upwards [hE, eventually_ge_atTop T] with t ht ht'
    exact (abs_le.mp (hB t ht')).1.trans (le_add_of_nonneg_left ht)
  filter_upwards [hd,dE] with t ht hte
  obtain ⟨x',y',dx,dy,hub⟩ := ht
  obtain ⟨d,hD,hb⟩ := hte
  have hq : HasDerivAt Q (qd a b c (x t) (y t) x' y') t := by
    have h := (((dx.pow 2).const_mul a).add ((dx.mul dy).const_mul b)).add
      ((dy.pow 2).const_mul c)
    norm_num at h
    exact h
  exact ⟨_,hD.add hq,(add_le_add hb le_rfl).trans hub⟩

private theorem correction {X z v e C D m N A : ℝ}
    (he : 0 < e) (hB : 0 < C*(1+e*m)-m-e*D)
    (hz : z = A+m*N) (hX : X = -(v-m*A)-C*A-D*N) :
    X*(z+e*v) + qd ((1+e*m+e*C)/2) (m+e*D) ((C*m+D*(1+e*m))/2)
      A N (v-m*A) A ≤ -(m*D*N^2) := by
  rw [hz,hX]
  unfold qd
  linarith only [mul_nonneg he.le (sq_nonneg (v-m*A)), mul_nonneg hB.le (sq_nonneg A)]

private theorem correction_zero {X z v e j m R : ℝ}
    (he : 0 < e) (hj : 0 < j) (hm : 0 < m)
    (hr : R = X+v+j*z) :
    X*(z+e*v) + qd ((1+e*j)/2) (-e) ((1+e*m)^2/(4*m*j))
      z R v (-m*R) ≤ -(j/2*z^2) := by
  apply sub_nonneg.mp
  rw [show -(j/2*z^2) - (X*(z+e*v) +
      qd ((1+e*j)/2) (-e) ((1+e*m)^2/(4*m*j)) z R v (-m*R)) =
      e*v^2 + (j*z-(1+e*m)*R)^2/(2*j) by
        unfold qd
        rw [hr]
        field_simp
        ring]
  positivity

/-- Reconstruct a scalar filter N with N' = z−mN from the three given
    coordinates. If its gain d vanishes the unused coordinate R simply decays. -/
private theorem centered_limit (p : Model) (w : Path p) (he : 1 ≤ p.M*p.e) :
    Tendsto (fun t => w.Z t-p.L) atTop (𝓝 0) := by
  obtain ⟨ep,hl,hB⟩ := parameters p he
  let z := fun t => w.Z t-p.L
  let j := p.C-p.m
  let d := p.m*j-p.D
  let R := fun t => w.X t+w.v t+j*z t
  have bz : BUC z := w.bucZ.sub (BUC.const p.L)
  have br : BUC R := (w.bucX.add w.bucv).add (bz.smul j)
  have dz : ∀ᶠ t in atTop, HasDerivAt z (w.v t) t := by
    filter_upwards [w.hdZ] with t ht
    exact ht.sub_const p.L
  have dr : ∀ᶠ t in atTop, HasDerivAt R (-p.m*R t+d*z t) t := by
    filter_upwards [w.hdX,w.hdv,dz] with t hx hv hz
    rw [show -p.m*R t+d*z t =
        p.dx (w.X t) (w.v t) (w.Z t) + p.dv (w.X t) (w.v t) (w.Z t) + j*w.v t by
          unfold R d j z Model.dx
          ring]
    exact (hx.add hv).add (hz.const_mul j)
  by_cases hd : d = 0
  · have hj : 0 < j := by
      have h : p.m*j = p.D := sub_eq_zero.mp hd
      exact pos_of_mul_pos_right (h.trans_gt p.hD) p.hm.le
    apply decay p w ep hl bz bz br ((1+p.e*j)/2) (-p.e) ((1+p.e*p.m)^2/(4*p.m*j))
      (half_pos hj)
    filter_upwards [dr,dz] with t hr hz
    rw [hd,zero_mul,add_zero] at hr
    exact ⟨_,_,hz,hr,correction_zero ep hj p.hm rfl⟩
  let N := fun t => d⁻¹ * R t
  let A := fun t => z t-p.m*N t
  have bn : BUC N := br.smul d⁻¹
  have ba : BUC A := bz.sub (bn.smul p.m)
  have dn : ∀ᶠ t in atTop, HasDerivAt N (A t) t := by
    filter_upwards [dr] with t hr
    rw [show A t = d⁻¹*(-p.m*R t+d*z t) by
          unfold A N
          field_simp
          ring]
    exact hr.const_mul d⁻¹
  have hn : Tendsto N atTop (𝓝 0) := by
    apply decay p w ep hl bn ba bn ((1+p.e*p.m+p.e*p.C)/2) (p.m+p.e*p.D)
      ((p.C*p.m+p.D*(1+p.e*p.m))/2) (mul_pos p.hm p.hD)
    filter_upwards [dn,dz] with t hN hz
    refine ⟨_,_,hz.sub (hN.const_mul p.m), hN, correction ep hB ?_ ?_⟩
    · unfold A z
      ring
    have hR : d*N t = R t := mul_inv_cancel_left₀ hd (R t)
    unfold A
    unfold d R j at hR
    linear_combination -hR
  have ha := ba.barbalat_deriv hn dn
  have hh : Tendsto (fun t => A t + p.m*N t) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ha.add (hn.const_mul p.m)
  simpa only [A,z,sub_add_cancel] using hh

end Low

theorem low_case (p : Model) (w : Path p) (he : 1 ≤ p.M*p.e) :
    Tendsto w.X atTop (𝓝 0) := by
  have hz : Tendsto w.Z atTop (𝓝 p.L) := by
    simpa only [zero_add,sub_add_cancel] using (Low.centered_limit p w he).add_const p.L
  have hv := w.bucv.barbalat_deriv hz w.hdZ
  have hd := w.bucdv.barbalat_deriv hv w.hdv
  have h := (hd.add (hv.const_mul p.l)).div (hz.add (hv.const_mul p.e)) (by
    simpa only [mul_zero,add_zero] using p.hL.ne')
  rw [mul_zero,mul_zero,add_zero,zero_div] at h
  apply h.congr'
  filter_upwards [w.fpos] with t ht
  change (p.dv (w.X t) (w.v t) (w.Z t) + p.l*w.v t) / (w.Z t+p.e*w.v t) = w.X t
  rw [Model.dv, sub_add_cancel, mul_div_cancel_left₀ _ ht.ne']

end
end Bio.sairs_global_stability_conjecture

/-! ## Case 2. Kinetic energy when M e < 1 and D ≤ m C -/

open Filter Topology Set
noncomputable section
namespace Bio.sairs_global_stability_conjecture

/-! The quadratic storage estimate for D ≤ m C.  The damping estimate
    survives at D = m C thanks to the kinetic term. -/

namespace Middle

theorem force_bound (p : Model) (X v Z : ℝ) (he : p.M*p.e < 1)
    (hX : -(p.M*p.n) < X) (hr : -p.n * Z < v) (hu : 0 < Z+p.e*v) :
    0 ≤ (v+p.e*p.dv X v Z) + p.l * (Z+p.e*v) := by
  have h : (v+p.e*p.dv X v Z) + p.l * (Z+p.e*v) =
      p.e * (Z+p.e*v) * (X+p.M*p.n) + (1-p.M*p.e)*(v+p.n*Z)
      + (p.l-p.n)*(Z+p.e*v) := by
    unfold Model.dv Model.l
    ring
  rw [h]
  exact add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg p.he hu.le) (by linarith only [hX]))
    (mul_nonneg (sub_nonneg.mpr he.le) (by linarith only [hr])))
    (mul_nonneg (sub_nonneg.mpr p.hnl) hu.le)

theorem kinetic (u du l K v X : ℝ) (hu : 0 < u) (huK : u ≤ K)
    (hl : 0 < l) (hdu : 0 ≤ du+l*u) :
    ((2*v*(u*X-l*v))*(2*u) - v^2*(2*du)) / (2*u)^2 ≤
      v*X - l/(2*K)*v^2 := by
  have h : ((2*v*(u*X-l*v))*(2*u) - v^2*(2*du)) / (2*u)^2 =
      v*X - l/(2*u)*v^2 - (du+l*u)*v^2/(2*u^2) := by
    field_simp
    ring
  rw [h]
  have ha : l/(2*K) ≤ l/(2*u) := by gcongr
  exact (sub_le_self _ (by positivity)).trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right ha (sq_nonneg v)) _)

theorem storage (B m C D X v z Y : ℝ) (hm : 0 < m) (hB : m^2 ≤ B)
    (hdef : B = m^2+m*C-D) (hY : Y = -X-v-D/m*z) :
    v*X + D/(2*m)*(2*z*v) +
      m/(2*B)*(2*Y*(m*X+C*v+D*z-D/m*v)) ≤ 0 := by
  have hp := (pow_pos hm 2).trans_le hB
  have h : v*X + D/(2*m)*(2*z*v) +
      m/(2*B)*(2*Y*(m*X+C*v+D*z-D/m*v)) =
      -((B-m^2)*v^2 + m^2*(Y+v)^2)/B := by
    rw [hY]
    field_simp
    rw [hdef]
    ring
  rw [h, neg_div]
  exact neg_nonpos.mpr (div_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hp.le)

def energy {p : Model} (w : Path p) (B t : ℝ) : ℝ :=
  (w.v t)^2/(2*(w.Z t+p.e*w.v t)) + p.D/(2*p.m)*(w.Z t-p.L)^2 +
    p.m/(2*B)*(-w.X t-w.v t-p.D/p.m*(w.Z t-p.L))^2

theorem dissipation {p : Model} (w : Path p) (he : p.M*p.e < 1) (hr : ∀ᶠ t in atTop, -p.n * w.Z t < w.v t)
    {B K : ℝ} (hB : p.m^2 ≤ B) (hdef : B = p.m^2+p.m*p.C-p.D)
    (hK : ∀ᶠ t in atTop, w.Z t+p.e*w.v t ≤ K) :
    ∀ᶠ t in atTop, ∃ d : ℝ, HasDerivAt (energy w B) d t ∧
      d ≤ -(p.l/(2*K)*(w.v t)^2) := by
  filter_upwards [w.hdX,w.hdv,w.hdZ,w.fpos,w.Xpos,hr,hK] with t hx hv hz hu hX hr' hk
  let Y := fun s => -w.X s-w.v s-p.D/p.m*(w.Z s-p.L)
  have hy : HasDerivAt Y
      (p.m*w.X t+p.C*w.v t+p.D*(w.Z t-p.L)-p.D/p.m*w.v t) t := by
    rw [show p.m*w.X t+p.C*w.v t+p.D*(w.Z t-p.L)-p.D/p.m*w.v t =
      -p.dx (w.X t) (w.v t) (w.Z t)-p.dv (w.X t) (w.v t) (w.Z t)-p.D/p.m*w.v t by
      unfold Model.dx
      ring]
    exact (hx.neg.sub hv).sub ((hz.sub_const p.L).const_mul _)
  have hf : HasDerivAt (fun s => 2*(w.Z s+p.e*w.v s))
      (2*(w.v t+p.e*p.dv (w.X t) (w.v t) (w.Z t))) t :=
    (hz.add (hv.const_mul p.e)).const_mul 2
  have hq := (hv.pow 2).div hf (mul_pos (by norm_num) hu).ne'
  have hs := ((hz.sub_const p.L).pow 2).const_mul (p.D/(2*p.m))
  have ht := (hy.pow 2).const_mul (p.m/(2*B))
  refine ⟨_,(hq.add hs).add ht,?_⟩
  simp only [Pi.pow_apply, Nat.cast_ofNat, show 2 - 1 = (1 : ℕ) by decide, pow_one]
  have hk' := kinetic _ _ _ K (w.v t) (w.X t) hu hk p.hl
    (force_bound p _ _ _ he hX hr' hu)
  have hs' := storage B p.m p.C p.D (w.X t) (w.v t) (w.Z t-p.L) (Y t) p.hm hB hdef rfl
  unfold Model.dv at hk' ⊢
  linarith only [hk',hs']

theorem velocity {p : Model} (w : Path p) (he : p.M*p.e < 1) (hmc : p.D ≤ p.m*p.C)
    (hr : ∀ᶠ t in atTop, -p.n * w.Z t < w.v t) :
    Tendsto w.v atTop (𝓝 0) := by
  have hZ : TailBound w.Z := w.Zb
  obtain ⟨K,hK⟩ := hZ.add ((TailBound.const p.e).mul w.vb)
  have hK' : ∀ᶠ t in atTop, w.Z t+p.e*w.v t ≤ K := by
    filter_upwards [hK] with t ht
    exact (le_abs_self _).trans ht
  obtain ⟨_,ht,hk⟩ := (w.fpos.and hK').exists
  have hp := ht.trans_le hk
  let B := p.m^2+p.m*p.C-p.D
  have hB : p.m^2 ≤ B := by unfold B; linarith only [hmc]
  have hb : ∀ᶠ t in atTop, 0 ≤ energy w B t := by
    have hbp := (pow_pos p.hm 2).trans_le hB
    have hD := p.hD
    have hm := p.hm
    filter_upwards [w.fpos] with t hu
    unfold energy
    positivity
  exact w.bucv.barbalat_sq (div_pos p.hl (mul_pos (by norm_num) hp)) hb
    (dissipation w he hr hB rfl hK')

end Middle

theorem middle_case_v (p : Model) (w : Path p) (he : p.M*p.e < 1) (hmc : p.D ≤ p.m*p.C)
    (hr : ∀ᶠ t in atTop, -p.n * w.Z t < w.v t) :
    Tendsto w.v atTop (𝓝 0) :=
  Middle.velocity w he hmc hr

end Bio.sairs_global_stability_conjecture
end

/-! ## Case 3. Logarithmic estimates when M e < 1, m C < D and k e ≤ 1 -/

noncomputable section
namespace Bio.sairs_global_stability_conjecture

/-! Estimates for the variable logarithmic scale when J ≥ 0. -/

def posK (x : ℝ) : ℝ := Real.log (1+x)-x/(1+x)

theorem posK_bounds (x : ℝ) (hx : 0 < 1+x) :
    0 ≤ posK x ∧ posK x ≤ x^2/(1+x) := by
  unfold posK
  constructor
  · apply sub_nonneg.mpr
    rw [show x/(1+x) = 1-(1+x)⁻¹ by field_simp; ring]
    exact Real.one_sub_inv_le_log_of_pos hx
  · rw [sub_le_iff_le_add, show x^2/(1+x)+x/(1+x) = x by field_simp; ring]
    simpa using Real.log_le_sub_one_of_pos hx

theorem posK_mono (x t : ℝ) (hx : 0 ≤ x) (hxt : x ≤ t) :
    posK x ≤ posK t := by
  have hx1 : 0 < 1+x := by positivity
  have ht1 : 0 < 1+t := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx1 ht1)
  rw [Real.log_div hx1.ne' ht1.ne'] at h
  unfold posK
  have he : (1+x)/(1+t)-1-x/(1+x)+t/(1+t) =
      -(x*(t-x)/((1+x)*(1+t))) := by field_simp; ring
  have ht := sub_nonneg.mpr hxt
  have hn : 0 ≤ x*(t-x)/((1+x)*(1+t)) := by positivity
  linarith only [h,he,hn]

set_option maxHeartbeats 1000000 in
theorem positive_control (j g m Q L A x t : ℝ)
    (hj : 0 ≤ j) (hjg : j ≤ g) (hgm : g ≤ m)
    (hQ : 0 < Q) (hL : 0 < L) (hx : 0 < 1+x) (ht : 0 < 1+t)
    (hTL : Q*t ≤ L) (hA : 0 ≤ A) (hAK : 0 ≤ t → posK t ≤ A) :
    j*Q*(t-x)*posK x ≤
      m*L*(A+(x-t)^2/((1+x)*(1+t)^2)) + g*Q*x^2/(1+x) := by
  have hg := hj.trans hjg
  have hm := hg.trans hgm
  obtain ⟨hK,hK'⟩ := posK_bounds x hx
  have hB : 0 ≤ (x-t)^2/((1+x)*(1+t)^2) := by positivity
  rcases le_total t x with htx | hxt
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr htx)) hK)
      (by positivity)
  have hd := sub_nonneg.mpr hxt
  rcases le_total 0 x with hx0 | hx0
  · have ht0 := hx0.trans hxt
    have hq : Q*(t-x) ≤ L := (mul_le_mul_of_nonneg_left
      (sub_le_self t hx0) hQ.le).trans hTL
    calc
      _ = j*(Q*(t-x))*posK x := by ring
      _ ≤ m*L*(A+(x-t)^2/((1+x)*(1+t)^2)) :=
        mul_le_mul (mul_le_mul (hjg.trans hgm) hq (by positivity) hm)
          ((posK_mono x t hx0 hxt).trans ((hAK ht0).trans (le_add_of_nonneg_right hB)))
          hK (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have h1 : j*Q*(t-x)*posK x ≤ g*Q*(t-x)*(x^2/(1+x)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjg hQ.le) hd)
      hK' hK (by positivity)
  apply h1.trans
  rcases le_total t 0 with ht0 | ht0
  · calc
      _ ≤ g*Q*1*(x^2/(1+x)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith only [ht0,hx]) (by positivity)
      _ = g*Q*x^2/(1+x) := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hs : x^2/(1+x) ≤ (x-t)^2/((1+x)*(1+t)^2) := by
    rw [div_le_div_iff₀ hx (by positivity)]
    rw [show x^2*((1+x)*(1+t)^2) = (-x*(1+t))^2*(1+x) by ring,
      show (x-t)^2 = (t-x)^2 by ring]
    apply mul_le_mul_of_nonneg_right _ hx.le
    apply pow_le_pow_left₀ (mul_nonneg (neg_nonneg.mpr hx0) ht.le)
    nlinarith only [mul_nonneg ht0 hx.le]
  calc
    _ ≤ g*Q*(1+t)*(x^2/(1+x)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith only [hx]) (by positivity)
    _ = g*(Q*t)*(x^2/(1+x)) + g*Q*x^2/(1+x) := by ring
    _ ≤ _ := add_le_add_left
      (mul_le_mul (mul_le_mul hgm hTL (by positivity) hm)
        (hs.trans (le_add_of_nonneg_left hA)) (by positivity) (by positivity)) _

theorem positive_parameters (p : Model)
    (he : p.M*p.e < 1) (hk : p.k*p.e ≤ 1) (hg : p.g < p.M) :
    0 ≤ p.l*(p.C-p.n)-p.D ∧
    0 ≤ p.l^2+2*p.l*(p.C-p.l)-2*p.D := by
  let s := p.M*p.n*p.e
  have hk0 := p.hn.trans p.hk
  have hs : s ≤ p.n := by
    unfold s
    nlinarith only [mul_le_mul_of_nonneg_right he.le p.hn.le]
  have hs0 : 0 ≤ s := mul_nonneg (mul_pos p.hM p.hn).le p.he
  have hkl : p.k-p.l ≤ p.M-s := by
    apply le_of_mul_le_mul_left _ hk0
    have h1 := mul_nonneg (sub_nonneg.mpr p.hk.le)
      (show 0 ≤ 2*p.M-p.k by linarith only [p.hkM,p.hnM])
    have h2 := mul_le_mul_of_nonneg_left hk (mul_pos p.hM p.hn).le
    unfold Model.l s
    nlinarith only [h1,h2]
  have hkl' : p.k-p.l ≤ s := by
    unfold Model.l s
    linarith only [p.hkM]
  constructor
  · have h3 := mul_le_mul_of_nonneg_left hkl p.hg
    have h4 := mul_le_mul_of_nonneg_right hg.le (sub_nonneg.mpr (hs.trans p.hnM))
    have h5 : p.l*(p.C-p.n)-p.D = p.M*(p.M-s)-p.g*(p.k-p.l) := by
      unfold Model.l Model.C Model.D s
      ring
    linarith only [h3,h4,h5]
  · have h3 := mul_le_mul_of_nonneg_left
      (show 2*(p.k-p.l) ≤ p.M by linarith only [hkl,hkl']) p.hg
    have h4 := mul_le_mul_of_nonneg_right hg.le p.hM.le
    have h5 : p.l^2+2*p.l*(p.C-p.l)-2*p.D =
        p.M^2+p.n^2-s^2-2*p.g*(p.k-p.l) := by
      unfold Model.l Model.C Model.D s
      ring
    nlinarith only [h3,h4,h5,pow_le_pow_left₀ hs0 hs 2]

theorem positive_scalar (D C l n r t : ℝ)
    (hD : 0 < D) (hl : 0 < l) (hnl : n < l) (hCl : 0 ≤ C-l)
    (h1 : 0 ≤ l*(C-n)-D) (h2 : 0 ≤ l^2+2*l*(C-l)-2*D)
    (hr : -n < r) (ht : 0 < 1+t) (hP : 0 < D+(C-l)*r)
    (htP : t*(D+(C-l)*r)=r*(r+l)) :
    0 ≤ l*r/D-t/(1+t) ∧ (0 ≤ t → posK t ≤ l*r/D-t/(1+t)) := by
  constructor
  · apply sub_nonneg.mpr
    rw [div_le_div_iff₀ ht hD]
    apply le_of_mul_le_mul_right _ hP
    have he : l*r*(1+t)*(D+(C-l)*r)-t*D*(D+(C-l)*r) =
        r^2*(l*(C+r)-D) := by
      linear_combination (l*r-D)*htP
    have h3 : 0 ≤ l*(C+r)-D := by
      linarith only [h1, mul_nonneg hl.le (show 0 ≤ r+n by linarith only [hr])]
    linarith only [he,mul_nonneg (sq_nonneg r) h3]
  · intro ht0
    have hr0 : 0 ≤ r := by
      apply nonneg_of_mul_nonneg_left _ (show 0 < r+l by linarith only [hr,hnl])
      rw [← htP]
      exact mul_nonneg ht0 hP.le
    unfold posK
    apply sub_le_sub _ le_rfl
    rw [Real.log_le_iff_le_exp ht]
    apply le_trans _ (Real.quadratic_le_exp_of_nonneg (show 0 ≤ l*r/D by positivity))
    have he : (l*r/D + (l*r/D)^2/2 - t) * (2*D^2*(D+(C-l)*r)) =
        r^2 * (D*(l^2+2*l*(C-l)-2*D) + l^2*(C-l)*r) := by
      field_simp
      linear_combination -2*D^2*htP
    have h3 : 0 ≤ l*r/D + (l*r/D)^2/2 - t := by
      apply nonneg_of_mul_nonneg_left _ (show 0 < 2*D^2*(D+(C-l)*r) by positivity)
      rw [he]
      exact mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hD.le h2)
        (mul_nonneg (mul_nonneg (sq_nonneg _) hCl) hr0))
    linarith only [h3]

set_option maxHeartbeats 1000000 in
theorem positive_main (p : Model) (r X H T Q x t : ℝ)
    (he : p.M*p.e < 1) (hk : p.k*p.e ≤ 1) (hg : p.g < p.M)
    (hr : -p.n < r) (hx0 : -(p.M*p.n)<X)
    (hH : H=1+r*p.e) (hT : T=r*(r+p.l)/H) (hQ : Q=p.D+p.J*r/H)
    (hx : x=X/Q) (ht : t=T/Q) (B : ℝ) (hB : 0 < B) (hTB : T≤B) :
    -p.m*B*((p.l*r/p.D - t/(1+t)) + (x-t)^2/((1+x)*(1+t)^2))
      - p.m*Q*x^2/(1+x) + p.J/H*Q*(t-x)*posK x ≤ - (p.m-p.g) * X^2/(X+Q) := by
  have hrn : 0 < r+p.n := by linarith only [hr]
  have hrM : 0 < r+p.M := by linarith only [hr,p.hnM]
  have hrk : 0 < r+p.k := by linarith only [hr,p.hk]
  have hHp : 0 < H := by
    linarith only [hH,p.strict_e he,mul_nonneg hrn.le p.he]
  have hQH : Q*H = p.M*p.n*H+p.g*(r+p.k) := by
    rw [hQ, add_mul, div_mul_cancel₀ _ hHp.ne', hH]
    unfold Model.D Model.J
    ring
  have hQmn : p.M*p.n ≤ Q := by
    apply le_of_mul_le_mul_right _ hHp
    rw [hQH]
    exact le_add_of_nonneg_right (mul_nonneg p.hg hrk.le)
  have hQp := (mul_pos p.hM p.hn).trans_le hQmn
  have hTH := (eq_div_iff hHp.ne').mp hT
  have hTmn : 0 < T+p.M*p.n := by
    apply pos_of_mul_pos_left _ hHp.le
    rw [add_mul,hTH,hH]
    unfold Model.l
    convert mul_pos hrn hrM using 1
    ring
  have hxQ : 0 < X+Q := by linarith only [hx0,hQmn]
  have htp : 0 < 1+t := by
    rw [ht,show 1+T/Q = (T+Q)/Q by field_simp; ring]
    exact div_pos (by linarith only [hTmn,hQmn]) hQp
  have hxp : 0 < 1+x := by
    rw [hx,show 1+X/Q = (X+Q)/Q by field_simp; ring]
    exact div_pos hxQ hQp
  have hJ0 : 0 ≤ p.J/H := div_nonneg (mul_nonneg p.hg (sub_nonneg.mpr hk)) hHp.le
  have hJg : p.J/H ≤ p.g := by
    rw [div_le_iff₀ hHp,hH]
    apply mul_le_mul_of_nonneg_left _ p.hg
    linarith only [mul_nonneg hrk.le p.he]
  have hCl : 0 ≤ p.C-p.l := by
    unfold Model.C Model.l
    linarith only [p.hg,mul_nonneg (mul_pos p.hM p.hn).le p.he]
  have hP : p.D+(p.C-p.l)*r = Q*H := by
    rw [hQH,hH]
    unfold Model.D Model.C Model.l
    ring
  have htQ : Q*t = T := by rw [ht, mul_div_cancel₀ _ hQp.ne']
  have htP : t*(p.D+(p.C-p.l)*r)=r*(r+p.l) := by
    rw [hP, ← mul_assoc, mul_comm t Q, htQ,hTH]
  obtain ⟨h1,h2⟩ := positive_parameters p he hk hg
  obtain ⟨hA,hAK⟩ := positive_scalar p.D p.C p.l p.n r t p.hD p.hl (p.strict_l he) hCl h1 h2 hr htp
    (by rw [hP]; exact mul_pos hQp hHp) htP
  have h := positive_control (p.J/H) p.g p.m Q B (p.l*r/p.D - t/(1+t)) x t hJ0 hJg
    p.hgm.le hQp hB hxp htp (htQ.le.trans hTB) hA hAK
  have hid : - (p.m-p.g) * X^2/(X+Q) = -(p.m-p.g)*Q*x^2/(1+x) := by
    rw [hx,show 1+X/Q = (X+Q)/Q by field_simp; ring]
    field_simp
  rw [hid]
  linear_combination h

end Bio.sairs_global_stability_conjecture
end

/-! ## Case 3. Energy dissipation and convergence -/

open Filter Topology Set
noncomputable section
namespace Bio.sairs_global_stability_conjecture

namespace Model

def posH (p : Model) (r : ℝ) := 1 + r*p.e
def posQ (p : Model) (r : ℝ) := p.D+p.J*r/p.posH r
def posT (p : Model) (r : ℝ) := r*(r+p.l)/p.posH r
def posF (p : Model) (r : ℝ) := p.posQ r/(p.posH r * (p.posT r + p.posQ r)^2)

theorem posH_pos (p : Model) {r : ℝ} (hr : -p.n < r) : 0 < p.posH r := by
  exact p.growth_pos hr

theorem posQ_mul (p : Model) (r : ℝ) (hr : -p.n < r) :
    p.posQ r * p.posH r = p.M*p.n*p.posH r+p.g*(r+p.k) := by
  rw [posQ, add_mul, div_mul_cancel₀ _ (p.posH_pos hr).ne']
  unfold D J posH
  ring

theorem posQ_ge (p : Model) {r : ℝ} (hr : -p.n < r) : p.M*p.n ≤ p.posQ r := by
  apply le_of_mul_le_mul_right _ (p.posH_pos hr)
  rw [p.posQ_mul r hr]
  exact le_add_of_nonneg_right (mul_nonneg p.hg (by linarith only [hr,p.hk]))

theorem posQ_pos (p : Model) {r : ℝ} (hr : -p.n < r) : 0 < p.posQ r :=
  (mul_pos p.hM p.hn).trans_le (p.posQ_ge hr)

theorem posTQ_pos (p : Model) {r : ℝ} (hr : -p.n < r) : 0 < p.posT r + p.posQ r := by
  apply lt_of_lt_of_le _ (add_le_add_right (p.posQ_ge hr) (p.posT r))
  apply pos_of_mul_pos_left _ (p.posH_pos hr).le
  rw [add_mul,posT,div_mul_cancel₀ _ (p.posH_pos hr).ne']
  unfold l posH
  convert mul_pos (show 0 < r+p.n by linarith only [hr])
    (show 0 < r+p.M by linarith only [hr,p.hnM]) using 1
  ring

theorem pos_cont (p : Model) {a b : ℝ} (ha : -p.n < a) :
    ContinuousOn p.posQ (Icc a b) ∧ ContinuousOn p.posF (Icc a b) := by
  have hH : ContinuousOn p.posH (Icc a b) := by unfold posH; fun_prop
  have hH' : ∀ r ∈ Icc a b, p.posH r ≠ 0 := fun _ hr => (p.posH_pos (ha.trans_le hr.1)).ne'
  have hQ : ContinuousOn p.posQ (Icc a b) :=
    continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div hH hH')
  have hT : ContinuousOn p.posT (Icc a b) :=
    (continuousOn_id.mul (continuousOn_id.add continuousOn_const)).div hH hH'
  exact ⟨hQ,hQ.div (hH.mul ((hT.add hQ).pow 2)) (fun r hr => mul_ne_zero (hH' r hr)
    (pow_ne_zero _ (p.posTQ_pos (ha.trans_le hr.1)).ne'))⟩

end Model

def posBase (X Q : ℝ) := X - Q * Real.log (1+X/Q)

theorem posBase_nonneg (X Q : ℝ) (hq : 0 < Q) (hx : 0 < X+Q) : 0 ≤ posBase X Q := by
  have hx1 : 0 < 1+X/Q := by
    rw [show 1+X/Q = (X+Q)/Q by field_simp; ring]
    exact div_pos hx hq
  have hlog := Real.log_le_sub_one_of_pos hx1
  rw [add_sub_cancel_left] at hlog
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hlog hq.le).trans_eq (mul_div_cancel₀ _ hq.ne'))

theorem posBase_deriv {X Q : ℝ → ℝ} {dX dQ u : ℝ}
    (hx : HasDerivAt X dX u) (hq : HasDerivAt Q dQ u)
    (hq0 : 0 < Q u) (hx1 : 0 < 1+X u/Q u) :
    HasDerivAt (fun t => posBase (X t) (Q t))
      (dX*(X u/Q u)/(1+X u/Q u)-dQ*posK (X u/Q u)) u := by
  convert hx.sub (hq.mul (((hx.div hq hq0.ne').const_add 1).log hx1.ne')) using 1 <;> try rfl
  unfold posK
  simp only [Pi.div_apply]
  generalize Real.log (1+X u/Q u) = c
  have hqx : 0 < Q u + X u := by
    rw [show Q u+X u = Q u*(1+X u/Q u) by field_simp]
    exact mul_pos hq0 hx1
  field_simp
  ring

theorem positive_identity (m B l D r Z H j Q x t : ℝ)
    (hx : 0 < 1+x) (ht : 0 < 1+t) :
    (m*(B-Q*x)-Z*H*(Q*x+Q))*x/(1+x)-j*Q*(x-t)*posK x + Z*H*(Q*x)
      - m*B*(l/D*r+(x-t)/(1+t)^2) =
    -m*B*((l*r/D - t/(1+t)) + (x-t)^2/((1+x)*(1+t)^2))
      - m*Q*x^2/(1+x) + j*Q*(t-x)*posK x := by
  have hfrac : x/(1+x) - t/(1+t) - (x-t)/(1+t)^2 =
      -(x-t)^2/((1+x)*(1+t)^2) := by field_simp; ring
  have hz : Z*H*(Q*x+Q)*x/(1+x) = Z*H*(Q*x) := by field_simp; ring
  linear_combination m*B*hfrac - hz

theorem positive_Q_deriv {p : Model} {R : ℝ → ℝ} {u X : ℝ}
    (hr : -p.n < R u)
    (hd : HasDerivAt R (p.posH (R u)*(X-p.posT (R u))) u) :
    HasDerivAt (fun s => p.posQ (R s))
      (p.J/p.posH (R u) * p.posQ (R u) * (X/p.posQ (R u)-p.posT (R u)/p.posQ (R u))) u := by
  have hH := p.posH_pos hr
  have hQ := p.posQ_pos hr
  have h : HasDerivAt (fun s => p.posH (R s))
      (p.posH (R u)*(X-p.posT (R u))*p.e) u := (hd.mul_const p.e).const_add 1
  convert ((hd.const_mul p.J).div h hH.ne').const_add p.D using 1 <;> try rfl
  field_simp
  unfold Model.posH
  ring

theorem positive_G_deriv {p : Model} {R G : ℝ → ℝ} {u X : ℝ}
    (hr : -p.n < R u)
    (hd : HasDerivAt R (p.posH (R u)*(X-p.posT (R u))) u)
    (hG : HasDerivAt G (p.posF (R u)) (R u)) :
    HasDerivAt (fun s => G (R s))
      ((X/p.posQ (R u) - p.posT (R u)/p.posQ (R u))/(1+p.posT (R u)/p.posQ (R u))^2) u := by
  have hH := p.posH_pos hr
  have hQ := p.posQ_pos hr
  have hTQ := p.posTQ_pos hr
  convert hG.comp u hd using 1 <;> try rfl
  unfold Model.posF
  rw [show 1+p.posT (R u)/p.posQ (R u) =
      (p.posT (R u)+p.posQ (R u))/p.posQ (R u) by field_simp; ring]
  field_simp

theorem positive_path_algebra (p : Model) (X v Z r B : ℝ)
    (hr : -p.n < r) (hz : 0 < Z) (hrz : r = v/Z) (hB : B=p.D*p.L/p.m) :
    (p.dv X v Z*Z - v*v)/Z^2 = p.posH r*(X-p.posT r) ∧
    p.dx X v Z = p.m*(B-X)-Z*p.posH r*(X+p.posQ r) ∧
    p.dv X v Z + p.l*v = Z*p.posH r*X := by
  have hH := p.posH_pos hr
  have hv : v = r*Z := ((eq_div_iff hz.ne').mp hrz).symm
  rw [hv]
  constructor
  · rw [mul_sub,Model.posT,mul_div_cancel₀ _ hH.ne']
    unfold Model.dv Model.posH
    field_simp
    ring
  constructor
  · rw [mul_sub,hB,mul_div_cancel₀ _ p.hm.ne',mul_add (Z*p.posH r),
      mul_assoc Z (p.posH r) (p.posQ r),mul_comm (p.posH r) (p.posQ r),p.posQ_mul r hr]
    unfold Model.dx Model.dv Model.posH Model.C Model.D Model.l
    ring
  · unfold Model.dv Model.posH
    ring

def posEnergy (p : Model) (w : Path p) (G : ℝ → ℝ) (B u : ℝ) : ℝ :=
  posBase (w.X u) (p.posQ (w.v u/w.Z u)) + (w.v u+p.l*w.Z u)
    - p.m*B*(p.l/p.D*Real.log (w.Z u)+G (w.v u/w.Z u))

set_option maxHeartbeats 750000 in
theorem positive_path_deriv (p : Model) (w : Path p) (G : ℝ → ℝ) (u r B : ℝ)
    (he : p.M*p.e < 1) (hk : p.k*p.e ≤ 1) (hg : p.g < p.M)
    (hr : -p.n < r) (hrz : r = w.v u/w.Z u)
    (hX : -(p.M*p.n) < w.X u) (hZ : 0 < w.Z u)
    (hG : HasDerivAt G (p.posF r) r)
    (hB : B = p.D*p.L/p.m) (hTB : p.posT r ≤ B)
    (hdX : HasDerivAt w.X (p.dx (w.X u) (w.v u) (w.Z u)) u)
    (hdv : HasDerivAt w.v (p.dv (w.X u) (w.v u) (w.Z u)) u)
    (hdZ : HasDerivAt w.Z (w.v u) u) :
    ∃ d : ℝ, HasDerivAt (posEnergy p w G B) d u ∧
      d ≤ -(p.m-p.g)*(w.X u)^2/(w.X u+p.posQ r) := by
  subst r
  let R := fun t => w.v t/w.Z t
  let Q := p.posQ (R u)
  let H := p.posH (R u)
  let T := p.posT (R u)
  let x := w.X u/Q
  let t := T/Q
  have hBp : 0 < B := hB.symm ▸ div_pos (mul_pos p.hD p.hL) p.hm
  have hQ : 0 < Q := p.posQ_pos hr
  have hTQ : 0 < T+Q := p.posTQ_pos hr
  have hXQ : 0 < w.X u+Q := by linarith only [hX,show p.M*p.n ≤ Q from p.posQ_ge hr]
  have hx : 0 < 1+x := by
    rw [show 1+x = (w.X u+Q)/Q by unfold x; field_simp; ring]
    exact div_pos hXQ hQ
  have ht : 0 < 1+t := by
    rw [show 1+t = (T+Q)/Q by unfold t; field_simp; ring]
    exact div_pos hTQ hQ
  obtain ⟨hdR',hX',hv'⟩ := positive_path_algebra p (w.X u) (w.v u) (w.Z u) (R u) B
    hr hZ rfl hB
  have hdR : HasDerivAt R (H*(w.X u-T)) u := hdR' ▸ hdv.div hdZ hZ.ne'
  have hdQ := positive_Q_deriv (p := p) (R := R) (X := w.X u) hr hdR
  have hdG := positive_G_deriv (p := p) (R := R) (X := w.X u) hr hdR hG
  have hdb := posBase_deriv hdX hdQ hQ hx
  have hdE := (hdb.add (hdv.add (hdZ.const_mul p.l))).sub
    ((((hdZ.log hZ.ne').const_mul (p.l/p.D)).add hdG).const_mul (p.m*B))
  refine ⟨_, hdE, ?_⟩
  rw [hX',hv']
  have hid := positive_identity p.m B p.l p.D (R u) (w.Z u) H (p.J/H) Q x t hx ht
  rw [show Q*x = w.X u by unfold x; rw [mul_div_cancel₀ _ hQ.ne']] at hid
  exact hid.trans_le (positive_main p (R u) (w.X u) H T Q x t he hk hg hr hX
    rfl rfl rfl rfl rfl B hBp hTB)

theorem positive_case (p : Model) (w : Path p)
    (he : p.M*p.e < 1) (hk : p.k*p.e ≤ 1) (hmc : p.m*p.C < p.D)
    (hrr : ∃ a b : ℝ, -p.n < a ∧ a ≤ b ∧ ∀ᶠ t in atTop, w.v t / w.Z t ∈ Icc a b)
    (htop : ∀ᶠ t in atTop, (w.v t / w.Z t)*(w.v t / w.Z t+p.l)/
      (1+w.v t / w.Z t*p.e) ≤ p.D*p.L/p.m) :
    Tendsto w.X atTop (𝓝 0) := by
  have hg : p.g < p.M := by
    have hgC := (mul_lt_mul_of_pos_right p.hgm p.hC).trans hmc
    unfold Model.C Model.D at hgC
    by_contra! hm
    nlinarith only [hgC,mul_le_mul_of_nonneg_left p.hkM p.hg,
      mul_le_mul_of_nonneg_left p.hnM p.hM.le, pow_le_pow_left₀ p.hM.le hm 2]
  let B := p.D*p.L/p.m
  have hB : 0 < B := div_pos (mul_pos p.hD p.hL) p.hm
  obtain ⟨a,b,ha,hab,hr⟩ := hrr
  obtain ⟨hcQ,hcF⟩ := p.pos_cont (b := b) ha
  obtain ⟨G,K,hG⟩ := bounded_primitive p.posF a b hab hcF
  obtain ⟨N,hN⟩ := isCompact_Icc.bddAbove_image hcQ
  obtain ⟨M,hM⟩ := w.Xb
  obtain ⟨P,hP⟩ := w.Zb
  have hlow : ∀ᶠ t in atTop, -(p.m*B*(p.l/p.D*P+K)) ≤ posEnergy p w G B t := by
    filter_upwards [hr,w.Xpos,w.Zpos,hP] with t hrt hx hz hp
    have hr' := ha.trans_le hrt.1
    have hxq : 0 < w.X t + p.posQ (w.v t/w.Z t) := by
      linarith only [hx,p.posQ_ge hr']
    have hbase := posBase_nonneg _ _ (p.posQ_pos hr') hxq
    have hv : 0 ≤ w.v t + p.l*w.Z t := by
      linarith only [(lt_div_iff₀ hz).mp hr',mul_le_mul_of_nonneg_right p.hnl hz.le]
    have hlog : Real.log (w.Z t) ≤ P := by
      linarith only [Real.log_le_sub_one_of_pos hz,(le_abs_self _).trans hp]
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hlog (div_pos p.hl p.hD).le)
      ((le_abs_self _).trans (hG _ hrt).2)
    unfold posEnergy
    linarith only [hbase,hv,mul_le_mul_of_nonneg_left hsum (mul_pos p.hm hB).le]
  let U := |M|+|N|+1
  have hU : 0 < U := by unfold U; positivity
  apply w.bucX.barbalat_sq (div_pos (sub_pos.mpr p.hgm) hU) hlow
  filter_upwards [hr,w.Xpos,w.Zpos,htop,w.hdX,w.hdv,w.hdZ,hM]
    with t hrt hx hz ht hdX hdv hdZ hm
  have hr' := ha.trans_le hrt.1
  obtain ⟨d,hd,hbound⟩ := positive_path_deriv p w G t (w.v t/w.Z t) B he hk hg hr'
    rfl hx hz (hG _ hrt).1 rfl ht hdX hdv hdZ
  refine ⟨d,hd,hbound.trans ?_⟩
  have hxq : 0 < w.X t + p.posQ (w.v t/w.Z t) := by
    linarith only [hx,p.posQ_ge hr']
  have hq : p.posQ (w.v t/w.Z t) ≤ N := hN (mem_image_of_mem _ hrt)
  have hxu : w.X t + p.posQ (w.v t/w.Z t) ≤ U := by
    unfold U
    linarith only [(le_abs_self _).trans hm,hq,le_abs_self M,le_abs_self N]
  rw [neg_mul,neg_div,neg_le_neg_iff,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr p.hgm.le) (sq_nonneg _)) hxq hxu

end Bio.sairs_global_stability_conjecture
end

/-! ## Case 4. A concave tangent bound and a quadratic form when M e < 1, m C < D and 1 ≤ k e -/

open Filter Topology Set
namespace Bio.sairs_global_stability_conjecture
noncomputable section

/-! A concave multiplier and a quadratic storage function for the
    nonpositive feedback coefficient g(1−ke). -/

def negF (M l e x : ℝ) : ℝ :=
  l*e*x + (1-l*e)*(l*M)*x/(l*M+x)

def negD (M l e x : ℝ) : ℝ :=
  l*e + (1-l*e)*(l*M)^2/(l*M+x)^2

def negP (C m Y z : ℝ) : ℝ :=
  3*Y^2/(C-m) + 3*Y*z + 3*(C-m)*z^2/2

def negPD (C D m Y z v : ℝ) : ℝ :=
  (6*Y/(C-m)+3*z)*(-m*Y-(C-m)*v-D*z) + (3*Y+3*(C-m)*z)*v

theorem negF_tangent (M l e X T : ℝ)
    (hc : 0 ≤ 1-l*e) (hX : 0 < l*M+X) (hT : 0 < l*M+T) :
    negF M l e X ≤ negF M l e T + negD M l e T*(X-T) := by
  apply sub_nonneg.mp
  rw [show negF M l e T + negD M l e T*(X-T) - negF M l e X =
    (1-l*e)*(l*M)^2*(X-T)^2 / ((l*M+T)^2*(l*M+X)) by
      unfold negF negD
      field_simp
      ring]
  positivity

theorem negF_T (M l e T H r : ℝ)
    (hl : 0 < l) (hc : 0 ≤ 1-l*e) (hH : 0 < H) (hT : 0 < l*M+T)
    (hr : M*H ≤ r+l) (hrH : H = 1+r*e) (ht : T*H = r*(r+l)) :
    negF M l e T ≤ l*r := by
  have h1 : T - l*r = (1-l*e)*r^2/H := by
    apply (eq_div_iff hH.ne').mpr
    linear_combination ht - l*r*hrH
  have h2 : T^2*H^2 - (l*M+T)*r^2*H = r^2*l*(r+l-M*H) := by
    linear_combination (T*H+r*(r+l)-r^2)*ht
  have h3 : r^2/H ≤ T^2/(l*M+T) := by
    rw [div_le_div_iff₀ hH hT]
    apply le_of_mul_le_mul_right _ hH
    linarith only [h2, mul_nonneg (mul_nonneg (sq_nonneg r) hl.le)
      (sub_nonneg.mpr hr)]
  have h4 : T - negF M l e T = (1-l*e)*(T^2/(l*M+T)) := by
    unfold negF
    field_simp
    ring
  rw [mul_div_assoc] at h1
  linarith only [h1,h4,mul_le_mul_of_nonneg_left h3 hc]

theorem negF_product (M n g k l e r X H D : ℝ)
    (hM : 0 < M) (hnM : n ≤ M) (hg : 0 ≤ g) (hgM : g < M)
    (hk : k ≤ M+n) (he : 0 < e) (hem : M*e < 1) (hke : 1 ≤ k*e)
    (hl : l = M+n-M*n*e) (hlp : 0 < l) (hD : D = M*n+g*k)
    (hr : -n < r) (hH : H=1+r*e) (hHp : 0 < H)
    (hx : -(M*n)<X) (hxp : 0<l*M+X) :
    D*H*X+g*(1-k*e)*r*X ≤ negF M l e X*(H*X+H*D+g*(1-k*e)*r) := by
  have hpn : M^2*(1-n*e) - (1-M*e)*g*(k-n) ≥ 0 := by
    have hbound : g*(k-n) ≤ M^2 := by
      calc
        _ ≤ g*M := mul_le_mul_of_nonneg_left (by linarith only [hk]) hg
        _ ≤ M^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hgM.le hM.le
    have hpn1 := mul_le_mul_of_nonneg_left hbound (sub_pos.mpr hem).le
    have hpn2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnM he.le)
      (sq_nonneg M)
    linarith only [hpn1,hpn2]
  have hpos : 0 ≤ H*(l*M+l*e*X)-(1-l*e)*(H*D+g*(1-k*e)*r) := by
    have hid : H*(l*M+l*e*X)-(1-l*e)*(H*D+g*(1-k*e)*r) =
        H*(M^2*(1-n*e) - (1-M*e)*g*(k-n)) + H*l*e*(M*n+X) +
          (1-M*e)*g*(r+n)*(k*e-1) := by
      rw [hH,hD,hl]
      ring
    rw [hid]
    have ht : 0 < M*n+X := by linarith only [hx]
    have hs : 0 ≤ k*e-1 := sub_nonneg.mpr hke
    have hv : 0 < r+n := by linarith only [hr]
    have hu := sub_pos.mpr hem
    positivity
  apply sub_nonneg.mp
  rw [show negF M l e X*(H*X+H*D+g*(1-k*e)*r) - (D*H*X+g*(1-k*e)*r*X) =
     X^2*(H*(l*M+l*e*X)-(1-l*e)*(H*D+g*(1-k*e)*r))/(l*M+X) by
       unfold negF
       field_simp
       ring]
  exact div_nonneg (mul_nonneg (sq_nonneg _) hpos) hxp.le

theorem neg_main (M n g m k e l D r H T X : ℝ)
    (hn : 0<n) (hnM : n≤M) (hg : 0≤g) (hgm : g<m) (hgM : g<M)
    (hk : k≤M+n) (he : 0<e) (hem : M*e<1) (hke : 1≤k*e)
    (hl : l=M+n-M*n*e) (hD : D=M*n+g*k)
    (hr : -n<r) (hH : H=1+r*e) (hT : T=r*(r+l)/H) (hx : -(M*n)<X) :
    negF M l e X ≤ l*r + negD M l e T*(X-T) ∧
    l*e*X^2 ≤ negF M l e X*X ∧
    D*H*X+g*(1-k*e)*r*X ≤ negF M l e X*(H*X+H*D+g*(1-k*e)*r) ∧
    g*(k*e-1)<m*l*e ∧ 0 < l*M+T := by
  have hM := hn.trans_le hnM
  have hne : n*e<1 := (mul_le_mul_of_nonneg_right hnM he.le).trans_lt hem
  have hln : n<l := by linarith only [hl, mul_pos hn (sub_pos.mpr hem),hnM]
  have hlp := hn.trans hln
  have hc : 0 ≤ 1-l*e := by
    rw [hl]
    nlinarith only [mul_pos (sub_pos.mpr hem) (sub_pos.mpr hne)]
  have hHp : 0 < H := by
    linarith only [hH,hne,mul_pos (show 0 < r+n by linarith only [hr]) he]
  have hxp : 0<l*M+X := by linarith only [hx,mul_lt_mul_of_pos_right hln hM]
  have htp : 0<l*M+T := by
    have hp : 0 < (r+M)*(r+n) :=
      mul_pos (by linarith only [hr,hnM]) (by linarith only [hr])
    have ht := (eq_div_iff hHp.ne').mp hT
    have hp' : 0 < T+M*n := by
      apply pos_of_mul_pos_left _ hHp.le
      rw [add_mul,ht,hH,hl]
      linarith only [hp]
    linarith only [hp',mul_lt_mul_of_pos_right hln hM]
  refine ⟨?_, ?_, negF_product M n g k l e r X H D hM hnM hg hgM hk he hem hke
    hl hlp hD hr hH hHp hx hxp, ?_, htp⟩
  · apply (negF_tangent M l e X T hc hxp htp).trans
    apply add_le_add_left
    apply negF_T M l e T H r hlp hc hHp htp _ hH ((eq_div_iff hHp.ne').mp hT)
    rw [hH,hl]
    linarith only [mul_pos (show 0 < r+n by linarith only [hr]) (sub_pos.mpr hem)]
  · apply sub_nonneg.mp
    rw [show negF M l e X*X-l*e*X^2 = (1-l*e)*(l*M)*X^2/(l*M+X) by
      unfold negF
      ring]
    positivity
  · have h1 : k*e-1 ≤ l*e := by
      linarith only [hem,mul_le_mul_of_nonneg_right hk he.le,
        mul_lt_mul_of_pos_right hln he]
    exact (mul_le_mul_of_nonneg_left h1 hg).trans_lt (by
      rw [mul_assoc m]
      exact mul_lt_mul_of_pos_right hgm (mul_pos hlp he))

private theorem neg_discr (C D m F : ℝ)
    (hC : 0<C) (hD : 0<D) (hm : 0<m) (hf : 0<F)
    (hF : F = C-m) (hmc : m*C≤D) (hcd : 3*D≤C^2) :
    0 ≤ 12*(1+6*m/F)*D - (3*m+6*D/F)^2 := by
  have h1 : 0 ≤ 6*D/F-3*m := by
    rw [sub_nonneg,le_div_iff₀ hf]
    rw [hF]
    linarith only [sq_nonneg m,hmc,hD]
  have h2 : 6*D/F-3*m ≤ 6*D/C := by
    have hcf : 2*D ≤ C*F := by rw [hF]; linarith only [hmc,hcd]
    field_simp
    rw [hF] at *
    linarith only [mul_le_mul_of_nonneg_left hcf hm.le]
  have h3 : (6*D/C)^2 ≤ 12*D := by
    field_simp
    linarith only [hcd]
  have h4 := (pow_le_pow_left₀ h1 h2 2).trans h3
  rw [show 12*(1+6*m/F)*D - (3*m+6*D/F)^2 =
      12*D - (6*D/F-3*m)^2 by ring]
  exact sub_nonneg.mpr h4

private theorem neg_psd (A B D Y z : ℝ) (ha : 0<A) (hd : 0 ≤ 12*A*D-B^2) :
    0 ≤ A*Y^2+B*Y*z+3*D*z^2 := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*A by positivity)
  rw [show 4*A*(A*Y^2+B*Y*z+3*D*z^2) =
    (2*A*Y+B*z)^2 + (12*A*D-B^2)*z^2 by ring]
  positivity

theorem neg_filter (C D m X v z : ℝ) (hC : 0<C) (hD : 0<D) (hm : 0<m)
    (hmc : m*C≤D) (hcd : 3*D≤C^2) :
    0<C-m ∧ 0 ≤ negP C m (X+v) z ∧ negPD C D m (X+v) z v + 2*v^2 ≤ X^2-X*v := by
  have hf : 0 < C-m := by
    apply pos_of_mul_pos_left _ hC.le
    linarith only [hmc,hcd,hD]
  refine ⟨hf, ?_, ?_⟩
  · rw [show negP C m (X+v) z = 3/(2*(C-m))*((X+v)^2+(X+v+(C-m)*z)^2) by
      unfold negP
      field_simp
      ring]
    positivity
  · apply sub_nonneg.mp
    rw [show X^2-X*v-(negPD C D m (X+v) z v + 2*v^2) =
        (1+6*m/(C-m))*(X+v)^2 + (3*m+6*D/(C-m))*(X+v)*z + 3*D*z^2 by
      unfold negPD
      field_simp
      ring]
    exact neg_psd _ _ _ _ _ (by positivity)
      (neg_discr C D m (C-m) hC hD hm hf rfl hmc hcd)

private theorem neg_hcd (p : Model) : 3*p.D ≤ p.C^2 := by
    unfold Model.C Model.D
    linarith only [sq_nonneg (p.M-p.n),sq_nonneg (p.M-p.g),sq_nonneg (p.n-p.g),
      mul_le_mul_of_nonneg_left p.hkM p.hg]

theorem neg_estimate (p : Model) (X v Z r H T : ℝ)
    (hem : p.M*p.e<1) (hke : 1≤p.k*p.e) (hmc : p.m*p.C≤p.D)
    (hr : -p.n<r) (hH : H=1+r*p.e) (hT : T=r*(r+p.l)/H)
    (hx : -(p.M*p.n)<X) (hz : 0<Z) (hv : v = r*Z) :
    0 < p.m*p.l*p.e+p.J ∧
    negF p.M p.l p.e X * p.dx X v Z +
      p.D*(p.dv X v Z+p.l*v) - p.D*p.L*(p.l*r+negD p.M p.l p.e T*(X-T)) -
      p.J*negPD p.C p.D p.m (X+v) (Z-p.L) v ≤ -(p.m*p.l*p.e+p.J)*X^2 := by
  have he : 0 < p.e := p.he.lt_of_ne (by intro h; rw [← h] at hke; linarith)
  have hgM : p.g < p.M := by
    have h1 := (mul_lt_mul_of_pos_right p.hgm p.hC).trans_le hmc
    unfold Model.C Model.D at h1
    have h2 : p.g^2 < p.M^2 := by
      linarith only [h1,mul_le_mul_of_nonneg_left p.hkM p.hg,
        mul_le_mul_of_nonneg_left p.hnM p.hM.le]
    by_contra! hh
    linarith only [h2,pow_le_pow_left₀ p.hM.le hh 2]
  have hcd := neg_hcd p
  have ⟨h1,h2,h3,h4,_⟩ := neg_main p.M p.n p.g p.m p.k p.e p.l p.D r H T X
    p.hn p.hnM p.hg p.hgm hgM p.hkM he hem hke rfl rfl hr hH hT hx
  have ⟨_,_,h5⟩ := neg_filter p.C p.D p.m X v (Z-p.L) p.hC p.hD p.hm hmc hcd
  have hdx : p.dx X v Z = p.D*p.L-p.m*X-Z*(H*X+H*p.D+p.J*r) := by
    unfold Model.dx Model.dv Model.l Model.C Model.D Model.J
    rw [hv,hH]
    ring
  have hdv : p.dv X v Z+p.l*v = Z*H*X := by
    unfold Model.dv
    rw [hv,hH]
    ring
  rw [hdx,hdv]
  have hj : 0 ≤ -p.J := by
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos p.hg (sub_nonpos.mpr hke))
  change p.D*H*X+p.J*r*X ≤ negF p.M p.l p.e X*(H*X+H*p.D+p.J*r) at h3
  constructor
  · unfold Model.J; linarith only [h4]
  · have hup := mul_le_mul_of_nonneg_left h5 hj
    have hzr : Z*(p.J*r*X) = p.J*v*X := by rw [hv]; ring
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_pos p.hD p.hL).le,
      mul_le_mul_of_nonneg_left h2 p.hm.le, mul_le_mul_of_nonneg_left h3 hz.le,
      hzr,hup,mul_nonneg hj (sq_nonneg v)]

namespace Negative


def H (p : Model) (r : ℝ) : ℝ := 1+r*p.e
def T (p : Model) (r : ℝ) : ℝ := r*(r+p.l)/H p r

theorem H_pos {p : Model} {r : ℝ} (he : p.M*p.e < 1) (hr : -p.n ≤ r) : 0 < H p r := by
  unfold H
  linarith only [mul_le_mul_of_nonneg_right hr p.he,p.strict_e he]

theorem T_pos {p : Model} {r : ℝ} (he : p.M*p.e < 1) (hr : -p.n ≤ r) : 0 < p.l*p.M+T p r := by
  have h := H_pos he hr
  have h1 : 0 ≤ T p r+p.M*p.n := by
    apply nonneg_of_mul_nonneg_left _ h
    unfold T
    rw [add_mul,div_mul_cancel₀ _ h.ne']
    unfold Model.l H
    linarith only [mul_nonneg (show 0 ≤ r+p.M by linarith only [hr,p.hnM])
      (show 0 ≤ r+p.n by linarith only [hr])]
  linarith only [h1,mul_lt_mul_of_pos_right (p.strict_l he) p.hM]

def Gd (p : Model) (r : ℝ) : ℝ := negD p.M p.l p.e (T p r)/H p r

theorem contG (p : Model) (he : p.M*p.e < 1) : ContinuousOn (Gd p) (Ici (-p.n)) := by
  intro r hr
  apply ContinuousAt.continuousWithinAt
  have h1 := (H_pos he (mem_Ici.mp hr)).ne'
  have h2 := (T_pos he (mem_Ici.mp hr)).ne'
  have hH : ContinuousAt (H p) r := by unfold H; fun_prop
  have hT : ContinuousAt (T p) r := ContinuousAt.div (by fun_prop) hH h1
  unfold Gd negD
  exact ContinuousAt.div (ContinuousAt.add continuousAt_const
    (ContinuousAt.div continuousAt_const (by fun_prop) (pow_ne_zero 2 h2))) hH h1

theorem contF (p : Model) (he : p.M*p.e < 1) : ContinuousOn (negF p.M p.l p.e) (Ici (-(p.M*p.n))) := by
  intro x hx
  have h : 0 < p.l*p.M+x := by
    linarith only [mem_Ici.mp hx,mul_lt_mul_of_pos_right (p.strict_l he) p.hM]
  apply ContinuousAt.continuousWithinAt
  unfold negF
  fun_prop (disch := exact h.ne')

def energy {p : Model} (w : Path p) (A G : ℝ → ℝ) (t : ℝ) : ℝ :=
  A (w.X t) + p.D*(w.v t+p.l*w.Z t) -
    p.D*p.L*(p.l*Real.log (w.Z t) + G (w.v t/w.Z t)) -
    p.J*negP p.C p.m (w.X t+w.v t) (w.Z t-p.L)

theorem derivP {p : Model} (w : Path p) {t : ℝ}
    (hx : HasDerivAt w.X (p.dx (w.X t) (w.v t) (w.Z t)) t)
    (hv : HasDerivAt w.v (p.dv (w.X t) (w.v t) (w.Z t)) t)
    (hz : HasDerivAt w.Z (w.v t) t) :
    HasDerivAt (fun s => negP p.C p.m (w.X s+w.v s) (w.Z s-p.L))
      (negPD p.C p.D p.m (w.X t+w.v t) (w.Z t-p.L) (w.v t)) t := by
  have hy := hx.add hv
  have hq := hz.sub_const p.L
  have h1 := ((hy.pow 2).const_mul 3).div_const (p.C-p.m)
  have h2 := (hy.const_mul 3).mul hq
  have h3 := ((hq.pow 2).const_mul (3*(p.C-p.m))).div_const 2
  convert (h1.add h2).add h3 using 1 <;> try rfl
  simp only [Pi.add_apply,Nat.cast_ofNat,show 2-1=(1 : ℕ) by decide,pow_one]
  unfold negPD Model.dx
  ring

theorem derivG {p : Model} (w : Path p) {G : ℝ → ℝ} {t : ℝ}
    (hv : HasDerivAt w.v (p.dv (w.X t) (w.v t) (w.Z t)) t)
    (hz : HasDerivAt w.Z (w.v t) t) (hZ : 0 < w.Z t)
    (hr : -p.n < w.v t/w.Z t)
    (hG : HasDerivAt G (Gd p (w.v t/w.Z t)) (w.v t/w.Z t)) :
    HasDerivAt (fun s => G (w.v s/w.Z s))
      (negD p.M p.l p.e (T p (w.v t/w.Z t)) * (w.X t-T p (w.v t/w.Z t))) t := by
  have hd : HasDerivAt (fun s => w.v s/w.Z s)
      (H p (w.v t/w.Z t)*(w.X t-T p (w.v t/w.Z t))) t := by
    convert hv.div hz hZ.ne' using 1 <;> try rfl
    unfold T
    rw [mul_sub,mul_div_cancel₀ _ (show 0 < H p (w.v t/w.Z t) from p.growth_pos hr).ne']
    unfold H Model.dv
    field_simp
    ring
  convert hG.comp t hd using 1 <;> try rfl
  unfold Gd
  rw [← mul_assoc,div_mul_cancel₀ _ (show 0 < H p (w.v t/w.Z t) from p.growth_pos hr).ne']

theorem dissipation {p : Model} (w : Path p) {A G : ℝ → ℝ} {t : ℝ}
    (he : p.M*p.e < 1) (hk : 1 ≤ p.k*p.e) (hmc : p.m*p.C < p.D)
    (hx : HasDerivAt w.X (p.dx (w.X t) (w.v t) (w.Z t)) t)
    (hv : HasDerivAt w.v (p.dv (w.X t) (w.v t) (w.Z t)) t)
    (hz : HasDerivAt w.Z (w.v t) t)
    (hX : -(p.M*p.n) < w.X t) (hZ : 0 < w.Z t) (hr : -p.n < w.v t/w.Z t)
    (hA : HasDerivAt A (negF p.M p.l p.e (w.X t)) (w.X t))
    (hG : HasDerivAt G (Gd p (w.v t/w.Z t)) (w.v t/w.Z t)) :
    0 < p.m*p.l*p.e+p.J ∧
    ∃ d, HasDerivAt (energy w A G) d t ∧ d ≤ -((p.m*p.l*p.e+p.J) * (w.X t)^2) := by
  have h1 := hA.comp t hx
  have h2 := (hv.add (hz.const_mul p.l)).const_mul p.D
  have h3 := (((hz.log hZ.ne').const_mul p.l).add
    (derivG w hv hz hZ hr hG)).const_mul (p.D*p.L)
  have h4 := (derivP w hx hv hz).const_mul p.J
  have ⟨hpos,hbound⟩ := neg_estimate p (w.X t) (w.v t) (w.Z t) (w.v t/w.Z t)
    (H p (w.v t/w.Z t)) (T p (w.v t/w.Z t)) he hk hmc.le hr rfl rfl hX hZ
      (div_mul_cancel₀ _ hZ.ne').symm
  rw [neg_mul] at hbound
  exact ⟨hpos,_,((h1.add h2).sub h3).sub h4,hbound⟩

theorem lower {p : Model} (w : Path p) {A G : ℝ → ℝ} {t U V W : ℝ} (hk : 1 ≤ p.k*p.e)
    (hmc : p.m*p.C < p.D) (hZ : 0 < w.Z t) (hr : -p.n < w.v t/w.Z t)
    (ha : |A (w.X t)| ≤ U) (hg : |G (w.v t/w.Z t)| ≤ V) (hz : |w.Z t| ≤ W) :
    -U - p.D*p.L*(p.l*W+V) ≤ energy w A G t := by
  have h1 : -U ≤ A (w.X t) := (abs_le.mp ha).1
  have h2 : 0 ≤ p.D*(w.v t+p.l*w.Z t) := by
    apply mul_nonneg p.hD.le
    linarith only [(lt_div_iff₀ hZ).mp hr,mul_le_mul_of_nonneg_right p.hnl hZ.le]
  have h3 : Real.log (w.Z t) ≤ W := by
    linarith only [Real.log_le_sub_one_of_pos hZ,(abs_le.mp hz).2]
  have h4 := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h3 p.hl.le) (abs_le.mp hg).2) (mul_pos p.hD p.hL).le
  have hj : p.J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos p.hg (sub_nonpos.mpr hk)
  have ⟨_,hP,_⟩ := neg_filter p.C p.D p.m (w.X t) (w.v t) (w.Z t-p.L)
    p.hC p.hD p.hm hmc.le (neg_hcd p)
  exact (sub_le_sub (h1.trans (le_add_of_nonneg_right h2)) h4).trans
    (by unfold energy; linarith only [mul_nonpos_of_nonpos_of_nonneg hj hP])

end Negative

open Negative in
theorem negative_case (p : Model) (w : Path p)
    (he : p.M*p.e < 1) (hk : 1 ≤ p.k*p.e) (hmc : p.m*p.C < p.D)
    (hrr : ∃ a b : ℝ, -p.n < a ∧ a ≤ b ∧ ∀ᶠ t in atTop, w.v t / w.Z t ∈ Icc a b) :
    Tendsto w.X atTop (𝓝 0) := by
  obtain ⟨a,b,ha,hab,hr⟩ := hrr
  obtain ⟨B,hB⟩ := w.Xb
  obtain ⟨W,hW⟩ := w.Zb
  have hx : ∀ᶠ t in atTop, w.X t ∈ Icc (-(p.M*p.n)) B := by
    filter_upwards [w.Xpos,hB] with t hX hb
    exact ⟨hX.le,(abs_le.mp hb).2⟩
  obtain ⟨_,h1,h2⟩ := hx.exists
  obtain ⟨A,U,hA⟩ := bounded_primitive (negF p.M p.l p.e) _ B (h1.trans h2)
    ((contF p he).mono Icc_subset_Ici_self)
  obtain ⟨G,V,hG⟩ := bounded_primitive (Gd p) a b hab
    ((contG p he).mono (fun _ hx => ha.le.trans hx.1))
  have hb : ∀ᶠ t in atTop, -U - p.D*p.L*(p.l*W+V) ≤ energy w A G t := by
    filter_upwards [w.Zpos,hx,hr,hW] with t hZ ht ht' hw
    exact lower w hk hmc hZ (ha.trans_le ht'.1) (hA _ ht).2 (hG _ ht').2 hw
  have hd : ∀ᶠ t in atTop, 0 < p.m*p.l*p.e+p.J ∧
      ∃ d, HasDerivAt (energy w A G) d t ∧ d ≤ -((p.m*p.l*p.e+p.J) * (w.X t)^2) := by
    filter_upwards [w.hdX,w.hdv,w.hdZ,w.Xpos,w.Zpos,hx,hr] with t hX hv hz hX' hZ ht ht'
    exact dissipation w he hk hmc hX hv hz hX' hZ (ha.trans_le ht'.1)
      (hA _ ht).1 (hG _ ht').1
  obtain ⟨_,hpos,_⟩ := hd.exists
  exact w.bucX.barbalat_sq hpos hb (hd.mono (fun _ ht => ht.2))

end
end Bio.sairs_global_stability_conjecture

/-! ## Exhaustion of the parameters -/

open Filter Topology Set
namespace Bio.sairs_global_stability_conjecture

/-- All parameter cases, including the transition surfaces. -/
theorem complete_limit (p : Model) (w : Path p) (hrM : ∀ᶠ t in atTop, -p.M*w.Z t < w.v t)
    (hS : ∃ a : ℝ, -(p.M*p.n) < a ∧ ∀ᶠ t in atTop, a ≤ w.X t) :
    Tendsto w.X atTop (𝓝 0) ∧ Tendsto w.v atTop (𝓝 0) ∧ Tendsto w.Z atTop (𝓝 p.L) := by
  suffices hx : Tendsto w.X atTop (𝓝 0) from ⟨hx,w.converges_of_X hx⟩
  rcases le_or_gt 1 (p.M*p.e) with he|he
  · exact low_case p w he
  have hrr := growth_bounds p w he hrM hS
  have hr : ∀ᶠ t in atTop, -p.n < w.v t / w.Z t := by
    obtain ⟨a,b,ha,_,ht⟩ := hrr
    filter_upwards [ht] with t h using ha.trans_le h.1
  rcases le_or_gt p.D (p.m*p.C) with hmc|hmc
  · have hr' : ∀ᶠ t in atTop, -p.n*w.Z t < w.v t := by
      filter_upwards [hr,w.Zpos] with t h hz using (lt_div_iff₀ hz).mp h
    exact (w.converges_of_v (middle_case_v p w he hmc hr') hr').1
  rcases le_total (p.k*p.e) 1 with hk|hk
  · exact positive_case p w he hk hmc hrr (top_bound p w he hk hr)
  · exact negative_case p w he hk hmc hrr

end Bio.sairs_global_stability_conjecture

/-! ## The original four equations -/

namespace Bio.sairs_global_stability_conjecture

/-- Conjecture 15 for all the stated rates. -/
theorem proof : ∀ q : Rates, 1 < q.R0 →
      (∀ x y z u : ℝ, Rates.Interior x y z u →
        ∃ S A I R : ℝ → ℝ, S 0 = x ∧ A 0 = y ∧ I 0 = z ∧ R 0 = u ∧ q.Forward S A I R) ∧
      (∀ S A I R : ℝ → ℝ, q.Forward S A I R →
        ∀ t : ℝ, 0 ≤ t → Rates.Interior (S t) (A t) (I t) (R t)) ∧
      ∃ s a i r : ℝ,
      q.Endemic s a i r ∧
      (∀ x y z u : ℝ, q.Endemic x y z u → x = s ∧ y = a ∧ z = i ∧ u = r) ∧
      (0 < q.δA + q.δI + q.ν → 0 < r) ∧
      q.Stable s a i r ∧ q.Attracts s a i r := by
  intro q hR
  refine ⟨q.start,fun _ _ _ _ h => h.interior,?_⟩
  obtain ⟨p,b⟩ := build_model q hR
  obtain ⟨s,a,i,r,hs,ha,hi,hr,he,hu,hpos⟩ := b.equilibrium
  refine ⟨s,a,i,r,he,hu,hpos,?_,?_⟩
  · intro ε hε
    obtain ⟨δ,hδ,hclose⟩ := transfer_stable p q.P q.b q.c s a i r b.hP q.hb b.hc
      hs ha hi hr ε hε
    refine ⟨δ,hδ,?_⟩
    intro S A I R h hinit
    obtain ⟨w,hX,hv,hZ,cX,cv,cZ,hd,_,_⟩ := b.lift h
    exact hclose S A I R w (fun t ht => (h.interior t ht).2.2.2.2) hX hv hZ cX cv cZ hd hinit
  · intro S A I R h
    obtain ⟨w,hX,hv,hZ,_,_,_,_,hrM,hS⟩ := b.lift h
    obtain ⟨lX,lv,lZ⟩ := complete_limit p w hrM hS
    exact transfer_limit p q.P q.b q.c s a i r b.hP q.hb b.hc hs ha hi hr S A I R w
      (fun t ht => (h.interior t ht).2.2.2.2) hX hv hZ lX lv lZ

end Bio.sairs_global_stability_conjecture

#print axioms Bio.sairs_global_stability_conjecture.proof
