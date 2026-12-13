import Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Part L2 of the Wilhelm–Heinrich argument. The result assumes the variational
equations, the adjoint, the endpoint jets obtained by varying the period, and
the nonvanishing denominator. No uniqueness or stability conclusion is assumed.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Fold

abbrev Triple := ℝ × ℝ × ℝ
abbrev Jet := ℝ → Triple

/-- A jet consists of a value and its first two time derivatives.
The forcing is the image under D³ + D² + pD + pX. -/
def Solves (p : ℝ) (X F : ℝ → ℝ) (u : Jet) : Prop :=
  ∀ t, HasDerivAt (fun s => (u s).1) (u t).2.1 t ∧
    HasDerivAt (fun s => (u s).2.1) (u t).2.2 t ∧
    HasDerivAt (fun s => (u s).2.2)
      (F t - (u t).2.2 - p * (u t).2.1 - p * X t * (u t).1) t

/-- The adjoint triple has entries H, H' and C = H'' - H' + pH. -/
def Adjoint (p : ℝ) (X : ℝ → ℝ) (J : Jet) : Prop :=
  ∀ t, HasDerivAt (fun s => (J s).1) (J t).2.1 t ∧
    HasDerivAt (fun s => (J s).2.1)
      ((J t).2.2 + (J t).2.1 - p * (J t).1) t ∧
    HasDerivAt (fun s => (J s).2.2) (p * X t * (J t).1) t

def B (J u : Triple) : ℝ :=
  J.1 * u.2.2 + (J.1 - J.2.1) * u.2.1 + J.2.2 * u.1

/-- The time derivative jet for a homogeneous solution. -/
def shift (p x : ℝ) (u : Triple) : Triple :=
  (u.2.1, u.2.2, 0 - u.2.2 - p*u.2.1 - p*x*u.1)

def Q (p x : ℝ) (J v : Triple) : ℝ := -B J (shift p x v)
def A (p q : ℝ) (J : Triple) : ℝ := J.2.2 - p*J.1 - q*J.2.1
def W (v h : Triple) : ℝ := v.1*h.2.1 - v.2.1*h.1

variable {p : ℝ} {X F : ℝ → ℝ} {J v h : Jet}

theorem concomitant_deriv (hJ : Adjoint p X J) (hu : Solves p X F h) (t : ℝ) :
    HasDerivAt (fun s => B (J s) (h s)) ((J t).1 * F t) t := by
  obtain ⟨dH, dH', dC⟩ := hJ t
  obtain ⟨du, du', du''⟩ := hu t
  apply (((dH.mul du'').add ((dH.sub dH').mul du')).add (dC.mul du)).congr_deriv
  simp only [Pi.sub_apply]
  ring

theorem shift_solves (hX : ∀ t, HasDerivAt X (X t * (v t).1) t)
    (hu : Solves p X 0 h) :
    Solves p X (fun t => -p * X t * (v t).1 * (h t).1)
      (fun t => shift p (X t) (h t)) := by
  intro t
  obtain ⟨du, du', du''⟩ := hu t
  refine ⟨du', du'', ?_⟩
  apply ((((du''.const_sub 0).sub (du'.const_mul p)).sub
    (((hX t).const_mul p).mul du))).congr_deriv
  simp only [shift, Pi.zero_apply]
  ring

/-- Algebraic elimination of the nonperiodic variation in L2. -/
theorem square_coordinate {x q U : ℝ} {j r s : Triple}
    (hr : r.2.2 = q*r.2.1 - U*r.1) (hs : s.2.2 = q*s.2.1 - U*s.1)
    (hQ : Q p x j r ≠ 0) :
    W r s * A p q j / Q p x j r =
      s.1 + B j (shift p x s) / Q p x j r * r.1 := by
  field_simp
  unfold Q B shift W A
  simp only [hr, hs]
  ring

/-- Differential square completion, including the varying denominator. -/
theorem square_deriv {L D : ℝ → ℝ} {t c x y : ℝ}
    (hL : HasDerivAt L (-c*x*y) t) (hD : HasDerivAt D (c*x^2) t) (hd : D t ≠ 0) :
    HasDerivAt (fun s => L s * L s / D s)
      (-c*((y + L t / D t * x)^2 - y^2)) t := by
  apply ((hL.mul hL).div hD hd).congr_deriv
  simp only [Pi.mul_apply]
  field_simp
  ring

private theorem B_step (j u v : Triple) (r : ℝ) :
    B j (u - r • v) = B j u - r * B j v := by
  simp only [B, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem B_plus (j u v : Triple) (r : ℝ) :
    B j (u + r • v) = B j u + r * B j v := by
  simp only [B, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Endpoint cancellation uses the first and second period derivatives r and s. -/
theorem endpoint_cancel {j v a u₀ u₁ k₀ k₁ : Triple} {r s : ℝ}
    (hv : B j v = 0) (hd : -B j a ≠ 0)
    (hu : u₁ = u₀ - r • a)
    (hk : k₁ = k₀ - s • v - (2*r) • u₀ + (r^2) • a) :
    B j k₁ + B j u₁ * B j u₁ / (-B j a) =
      B j k₀ + B j u₀ * B j u₀ / (-B j a) := by
  rw [hk, hu, B_plus, B_step, B_step, B_step, hv]
  have hn := neg_ne_zero.mp hd
  field_simp
  ring

private theorem integrate {H Z C : ℝ → ℝ} {mII T : ℝ} (hp : p ≠ 0)
    (hX : Continuous X) (hH : Continuous H) (hZ : Continuous Z)
    (dC : ∀ t, HasDerivAt C (p * (H t * mII - X t * H t * Z t ^ 2)) t)
    (hC : C T = C 0) :
    (∫ t in (0:ℝ)..T, H t) * mII = ∫ t in (0:ℝ)..T, X t * H t * Z t ^ 2 := by
  have hl : Continuous (fun t => H t * mII) := hH.mul continuous_const
  have hr : Continuous (fun t => X t * H t * Z t ^ 2) := (hX.mul hH).mul (hZ.pow 2)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := T) (f := C)
    (f' := fun t => p * (H t * mII - X t * H t * Z t ^ 2))
    (fun t _ => dC t) ((continuous_const.mul (hl.sub hr)).intervalIntegrable 0 T)
  rw [hC, sub_self, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hl.intervalIntegrable 0 T) (hr.intervalIntegrable 0 T),
    intervalIntegral.integral_mul_const] at hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hp)

/-- Formula L1. Here v is the tangent, h the first action variation, k the
second action variation. The last two input equations are the endpoint jets
for h' and k, with period derivatives TI and TII. -/
theorem second_gain_identity {q U : ℝ → ℝ} {k : Jet} {mII TI TII T : ℝ}
    (hp : 0 < p) (hX : ∀ t, HasDerivAt X (X t * (v t).1) t)
    (hJ : Adjoint p X J) (hv : Solves p X 0 v) (hh : Solves p X 0 h)
    (hk : Solves p X (fun t => p*mII - p*X t*(h t).1^2) k)
    (hv2 : ∀ t, (v t).2.2 = q t * (v t).2.1 - U t * (v t).1)
    (hh2 : ∀ t, (h t).2.2 = q t * (h t).2.1 - U t * (h t).1)
    (hQ : ∀ t, 0 < Q p (X t) (J t) (v t))
    (hJper : J T = J 0) (hXper : X T = X 0) (hvper : v T = v 0)
    (hann : B (J 0) (v 0) = 0)
    (hhend : shift p (X T) (h T) =
      shift p (X 0) (h 0) - TI • shift p (X 0) (v 0))
    (hkend : k T = k 0 - TII • v 0 - (2*TI) • shift p (X 0) (h 0)
        + (TI^2) • shift p (X 0) (v 0)) :
    (∫ t in (0:ℝ)..T, (J t).1) * mII =
      ∫ t in (0:ℝ)..T, X t * (J t).1 *
        (W (v t) (h t) * A p (q t) (J t) / Q p (X t) (J t) (v t))^2 := by
  let L := fun t => B (J t) (shift p (X t) (h t))
  let D := fun t => Q p (X t) (J t) (v t)
  let Z := fun t => W (v t) (h t) * A p (q t) (J t) / D t
  let C := fun t => B (J t) (k t) + L t * L t / D t
  have hn : ∀ t, D t ≠ 0 := fun t => (hQ t).ne'
  have hz : ∀ t, Z t = (h t).1 + L t / D t * (v t).1 :=
    fun t => square_coordinate (hv2 t) (hh2 t) (hn t)
  have dL : ∀ t, HasDerivAt L (-(p*X t*(J t).1)*(v t).1*(h t).1) t := by
    intro t
    apply (concomitant_deriv hJ (shift_solves hX hh) t).congr_deriv
    ring
  have dD : ∀ t, HasDerivAt D (p*X t*(J t).1*(v t).1^2) t := by
    intro t
    apply (concomitant_deriv hJ (shift_solves hX hv) t).neg.congr_deriv
    ring
  have cZ : Continuous Z := by
    rw [funext hz]
    exact continuous_iff_continuousAt.mpr fun t =>
      (hh t).1.continuousAt.add (((dL t).continuousAt.div (dD t).continuousAt
        (hn t)).mul (hv t).1.continuousAt)
  refine integrate (C := C) (Z := Z) hp.ne'
    (continuous_iff_continuousAt.mpr fun t => (hX t).continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (hJ t).1.continuousAt) cZ ?_ ?_
  · intro t
    have dS := square_deriv (dL t) (dD t) (hn t)
    apply ((concomitant_deriv hJ hk t).add dS).congr_deriv
    rw [hz t]
    ring
  · dsimp only [C, L, D, Q]
    rw [hJper, hvper, hXper]
    rw [hXper] at hhend
    exact endpoint_cancel hann (hn 0) hhend hkend

#print axioms second_gain_identity

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Fold
