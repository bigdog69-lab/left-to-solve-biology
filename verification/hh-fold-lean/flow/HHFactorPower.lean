import HHFactor
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Exact products of the value and the variational power series

Keep the section current fixed in each time expansion. The two independent
first variations multiply into the mixed column, each squaring to zero.
The series are purely formal. No convergence result is used here.
-/
noncomputable section
namespace HHAlg.Series
open PowerSeries
abbrev R := PowerSeries ℝ

def pack (u : ℕ → W) : Four R :=
  ((mk fun i => (u i).1.1,mk fun i => (u i).1.2),
   (mk fun i => (u i).2.1,mk fun i => (u i).2.2))

def mult (x y : Four R) : Four R :=
  ((x.1.1*y.1.1, x.1.1*y.1.2+x.1.2*y.1.1),
   (x.1.1*y.2.1+x.2.1*y.1.1, x.1.1*y.2.2+x.1.2*y.2.1+x.2.1*y.1.2+x.2.2*y.1.1))

theorem prod (a b : R) (k : ℕ) :
    coeff k (a * b) = ∑ i ∈ Finset.range (k+1), coeff i a * coeff (k-i) b := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem pack_mul (u v : ℕ → W) : pack (conv u v) = mult (pack u) (pack v) := by
  refine Prod.ext (Prod.ext (PowerSeries.ext fun k => ?_) (PowerSeries.ext fun k => ?_))
    (Prod.ext (PowerSeries.ext fun k => ?_) (PowerSeries.ext fun k => ?_))
  all_goals simp only [mult, pack, coeff_mk, map_add, prod, conv, Prod.fst_sum, Prod.snd_sum,
    mul, Finset.sum_add_distrib]

def d1 (z : R) : ℕ → R
  | 0 => 0
  | i+1 => ((i:R)+1) * z^i

def d2 (z : R) : ℕ → R
  | 0 => 0
  | i+1 => ((i:R)+1) * d1 z i

theorem d1_succ (z : R) (i : ℕ) : d1 z (i+1) = z * d1 z i + z^i := by
  cases i <;> simp only [d1, Nat.cast_zero, Nat.cast_succ, pow_succ] <;> ring

theorem d2_succ (z : R) (i : ℕ) : d2 z (i+1) = z * d2 z i + 2 * d1 z i := by
  cases i with
  | zero => simp [d2,d1]
  | succ i =>
    simp only [d2,Nat.cast_succ,d1_succ]
    cases i <;> simp only [d1,Nat.cast_succ,Nat.cast_zero,pow_succ]
    all_goals ring

def analytic (x : Four R) (i : ℕ) : Four R :=
  let z := x.1.1
  ((z^i, d1 z i*x.1.2),(d1 z i*x.2.1, d1 z i*x.2.2 + d2 z i*x.2.1*x.1.2))

theorem step (x : Four R) (i : ℕ) :
    mult x (analytic x i) = analytic x (i+1) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  all_goals simp only [mult,analytic,d1_succ,d2_succ,pow_succ]
  all_goals ring

theorem pack_pow (u : ℕ → W) (i : ℕ) :
    pack (powers u i) = analytic (pack u) i := by
  induction i with
  | zero =>
    refine Prod.ext (Prod.ext (PowerSeries.ext fun k => ?_) (PowerSeries.ext fun k => ?_))
      (Prod.ext (PowerSeries.ext fun k => ?_) (PowerSeries.ext fun k => ?_))
    all_goals simp only [analytic, pack, d1, d2, zero_mul, zero_add, pow_zero, coeff_one, map_zero,
      coeff_mk,powers]
    all_goals split <;> rfl
  | succ i ih => rw [powers,pack_mul,ih,step]

theorem scalar_power (z : ℕ → ℝ) (i k : ℕ) :
    coeff k ((mk z)^i) = spw z i k := by
  induction i generalizing k with
  | zero => rw [pow_zero,coeff_one,spw]
  | succ i ih =>
    rw [pow_succ',prod,spw]
    simp only [coeff_mk, ih, HHRate.prod]

end HHAlg.Series
