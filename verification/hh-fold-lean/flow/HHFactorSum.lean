import HHFactorPower

/-! Truncating a scalar formal series and its first two derivatives. -/
noncomputable section
namespace HHAlg.Series
open PowerSeries

def poly (r : ℕ → ℝ) (z : R) (n : ℕ) := ∑ i ∈ Finset.range n, C (r i) * z^i

theorem first (r : ℕ → ℝ) (z : R) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), C (r i) * d1 z i) = poly (dr r) z n := by
  rw [Finset.sum_range_succ']
  simp only [d1,mul_zero,add_zero,poly,dr,map_mul,map_add,map_one,map_natCast]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem second (r : ℕ → ℝ) (z : R) (n : ℕ) :
    (∑ i ∈ Finset.range (n+2), C (r i) * d2 z i) = poly (dr (dr r)) z n := by
  rw [←first,Finset.sum_range_succ']
  simp only [d2,mul_zero,add_zero,dr,map_mul,map_add,map_one,map_natCast]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem vanish {z : ℕ → ℝ} (h : z 0 = 0) {i k : ℕ} (hk : k < i) :
    spw z i k = 0 := by
  induction i generalizing k with
  | zero => omega
  | succ i ih =>
    rw [spw,HHRate.prod]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hz : j = 0
    · rw [hz,h,zero_mul]
    · rw [ih (k:=k-j) (by omega),mul_zero]

theorem read_poly (r : ℕ → ℝ) {z : ℕ → ℝ} (h : z 0 = 0) {k n : ℕ} (hk : k < n) :
    coeff k (poly r (mk z) n) = sev r z k := by
  simp only [poly,map_sum,coeff_C_mul,scalar_power,sev]
  symm
  apply Finset.sum_subset (Finset.range_mono hk)
  intro i _ hi
  rw [Finset.mem_range] at hi
  rw [vanish h (by omega : k < i), mul_zero]

theorem read_prod {a : R} {f : ℕ → ℝ} {n : ℕ} (b : ℕ → ℝ)
    (h : ∀ k < n, coeff k a = f k) {k : ℕ} (hk : k < n) :
    coeff k (a * mk b) = HHRate.prod f b k := by
  rw [prod,HHRate.prod]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [coeff_mk, h i (by rw [Finset.mem_range] at hi; omega)]

def unpack (a : Four R) (i : ℕ) : W :=
  ((coeff i a.1.1, coeff i a.1.2), (coeff i a.2.1, coeff i a.2.2))

def evalPoly (r : ℕ → ℝ) (u : ℕ → W) (n : ℕ) : Four R :=
  ∑ i ∈ Finset.range n, (C (r i) : R) • analytic (pack u) i

theorem unpack_eval (r : ℕ → ℝ) (u : ℕ → W) (k : ℕ) :
    evaluate r u k = unpack (evalPoly r (delta u) (k+3)) k := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  all_goals simp only [evaluate,unpack,evalPoly,←pack_pow,Prod.fst_sum,Prod.snd_sum,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_sum,coeff_C_mul]
  all_goals simp only [pack,coeff_mk]

theorem expand (r : ℕ → ℝ) (u : ℕ → W) (k : ℕ) :
    evalPoly r u (k+3) =
    let x := pack u
    let f := poly r x.1.1 (k+3)
    let g := poly (dr r) x.1.1 (k+2)
    let h := poly (dr (dr r)) x.1.1 (k+1)
    ((f,g*x.1.2),(g*x.2.1,g*x.2.2+h*x.2.1*x.1.2)) := by
  dsimp only
  rw [←first r _ (k+2),←second r _ (k+1)]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  all_goals simp only [evalPoly,analytic,poly,Prod.fst_sum,Prod.snd_sum,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

end HHAlg.Series
