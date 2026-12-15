import HHRateCompose

/-! Matching all derivatives through the Taylor cutoff. -/
noncomputable section
namespace HHRate
open scoped ContDiff

def poly (u : ℝ) (a : ℝ → ℝ) (N : ℕ) (z : ℝ) :=
  ∑ i ∈ Finset.range (N+1), (16^i * rate a i u) * ((1/16:ℝ) * (z-u))^i

theorem smooth_poly (u : ℝ) (a : ℝ → ℝ) (N : ℕ) : ContDiff ℝ ∞ (poly u a N) := by
  unfold poly
  fun_prop

theorem jet_fin_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E} (hG : ContDiff ℝ ∞ G)
    (a : ℕ → E → ℝ) (ha : ∀ i, ContDiff ℝ ∞ (a i)) (N k : ℕ) (x : E) :
    jet G (fun y => ∑ i ∈ Finset.range N, a i y) k x =
      ∑ i ∈ Finset.range N, jet G (a i) k x := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    cases k with
    | zero => rfl
    | succ k => exact jet_constant _ _ _ _
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    rw [jet_add hG (by fun_prop) (ha N), ih]

theorem rate_poly {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (u : ℝ) {N k : ℕ} (hk : k ≤ N) :
    rate (poly u a N) k u = rate a k u := by
  let b (i : ℕ) (z : ℝ) := rate a i u * (z-u)^i
  have he : poly u a N = fun z => ∑ i ∈ Finset.range (N+1), b i z := by
    funext z
    unfold poly
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold b
    rw [mul_pow, div_pow, one_pow]
    field_simp
  have ex := jet_comp_finite (G:=fun _ : ℝ => 1) contDiff_const
    (f:=fun y => y) contDiff_id ha N k hk u
  rw [he]
  unfold rate
  rw [jet_fin_sum contDiff_const b (by intro i; unfold b; fun_prop)]
  refine Eq.trans ?_ ex.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  exact jet_scale contDiff_const (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ => (z-u)^i))
    (rate a i u) k u

#print axioms HHRate.rate_poly
end HHRate
