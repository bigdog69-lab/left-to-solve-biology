import HHTrial
import HHRateNext

/-!
## Interval evaluation of the nonlinear gate substitutions

The powers of the voltage displacement have zero coefficients below their
order. For higher terms both formation of powers and gate-rate substitution
use the checked single-rounding scalar products.
-/
noncomputable section
namespace HHTrial
open HHQ HHFold
open HHRate (jet state)
open scoped ContDiff

def disp (x y : Phase) := (y.1 - x.1)/16

private theorem smooth_disp (x:Phase) : ContDiff ℝ ∞ (disp x) := by unfold disp;fun_prop

private theorem dpos {J : ℝ} {x : Phase} {k : ℕ} (hk : k ≠ 0) :
    jet (rhs J) (disp x) k x = (HHEnclose.coeff (rhs J) k x).1 / 16 := by
  let e := ContinuousLinearMap.fst ℝ ℝ Gates
  have f : disp x = fun y => (16:ℝ)⁻¹ * (e y - x.1) := by
    funext y
    change (y.1-x.1)/16=(16:ℝ)⁻¹*(y.1-x.1)
    rw [div_eq_inv_mul]
  rw [f,HHRate.jet_scale (smooth_at_current J) (e.contDiff.sub contDiff_const),
    HHRate.jet_sub (smooth_at_current J) e.contDiff contDiff_const,
    HHRate.jet_eq_coeff (smooth_at_current J) e]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [HHRate.jet_constant,sub_zero,← div_eq_inv_mul]
  rfl

private theorem vanish (J : ℝ) (x : Phase) (i k : ℕ) (h : k < i+1) :
    jet (rhs J) (fun y => disp x y ^ (i+1)) k x = 0 := by
  induction i generalizing k with
  | zero =>
    have r : k=0 := by omega
    simp [r,disp]
  | succ i ih =>
    simp only [pow_succ' (disp x _) (i+1)]
    rw [HHRate.jet_mul (smooth_at_current J) (smooth_disp x) ((smooth_disp x).pow (i+1))]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases e : j=0
    · simp [e,disp]
    · rw [ih (k-j) (by omega),mul_zero]

variable {J t : ℝ} {x : Phase} {p k : ℕ} {u : Series}

theorem delta_in (h : (u k).In p (state t J x k).1) :
    (delta u k).In p (t^k * jet (rhs J) (disp x) k x) := by
  by_cases q : k=0
  · simpa [delta,q,disp] using B.In.zero p
  · rw [delta,if_neg q,dpos q]
    have s := h.scale 1 (d:=16) (by decide)
    unfold state at s
    simp only [Prod.smul_fst,smul_eq_mul,Int.cast_one,mul_one,Int.cast_ofNat] at s
    rw [← mul_div_assoc]
    exact s

theorem powers_in (h : ∀ j ≤ k, (u j).In p (state t J x j).1) (i : ℕ) :
    (powers p u i k).In p (t^k * jet (rhs J) (fun y => disp x y ^ (i+1)) k x) := by
  induction i generalizing k with
  | zero => simpa [powers] using delta_in (h _ le_rfl)
  | succ i ih =>
    by_cases hk : k < i+2
    · simp only [powers,if_pos hk,vanish J x (i+1) k hk,mul_zero]
      exact B.In.zero p
    simp only [powers,if_neg hk]
    simp only [pow_succ' (disp x _) (i+1)]
    rw [HHRate.jet_mul (smooth_at_current J) (smooth_disp x) ((smooth_disp x).pow (i+1))]
    have b := B.conv_in (n:=k) (f:=delta u) (g:=powers p u i)
      (fun j hj => delta_in (h j hj))
      (fun j hj => ih (k:=j) (fun r hr => h r (hr.trans hj)))
    unfold prod
    convert b using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hp := pow_add t j (k-j)
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))] at hp
    rw [hp]
    ring

def RateBox (r : Series) (a : ℝ → ℝ) (p k : ℕ) (x : Phase) : Prop :=
  ∀ j ≤ k, (r j).In p (16^j * HHRate.rate a j x.1)

theorem rate_in {i : Fin 6} {r : Series}
    (h : ∀ j ≤ k, (u j).In p (state t J x j).1)
    (b : RateBox r (HHRate.rows i) p k x) :
    (rate p r u k).In p (HHRate.scaled i t J x k) := by
  unfold HHRate.scaled
  by_cases e : k=0
  · simpa [rate,e,HHRate.rate] using b 0 (by omega)
  rw [rate,if_neg e,HHRate.jet_comp_scaled (smooth_at_current J) contDiff_fst (HHRate.rows_smooth i)]
  rw [Finset.sum_range_succ']
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e
  simp only [pow_zero,HHRate.jet_constant,mul_zero,add_zero]
  have q := B.dot_in (n:=n+1) (f:=fun j => r (j+1)) (g:=fun j => powers p u j (n+1))
    (fun j hj => b (j+1) hj) (fun j _ => powers_in h j)
  convert q using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  unfold disp
  rw [mul_left_comm]

end HHTrial
