import HHRateScalar

/-!
## finite Taylor substitution

At physical degree k the Taylor expansion of a scalar gate rate can
be truncated at any order N ≥ k. This equality is about Taylor
coefficients and needs no convergence hypothesis on the power series.
-/
noncomputable section
namespace HHRate
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → E} {f : E → ℝ} {a : ℝ → ℝ}

theorem rate_deriv_shift (ha : ContDiff ℝ ∞ a) (k : ℕ) (u : ℝ) :
    rate (deriv a) k u = ((k:ℝ)+1) * rate a (k+1) u := by
  have e : deriv a = rate a 1 := by
    funext z
    change deriv (rate a 0) z = _; simpa using (rate_deriv ha 0 z).deriv
  rw [e]
  exact jet_shift contDiff_const ha k u

private def pw (u : ℝ) (i : ℕ) (z : ℝ) := (z-u)^i

private theorem jet_pow_succ (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f)
    (u : ℝ) (i k : ℕ) (x : E) :
    ((k:ℝ)+1) * jet G (pw u (i+1) ∘ f) (k+1) x =
    ((i:ℝ)+1) * ∑ j ∈ Finset.range (k+1),
      jet G (pw u i ∘ f) j x * ((((k-j:ℕ):ℝ)+1) * jet G f (k-j+1) x) := by
  have hs (l : ℕ) : ContDiff ℝ ∞ (pw u l) := by unfold pw; fun_prop
  have hd (z : ℝ) : HasDerivAt (pw u (i+1)) (((i:ℝ)+1) * pw u i z) z := by
    apply (((hasDerivAt_id' z).sub_const u).pow (i+1)).congr_deriv
    simp [pw]
  rw [jet_comp hG hf (hs _) (contDiff_const.mul (hs _)) hd, ← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc ((i:ℝ)+1),← jet_scale hG ((hs _).comp hf)]
  rfl

private theorem comp_powers (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f)
    (ha : ContDiff ℝ ∞ a) (N k : ℕ) (hk : k ≤ N) (x : E) :
    jet G (a ∘ f) k x =
      ∑ i ∈ Finset.range (N+1), rate a i (f x) * jet G (pw (f x) i ∘ f) k x := by
  induction N generalizing a k with
  | zero =>
    have : k = 0 := by omega
    simp [this,pw]
  | succ N ih =>
    cases k with
    | zero =>
      rw [Finset.sum_range_succ']
      simp [pw]
    | succ k =>
      have hd := (contDiff_infty_iff_deriv.mp ha).2
      have d : ∀ z, HasDerivAt a (deriv a z) z :=
        fun z => ((contDiff_infty_iff_deriv.mp ha).1 z).hasDerivAt
      have p0 : pw (f x) 0 ∘ f = (fun _ => 1) := by ext; simp [pw]
      rw [Finset.sum_range_succ',p0,jet_constant,mul_zero,add_zero]
      apply mul_left_cancel₀ (show ((k:ℝ)+1) ≠ 0 by positivity)
      rw [jet_comp hG hf ha hd d, ← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul]
      let q (j : ℕ) := (((k-j:ℕ):ℝ)+1) * jet G f (k-j+1) x
      let v (j i : ℕ) := rate (deriv a) i (f x) * jet G (pw (f x) i ∘ f) j x * q j
      calc
        _ = ∑ j ∈ Finset.range (k+1), ∑ i ∈ Finset.range (N+1), v j i := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          rw [ih hd j (by omega), Finset.sum_mul]
        _ = _ := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [v, rate_deriv_shift ha, mul_assoc, ← Finset.mul_sum]
          rw [mul_left_comm ((k:ℝ)+1),jet_pow_succ hG hf]
          unfold q
          ring

theorem jet_comp_finite (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f)
    (ha : ContDiff ℝ ∞ a) (N k : ℕ) (hk : k ≤ N) (x : E) :
    jet G (a ∘ f) k x =
      ∑ i ∈ Finset.range (N+1), rate a i (f x) * jet G (fun y => (f y - f x)^i) k x :=
  comp_powers hG hf ha N k hk x

theorem jet_comp_scaled (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f)
    (ha : ContDiff ℝ ∞ a) (k : ℕ) (x : E) :
    jet G (a ∘ f) k x =
      ∑ i ∈ Finset.range (k+1), (16^i * rate a i (f x)) *
        jet G (fun y => ((f y - f x)/16)^i) k x := by
  rw [jet_comp_finite hG hf ha k k le_rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : (fun y => ((f y - f x)/16)^i) =
      (fun y => ((16:ℝ)^i)⁻¹ * (f y - f x)^i) := by
    funext y
    rw [div_pow,div_eq_inv_mul]
  rw [eq,jet_scale hG ((hf.sub contDiff_const).pow i)]
  field_simp

#print axioms HHRate.jet_comp_scaled
end HHRate
