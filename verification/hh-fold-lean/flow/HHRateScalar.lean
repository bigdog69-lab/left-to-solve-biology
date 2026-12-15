import HHRateRecip

/-!
## Scalar Taylor coefficients

The autonomous field of constant speed one gives ordinary Taylor
coefficients. The same definition works for the unscaled voltage and
for the argument of the removable quotient.
-/
noncomputable section
namespace HHRate
open scoped ContDiff Nat
open HHFold HHQ

def rate (a : ℝ → ℝ) := jet (fun _ => 1) a

@[simp] theorem rate_zero (a : ℝ → ℝ) (u : ℝ) : rate a 0 u = a u := rfl

theorem smooth_rate {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (k : ℕ) :
    ContDiff ℝ ∞ (rate a k) := smooth_jet contDiff_const ha k

theorem rate_deriv {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (k : ℕ) (u : ℝ) :
    HasDerivAt (rate a k) (((k:ℝ)+1) * rate a (k+1) u) u := by
  have D := ((smooth_rate ha k).differentiable (by simp) u).hasFDerivAt.hasDerivAt
  apply D.congr_deriv
  exact jet_d (fun _ => 1) a k u

theorem rate_of_shift (a : ℕ → ℝ → ℝ)
    (d : ∀ i z, HasDerivAt (a i) (((i:ℝ)+1) * a (i+1) z) z)
    (k : ℕ) : rate (a 0) k = a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext z
    unfold rate at *
    rw [jet,ih]
    dsimp only
    rw [(d k z).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,one_smul,
      ← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem rate_ecoef (k : ℕ) : rate (ecoef 0) k = ecoef k :=
  rate_of_shift ecoef ecoef_deriv k

theorem rate_exp (k : ℕ) (z : ℝ) : rate Real.exp k z = Real.exp z / (k !:ℝ) := by
  let a : ℕ → ℝ → ℝ := fun j x => Real.exp x / (j !:ℝ)
  have d (i : ℕ) (x : ℝ) : HasDerivAt (a i) (((i:ℝ)+1)*a (i+1) x) x := by
    apply ((Real.hasDerivAt_exp x).div_const (i !:ℝ)).congr_deriv
    dsimp [a]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have h := rate_of_shift a d k
  rw [show a 0 = Real.exp by ext; simp [a]] at h
  exact congrFun h z

theorem rate_affine {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (v w : ℝ) (k : ℕ) (u : ℝ) :
    rate (fun x => a (v + w*x)) k u = w^k * rate a k (v+w*u) := by
  let b (j : ℕ) (x : ℝ) := w^j * rate a j (v+w*x)
  have d (i : ℕ) (x : ℝ) : HasDerivAt (b i) (((i:ℝ)+1)*b (i+1) x) x := by
    have h := ((rate_deriv ha i (v+w*x)).comp x
      (((hasDerivAt_id' x).const_mul w).const_add v)).const_mul (w^i)
    apply h.congr_deriv
    dsimp only [b]
    rw [pow_succ]
    ring
  have q := rate_of_shift b d k
  rw [show b 0 = fun x => a (v + w*x) by ext; simp [b]] at q
  exact congrFun q u

theorem rate_gate {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (c d : ℝ) (k : ℕ) (u : ℝ) :
    rate (fun x => a ((c-x)/d)) k u = (-1/d)^k * rate a k ((c-u)/d) := by
  have h (x : ℝ) : (c-x)/d = c/d + (-1/d)*x := by ring
  simp only [h]
  exact rate_affine ha (c/d) (-1/d) k u

theorem rate_scale {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (c : ℝ) (k : ℕ) (u : ℝ) :
    rate (fun x => c * a x) k u = c * rate a k u :=
  jet_scale contDiff_const ha c k u

theorem rate_add {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (k : ℕ) (u : ℝ) :
    rate (fun x => a x + b x) k u = rate a k u + rate b k u :=
  jet_add contDiff_const ha hb k u

theorem rate_psi_in {p : ℕ} {D : ℕ → B}
    (hD : (D 0).hi < 0 ∨ 0 < (D 0).lo) (n : ℕ) (z : ℝ)
    (h : ∀ i ≤ n, (D i).In p (ecoef i z)) :
    (B.recip p D n).In p (rate psi n z) := by
  apply B.recip_jet_in (f:=ecoef 0) contDiff_const (smooth_ecoef 0) smooth_psi
    reciprocal hD n z
  intro i hi
  rw [←rate, rate_ecoef]
  exact h i hi

theorem rate_inv_scaled_in {a b : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (e : ∀ z, a z * b z = 1)
    {p : ℕ} {D : ℕ → B} (hD : (D 0).hi < 0 ∨ 0 < (D 0).lo) (n : ℕ) (z w : ℝ)
    (h : ∀ i ≤ n, (D i).In p (w^i * rate a i z)) :
    (B.recip p D n).In p (w^n * rate b n z) := by
  let a' := fun t : ℝ => a (z+w*t)
  let b' := fun t : ℝ => b (z+w*t)
  have aa : ContDiff ℝ ∞ a' := ha.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => z+w*t))
  have bb : ContDiff ℝ ∞ b' := hb.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => z+w*t))
  have eq : rate b' n 0 = w^n * rate b n z := by simp [b',rate_affine hb]
  rw [← eq]
  apply B.recip_jet_in contDiff_const aa bb (fun x => e _) hD n 0
  intro i hi
  rw [← rate]
  simpa [a',rate_affine ha] using h i hi

#print axioms rate_inv_scaled_in
#print axioms rate_psi_in
end HHRate
