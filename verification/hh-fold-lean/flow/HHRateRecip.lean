import HHRateJets
import HHDyadicDot

/-!
## Reciprocal power series, one outward rounding per dot product

The list holds the coefficients in decreasing order, so each new
coefficient uses only previous entries and the fixed reciprocal of
the denominator at degree zero. A single strict sign test suffices.
-/
namespace HHQ.B
open HHRate HHFold
open scoped ContDiff

def recipRows (p : ℕ) (D : ℕ → B) : ℕ → List B
  | 0 => [(D 0).inv p]
  | k+1 =>
    let q := recipRows p D k
    let m := ((D 0).inv p).neg
    let d := dot p (k+1) (fun j => D (j+1)) (fun j => q[j]?.getD zero)
    m.mul d p :: q

def recip (p : ℕ) (D : ℕ → B) (n : ℕ) : B :=
  ((recipRows p D n)[0]?).getD zero

theorem recipRows_in {p : ℕ} {D : ℕ → B} {d q : ℕ → ℝ}
    (hD : (D 0).hi < 0 ∨ 0 < (D 0).lo)
    (h0 : q 0 = (d 0)⁻¹)
    (hs : ∀ k, q (k+1) = -q 0 * ∑ j ∈ Finset.range (k+1), d (j+1) * q (k-j))
    (n : ℕ) (h : ∀ i ≤ n, (D i).In p (d i)) (j : ℕ) (hj : j ≤ n) :
    ((recipRows p D n)[j]?.getD zero).In p (q (n-j)) := by
  have qa : ((D 0).inv p).In p (q 0) := h0.symm ▸ (h 0 (Nat.zero_le _)).inv hD
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j; exact qa
  | succ k ih =>
    have old := ih (fun i hi => h i (by omega))
    cases j with
    | zero =>
      rw [Nat.sub_zero, hs]
      exact qa.neg.mul (dot_in (x:=fun i => d (i+1)) (y:=fun i => q (k-i))
        (f:=fun i => D (i+1)) (g:=fun i => (recipRows p D k)[i]?.getD zero)
        (fun i hi => h _ (by omega)) (fun i hi => old i (by omega)))
    | succ j =>
      rw [Nat.succ_sub_succ_eq_sub,recipRows]
      simp only [List.getElem?_cons_succ]
      exact old j (by omega)

theorem recip_in {p : ℕ} {D : ℕ → B} {d q : ℕ → ℝ}
    (hD : (D 0).hi < 0 ∨ 0 < (D 0).lo)
    (h0 : q 0 = (d 0)⁻¹)
    (hs : ∀ k, q (k+1) = -q 0 * ∑ j ∈ Finset.range (k+1), d (j+1) * q (k-j))
    (n : ℕ) (h : ∀ i ≤ n, (D i).In p (d i)) : (recip p D n).In p (q n) :=
  recipRows_in hD h0 hs n h 0 (Nat.zero_le n)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → E} {f g : E → ℝ}

theorem recip_jet_in (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (eq : ∀ z, f z * g z = 1) {p : ℕ} {D : ℕ → B}
    (hD : (D 0).hi < 0 ∨ 0 < (D 0).lo) (n : ℕ) (x : E)
    (h : ∀ i ≤ n, (D i).In p (jet G f i x)) :
    (recip p D n).In p (jet G g n x) := by
  apply recip_in (d:=fun i => jet G f i x) (q:=fun i => jet G g i x) hD _ _
    n h
  · exact eq_inv_of_mul_eq_one_right (eq x)
  · exact fun k => jet_recip hG hf hg eq k x

theorem recip_psi_in (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f)
    {p : ℕ} {D : ℕ → B} (hD : (D 0).hi < 0 ∨ 0 < (D 0).lo) (n : ℕ) (x : E)
    (h : ∀ i ≤ n, (D i).In p (jet G (ecoef 0 ∘ f) i x)) :
    (recip p D n).In p (jet G (psi ∘ f) n x) :=
  recip_jet_in hG ((smooth_ecoef 0).comp hf) (smooth_psi.comp hf)
    (fun z => reciprocal (f z)) hD n x h

#print axioms recip_psi_in
end HHQ.B
