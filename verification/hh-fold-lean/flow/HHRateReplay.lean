import HHRateRecip

/-! An explicit table of reciprocal coefficients can be checked one row
at a time without evaluating earlier recurrences again. -/
namespace HHQ.B

def recTest (p : ℕ) (d q : ℕ → B) : ℕ → Bool
  | 0 => decide ((d 0).inv p = q 0)
  | k+1 => decide ((q 0).neg.mul (dot p (k+1) (fun i => d (i+1)) (fun i => q (k-i))) p = q (k+1))

theorem accum_congr {f g : ℕ → B} {n : ℕ} (h : ∀ i < n, f i = g i) :
    accum f n = accum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [accum, accum, ih (fun i hi => h i (by omega)),h n (by omega)]

theorem dot_congr {f g f' g' : ℕ → B} {p n : ℕ} (h : ∀ i < n, f i = f' i)
    (k : ∀ i < n, g i = g' i) : dot p n f g = dot p n f' g' := by
  unfold dot
  congr 1
  apply accum_congr
  intro i hi
  rw [h i hi,k i hi]

theorem recTest_rows {p n : ℕ} {d q : ℕ → B} (h : ∀ i ≤ n, recTest p d q i = true)
    (j : ℕ) (hj : j ≤ n) : (recipRows p d n)[j]?.getD zero = q (n-j) := by
  have h0 := h 0 (Nat.zero_le _)
  simp only [recTest,decide_eq_true_eq] at h0
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact h0
  | succ k ih =>
    have old := ih (fun i hi => h i (by omega))
    cases j with
    | zero =>
      have step := h (k+1) le_rfl
      simp only [recTest,decide_eq_true_eq] at step
      simp only [recipRows, List.getElem?_cons_zero,Option.getD_some,h0,Nat.sub_zero]
      refine Eq.trans ?_ step
      congr 1
      exact dot_congr (fun _ _ => rfl) (fun i hi => old i (by omega))
    | succ j =>
      simp only [recipRows,List.getElem?_cons_succ,Nat.succ_sub_succ_eq_sub]
      exact old j (by omega)

theorem recTest_eq {p n : ℕ} {d q : ℕ → B} (h : ∀ i ≤ n, recTest p d q i = true) :
    recip p d n = q n := recTest_rows h 0 (Nat.zero_le _)

#print axioms recTest_eq
end HHQ.B
