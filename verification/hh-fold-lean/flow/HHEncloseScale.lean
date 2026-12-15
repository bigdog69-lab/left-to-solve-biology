import HHEncloseScaleDefs
namespace HHQ.Pack
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

private theorem shift480 (n : ℕ) : n <<< 480 = base*n := by
  exact (Nat.shiftLeft_eq n 480).trans (Nat.mul_comm n base)

private theorem enc_digits (f : ℕ → ℕ) (n j : ℕ) :
    Rep (encode f j n) (fun i => f (j+i)) n := by
  induction n generalizing j with
  | zero => trivial
  | succ n ih =>
    refine ⟨encode f (j+1) n,?_,(ih (j+1)).congr ?_⟩
    · exact congrArg (f j + ·) (shift480 (encode f (j+1) n))
    · intro i _
      simp only [tail,show j+1+i=j+(i+1) by omega]

private theorem mask_digit (x : ℕ) (f : ℕ → ℕ) {k n : ℕ} (hk : k < n) :
    digit (x &&& parityMask n f) k = digit x k * (f k % 2) := by
  let a := fun i => if f i % 2 = 0 then 0 else base-1
  have sm (i : ℕ) (_ : i ≤ k) : a (0+i) < base := by
    unfold a base
    split <;> decide +kernel
  rw [digit_and,parityMask,(enc_digits a n 0).get hk sm,Nat.zero_add]
  rcases Nat.mod_two_eq_zero_or_one (f k) with h|h
  · simp [a,h]
  · have h' : digit x k < 2^480 := Nat.mod_lt _ (by unfold base; positivity)
    simp only [a,h,one_ne_zero,↓reduceIte,mul_one,base,Nat.and_two_pow_sub_one_of_lt_two_pow h']

theorem digit_varying {n m x k : ℕ} {f : ℕ → ℕ} (hk : k < n)
    (hf : ∀ i < n, f i < 2^m) (hs : ∀ i < n, digit x i * f i < base) :
    digit (varying n x f m) k = digit x k * f k := by
  induction m generalizing f k with
  | zero =>
    have s := hf k hk
    simp [varying,digit,show f k = 0 by simpa using s]
  | succ m ih =>
    have t (i : ℕ) (hi : i < n) : f i / 2 < 2^m := by
      rw [Nat.div_lt_iff_lt_mul (by decide),←pow_succ]
      exact hf i hi
    have h (i : ℕ) (hi : i < n) : digit x i * (f i / 2) < base :=
      (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans_lt (hs i hi)
    have e (i : ℕ) (hi : i < n) :
        digit (varying n x (fun i => f i/2) m * 2) i = digit x i * (f i / 2) * 2 := by
      rw [digit_mul_const,ih hi t h]
      intro j hj
      rw [ih (hj.trans_lt hi) t h,mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ 2)).trans_lt (hs j (hj.trans_lt hi))
    have v (i : ℕ) : digit x i * (f i % 2) + digit x i * (f i / 2) * 2 =
        digit x i * f i := by
      rw [mul_assoc,mul_comm (f i / 2),←mul_add,Nat.mod_add_div]
    rw [varying,digit_add,mask_digit x f hk,e k hk,v]
    intro i hi
    rw [mask_digit x f (hi.trans_lt hk),e i (hi.trans_lt hk),v]
    exact hs i (hi.trans_lt hk)

theorem digit_mulDegree {n x k : ℕ} (hn : n < 64) (hk : k < n)
    (hs : ∀ i < n, digit x i * (i+1) < base) :
    digit (mulDegree n x) k = digit x k * (k+1) :=
  digit_varying (f:=fun i => i+1) hk (fun i hi => by change i+1 < 64; omega) hs

theorem leN_ok {n x y : ℕ} (he : leN n x y = true)
    (hs : ∀ i < n, digit x i < 2^478 ∧ digit y i < 2^478)
    (k : ℕ) (hk : k < n) : digit x k ≤ digit y k := by
  rw [leN,beq_iff_eq] at he
  have h (i : ℕ) (hi : i < n) : digit (y + rep n (2^478)) i = digit y i + 2^478 := by
    rw [digit_add,digit_rep (by unfold base; decide +kernel) hi]
    intro j hj
    rw [digit_rep (by unfold base; decide +kernel) (hj.trans_lt hi)]
    have := (hs j (hj.trans_lt hi)).2
    unfold base
    omega
  have e := congrArg (fun a => digit a k) he
  have t (i : ℕ) (hi : i ≤ k) : digit x i ≤ digit (y + rep n (2^478)) i := by
    rw [h i (hi.trans_lt hk)]
    exact (hs i (hi.trans_lt hk)).1.le.trans (Nat.le_add_left _ _)
  simp only [digit_right (by decide : 478 ≤ 480) hk,digit_subN hk t,h k hk,
    digit_rep (by unfold base; decide +kernel : 1 < base) hk] at e
  omega

end HHQ.Pack
