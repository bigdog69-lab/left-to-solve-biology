import HHEncloseLanes

/-! Bitwise operations act independently in each 480-bit lane. -/
namespace HHQ.Pack
set_option exponentiation.threshold 512

theorem digit_and (x y k : ℕ) : digit (x &&& y) k = digit x k &&& digit y k := by
  unfold digit base
  rw [Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem digit_or (x y k : ℕ) : digit (x ||| y) k = digit x k ||| digit y k := by
  unfold digit base
  rw [Nat.or_div_two_pow,Nat.or_mod_two_pow]

theorem digit_xor (x y k : ℕ) : digit (x ^^^ y) k = digit x k ^^^ digit y k := by
  unfold digit base
  rw [Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem digit_masked {x p k : ℕ} (hp : p ≤ 480) :
    digit (x >>> p) k &&& (2^(480-p)-1) = digit x k / 2^p := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [digit,base,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : i + p < 480
  · simp only [show i < 480-p by omega,show i < 480 by omega,h,decide_true,
      Bool.true_and,Bool.and_true,show p + (i + 480*k) = i + p + 480*k by omega]
  · simp only [show ¬i < 480-p by omega,h,decide_false,Bool.and_false,Bool.false_and]

def right (n x p : ℕ) := (x >>> p) &&& rep n (2^(480-p)-1)

theorem digit_right {n x p k : ℕ} (hp : p ≤ 480) (hk : k < n) :
    digit (right n x p) k = digit x k / 2^p := by
  have hd : 2^(480-p)-1 < base := by
    unfold base
    exact lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le 480 p))
  rw [right,digit_and,digit_rep hd hk,digit_masked hp]

#print axioms digit_right
end HHQ.Pack
