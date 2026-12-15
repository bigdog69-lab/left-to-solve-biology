import HHEncodeBits
import HHEncloseLanes

/-!
## Zero tests for packed products

Rounding preserves an exactly zero center with zero radius. In each lane
bit 478 records whether the difference between the two center encodings
or the radius has at least one nonzero bit.
-/
namespace HHQ.Pack
set_option exponentiation.threshold 512

def flag (n x y z : ℕ) : ℕ :=
  right n (((x ^^^ y) ||| z) + rep n (2^478-1)) 478

private theorem exactly_zero (x y z : ℕ) :
    (x ^^^ y) ||| z = 0 ↔ x = y ∧ z = 0 := by
  rw [Nat.or_eq_zero_iff]
  have eq : x ^^^ y = 0 ↔ x = y := by
    constructor
    · intro h
      have e := congrArg (fun t : ℕ => x ^^^ t) h
      simpa [← Nat.xor_assoc] using e.symm
    · rintro rfl; simp
  rw [eq]

private theorem lane_flag {a : ℕ} (ha : a < 2^477) :
    (a + (2^478-1)) / 2^478 = if a = 0 then 0 else 1 := by
  split <;> omega

theorem digit_flag {n x y z k : ℕ}
    (small : ∀ i < n, digit x i < 2^477 ∧ digit y i < 2^477 ∧ digit z i < 2^477)
    (hk : k < n) :
    digit (flag n x y z) k = if digit x k = digit y k ∧ digit z k = 0 then 0 else 1 := by
  have v (i : ℕ) (hi : i < n) : digit ((x ^^^ y) ||| z) i < 2^477 := by
    obtain ⟨a,b,c⟩ := small i hi
    rw [digit_or,digit_xor]
    exact Nat.or_lt_two_pow (Nat.xor_lt_two_pow a b) c
  have h : (2:ℕ)^478-1 < base := by decide
  have safe (i : ℕ) (hi : i ≤ k) :
      digit ((x ^^^ y) ||| z) i + digit (rep n (2^478-1)) i < base := by
    have ht := hi.trans_lt hk
    rw [digit_rep h ht]
    have := v i ht
    unfold base
    omega
  rw [flag,digit_right (by decide) hk,digit_add safe,digit_rep h hk,lane_flag (v k hk),
    digit_or,digit_xor]
  simp only [exactly_zero]

#print axioms digit_flag
end HHQ.Pack
