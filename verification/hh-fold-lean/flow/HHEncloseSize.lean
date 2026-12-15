import HHEncodeBits

/-! One mask per packed integer checks the high bits of every digit. -/
namespace HHQ.Pack
set_option exponentiation.threshold 512

def below (n x : ℕ) := (x &&& rep n (base - 2^230)) == 0

theorem below_ok {n x : ℕ} (h : below n x = true) (k : ℕ) (hk : k < n) :
    digit x k ≤ bound := by
  rw [below,beq_iff_eq] at h
  have b : base - 2^230 < base := by unfold base; decide +kernel
  have m : (base - 2^230) / 2^230 = 2^250-1 := by unfold base; decide +kernel
  have s : digit x k < base := Nat.mod_lt _ (by unfold base; positivity)
  have t : digit x k / 2^230 < 2^250 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add]
    exact s
  have e := congrArg (fun v => digit v k / 2^230) h
  rw [digit_and,digit_rep b hk,Nat.and_div_two_pow,m,Nat.and_two_pow_sub_one_of_lt_two_pow t,
    show digit 0 k = 0 by simp [digit], Nat.zero_div] at e
  unfold bound
  omega

def small (n : ℕ) (x : Pack) := below n x.pos && below n x.neg && below n x.rad

theorem small_ok {n : ℕ} {x : Pack} (h : small n x = true) (k : ℕ) (hk : k < n) :
    digit x.pos k ≤ bound ∧ digit x.neg k ≤ bound ∧ digit x.rad k ≤ bound := by
  simp only [small,Bool.and_eq_true] at h
  exact ⟨below_ok h.1.1 k hk,below_ok h.1.2 k hk,below_ok h.2 k hk⟩

end HHQ.Pack
