import HHEncloseDigits

/-! Digit operations on packed integers with no inter-digit carries or borrows. -/
namespace HHQ.Pack

theorem digit_add {x y k : ℕ} (h : ∀ i ≤ k, digit x i + digit y i < base) :
    digit (x+y) k = digit x k + digit y k :=
  ((rep_digit x (k+1)).add (rep_digit y (k+1))).get (by omega : k < k+1) h

theorem digit_mul_const {x d k : ℕ} (h : ∀ i ≤ k, digit x i * d < base) :
    digit (x*d) k = digit x k * d := by
  rw [mul_comm x d,mul_comm (digit x k) d]
  exact ((rep_digit x (k+1)).scale d).get (by omega : k < k+1)
    (fun i hi => by rw [mul_comm]; exact h i hi)

theorem digit_sub {x y k : ℕ} (hxy : y ≤ x) (h : ∀ i ≤ k, digit y i ≤ digit x i) :
    digit (x-y) k = digit x k - digit y k := by
  induction k generalizing x y with
  | _ =>
    have b : 0 < base := by unfold base; positivity
    have z := h 0 (Nat.zero_le _)
    rw [digit_zero,digit_zero] at z
    have m : y/base ≤ x/base := Nat.div_le_div_right hxy
    have e : x-y = (x%base-y%base) + base*(x/base-y/base) := by
      rw [Nat.mul_sub]
      have ex := Nat.mod_add_div x base
      have ey := Nat.mod_add_div y base
      have le := Nat.mul_le_mul_left base m
      omega
    have t : x%base-y%base < base := (Nat.sub_le _ _).trans_lt (Nat.mod_lt _ b)
    first
    | rw [e,digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t,digit_zero,digit_zero]
    | rename_i k ih
      rw [digit_succ,e,Nat.add_mul_div_left _ _ b,Nat.div_eq_of_lt t,zero_add,
        digit_succ x,digit_succ y]
      exact ih m (fun i hi => by rw [←digit_succ,←digit_succ]; exact h _ (by omega))

def rep (n d : ℕ) := d * ((2^(480*n)-1)/(base-1))

private def geom : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + base*geom n

private theorem geom_eq (n : ℕ) : 2^(480*n) = geom n * (base-1) + 1 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    have h : base - 1 + 1 = base := Nat.sub_add_cancel (by unfold base; decide +kernel)
    rw [Nat.mul_succ,pow_add,ih,geom]
    change (geom n * (base-1) + 1)*base = _
    calc
      _ = base * geom n * (base-1) + base := by ring
      _ = _ := by
        conv => lhs; rhs; rw [←h]
        ring

private theorem rep_geom (n d : ℕ) : rep n d = d * geom n := by
  have b : 0 < base-1 := by unfold base; decide +kernel
  rw [rep,geom_eq,Nat.add_sub_cancel,Nat.mul_div_cancel _ b]

theorem digit_rep {n d k : ℕ} (hd : d < base) (hk : k < n) : digit (rep n d) k = d := by
  have r : Rep (d * geom n) (fun _ => d) n := by
    clear hk
    induction n with
    | zero => trivial
    | succ n ih => exact ⟨d * geom n,by rw [geom]; ring,ih⟩
  rw [rep_geom]
  exact r.get hk (fun _ _ => hd)

end HHQ.Pack
