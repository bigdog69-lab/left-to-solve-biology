import HHEncloseLanes

/-! Truncation and subtraction with arbitrary high digits. -/
namespace HHQ.Pack

def subN (n x y : ℕ) := x + 2^(480*n) - y % 2^(480*n)

theorem digit_mod {n x k : ℕ} (hk : k < n) :
    digit (x % 2^(480*n)) k = digit x k := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
  have e : 2^(480*n) = (2:ℕ)^(480*k) * (base * 2^(480*j)) := by
    rw [hj,base,←pow_add,←pow_add]
    congr 1
    omega
  rw [digit,digit,e,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

theorem digit_subN {n x y k : ℕ} (hk : k < n) (h : ∀ i ≤ k, digit y i ≤ digit x i) :
    digit (subN n x y) k = digit x k - digit y k := by
  have a (i : ℕ) (hi : i < n) : digit (x+2^(480*n)) i = digit x i := by
    rw [←digit_mod hi,Nat.add_mod_right,digit_mod hi]
  have b : y % 2^(480*n) ≤ x + 2^(480*n) :=
    (Nat.mod_lt _ (by positivity)).le.trans (Nat.le_add_left _ _)
  have c (i : ℕ) (hi : i ≤ k) : digit (y % 2^(480*n)) i ≤ digit (x+2^(480*n)) i := by
    rw [digit_mod (hi.trans_lt hk), a i (hi.trans_lt hk)]
    exact h i hi
  rw [subN,digit_sub b c,a k hk,digit_mod hk]

end HHQ.Pack
