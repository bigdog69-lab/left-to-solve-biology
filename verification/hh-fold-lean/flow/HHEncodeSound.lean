import HHEncode
namespace HHQ.Pack
open HHAlg
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

private theorem digit_head {x y : ℕ} (h : x < base) : digit (x + (y <<< 480)) 0 = x := by
  rw [digit,Nat.mul_zero,pow_zero,Nat.div_one,Nat.shiftLeft_eq]
  exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt h)

private theorem digit_tail {x y i : ℕ} (h : x < base) :
    digit (x + (y <<< 480)) (i+1) = digit y i := by
  rw [digit,digit,Nat.shiftLeft_eq,Nat.mul_add,Nat.mul_one,Nat.add_comm _ 480,pow_add,
    ← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (show x < 2^480 from h),Nat.zero_add]

private theorem digit_encode {f : ℕ → ℕ} {n i j : ℕ} (hi : i < n)
    (h : ∀ l < n, f (j+l) ≤ bound) :
    digit (encode f j n) i = f (j+i) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    have h0 : f j < base := (h 0 (by omega)).trans_lt (by decide : bound < base)
    cases i with
    | zero => exact digit_head (y:=encode f (j+1) n) h0
    | succ i =>
      change digit (f j + (encode f (j+1) n <<< 480)) (i+1) = _
      rw [digit_tail h0,ih (by omega) (by
        intro l hl
        rw [Nat.add_right_comm,Nat.add_assoc]
        exact h (l+1) (by omega)),Nat.add_right_comm,Nat.add_assoc]

theorem is_of {f : ℕ → B} {n : ℕ} (h : check f n = true) : (of f n).Is f n := by
  simp only [check,List.all_eq_true,List.mem_range,fits,decide_eq_true_eq] at h
  intro i hi
  have p := digit_encode (f:=fun j => (f j).c.toNat) (j:=0) hi
    (fun l hl => (h _ (by omega)).1)
  have m := digit_encode (f:=fun j => (-(f j).c).toNat) (j:=0) hi
    (fun l hl => (h _ (by omega)).2.1)
  have r := digit_encode (f:=fun j => (f j).r.toNat) (j:=0) hi
    (fun l hl => (h _ (by omega)).2.2.2)
  simp only [Nat.zero_add] at p m r
  simp only [of,p,m,r,Int.toNat_of_nonneg (h i hi).2.2.1, true_and]
  exact ⟨(h i hi).1,(h i hi).2.1,(h i hi).2.2.2⟩

theorem is_of4 {f : ℕ → D} {n : ℕ} (h : check4 f n = true) : Is4 (of4 f n) f n := by
  simp only [check4,Bool.and_eq_true] at h
  exact ⟨is_of h.1.1.1,is_of h.1.1.2,is_of h.1.2,is_of h.2⟩

#print axioms is_of4
end HHQ.Pack
