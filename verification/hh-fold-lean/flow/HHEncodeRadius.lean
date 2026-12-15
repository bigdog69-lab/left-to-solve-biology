import HHEncodeFlag

/-! Vectorized outward rounding, with exact zeros left unchanged. -/
namespace HHQ.Pack
set_option exponentiation.threshold 512

def radii (n p : ℕ) (x : Pack) :=
  right n x.rad p + flag n x.pos x.neg x.rad * 2

theorem digit_radii {n p k : ℕ} {x : Pack} (hp : p ≤ 192)
    (h : ∀ i < n, digit x.pos i < 2^477 ∧ digit x.neg i < 2^477 ∧ digit x.rad i < 2^477)
    (hk : k < n) :
    (digit (radii n p x) k : ℤ) = ((x.atB k).rnd p).r := by
  have hp' : p ≤ 480 := by omega
  have hs (i : ℕ) (hi : i < n) :
      digit (flag n x.pos x.neg x.rad) i * 2 ≤ 2 := by
    rw [digit_flag h hi]
    split <;> decide
  have ht (i : ℕ) (hi : i < n) :
      digit (flag n x.pos x.neg x.rad * 2) i = digit (flag n x.pos x.neg x.rad) i * 2 :=
    digit_mul_const (fun j hj => (hs j (hj.trans_lt hi)).trans_lt (by decide))
  have safe (i : ℕ) (hi : i ≤ k) :
      digit (right n x.rad p) i + digit (flag n x.pos x.neg x.rad * 2) i < base := by
    have hl := hi.trans_lt hk
    rw [digit_right hp' hl,ht i hl]
    have hr := Nat.div_le_self (digit x.rad i) (2^p)
    have hv := (h i hl).2.2
    have hb := hs i hl
    unfold base
    omega
  rw [radii,digit_add safe,digit_right hp' hk,ht k hk,digit_flag h hk]
  simp only [B.rnd,B.reduce,atB,B.zero,Bool.and_eq_true,beq_iff_eq,
    sub_eq_zero,Int.ofNat_inj,Int.natCast_eq_zero]
  split <;> simp_all [Int.natCast_ediv]

#print axioms digit_radii
end HHQ.Pack
