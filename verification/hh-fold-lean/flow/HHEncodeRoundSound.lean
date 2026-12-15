import HHEncodeRound

namespace HHQ.Pack
set_option exponentiation.threshold 512

private theorem toNat_div (z : ℤ) {d : ℕ} (hd : 0 < d) :
    z.toNat / d = (z/(d:ℤ)).toNat := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  rcases le_or_gt 0 z with h|h
  · apply Int.ofNat_inj.mp
    rw [Int.natCast_ediv,Int.toNat_of_nonneg h,
      Int.toNat_of_nonneg (Int.ediv_nonneg h hd'.le)]
  · rw [Int.toNat_eq_zero.mpr h.le,Int.toNat_eq_zero.mpr
      (Int.ediv_neg_of_neg_of_pos h hd').le,Nat.zero_div]

private theorem div_negative (z : ℤ) {d : ℤ} (hd : 0 < d) :
    (d-1-z)/d = -(z/d) := by
  apply (Int.ediv_eq_iff_of_pos hd).mpr
  have h := (Int.ediv_eq_iff_of_pos hd).mp (rfl : z/d = z/d)
  rw [neg_mul]
  omega

private theorem clip_digit {n p a x y k : ℕ}
    (hp : p ≤ 192) (ha : a ≤ 2^p)
    (h : ∀ i < n, digit x i < 2^477 ∧ digit y i < 2^477)
    (hk : k < n) :
    digit (clip n p a x y) k = (((digit x k:ℤ) - digit y k + a) / (2^p:ℤ)).toNat := by
  let w := x + rep n (2^478 + a)
  let z := subN n w y
  have ha' : a ≤ 2^192 := ha.trans (Nat.pow_le_pow_right (by decide) hp)
  have hb : 2^478 + a < base := by unfold base; omega
  have hw (i : ℕ) (hi : i < n) : digit w i = digit x i + (2^478 + a) := by
    unfold w
    rw [digit_add,digit_rep hb hi]
    intro j hj
    rw [digit_rep hb (hj.trans_lt hi)]
    have := (h j (hj.trans_lt hi)).1
    unfold base
    omega
  have hz (i : ℕ) (hi : i < n) : digit z i = digit x i + (2^478 + a) - digit y i := by
    unfold z
    rw [digit_subN hi,hw i hi]
    intro j hj
    rw [hw j (hj.trans_lt hi)]
    have := (h j (hj.trans_lt hi)).2
    omega
  have size (i : ℕ) (hi : i < n) : digit z i < 2 * 2^478 := by
    rw [hz i hi]
    have := (h i hi).1
    omega
  have hs (i : ℕ) (hi : i < n) :
      digit (right n z 478) i = if 2^478 ≤ digit z i then 1 else 0 := by
    rw [digit_right (by decide : 478 ≤ 480) hi]
    split
    · exact Nat.div_eq_of_lt_le (by omega) (size i hi)
    · exact Nat.div_eq_of_lt (by omega)
  have safe (i : ℕ) (hi : i ≤ k) : digit (right n z 478) i * (2^478-1) < base := by
    rw [hs i (hi.trans_lt hk)]
    split <;> decide
  change digit (right n (z &&& (right n z 478 * (2^478-1))) p) k = _
  have heq : (2^p:ℤ) = ((2^p:ℕ):ℤ) := by simp
  rw [digit_right (by omega : p ≤ 480) hk,digit_and,digit_mul_const safe,hs k hk,
    heq,← toNat_div _ (by positivity)]
  have b := hz k hk
  have c := size k hk
  split
  · rw [Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_sub_mod (by omega : digit z k ≥ 2^478),
      Nat.mod_eq_of_lt (by omega : digit z k - 2^478 < 2^478)]
    apply congrArg (fun a : ℕ => a / 2^p)
    omega
  · rw [Nat.zero_mul,Nat.and_zero,Int.toNat_eq_zero.mpr (by omega)]

private theorem rnd_center (b : B) (p : ℕ) :
    (b.rnd p).c = (b.c + 2^p/2) / 2^p := by
  unfold B.rnd B.reduce
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1,zero_add,Int.ediv_eq_zero_of_lt]
    · rfl
    · exact Int.ediv_nonneg (by positivity) (by decide)
    · have := (show (0:ℤ) < 2^p by positivity)
      omega
  · rfl

theorem round_digits {n p k : ℕ} {x : Pack} (hp : p ≤ 192)
    (h : ∀ i < n, digit x.pos i < 2^477 ∧ digit x.neg i < 2^477 ∧ digit x.rad i < 2^477)
    (hk : k < n) :
    digit (round n p x).pos k = ((x.atB k).rnd p).c.toNat ∧
      digit (round n p x).neg k = (-((x.atB k).rnd p).c).toNat ∧
      (digit (round n p x).rad k:ℤ) = ((x.atB k).rnd p).r := by
  have hh : (2^p:ℕ)/2 ≤ 2^p := Nat.div_le_self _ _
  have hv : (2^p:ℕ) - 1 - 2^p/2 ≤ 2^p := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have he : ((2^p-1-2^p/2:ℕ):ℤ) = 2^p-1-2^p/2 := by
    have ht := (show (0:ℕ) < 2^p by positivity)
    rw [Int.natCast_sub (by omega),Int.natCast_sub (by omega)]
    simp
  refine ⟨?_,?_,digit_radii hp h hk⟩
  · rw [rnd_center]
    unfold round
    dsimp only
    rw [clip_digit hp hh (fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩) hk]
    simp [atB]
  · rw [rnd_center,← div_negative _ (by positivity)]
    unfold round
    dsimp only
    rw [clip_digit hp hv (fun i hi => ⟨(h i hi).2.1,(h i hi).1⟩) hk,he]
    unfold atB
    dsimp only
    congr 2
    ring

theorem is_round {n p : ℕ} {x : Pack} (hp : p ≤ 192)
    (h : ∀ i < n, digit x.pos i < 2^477 ∧ digit x.neg i < 2^477 ∧ digit x.rad i < 2^477)
    (hs : small n (round n p x) = true) :
    (round n p x).Is (fun i => (x.atB i).rnd p) n := by
  intro k hk
  obtain ⟨a,b,c⟩ := round_digits hp h hk
  exact ⟨a,b,c,small_ok hs k hk⟩

#print axioms is_round
end HHQ.Pack
