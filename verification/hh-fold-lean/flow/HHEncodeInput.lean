import HHBatch
import HHEncodeOps

/-!
# Vectorized decoding of a time series

Each lane contains a biased 240-bit center and an unsigned 240-bit radius.
The masked difference removes the bias from all lanes simultaneously.
Only the two center packets use the difference operation.
-/

namespace HHQ.Pack.Vec
set_option exponentiation.threshold 512

def biased (n a : ℕ) : Pack :=
  ⟨a &&& rep n (2^240-1), rep n (2^239), right n a 240⟩

def decode (n a : ℕ) : Pack :=
  let q := biased n a
  let d := round n 0 q
  ⟨d.pos,d.neg,q.rad⟩

def strip (n a : ℕ) : Vec :=
  let p := decode n a
  ⟨p,small n p⟩

private theorem fields {a n k : ℕ} (hk : k < n) :
    digit (biased n a).pos k = a / 2^(480*k) % 2^240 ∧
    digit (biased n a).neg k = 2^239 ∧
    digit (biased n a).rad k = a / 2^(480*k) / 2^240 % 2^240 := by
  have e : base = 2^240 * 2^240 := by decide
  unfold biased
  dsimp only
  rw [digit_and,digit_rep (by decide : 2^240-1 < base) hk,
      Nat.and_two_pow_sub_one_eq_mod,digit_rep (by decide : 2^239 < base) hk,
      digit_right (by decide : 240 ≤ 480) hk]
  simp only [digit,e,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod,and_self]

theorem biased_atB {a n k : ℕ} (hk : k < n) :
    (biased n a).atB k = HHBatch.unpackB 240 a k := by
  obtain ⟨x,y,z⟩ := fields (a:=a) hk
  simp only [atB,x,y,z,HHBatch.unpackB,Nat.shiftRight_eq_div_pow,Nat.cast_pow,
    Nat.cast_ofNat]

private theorem strip_small {n a : ℕ} :
    ∀ k < n, digit (biased n a).pos k < 2^477 ∧ digit (biased n a).neg k < 2^477 ∧
      digit (biased n a).rad k < 2^477 := by
  intro k hk
  obtain ⟨x,y,z⟩ := fields (a:=a) hk
  rw [x,y,z]
  have m (u : ℕ) : u % 2^240 < 2^477 :=
    (Nat.mod_lt _ (by decide : 0 < 2^240)).trans (by decide)
  exact ⟨m _,by decide,m _⟩

private theorem center_zero (b : B) : (b.rnd 0).c = b.c := by
  unfold B.rnd B.reduce
  split
  · rename_i h
    rw [Bool.and_eq_true,beq_iff_eq] at h
    exact h.1.symm
  · simp

theorem strip_is (n a : ℕ) : (strip n a).Is (HHBatch.unpackB 240 a) n := by
  intro h k hk
  have r := round_digits (x:=biased n a) (p:=0) (by decide) strip_small hk
  rw [center_zero] at r
  rw [← biased_atB hk]
  exact ⟨r.1,r.2.1,rfl,small_ok h k hk⟩

#print axioms strip_is
end HHQ.Pack.Vec
