import HHEncodeOps

/-! Addition normalizes the two sign packets, preserving the exact sum
of radii without a rounding increment. -/
namespace HHQ.Pack
set_option exponentiation.threshold 512

private theorem sum_digit {n k x y : ℕ} (hk : k < n)
    (hx : ∀ i < n, digit x i ≤ bound) (hy : ∀ i < n, digit y i ≤ bound) :
    digit (x+y) k = digit x k + digit y k ∧ digit (x+y) k < 2^477 := by
  have sm (i : ℕ) (hi : i < n) : digit x i + digit y i < 2^477 :=
    (Nat.add_le_add (hx _ hi) (hy _ hi)).trans_lt (by decide)
  rw [digit_add (fun i hi => (sm i (hi.trans_lt hk)).trans (by decide : 2^477 < base))]
  exact ⟨rfl,sm k hk⟩

private theorem center_zero (b : B) : (b.rnd 0).c = b.c := by
  unfold B.rnd B.reduce
  split
  · rename_i h
    rw [Bool.and_eq_true,beq_iff_eq] at h
    exact h.1.symm
  · simp

theorem Vec.add_is {n : ℕ} {x y : Vec} {f g : ℕ → B}
    (hx : x.Is f n) (hy : y.Is g n) :
    (add n x y).Is (fun k => (f k).add (g k)) n := by
  intro h
  simp only [add,Bool.and_eq_true] at h
  have a := hx h.1.1
  have b := hy h.1.2
  have pos (k : ℕ) (hk : k < n) := sum_digit hk
    (fun i hi => (a i hi).2.2.2.1) (fun i hi => (b i hi).2.2.2.1)
  have neg (k : ℕ) (hk : k < n) := sum_digit hk
    (fun i hi => (a i hi).2.2.2.2.1) (fun i hi => (b i hi).2.2.2.2.1)
  have rad (k : ℕ) (hk : k < n) := sum_digit hk
    (fun i hi => (a i hi).2.2.2.2.2) (fun i hi => (b i hi).2.2.2.2.2)
  intro k hk
  have r := round_digits (x:=x.val.plus y.val) (p:=0) (by decide)
    (fun i hi => ⟨(pos i hi).2,(neg i hi).2,(rad i hi).2⟩) hk
  have z : (((x.val.plus y.val).atB k).rnd 0).c = ((f k).add (g k)).c := by
    rw [center_zero,← is_atB a hk,← is_atB b hk]
    simp only [atB,plus,(pos k hk).1,(neg k hk).1,B.add,Int.natCast_add]
    ring
  rw [z] at r
  refine ⟨r.1,r.2.1,?_,small_ok h.2 k hk⟩
  change (digit (x.val.rad+y.val.rad) k:ℤ) = (f k).r + (g k).r
  rw [(rad k hk).1,Int.natCast_add,(a k hk).2.2.1,(b k hk).2.2.1]

#print axioms Vec.add_is
end HHQ.Pack
