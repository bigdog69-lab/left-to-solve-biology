import Resolution
namespace AutoPivot
noncomputable section
open Resolution

def bit (x : Nat) := Nat.xor x (Nat.land x (Nat.sub x 1))
def mate (k : Nat) := @Bool.rec (fun _ => Nat) (Nat.div k 2) (Nat.mul k 2)
    (Nat.beq (Nat.mod k 3) 1)

theorem bitZero : bit 0 = 0 := rfl

theorem bitOdd (x : Nat) : bit (2*x+1) = 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((2*x+1) ^^^ ((2*x+1) &&& ((2*x+1)-1))).testBit i = _
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    rw [Nat.testBit_xor,Nat.testBit_and]
    simp only [Nat.testBit_succ]
    simp [Nat.mul_add_div]

theorem bitEven (x : Nat) : bit (2*x) = 2 * bit x := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((2*x) ^^^ ((2*x) &&& ((2*x)-1))).testBit i = (2 * (x ^^^ (x &&& (x-1)))).testBit i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    rw [Nat.testBit_xor,Nat.testBit_and]
    simp only [Nat.testBit_succ]
    have e : (2*x-1)/2 = x-1 := by omega
    simp [e]

theorem power (x : Nat) : bit x = 0 ∨ ∃ p : Nat, bit x = 2^p := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases a : x = 0
    · exact .inl (a ▸ bitZero)
    by_cases b : x % 2 = 0
    · have h := ih (x/2) (by omega)
      rw [show x = 2 * (x/2) by omega, bitEven]
      rcases h with h|⟨p,h⟩
      · exact .inl (by rw [h,Nat.mul_zero])
      · exact .inr ⟨p+1,by rw [h,Nat.pow_succ,Nat.mul_comm]⟩
    · exact .inr ⟨0, by rw [show x = 2*(x/2)+1 by omega, bitOdd]⟩

theorem mod3 (n : Nat) : 2^(2*n) % 3 = 1 := by
  induction n with
  | zero => decide
  | succ n h =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,h]

theorem matePower (p : Nat) : mate (2^p) = 2^(p ^^^ 1) := by
  have even (n : Nat) : 2*n ^^^ 1 = 2*n + 1 := by
    simpa [idx] using (opp (i:=n) (b:=false))
  have odd (n : Nat) : (2*n+1) ^^^ 1 = 2*n := by rw [←even,Nat.xor_assoc];simp
  by_cases h : p%2=0
  · generalize hj : p/2 = n
    rw [show p = 2*n by omega,even,Nat.pow_succ]
    unfold mate
    have hm : Nat.mod (2^(2*n)) 3 = 1 := mod3 n
    rw [hm]
    rfl
  · generalize hj : p/2 = n
    rw [show p = 2*n+1 by omega,odd,Nat.pow_succ]
    unfold mate
    have eq : (2^(2*n)*2)%3 = 2 := by rw [Nat.mul_mod,mod3]
    change Nat.mod _ 3 = 2 at eq
    rw [eq]
    change 2^(2*n)*2/2=_
    simp

def dual (y even : Nat) :=
  Nat.lor (Nat.shiftLeft (Nat.land y even) 1) (Nat.land (Nat.shiftRight y 1) even)
def join (x y even : Nat) : Nat :=
  let k := bit (Nat.land x (dual y even))
  Nat.lor (Nat.xor x k) (Nat.xor y (mate k))

theorem sound {t : Assignment} {x y : Nat} (even : Nat) (u : Yes t x) (v : Yes t y) :
    Yes t (join x y even) := by
  unfold join
  dsimp only
  rcases power (Nat.land x (dual y even)) with z|⟨p,hp⟩
  · rw [z]
    change Yes t ((x ^^^ 0) ||| (y ^^^ 0))
    rw [Nat.xor_zero]
    exact left u
  · rw [hp,matePower]
    exact res p u v

end
end AutoPivot
#print axioms AutoPivot.sound
