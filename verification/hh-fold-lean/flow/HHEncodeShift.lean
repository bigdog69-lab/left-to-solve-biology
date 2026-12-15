import HHEncodeAdd
import HHDyadicMixed

/-! Add an exact integer offset to the constant term of the physical
voltage without touching any variational columns. -/
namespace HHQ.Pack
set_option exponentiation.threshold 512

def Vec.constant (z : ℤ) : Vec :=
  ⟨⟨z.toNat,(-z).toNat,0⟩,decide (z.toNat ≤ bound ∧ (-z).toNat ≤ bound)⟩

theorem Vec.constant_is (n : ℕ) (z : ℤ) :
    (constant z).Is (fun k => if k = 0 then ⟨z,0⟩ else B.zero) n := by
  intro h i _
  simp only [constant,decide_eq_true_eq] at h
  have l := h.1.trans_lt (by decide : bound < base)
  have r := h.2.trans_lt (by decide : bound < base)
  cases i with
  | zero =>
    simp only [constant,digit_zero,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r,
      Nat.zero_mod,if_true,Nat.cast_zero]
    exact ⟨trivial,trivial,trivial,h.1,h.2,Nat.zero_le _⟩
  | succ i =>
    simp only [constant,digit_succ,Nat.div_eq_of_lt l,Nat.div_eq_of_lt r]
    simp [B.zero,digit]

namespace Vec4
def shift (N p : ℕ) (z : ℤ) (u : Vec4) : Vec4 :=
  let w := Vec.add N ⟨u.val.1.1,u.ok⟩ (Vec.constant (z*2^p))
  ⟨((w.val,u.val.1.2),u.val.2),w.ok⟩

theorem shift_is {N p : ℕ} {u : Vec4} {U : ℕ → D} (hu : u.Is U N) (z : ℤ) :
    (shift N p z u).Is (D.shift z p U) N := by
  intro h
  let a : Vec := ⟨u.val.1.1,u.ok⟩
  have ha : a.Is (fun k => (U k).1.1) N := fun hz => (hu hz).1
  have w := Vec.add_is ha (Vec.constant_is N (z*2^p)) h
  have hs : u.ok = true := by
    simp only [shift,Vec.add,Bool.and_eq_true] at h
    exact h.1.1
  have b := hu hs
  have e : D.shift z p U = fun k =>
      (((U k).1.1.add (if k = 0 then ⟨z*2^p,0⟩ else B.zero), (U k).1.2), (U k).2) := by
    funext k
    by_cases hk : k = 0 <;> simp [D.shift,hk,D.scalar,D.add,B.add,B.zero]
  rw [e]
  exact ⟨w,b.2⟩

#print axioms shift_is
end Vec4
end HHQ.Pack
