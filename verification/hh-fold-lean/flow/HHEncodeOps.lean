import HHEncodeSound
import HHEncodeVec4
import HHTrial

/-! Packed series with explicitly checked size conditions. -/
namespace HHQ.Pack
open HHAlg

structure Vec where
  val : Pack
  ok : Bool

structure Vec4 where
  val : Four Pack
  ok : Bool

namespace Vec
def Is (z : Vec) (f : ℕ → B) (n : ℕ) := z.ok = true → z.val.Is f n
def input (n : ℕ) (f : ℕ → B) : Vec := ⟨of f n,check f n⟩
def mul (n p : ℕ) (x y : Vec) : Vec :=
  let z := vmul n p x.val y.val
  ⟨z,x.ok && y.ok && small n z⟩

theorem input_is (n : ℕ) (f : ℕ → B) : (input n f).Is f n := fun h => is_of h

theorem mul_is {n p : ℕ} {x y : Vec} {f g : ℕ → B}
    (hp : p ≤ 192) (hn : n ≤ 1024) (hx : x.Is f n) (hy : y.Is g n) :
    (mul n p x y).Is (HHTrial.prod p f g) n := by
  intro h
  simp only [mul,Bool.and_eq_true] at h
  exact is_vmul hp hn (hx h.1.1) (hy h.1.2) h.2

def add (n : ℕ) (x y : Vec) : Vec :=
  let z := round n 0 (x.val.plus y.val)
  ⟨⟨z.pos,z.neg,x.val.rad + y.val.rad⟩,x.ok && y.ok &&
    small n ⟨z.pos,z.neg,x.val.rad + y.val.rad⟩⟩

end Vec

namespace Vec4
def Is (z : Vec4) (f : ℕ → D) (n : ℕ) := z.ok = true → Is4 z.val f n
def input (n : ℕ) (f : ℕ → D) : Vec4 := ⟨of4 f n,check4 f n⟩
def mul (n p : ℕ) (x y : Vec4) : Vec4 :=
  let z := vmul4 n p x.val y.val
  ⟨z,x.ok && y.ok && small4 n z⟩

theorem input_is (n : ℕ) (f : ℕ → D) : (input n f).Is f n := fun h => is_of4 h

theorem mul_is {n p : ℕ} {x y : Vec4} {f g : ℕ → D}
    (hp : p ≤ 192) (hn : n ≤ 1024) (hx : x.Is f n) (hy : y.Is g n) :
    (mul n p x y).Is (D.conv p f g) n := by
  intro h
  simp only [mul,Bool.and_eq_true] at h
  exact is_vmul4 hp hn (hx h.1.1) (hy h.1.2) h.2
end Vec4

#print axioms Vec.mul_is
#print axioms Vec4.mul_is
end HHQ.Pack
