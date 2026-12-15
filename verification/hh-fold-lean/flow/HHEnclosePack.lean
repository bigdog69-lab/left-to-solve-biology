import HHDyadicAlg

/-!
# Packed convolutions for integer balls

Each input digit stores the magnitude of the positive or negative part
of a center, or a radius. Six natural-number products compute both
center parts and the radius of every coefficient simultaneously.
-/

namespace HHQ
open HHAlg

structure Pack where
  pos : ℕ
  neg : ℕ
  rad : ℕ

namespace Pack
def base : ℕ := 2^480
def bound : ℕ := 2^230
def digit (x k : ℕ) := x / 2^(480*k) % base

def atB (x : Pack) (k : ℕ) : B :=
  ⟨(digit x.pos k:ℤ) - (digit x.neg k:ℤ), (digit x.rad k:ℤ)⟩

def Is (x : Pack) (f : ℕ → B) (n : ℕ) : Prop :=
  ∀ i < n, digit x.pos i = (f i).c.toNat ∧ digit x.neg i = (-(f i).c).toNat ∧
    (digit x.rad i:ℤ) = (f i).r ∧ digit x.pos i ≤ bound ∧
    digit x.neg i ≤ bound ∧ digit x.rad i ≤ bound

def raw (x y : Pack) : Pack :=
  ⟨x.pos*y.pos + x.neg*y.neg,
   x.pos*y.neg + x.neg*y.pos,
   (x.pos+x.neg)*y.rad + x.rad*(y.pos+y.neg+y.rad)⟩

def conv (p k : ℕ) (x y : Pack) : B := ((raw x y).atB k).rnd p

def read4 (x : Four Pack) (k : ℕ) : D :=
  ((x.1.1.atB k,x.1.2.atB k),(x.2.1.atB k,x.2.2.atB k))

def Is4 (x : Four Pack) (f : ℕ → D) (n : ℕ) : Prop :=
  x.1.1.Is (fun i => (f i).1.1) n ∧ x.1.2.Is (fun i => (f i).1.2) n ∧
  x.2.1.Is (fun i => (f i).2.1) n ∧ x.2.2.Is (fun i => (f i).2.2) n

def conv4 (p k : ℕ) (x y : Four Pack) : D :=
  let term := fun a b => (raw a b).atB k
  D.rnd ((term x.1.1 y.1.1, (term x.1.1 y.1.2).add (term x.1.2 y.1.1)),
    ((term x.1.1 y.2.1).add (term x.2.1 y.1.1),
      (((term x.1.1 y.2.2).add (term x.1.2 y.2.1)).add
        (term x.2.1 y.1.2)).add (term x.2.2 y.1.1))) p

theorem is_atB {x : Pack} {f : ℕ → B} {n k : ℕ} (hx : x.Is f n) (hk : k < n) :
    x.atB k = f k := by
  obtain ⟨hp,hn,hr,_⟩ := hx k hk
  rw [atB,hp,hn,hr,show ((f k).c.toNat:ℤ) - ((-(f k).c).toNat:ℤ) = (f k).c by omega]

theorem is_read4 {x : Four Pack} {f : ℕ → D} {n k : ℕ} (hx : Is4 x f n) (hk : k < n) :
    read4 x k = f k := by
  rw [read4,is_atB hx.1 hk,is_atB hx.2.1 hk,is_atB hx.2.2.1 hk,is_atB hx.2.2.2 hk]

end Pack
end HHQ
