import HHEnclosePack

/-!
# Encoding and checking coefficient packs

A degree bound and the three digit bounds are checked on the input side.
Every digit of a packed operand then represents its intended integer.
-/

namespace HHQ.Pack
set_option exponentiation.threshold 512
set_option maxRecDepth 4096
open HHAlg

def encode (f : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f j + (encode f (j+1) n <<< 480)

def of (f : ℕ → B) (n : ℕ) : Pack :=
  ⟨encode (fun i => (f i).c.toNat) 0 n,
   encode (fun i => (-(f i).c).toNat) 0 n,
   encode (fun i => (f i).r.toNat) 0 n⟩

def of4 (f : ℕ → D) (n : ℕ) : Four Pack :=
  ((of (fun i => (f i).1.1) n,of (fun i => (f i).1.2) n),
   (of (fun i => (f i).2.1) n,of (fun i => (f i).2.2) n))

def fits (b : B) : Bool :=
  decide (b.c.toNat ≤ bound ∧ (-b.c).toNat ≤ bound ∧ 0 ≤ b.r ∧ b.r.toNat ≤ bound)

def check (f : ℕ → B) (n : ℕ) : Bool := (List.range n).all (fun i => fits (f i))

def check4 (f : ℕ → D) (n : ℕ) : Bool :=
  check (fun i => (f i).1.1) n && check (fun i => (f i).1.2) n &&
    check (fun i => (f i).2.1) n && check (fun i => (f i).2.2) n

end HHQ.Pack
