import HHFastExp

/-! Natural number enclosures for the positive exponential moments. The
argument is a signed rational. A clipped lower center remains valid since
the exact moments are nonnegative. -/
namespace HHQ
open HHRate

structure NBall where
  c : ℕ
  r : ℕ
  deriving Repr

namespace NBall
def box (b : NBall) : B := ⟨b.c,b.r⟩
def clip (b : B) : NBall := ⟨b.c.toNat,b.r.toNat⟩

def advance (e : NBall) (a b d j : ℕ) (y : NBall) : NBall :=
  ⟨(d*e.c + b*y.c - a*y.c)/(j*d),(d*e.r + (a+b)*y.r)/(j*d)+2⟩

def reverse (p : ℕ) (e : NBall) (a b d N : ℕ) : ℕ → NBall
  | 0 => ⟨0,max (2^p) (e.c+e.r)⟩
  | i+1 => advance e a b d (N-i) (reverse p e a b d N i)

def moment (p : ℕ) (e : B) (n : ℤ) (d N k : ℕ) : NBall :=
  let m := reverse p (clip e) n.toNat (-n).toNat d N (N-k)
  ⟨m.c / k.factorial, m.r / k.factorial + 2⟩

end NBall
namespace Piece

def endpointNat (w : Piece) (p : ℕ) (a d v : ℤ) : B :=
  Fast.expQ (p+64) w.expN w.expS (a*2^p-v) (d*2^p)

def exNat (w : Piece) (p : ℕ) (a d : ℤ) : B :=
  B.enclose (w.endpointNat p a d w.hi) (w.endpointNat p a d w.lo) 64

def xhNat (w : Piece) (p : ℕ) := w.exNat p 30 10
def bnNat (w : Piece) (p : ℕ) := w.exNat p 0 80
def bmNat (w : Piece) (p : ℕ) := w.exNat p 0 18
def ahNat (w : Piece) (p : ℕ) := w.exNat p 0 20

def ecoNat (w : Piece) (p : ℕ) (a v : ℤ) (k : ℕ) : B :=
  if k ≤ w.ecoN then (NBall.moment (p+64) (w.endpointNat p a 10 v) (a*2^p-v)
    (10*2^p) w.ecoN k).box else w.eco p a v k

def enNat (w : Piece) (p k : ℕ) : B :=
  B.enclose (w.ecoNat p 10 w.hi k) (w.ecoNat p 10 w.lo k) 64
def emNat (w : Piece) (p k : ℕ) : B :=
  B.enclose (w.ecoNat p 25 w.hi k) (w.ecoNat p 25 w.lo k) 64
end Piece
end HHQ
