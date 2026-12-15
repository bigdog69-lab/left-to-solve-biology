import HHEncode
namespace HHQ.Pack

def plus (x y : Pack) : Pack := ⟨x.pos+y.pos,x.neg+y.neg,x.rad+y.rad⟩

def weight (a : B) : Pack := ⟨a.c.toNat,(-a.c).toNat,a.r.toNat⟩

def weighted (r : ℕ → B) (q : ℕ → Pack) : ℕ → Pack
  | 0 => ⟨0,0,0⟩
  | n+1 => plus (weighted r q n) (raw (weight (r n)) (q n))

end HHQ.Pack
