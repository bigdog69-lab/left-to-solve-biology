import HHDyadicDot
import HHBundle

namespace HHTrial
open HHQ
abbrev Series := ℕ → B

def shift (n : ℤ) (p : ℕ) (f : Series) (k : ℕ) : B :=
  if k = 0 then (f 0).add ⟨n*2^p,0⟩ else f k

def delta (u : Series) (k : ℕ) : B :=
  if k=0 then B.zero else (u k).scale 1 16

def prod (p : ℕ) (f g : Series) (k : ℕ) := B.conv p k f g

def powers (p : ℕ) (u : Series) : ℕ → Series
  | 0 => delta u
  | n+1 => fun k => if k<n+2 then B.zero else prod p (delta u) (powers p u n) k

def rate (p : ℕ) (r u : Series) (k : ℕ) : B :=
  if k = 0 then r 0 else B.dot p k (fun j => r (j+1)) (fun j => powers p u j k)

def times (b : B) (n : ℤ) : B := ⟨b.c*n,b.r*|n|⟩

def nextU (p hn den : ℕ) (j : B) (u m n h : Series) (k : ℕ) : B :=
  let m2 := prod p m m
  let g := prod p (prod p m2 m) h
  let n2 := prod p n n
  let a := prod p g (shift (-115) p u) k
  let b := prod p (prod p n2 n2) (shift 12 p u) k
  let c := ((times a (-1200)).add (times b (-360))).add (times (u k) (-3))
  let d := if k = 0 then (c.add (times j 10)).add (rat p 31839 1000) else c
  d.scale hn (10*(k+1)*den)

def nextGate (p hn den : ℕ) (u v a b : Series) (k : ℕ) : B :=
  ((rate p a u k).sub (prod p (rate p b u) v k)).scale hn ((k+1)*den)

def passes (p hn den : ℕ) (j : B) (u m n h : Series) (rs : Fin 6 → Series)
    (k : ℕ) : Bool :=
  decide (nextU p hn den j u m n h k = u (k+1) ∧
    nextGate p hn den u m (rs 2) (rs 3) k = m (k+1) ∧
    nextGate p hn den u n (rs 0) (rs 1) k = n (k+1) ∧
    nextGate p hn den u h (rs 4) (rs 5) k = h (k+1))

end HHTrial
