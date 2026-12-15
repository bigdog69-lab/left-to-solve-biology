import HHTrial
import HHEncode
namespace HHTrial.Fast2
open HHQ
def mul (p : ℕ) (f g : Series) (k : ℕ) : B :=
  if Pack.check f 25 && Pack.check g 25 then
    Pack.conv p k (Pack.of f 25) (Pack.of g 25)
  else prod p f g k

def mem (f : Series) (k : ℕ) : B := ((List.range 25).map f)[k]?.getD B.zero

def prodF (p : ℕ) (f g : Series) : Series := mem (mul p f g)

def powersF (p : ℕ) (u : Series) : ℕ → Series
  | 0 => mem (delta u)
  | n+1 => mem fun k => if k<n+2 then B.zero else mul p (mem (delta u)) (powersF p u n) k

def rateF (p : ℕ) (r u : Series) : Series := mem fun k =>
  if k = 0 then r 0 else B.dot p k (fun j => r (j+1)) (fun j => powersF p u j k)

def nextUF (p hn den : ℕ) (j : B) (u m n h : Series) (k : ℕ) : B :=
  let m2 := prodF p m m
  let g := prodF p (prodF p m2 m) h
  let n2 := prodF p n n
  let a := mul p g (shift (-115) p u) k
  let b := mul p (prodF p n2 n2) (shift 12 p u) k
  let c := ((times a (-1200)).add (times b (-360))).add (times (u k) (-3))
  let d := if k = 0 then (c.add (times j 10)).add (rat p 31839 1000) else c
  d.scale hn (10*(k+1)*den)

def nextGateF (p hn den : ℕ) (u v a b : Series) (k : ℕ) : B :=
  ((rateF p a u k).sub (mul p (rateF p b u) v k)).scale hn ((k+1)*den)

def passesF (p hn den : ℕ) (j : B) (u m n h : Series) (rs : Fin 6 → Series)
    (k : ℕ) : Bool :=
  decide (nextUF p hn den j u m n h k = u (k+1) ∧
    nextGateF p hn den u m (rs 2) (rs 3) k = m (k+1) ∧
    nextGateF p hn den u n (rs 0) (rs 1) k = n (k+1) ∧
    nextGateF p hn den u h (rs 4) (rs 5) k = h (k+1))


end HHTrial.Fast2
