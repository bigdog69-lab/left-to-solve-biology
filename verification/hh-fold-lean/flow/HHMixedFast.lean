import HHDyadicSplitDefs
import HHTrialFast2
import HHMixedCheck

/-! Packed products for a full mixed trial step. -/
namespace HHMixed
open HHQ HHAlg HHTrial

def mul (p : ℕ) (f g : ℕ → D) (k : ℕ) : D :=
  if Pack.check4 f 25 && Pack.check4 g 25 then
    Pack.conv4 p k (Pack.of4 f 25) (Pack.of4 g 25)
  else D.conv p f g k

def memo (f : ℕ → D) (k : ℕ) : D := ((List.range 25).map f)[k]?.getD D.zero

def prodF (p : ℕ) (f g : ℕ → D) : ℕ → D := memo (mul p f g)

def factored (p : ℕ) (r : Series) (u : ℕ → D) : ℕ → D := memo fun k =>
  let d := D.delta u
  let z := fun j => (u j).1.1
  let e := Fast2.mem fun j => (d j).1.2
  let n := Fast2.mem fun j => (d j).2.1
  let w := Fast2.mem fun j => (d j).2.2
  let f := Fast2.rateF p r z
  let g := Fast2.rateF p (D.dr r) z
  let h := Fast2.rateF p (D.dr (D.dr r)) z
  ((f k, Fast2.mul p g e k), (Fast2.mul p g n k,
    (Fast2.mul p g w k).add (Fast2.mul p (Fast2.prodF p h n) e k)))

def nextU (p hn den : ℕ) (j : D) (u m n h : ℕ → D) (k : ℕ) : D :=
  let m2 := prodF p m m
  let g := prodF p (prodF p m2 m) h
  let n2 := prodF p n n
  let a := mul p g (D.shift (-115) p u) k
  let b := mul p (prodF p n2 n2) (D.shift 12 p u) k
  let c := D.add (D.add (D.times a (-1200)) (D.times b (-360))) (D.times (u k) (-3))
  let d := if k = 0 then D.add (D.add c (D.times j 10)) (D.scalar (rat p 31839 1000)) else c
  D.scale d hn (10*(k+1)*den)

def nextGate (p hn den : ℕ) (v a b : ℕ → D) (k : ℕ) : D :=
  D.scale (D.sub (a k) (mul p b v k)) hn ((k+1)*den)

def Table.passesF (A : Table) (p hn den : ℕ) (j : D) (rs : HHMixed.Rates) (k : ℕ) : Bool :=
  let v := fun i => factored p (rs i) A.u
  decide (nextU p hn den j A.u A.m A.n A.h k = A.u (k+1) ∧
    nextGate p hn den A.m (v 2) (v 3) k = A.m (k+1) ∧
    nextGate p hn den A.n (v 0) (v 1) k = A.n (k+1) ∧
    nextGate p hn den A.h (v 4) (v 5) k = A.h (k+1))

end HHMixed
