import Statements.«ctln-target-free-clique-smallest-counterexample»
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- CTLN target-free clique problem, part (a).
For a positive equilibrium with five active neurons, any missing arc
forces an active Jacobian root with real part at least (δ−ε)/2.

Main results: Five.instability and Five.five_clique.
The certificate is checked by kernel reduction. No external data,
native computation, or real-parameter sampling is needed.
See also Nine.witness and Nine.part_b for part (b). -/

namespace Five

def bit (a j : ℕ) : ℕ := (a >>> j) % 2
def rows (a b c d e : ℕ) : Fin 5 → ℕ := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e
def decode (r : Fin 5 → ℕ) (i j : Fin 5) : ℤ := (bit (r i) j.val : ℤ)
def clash (i a b : ℕ) : Bool := ((a ||| (1 <<< i)) &&& b) == (a ||| (1 <<< i))
end Five

namespace Five

def pack (f : Fin 5 → ℕ) : ℕ :=
  f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4

def flipCol (i j : Fin 5) (a : ℕ) : ℕ :=
  pack fun k => bit a ((Equiv.swap i j) k).val

def score (r : Fin 5 → ℕ) : ℕ :=
  (((r 0 * 32 + r 1) * 32 + r 2) * 32 + r 3) * 32 + r 4

/- A canonical representative maximizes the base-32 score. At step n
compare only prefixes fully determined after the first n+1 rows.
Each swap is a simultaneous relabeling of sources and targets. -/
def keep0 (a : ℕ) : Bool :=
  bit a 0 == 0 &&
  decide (flipCol 1 2 a ≤ a) &&
  decide (flipCol 1 3 a ≤ a) &&
  decide (flipCol 1 4 a ≤ a) &&
  decide (flipCol 2 3 a ≤ a) &&
  decide (flipCol 2 4 a ≤ a) &&
  decide (flipCol 3 4 a ≤ a)

def keep1 (a b : ℕ) : Bool :=
  bit b 1 == 0 &&
  !clash 1 b a &&
  !clash 0 a b &&
  decide ((flipCol 2 3 a * 32 + flipCol 2 3 b) ≤ (a * 32 + b)) &&
  decide ((flipCol 2 4 a * 32 + flipCol 2 4 b) ≤ (a * 32 + b)) &&
  decide ((flipCol 3 4 a * 32 + flipCol 3 4 b) ≤ (a * 32 + b)) &&
  decide (flipCol 0 1 b ≤ a)

def keep2 (a b c : ℕ) : Bool :=
  bit c 2 == 0 &&
  !clash 2 c a &&
  !clash 0 a c &&
  !clash 2 c b &&
  !clash 1 b c &&
  decide (((flipCol 3 4 a * 32 + flipCol 3 4 b) * 32 + flipCol 3 4 c) ≤ ((a * 32 + b) * 32 + c)) &&
  decide (flipCol 0 2 c ≤ a) &&
  decide ((flipCol 1 2 a * 32 + flipCol 1 2 c) ≤ (a * 32 + b))

def keep3 (a b c d : ℕ) : Bool :=
  bit d 3 == 0 &&
  !clash 3 d a &&
  !clash 0 a d &&
  !clash 3 d b &&
  !clash 1 b d &&
  !clash 3 d c &&
  !clash 2 c d &&
  decide (flipCol 0 3 d ≤ a) &&
  decide ((flipCol 1 3 a * 32 + flipCol 1 3 d) ≤ (a * 32 + b)) &&
  decide (((flipCol 2 3 a * 32 + flipCol 2 3 b) * 32 + flipCol 2 3 d) ≤ ((a * 32 + b) * 32 + c))

def keep4 (a b c d e : ℕ) : Bool :=
  bit e 4 == 0 &&
  !clash 4 e a &&
  !clash 0 a e &&
  !clash 4 e b &&
  !clash 1 b e &&
  !clash 4 e c &&
  !clash 2 c e &&
  !clash 4 e d &&
  !clash 3 d e &&
  decide (flipCol 0 4 e ≤ a) &&
  decide ((flipCol 1 4 a * 32 + flipCol 1 4 e) ≤ (a * 32 + b)) &&
  decide (((flipCol 2 4 a * 32 + flipCol 2 4 b) * 32 + flipCol 2 4 e) ≤ ((a * 32 + b) * 32 + c)) &&
  decide ((((flipCol 3 4 a * 32 + flipCol 3 4 b) * 32 + flipCol 3 4 c) * 32 + flipCol 3 4 e) ≤ (((a * 32 + b) * 32 + c) * 32 + d))

end Five

namespace Five

/- Laplace expansion with explicit arguments allows the kernel to share
identical minors across the branches of the expansion. -/

def det2 (a00 a01 a10 a11 : ℤ) : ℤ :=
  a00*a11 - a01*a10

def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) : ℤ :=
  a00 * det2 a11 a12 a21 a22
    - a01 * det2 a10 a12 a20 a22
    + a02 * det2 a10 a11 a20 a21

def det4 (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ℤ) : ℤ :=
  a00 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33
    - a01 * det3 a10 a12 a13 a20 a22 a23 a30 a32 a33
    + a02 * det3 a10 a11 a13 a20 a21 a23 a30 a31 a33
    - a03 * det3 a10 a11 a12 a20 a21 a22 a30 a31 a32

def det5 (a00 a01 a02 a03 a04 a10 a11 a12 a13 a14 a20 a21 a22 a23 a24 a30 a31 a32 a33 a34 a40 a41 a42 a43 a44 : ℤ) : ℤ :=
  a00 * det4 a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44
    - a01 * det4 a10 a12 a13 a14 a20 a22 a23 a24 a30 a32 a33 a34 a40 a42 a43 a44
    + a02 * det4 a10 a11 a13 a14 a20 a21 a23 a24 a30 a31 a33 a34 a40 a41 a43 a44
    - a03 * det4 a10 a11 a12 a14 a20 a21 a22 a24 a30 a31 a32 a34 a40 a41 a42 a44
    + a04 * det4 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 a40 a41 a42 a43

def detI (N : Fin 5 → Fin 5 → ℤ) (z t : ℤ) : ℤ :=
  det5
    (z+1+2*N 0 0+t) (2*N 0 1+t) (2*N 0 2+t) (2*N 0 3+t) (2*N 0 4+t)
    (2*N 1 0+t) (z+1+2*N 1 1+t) (2*N 1 2+t) (2*N 1 3+t) (2*N 1 4+t)
    (2*N 2 0+t) (2*N 2 1+t) (z+1+2*N 2 2+t) (2*N 2 3+t) (2*N 2 4+t)
    (2*N 3 0+t) (2*N 3 1+t) (2*N 3 2+t) (z+1+2*N 3 3+t) (2*N 3 4+t)
    (2*N 4 0+t) (2*N 4 1+t) (2*N 4 2+t) (2*N 4 3+t) (z+1+2*N 4 4+t)

/- Choose B = 2^36.  At z = B^2 and t = B, each power of z has
two balanced digits, the intercept and slope of its affine coefficient.
The interpolation bounds below rule out carries between these digits. -/
def digit : ℤ → ℕ → ℤ
  | v, 0 => (v + 34359738368) % 68719476736 - 34359738368
  | v, j+1 => digit ((v + 34359738368) / 68719476736) j

def extract (N : Fin 5 → Fin 5 → ℤ) : ℕ → ℤ :=
  digit (24 * detI N 4722366482869645213696 68719476736)

abbrev Quad := ℤ × ℤ × ℤ
abbrev Cubic := ℤ × Quad
abbrev Quartic := ℤ × Cubic

def le1 (a : ℤ × ℤ) : Bool := decide (a.1 ≤ 0) && decide (a.2 ≤ 0)
def le2 (a : Quad) : Bool := decide (a.1 ≤ 0) && le1 a.2
def le3 (a : Cubic) : Bool := decide (a.1 ≤ 0) && le2 a.2
def le4 (a : Quartic) : Bool := decide (a.1 ≤ 0) && le3 a.2

def mulSub (a b c : ℤ × ℤ) : Quad :=
  (a.1*b.1-24*c.1, a.1*b.2+a.2*b.1-24*c.2, a.2*b.2)

def mul2 (a : ℤ × ℤ) (p : Quad) : Cubic :=
  (a.1*p.1, a.1*p.2.1+a.2*p.1, a.1*p.2.2+a.2*p.2.1, a.2*p.2.2)

def sub3 (p q : Cubic) : Cubic :=
  (p.1-q.1, p.2.1-q.2.1, p.2.2.1-q.2.2.1, p.2.2.2-q.2.2.2)

def mul3 (a : ℤ × ℤ) (p : Cubic) : Quartic :=
  (a.1*p.1, a.1*p.2.1+a.2*p.1, a.1*p.2.2.1+a.2*p.2.1,
    a.1*p.2.2.2+a.2*p.2.2.1, a.2*p.2.2.2)

def sub4 (p q : Quartic) : Quartic :=
  (p.1-q.1, p.2.1-q.2.1, p.2.2.1-q.2.2.1, p.2.2.2.1-q.2.2.2.1, p.2.2.2.2-q.2.2.2.2)

def extend2 (p : Quad) : Cubic := (24*p.1, 24*p.2.1, 24*p.2.2, 0)

/-- A coefficient or a Hurwitz determinant is nonpositive for every t ≥ 0.
Inputs are scaled by 24, so the j-th Hurwitz determinant uses scale 24^j. -/
def obstruction (a b c d e : ℤ × ℤ) : Bool :=
  let h₂ := mulSub a b c
  let q := mulSub a d e
  let h₃ := sub3 (mul2 c h₂) (mul2 a q)
  let r := sub3 (mul2 b h₂) (extend2 q)
  let h₄ := sub4 (mul3 d h₃) (mul3 e r)
  le1 e || le1 b || le1 c || le1 d || le2 h₂ || le3 h₃ || le4 h₄

def spectral (N : Fin 5 → Fin 5 → ℤ) : Bool :=
  let f := extract N
  obstruction (f 8, f 9) (f 6, f 7) (f 4, f 5) (f 2, f 3) (f 0, f 1)

def twins (r : Fin 5 → ℕ) (s u v k : Fin 5) : Bool :=
  (r s == 1 <<< u.val) && (r u == r v) &&
    (r k == ((1 <<< s.val) ||| (1 <<< v.val))) && (s != v)

/-- A short list of candidate witnesses for the equal-row obstruction.
Any selected witness is checked directly against the input rows. -/
def exceptional (r : Fin 5 → ℕ) : Bool :=
  twins r 0 4 1 2 ||
  twins r 0 4 2 3 ||
  twins r 0 4 3 1 ||
  twins r 3 0 1 4 ||
  twins r 3 1 0 2 ||
  twins r 3 0 1 2 ||
  twins r 4 2 1 3 ||
  twins r 4 1 2 3 ||
  twins r 1 4 3 2 ||
  twins r 4 2 3 0 ||
  twins r 3 2 4 0 ||
  twins r 2 3 4 1

def walk (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && walk f n

def tailCheck (a b c : ℕ) : Bool :=
  walk (fun d => !keep3 a b c d ||
    walk (fun e => !keep4 a b c d e ||
      ((a+b+c+d+e == 0) || exceptional (rows a b c d e) ||
        spectral (decode (rows a b c d e)))) 32) 32

end Five

namespace Five

set_option maxRecDepth 8000
set_option maxHeartbeats 0

/- Each row uses five bits. These are the surviving three-row prefixes.
The kernel checks coverage below, as well as every completion of each
listed prefix. Separate proof terms keep each kernel computation small. -/
def prefixes : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (16, 0, 0), (16, 1, 0), (16, 1, 1),
   (16, 8, 0), (16, 8, 1), (16, 8, 2), (16, 8, 3),
   (16, 8, 8), (16, 9, 0), (16, 9, 1), (16, 9, 2),
   (16, 9, 3), (16, 9, 8), (16, 9, 9), (16, 12, 1),
   (16, 12, 2), (16, 12, 3), (16, 12, 9), (16, 12, 10),
   (16, 13, 2), (16, 13, 3), (16, 13, 10), (16, 13, 11),
   (16, 16, 0), (16, 16, 1), (16, 16, 2), (16, 16, 3),
   (16, 16, 8), (16, 16, 9), (16, 16, 10), (16, 16, 11),
   (16, 16, 16), (24, 0, 0), (24, 1, 0), (24, 1, 1),
   (24, 4, 1), (24, 4, 2), (24, 5, 2), (24, 5, 3),
   (24, 16, 0), (24, 16, 1), (24, 16, 2), (24, 16, 3),
   (24, 16, 8), (24, 16, 9), (24, 16, 10), (24, 16, 11),
   (24, 16, 16), (24, 17, 0), (24, 17, 1), (24, 17, 2),
   (24, 17, 3), (24, 17, 8), (24, 17, 9), (24, 17, 10),
   (24, 17, 11), (24, 17, 16), (24, 17, 17), (24, 20, 1),
   (24, 20, 2), (24, 20, 3), (24, 20, 8), (24, 20, 9),
   (24, 20, 10), (24, 20, 11), (24, 20, 17), (24, 20, 18),
   (24, 21, 2), (24, 21, 3), (24, 21, 8), (24, 21, 9),
   (24, 21, 10), (24, 21, 11), (24, 21, 18), (24, 21, 19),
   (24, 24, 0), (24, 24, 1), (24, 24, 2), (24, 24, 3),
   (24, 24, 16), (24, 24, 17), (24, 24, 18), (24, 24, 19),
   (24, 24, 24), (28, 0, 1), (28, 0, 17), (28, 0, 25),
   (28, 1, 1), (28, 1, 2), (28, 1, 17), (28, 1, 18),
   (28, 1, 25), (28, 1, 26), (28, 16, 1), (28, 16, 2),
   (28, 16, 3), (28, 16, 9), (28, 16, 10), (28, 16, 11),
   (28, 16, 17), (28, 16, 25), (28, 17, 1), (28, 17, 2),
   (28, 17, 3), (28, 17, 9), (28, 17, 10), (28, 17, 11),
   (28, 17, 17), (28, 17, 18), (28, 17, 25), (28, 17, 26),
   (28, 24, 1), (28, 24, 2), (28, 24, 3), (28, 24, 17),
   (28, 24, 18), (28, 24, 19), (28, 24, 25), (28, 25, 1),
   (28, 25, 2), (28, 25, 3), (28, 25, 17), (28, 25, 18),
   (28, 25, 19), (28, 25, 25), (28, 25, 26), (28, 28, 1),
   (28, 28, 2), (28, 28, 3), (28, 28, 17), (28, 28, 18),
   (28, 28, 19), (28, 28, 25), (28, 28, 26), (30, 1, 1),
   (30, 17, 1), (30, 17, 3), (30, 17, 9), (30, 17, 11),
   (30, 17, 17), (30, 25, 1), (30, 25, 3), (30, 25, 17),
   (30, 25, 19), (30, 25, 25), (30, 29, 3), (30, 29, 19),
   (30, 29, 27)]

theorem prefix_search :
    walk (fun a => !keep0 a ||
      walk (fun b => !keep1 a b ||
        walk (fun c => !keep2 a b c || prefixes.contains (a,b,c)) 32) 32) 32 = true := by
  decide +kernel

/- Each proof is a small definition so Lean elaborates the checks
synchronously. The kernel verifies every one by reduction. -/
section Batch
set_option linter.defProp false

private def test0 : tailCheck 0 0 0 = true := by decide +kernel
private def test1 : tailCheck 16 0 0 = true := by decide +kernel
private def test2 : tailCheck 16 1 0 = true := by decide +kernel
private def test3 : tailCheck 16 1 1 = true := by decide +kernel
private def test4 : tailCheck 16 8 0 = true := by decide +kernel
private def test5 : tailCheck 16 8 1 = true := by decide +kernel
private def test6 : tailCheck 16 8 2 = true := by decide +kernel
private def test7 : tailCheck 16 8 3 = true := by decide +kernel
private def test8 : tailCheck 16 8 8 = true := by decide +kernel
private def test9 : tailCheck 16 9 0 = true := by decide +kernel
private def test10 : tailCheck 16 9 1 = true := by decide +kernel
private def test11 : tailCheck 16 9 2 = true := by decide +kernel
private def test12 : tailCheck 16 9 3 = true := by decide +kernel
private def test13 : tailCheck 16 9 8 = true := by decide +kernel
private def test14 : tailCheck 16 9 9 = true := by decide +kernel
private def test15 : tailCheck 16 12 1 = true := by decide +kernel
private def test16 : tailCheck 16 12 2 = true := by decide +kernel
private def test17 : tailCheck 16 12 3 = true := by decide +kernel
private def test18 : tailCheck 16 12 9 = true := by decide +kernel
private def test19 : tailCheck 16 12 10 = true := by decide +kernel
private def test20 : tailCheck 16 13 2 = true := by decide +kernel
private def test21 : tailCheck 16 13 3 = true := by decide +kernel
private def test22 : tailCheck 16 13 10 = true := by decide +kernel
private def test23 : tailCheck 16 13 11 = true := by decide +kernel
private def test24 : tailCheck 16 16 0 = true := by decide +kernel
private def test25 : tailCheck 16 16 1 = true := by decide +kernel
private def test26 : tailCheck 16 16 2 = true := by decide +kernel
private def test27 : tailCheck 16 16 3 = true := by decide +kernel
private def test28 : tailCheck 16 16 8 = true := by decide +kernel
private def test29 : tailCheck 16 16 9 = true := by decide +kernel
private def test30 : tailCheck 16 16 10 = true := by decide +kernel
private def test31 : tailCheck 16 16 11 = true := by decide +kernel
private def test32 : tailCheck 16 16 16 = true := by decide +kernel
private def test33 : tailCheck 24 0 0 = true := by decide +kernel
private def test34 : tailCheck 24 1 0 = true := by decide +kernel
private def test35 : tailCheck 24 1 1 = true := by decide +kernel
private def test36 : tailCheck 24 4 1 = true := by decide +kernel
private def test37 : tailCheck 24 4 2 = true := by decide +kernel
private def test38 : tailCheck 24 5 2 = true := by decide +kernel
private def test39 : tailCheck 24 5 3 = true := by decide +kernel
private def test40 : tailCheck 24 16 0 = true := by decide +kernel
private def test41 : tailCheck 24 16 1 = true := by decide +kernel
private def test42 : tailCheck 24 16 2 = true := by decide +kernel
private def test43 : tailCheck 24 16 3 = true := by decide +kernel
private def test44 : tailCheck 24 16 8 = true := by decide +kernel
private def test45 : tailCheck 24 16 9 = true := by decide +kernel
private def test46 : tailCheck 24 16 10 = true := by decide +kernel
private def test47 : tailCheck 24 16 11 = true := by decide +kernel
private def test48 : tailCheck 24 16 16 = true := by decide +kernel
private def test49 : tailCheck 24 17 0 = true := by decide +kernel
private def test50 : tailCheck 24 17 1 = true := by decide +kernel
private def test51 : tailCheck 24 17 2 = true := by decide +kernel
private def test52 : tailCheck 24 17 3 = true := by decide +kernel
private def test53 : tailCheck 24 17 8 = true := by decide +kernel
private def test54 : tailCheck 24 17 9 = true := by decide +kernel
private def test55 : tailCheck 24 17 10 = true := by decide +kernel
private def test56 : tailCheck 24 17 11 = true := by decide +kernel
private def test57 : tailCheck 24 17 16 = true := by decide +kernel
private def test58 : tailCheck 24 17 17 = true := by decide +kernel
private def test59 : tailCheck 24 20 1 = true := by decide +kernel
private def test60 : tailCheck 24 20 2 = true := by decide +kernel
private def test61 : tailCheck 24 20 3 = true := by decide +kernel
private def test62 : tailCheck 24 20 8 = true := by decide +kernel
private def test63 : tailCheck 24 20 9 = true := by decide +kernel
private def test64 : tailCheck 24 20 10 = true := by decide +kernel
private def test65 : tailCheck 24 20 11 = true := by decide +kernel
private def test66 : tailCheck 24 20 17 = true := by decide +kernel
private def test67 : tailCheck 24 20 18 = true := by decide +kernel
private def test68 : tailCheck 24 21 2 = true := by decide +kernel
private def test69 : tailCheck 24 21 3 = true := by decide +kernel
private def test70 : tailCheck 24 21 8 = true := by decide +kernel
private def test71 : tailCheck 24 21 9 = true := by decide +kernel
private def test72 : tailCheck 24 21 10 = true := by decide +kernel
private def test73 : tailCheck 24 21 11 = true := by decide +kernel
private def test74 : tailCheck 24 21 18 = true := by decide +kernel
private def test75 : tailCheck 24 21 19 = true := by decide +kernel
private def test76 : tailCheck 24 24 0 = true := by decide +kernel
private def test77 : tailCheck 24 24 1 = true := by decide +kernel
private def test78 : tailCheck 24 24 2 = true := by decide +kernel
private def test79 : tailCheck 24 24 3 = true := by decide +kernel
private def test80 : tailCheck 24 24 16 = true := by decide +kernel
private def test81 : tailCheck 24 24 17 = true := by decide +kernel
private def test82 : tailCheck 24 24 18 = true := by decide +kernel
private def test83 : tailCheck 24 24 19 = true := by decide +kernel
private def test84 : tailCheck 24 24 24 = true := by decide +kernel
private def test85 : tailCheck 28 0 1 = true := by decide +kernel
private def test86 : tailCheck 28 0 17 = true := by decide +kernel
private def test87 : tailCheck 28 0 25 = true := by decide +kernel
private def test88 : tailCheck 28 1 1 = true := by decide +kernel
private def test89 : tailCheck 28 1 2 = true := by decide +kernel
private def test90 : tailCheck 28 1 17 = true := by decide +kernel
private def test91 : tailCheck 28 1 18 = true := by decide +kernel
private def test92 : tailCheck 28 1 25 = true := by decide +kernel
private def test93 : tailCheck 28 1 26 = true := by decide +kernel
private def test94 : tailCheck 28 16 1 = true := by decide +kernel
private def test95 : tailCheck 28 16 2 = true := by decide +kernel
private def test96 : tailCheck 28 16 3 = true := by decide +kernel
private def test97 : tailCheck 28 16 9 = true := by decide +kernel
private def test98 : tailCheck 28 16 10 = true := by decide +kernel
private def test99 : tailCheck 28 16 11 = true := by decide +kernel
private def test100 : tailCheck 28 16 17 = true := by decide +kernel
private def test101 : tailCheck 28 16 25 = true := by decide +kernel
private def test102 : tailCheck 28 17 1 = true := by decide +kernel
private def test103 : tailCheck 28 17 2 = true := by decide +kernel
private def test104 : tailCheck 28 17 3 = true := by decide +kernel
private def test105 : tailCheck 28 17 9 = true := by decide +kernel
private def test106 : tailCheck 28 17 10 = true := by decide +kernel
private def test107 : tailCheck 28 17 11 = true := by decide +kernel
private def test108 : tailCheck 28 17 17 = true := by decide +kernel
private def test109 : tailCheck 28 17 18 = true := by decide +kernel
private def test110 : tailCheck 28 17 25 = true := by decide +kernel
private def test111 : tailCheck 28 17 26 = true := by decide +kernel
private def test112 : tailCheck 28 24 1 = true := by decide +kernel
private def test113 : tailCheck 28 24 2 = true := by decide +kernel
private def test114 : tailCheck 28 24 3 = true := by decide +kernel
private def test115 : tailCheck 28 24 17 = true := by decide +kernel
private def test116 : tailCheck 28 24 18 = true := by decide +kernel
private def test117 : tailCheck 28 24 19 = true := by decide +kernel
private def test118 : tailCheck 28 24 25 = true := by decide +kernel
private def test119 : tailCheck 28 25 1 = true := by decide +kernel
private def test120 : tailCheck 28 25 2 = true := by decide +kernel
private def test121 : tailCheck 28 25 3 = true := by decide +kernel
private def test122 : tailCheck 28 25 17 = true := by decide +kernel
private def test123 : tailCheck 28 25 18 = true := by decide +kernel
private def test124 : tailCheck 28 25 19 = true := by decide +kernel
private def test125 : tailCheck 28 25 25 = true := by decide +kernel
private def test126 : tailCheck 28 25 26 = true := by decide +kernel
private def test127 : tailCheck 28 28 1 = true := by decide +kernel
private def test128 : tailCheck 28 28 2 = true := by decide +kernel
private def test129 : tailCheck 28 28 3 = true := by decide +kernel
private def test130 : tailCheck 28 28 17 = true := by decide +kernel
private def test131 : tailCheck 28 28 18 = true := by decide +kernel
private def test132 : tailCheck 28 28 19 = true := by decide +kernel
private def test133 : tailCheck 28 28 25 = true := by decide +kernel
private def test134 : tailCheck 28 28 26 = true := by decide +kernel
private def test135 : tailCheck 30 1 1 = true := by decide +kernel
private def test136 : tailCheck 30 17 1 = true := by decide +kernel
private def test137 : tailCheck 30 17 3 = true := by decide +kernel
private def test138 : tailCheck 30 17 9 = true := by decide +kernel
private def test139 : tailCheck 30 17 11 = true := by decide +kernel
private def test140 : tailCheck 30 17 17 = true := by decide +kernel
private def test141 : tailCheck 30 25 1 = true := by decide +kernel
private def test142 : tailCheck 30 25 3 = true := by decide +kernel
private def test143 : tailCheck 30 25 17 = true := by decide +kernel
private def test144 : tailCheck 30 25 19 = true := by decide +kernel
private def test145 : tailCheck 30 25 25 = true := by decide +kernel
private def test146 : tailCheck 30 29 3 = true := by decide +kernel
private def test147 : tailCheck 30 29 19 = true := by decide +kernel
private def test148 : tailCheck 30 29 27 = true := by decide +kernel

end Batch

private def passed (p : ℕ × ℕ × ℕ) : Prop := tailCheck p.1 p.2.1 p.2.2 = true

private theorem joinTest {a b c : ℕ} {l : List (ℕ × ℕ × ℕ)}
    (h : tailCheck a b c = true) (hl : ∀ p ∈ l, passed p) :
    ∀ p ∈ (a,b,c)::l, passed p := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hmem
  · exact h
  · exact hl p hmem

theorem table_checked : ∀ p ∈ prefixes, tailCheck p.1 p.2.1 p.2.2 = true :=
  joinTest test0 (
  joinTest test1 (
  joinTest test2 (
  joinTest test3 (
  joinTest test4 (
  joinTest test5 (
  joinTest test6 (
  joinTest test7 (
  joinTest test8 (
  joinTest test9 (
  joinTest test10 (
  joinTest test11 (
  joinTest test12 (
  joinTest test13 (
  joinTest test14 (
  joinTest test15 (
  joinTest test16 (
  joinTest test17 (
  joinTest test18 (
  joinTest test19 (
  joinTest test20 (
  joinTest test21 (
  joinTest test22 (
  joinTest test23 (
  joinTest test24 (
  joinTest test25 (
  joinTest test26 (
  joinTest test27 (
  joinTest test28 (
  joinTest test29 (
  joinTest test30 (
  joinTest test31 (
  joinTest test32 (
  joinTest test33 (
  joinTest test34 (
  joinTest test35 (
  joinTest test36 (
  joinTest test37 (
  joinTest test38 (
  joinTest test39 (
  joinTest test40 (
  joinTest test41 (
  joinTest test42 (
  joinTest test43 (
  joinTest test44 (
  joinTest test45 (
  joinTest test46 (
  joinTest test47 (
  joinTest test48 (
  joinTest test49 (
  joinTest test50 (
  joinTest test51 (
  joinTest test52 (
  joinTest test53 (
  joinTest test54 (
  joinTest test55 (
  joinTest test56 (
  joinTest test57 (
  joinTest test58 (
  joinTest test59 (
  joinTest test60 (
  joinTest test61 (
  joinTest test62 (
  joinTest test63 (
  joinTest test64 (
  joinTest test65 (
  joinTest test66 (
  joinTest test67 (
  joinTest test68 (
  joinTest test69 (
  joinTest test70 (
  joinTest test71 (
  joinTest test72 (
  joinTest test73 (
  joinTest test74 (
  joinTest test75 (
  joinTest test76 (
  joinTest test77 (
  joinTest test78 (
  joinTest test79 (
  joinTest test80 (
  joinTest test81 (
  joinTest test82 (
  joinTest test83 (
  joinTest test84 (
  joinTest test85 (
  joinTest test86 (
  joinTest test87 (
  joinTest test88 (
  joinTest test89 (
  joinTest test90 (
  joinTest test91 (
  joinTest test92 (
  joinTest test93 (
  joinTest test94 (
  joinTest test95 (
  joinTest test96 (
  joinTest test97 (
  joinTest test98 (
  joinTest test99 (
  joinTest test100 (
  joinTest test101 (
  joinTest test102 (
  joinTest test103 (
  joinTest test104 (
  joinTest test105 (
  joinTest test106 (
  joinTest test107 (
  joinTest test108 (
  joinTest test109 (
  joinTest test110 (
  joinTest test111 (
  joinTest test112 (
  joinTest test113 (
  joinTest test114 (
  joinTest test115 (
  joinTest test116 (
  joinTest test117 (
  joinTest test118 (
  joinTest test119 (
  joinTest test120 (
  joinTest test121 (
  joinTest test122 (
  joinTest test123 (
  joinTest test124 (
  joinTest test125 (
  joinTest test126 (
  joinTest test127 (
  joinTest test128 (
  joinTest test129 (
  joinTest test130 (
  joinTest test131 (
  joinTest test132 (
  joinTest test133 (
  joinTest test134 (
  joinTest test135 (
  joinTest test136 (
  joinTest test137 (
  joinTest test138 (
  joinTest test139 (
  joinTest test140 (
  joinTest test141 (
  joinTest test142 (
  joinTest test143 (
  joinTest test144 (
  joinTest test145 (
  joinTest test146 (
  joinTest test147 (
  joinTest test148 (by simp)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Five

namespace Five

abbrev Graph := Fin 5 → Fin 5 → ℤ

def encode (N : Graph) (i : Fin 5) : ℕ := pack fun j => (N i j).toNat

def relabel (p : Equiv.Perm (Fin 5)) (N : Graph) : Graph := fun i j => N (p i) (p j)

private theorem unpack (f : Fin 5 → ℕ) (h : ∀ i, f i < 2) :
    pack f < 32 ∧ ∀ j : Fin 5, bit (pack f) j.val = f j := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  constructor
  · unfold pack
    omega
  · intro j
    fin_cases j
    · change bit (pack f) 0 = f 0
      norm_num [bit, pack, Nat.shiftRight_eq_div_pow]
      omega
    · change bit (pack f) 1 = f 1
      norm_num [bit, pack, Nat.shiftRight_eq_div_pow]
      omega
    · change bit (pack f) 2 = f 2
      norm_num [bit, pack, Nat.shiftRight_eq_div_pow]
      omega
    · change bit (pack f) 3 = f 3
      norm_num [bit, pack, Nat.shiftRight_eq_div_pow]
      omega
    · change bit (pack f) 4 = f 4
      norm_num [bit, pack, Nat.shiftRight_eq_div_pow]
      omega

theorem encoding {N : Graph} (hb : ∀ i j, N i j = 0 ∨ N i j = 1) :
    (∀ i, encode N i < 32) ∧ decode (encode N) = N := by
  have hk (i : Fin 5) := unpack (fun j => (N i j).toNat)
    (by intro j; specialize hb i j; omega)
  refine ⟨fun i => (hk i).1, ?_⟩
  funext i j
  unfold decode encode
  rw [(hk i).2 j]
  specialize hb i j
  omega

theorem canonical (N : Graph) :
    ∃ p : Equiv.Perm (Fin 5), ∀ q : Equiv.Perm (Fin 5),
      score (encode (relabel q (relabel p N))) ≤ score (encode (relabel p N)) := by
  classical
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p => score (encode (relabel p N))) Finset.univ_nonempty
  exact ⟨p, fun q => hp (q.trans p) (Finset.mem_univ _)⟩

def earlier (r s : Fin 5 → ℕ) : Prop :=
  r 0 ≤ s 0 ∧
  r 0 * 32 + r 1 ≤ s 0 * 32 + s 1 ∧
  (r 0 * 32 + r 1) * 32 + r 2 ≤ (s 0 * 32 + s 1) * 32 + s 2 ∧
  ((r 0 * 32 + r 1) * 32 + r 2) * 32 + r 3 ≤ ((s 0 * 32 + s 1) * 32 + s 2) * 32 + s 3

theorem swap_bound {r : Fin 5 → ℕ} (hr : ∀ i, r i < 32)
    (h : ∀ q : Equiv.Perm (Fin 5), score (encode (relabel q (decode r))) ≤ score r)
    (i j : Fin 5) : earlier (fun k => flipCol i j (r ((Equiv.swap i j) k))) r := by
  have hh := h (Equiv.swap i j)
  have eq : encode (relabel (Equiv.swap i j) (decode r)) =
      fun k => flipCol i j (r ((Equiv.swap i j) k)) := by
    funext k
    simp [encode, relabel, decode, flipCol]
  rw [eq] at hh
  have aux (s : Fin 5 → ℕ) (hs : score s ≤ score r) : earlier s r := by
    have h1 := hr 1
    have h2 := hr 2
    have h3 := hr 3
    have h4 := hr 4
    unfold earlier
    unfold score at hs
    omega
  exact aux _ hh

theorem keep_all {r : Fin 5 → ℕ} (hr : ∀ i, r i < 32)
    (hd : ∀ i, bit (r i) i.val = 0)
    (hn : ∀ i k : Fin 5, clash i.val (r i) (r k) = false)
    (h : ∀ q : Equiv.Perm (Fin 5), score (encode (relabel q (decode r))) ≤ score r) :
    keep0 (r 0) = true ∧
    keep1 (r 0) (r 1) = true ∧
    keep2 (r 0) (r 1) (r 2) = true ∧
    keep3 (r 0) (r 1) (r 2) (r 3) = true ∧
    keep4 (r 0) (r 1) (r 2) (r 3) (r 4) = true := by
  have hs := swap_bound hr h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [keep0, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨hd 0, (hs 1 2).1⟩, (hs 1 3).1⟩, (hs 1 4).1⟩, (hs 2 3).1⟩, (hs 2 4).1⟩, (hs 3 4).1⟩
  · simp only [keep1, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨hd 1, hn 1 0⟩, hn 0 1⟩, (hs 2 3).2.1⟩, (hs 2 4).2.1⟩, (hs 3 4).2.1⟩, (hs 0 1).1⟩
  · simp only [keep2, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨hd 2, hn 2 0⟩, hn 0 2⟩, hn 2 1⟩, hn 1 2⟩, (hs 3 4).2.2.1⟩, (hs 0 2).1⟩, (hs 1 2).2.1⟩
  · simp only [keep3, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd 3, hn 3 0⟩, hn 0 3⟩, hn 3 1⟩, hn 1 3⟩, hn 3 2⟩, hn 2 3⟩, (hs 0 3).1⟩, (hs 1 3).2.1⟩, (hs 2 3).2.2.1⟩
  · simp only [keep4, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd 4, hn 4 0⟩, hn 0 4⟩, hn 4 1⟩, hn 1 4⟩, hn 4 2⟩, hn 2 4⟩, hn 4 3⟩, hn 3 4⟩, (hs 0 4).1⟩, (hs 1 4).2.1⟩, (hs 2 4).2.2.1⟩, (hs 3 4).2.2.2⟩

end Five

namespace Five

/-- The shifted active matrix of a five-vertex CTLN.  A 1 in N i j
indicates that the edge j → i is missing. -/
def mat (N : Fin 5 → Fin 5 → ℤ) (z t : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => (if i=j then z+1 else 0) + 2*(N i j : ℂ) + t

end Five

namespace Five

private theorem weight_eq {N : Fin 5 → Fin 5 → ℤ}
    (hdiag : ∀ i, N i i = 0) (hbits : ∀ i j, N i j = 0 ∨ N i j = 1)
    (ε δ : ℝ) (i j : Fin 5) :
    weight N ε δ i j = (if i = j then 1-ε else 0) + (ε-1) - (ε+δ)*(N i j : ℝ) := by
  by_cases hij : i = j
  · subst j
    simp [weight, hdiag]
  · rcases hbits i j with h | h <;> simp [weight, hij, h] <;> ring

private theorem normalizeRow {N : Fin 5 → Fin 5 → ℤ} {ε δ θ : ℝ} {x : Fin 5 → ℝ}
    (hdiag : ∀ i, N i i = 0) (hbits : ∀ i j, N i j = 0 ∨ N i j = 1)
    (he : 0 < ε) (hfix : ∀ i, x i = θ + ∑ j, weight N ε δ i j * x j)
    (i : Fin 5) :
    x i + ((ε+δ)/ε) * (∑ j, (N i j : ℝ)*x j) =
      (θ + (ε-1)*(∑ j, x j))/ε := by
  have hrow : (∑ j, weight N ε δ i j * x j) =
      (1-ε)*x i + (ε-1)*(∑ j, x j) - (ε+δ)*(∑ j, (N i j : ℝ)*x j) := by
    simp only [weight_eq hdiag hbits, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ite_mul, zero_mul, mul_assoc, ← Finset.mul_sum]
    simp
  have h := hfix i
  rw [hrow] at h
  apply (eq_div_iff he.ne').2
  rw [add_mul, mul_right_comm _ (∑ j, (N i j : ℝ)*x j) ε, div_mul_cancel₀ _ he.ne']
  linarith

private theorem shifted {N : Fin 5 → Fin 5 → ℤ} {ε δ : ℝ}
    (hdiag : ∀ i, N i i = 0) (hbits : ∀ i j, N i j = 0 ∨ N i j = 1)
    {t : ℝ} (ht : ((ε+δ)/2)*t = 1-ε) (z : ℂ) :
    charMatrix N ε δ (↑((δ-ε)/2) + ↑((ε+δ)/2)*z) =
    (↑((ε+δ)/2) : ℂ) • mat N z t := by
  have ht' : (((ε : ℂ)+δ)/2)*t = 1-ε := by exact_mod_cast ht
  ext i j
  simp only [charMatrix, mat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    weight_eq hdiag hbits, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
  rw [mul_add _ _ (t : ℂ), ht']
  by_cases hij : i = j <;> simp [hij] <;> ring

private theorem reindex (N : Fin 5 → Fin 5 → ℤ) (p : Equiv.Perm (Fin 5)) (z t : ℂ) :
    (mat (fun i j => N (p i) (p j)) z t).det = (mat N z t).det := by
  have h : mat (fun i j => N (p i) (p j)) z t = (mat N z t).submatrix p p := by
    ext i j
    simp [mat]
  rw [h, Matrix.det_submatrix_equiv_self]

/-- The positive equilibrium equations and a strict spectral upper bound imply
normalized row equations and strict stability of the normalized polynomial,
in any order of the vertices. -/
theorem physicalBound {N : Fin 5 → Fin 5 → ℤ} {ε δ θ : ℝ} {x : Fin 5 → ℝ}
    (hdiag : ∀ i, N i i = 0) (hbits : ∀ i j, N i j = 0 ∨ N i j = 1)
    (he : 0 < ε) (hd : 0 < δ) (hl : ε ≤ 1)
    (hfix : ∀ i, x i = θ + ∑ j, weight N ε δ i j * x j)
    (hst : ∀ z : ℂ, (charMatrix N ε δ z).det = 0 → z.re < (δ-ε)/2)
    (p : Equiv.Perm (Fin 5)) :
    ∃ c y t : ℝ, 1 < c ∧ 0 ≤ t ∧
      (∀ i, x (p i) + c * (∑ j, (N (p i) (p j) : ℝ) * x (p j)) = y) ∧
      (∀ z : ℂ, (mat (fun i j => N (p i) (p j)) z t).det = 0 → z.re < 0) := by
  have hp : 0 < (ε+δ)/2 := by positivity
  let t := (1-ε)/((ε+δ)/2)
  have ht : ((ε+δ)/2)*t = 1-ε := mul_div_cancel₀ _ hp.ne'
  refine ⟨(ε+δ)/ε, (θ+(ε-1)*(∑ j, x j))/ε, t,
    (one_lt_div he).2 (by linarith), div_nonneg (sub_nonneg.mpr hl) hp.le, ?_, ?_⟩
  · intro i
    rw [Equiv.sum_comp p (fun j => (N (p i) j : ℝ) * x j)]
    exact normalizeRow hdiag hbits he hfix (p i)
  · intro z hz
    rw [reindex] at hz
    have h := hst (↑((δ-ε)/2) + ↑((ε+δ)/2)*z) (by
      rw [shifted hdiag hbits ht, Matrix.det_smul, hz, mul_zero])
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero] at h
    by_contra! hn
    exact (not_lt_of_ge (le_add_of_nonneg_right (mul_nonneg hp.le hn))) h

end Five

namespace Five

private theorem singleton_bits :
    ∀ (i j : Fin 5), bit (1 <<< i.val) j.val = if j = i then 1 else 0 := by
  decide +kernel

private theorem pair_bits :
    ∀ (i k j : Fin 5), i ≠ k →
      bit ((1 <<< i.val) ||| (1 <<< k.val)) j.val =
        (if j = i then 1 else 0) + (if j = k then 1 else 0) := by
  decide +kernel

/- A strict surplus of x i among the missing inputs of k forces x k < 0. -/
private theorem surplus {r : Fin 5 → ℕ} {c y : ℝ} {x : Fin 5 → ℝ}
    (hc : 1 < c) (hp : ∀ i, 0 < x i)
    (he : ∀ i, x i + c * (∑ j, (decode r i j : ℝ) * x j) = y)
    (i k : Fin 5)
    (h : x i + (∑ j, (decode r i j : ℝ) * x j) ≤ ∑ j, (decode r k j : ℝ) * x j) :
    False := by
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ c by linarith)
  rw [mul_add] at hm
  have hi : x i < c * x i := lt_mul_of_one_lt_left (hp i) hc
  linarith only [he i, he k, hp k, hi, hm]

/-- Identical missing-input rows give identical activities. This also
eliminates a surplus of x s in which v substitutes for u. -/
theorem no_twin_clash {r : Fin 5 → ℕ} {c y : ℝ} {x : Fin 5 → ℝ}
    (hc : 1 < c) (hp : ∀ i, 0 < x i)
    (he : ∀ i, x i + c * (∑ j, (decode r i j : ℝ) * x j) = y)
    (s u v k : Fin 5) (hs : r s = 1 <<< u.val) (huv : r u = r v)
    (hk : r k = (1 <<< s.val) ||| (1 <<< v.val)) (hsv : s ≠ v) : False := by
  have hu := he u
  have hv := he v
  simp only [decode, huv] at hu hv
  have hx : x u = x v := add_right_cancel (hu.trans hv.symm)
  apply surplus hc hp he s k
  simp only [decode, hs, hk, singleton_bits, fun j => pair_bits s v j hsv]
  simp [add_mul, ite_mul, Finset.sum_add_distrib, hx]

private theorem bit_one (a j : ℕ) : bit a j = 1 ↔ a.testBit j = true := by
  simp [bit, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]

/-- A row containing all of i's missing inputs as well as i itself
would violate the positive equilibrium equations. -/
theorem no_clash {r : Fin 5 → ℕ} {c y : ℝ} {x : Fin 5 → ℝ}
    (hd : ∀ i, bit (r i) i.val = 0) (hc : 1 < c) (hp : ∀ i, 0 < x i)
    (he : ∀ i, x i + c * (∑ j, (decode r i j : ℝ) * x j) = y)
    (i k : Fin 5) : clash i.val (r i) (r k) = false := by
  by_contra h
  simp [clash] at h
  have hin : ∀ j, bit (r i) j = 1 ∨ i.val = j → bit (r k) j = 1 := by
    intro j hj
    have ha := congrArg (fun m : ℕ => m.testBit j) h
    have hb : (r i ||| (1 <<< i.val)).testBit j = true := by
      rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq, ← bit_one]
      exact hj
    rw [Nat.testBit_and, hb, Bool.true_and] at ha
    exact (bit_one _ _).2 ha
  apply surplus hc hp he i k
  have hs : x i = ∑ j : Fin 5, if j = i then x j else 0 := by simp
  rw [hs, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases hji : j = i
  · subst j
    simp [decode, hd i, hin i.val (Or.inr rfl)]
  · simp only [if_neg hji, zero_add]
    apply mul_le_mul_of_nonneg_right _ (hp j).le
    have hle : bit (r i) j.val ≤ bit (r k) j.val := by
      have hm : bit (r i) j.val < 2 := Nat.mod_lt _ (by decide)
      by_cases hbit : bit (r i) j.val = 1
      · exact le_of_eq (hbit.trans (hin _ (Or.inl hbit)).symm)
      · omega
    unfold decode
    exact_mod_cast hle

end Five

namespace Five

private theorem no_twins {r : Fin 5 → ℕ} {c y : ℝ} {x : Fin 5 → ℝ}
    (hc : 1 < c) (hp : ∀ i, 0 < x i)
    (he : ∀ i, x i + c * (∑ j, (decode r i j : ℝ) * x j) = y)
    (s u v k : Fin 5) : twins r s u v k = false := by
  by_contra h
  have ht : twins r s u v k = true := Bool.eq_true_of_not_eq_false h
  simp only [twins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht
  exact no_twin_clash hc hp he s u v k ht.1.1.1 ht.1.1.2 ht.1.2 ht.2

theorem no_exception {r : Fin 5 → ℕ} {c y : ℝ} {x : Fin 5 → ℝ}
    (hc : 1 < c) (hp : ∀ i, 0 < x i)
    (he : ∀ i, x i + c * (∑ j, (decode r i j : ℝ) * x j) = y) :
    exceptional r = false := by
  simp only [exceptional, no_twins hc hp he, Bool.or_false]

end Five

namespace Five

/- A monic quintic is determined by its values at 0,1,2,3,4.
These are its descending coefficients, omitting the leading 1,
multiplied by 4! to keep the finite computation integral. -/

def coA (D : ℤ → ℤ → ℤ) (t : ℤ) : ℤ :=
  D 0 t - 4*D 1 t + 6*D 2 t - 4*D 3 t + D 4 t - 240

def coB (D : ℤ → ℤ → ℤ) (t : ℤ) : ℤ :=
  -10*D 0 t + 36*D 1 t - 48*D 2 t + 28*D 3 t - 6*D 4 t + 840

def coC (D : ℤ → ℤ → ℤ) (t : ℤ) : ℤ :=
  35*D 0 t - 104*D 1 t + 114*D 2 t - 56*D 3 t + 11*D 4 t - 1200

def coD (D : ℤ → ℤ → ℤ) (t : ℤ) : ℤ :=
  -50*D 0 t + 96*D 1 t - 72*D 2 t + 32*D 3 t - 6*D 4 t + 576

def coE (D : ℤ → ℤ → ℤ) (t : ℤ) : ℤ := 24*D 0 t

noncomputable def lin (f : ℤ → ℤ) (t : ℝ) : ℝ :=
  ((f 0 : ℝ) + ((f 1 - f 0 : ℤ) : ℝ)*t)/24

end Five

namespace Five

open Matrix Polynomial

private def subZero (A : Matrix (Fin 5) (Fin 5) ℂ) (i : Fin 5) :=
  A.updateRow i (A i + (-1 : ℂ) • A 0)

private theorem det_subZero (A : Matrix (Fin 5) (Fin 5) ℂ) {i : Fin 5} (hi : i ≠ 0) :
    (subZero A i).det = A.det :=
  Matrix.det_updateRow_add_smul_self A hi _

/-- Subtract row zero from the other four. Only row zero still depends on t. -/
private theorem matrixAffine (N : Fin 5 → Fin 5 → ℤ) (z t : ℂ) :
    (mat N z t).det =
    (mat N z 0).det + ((mat N z 1).det - (mat N z 0).det)*t := by
  let A := mat N z 0
  let B := Matrix.of fun i j => A i j - A 0 j
  let u : Fin 5 → ℂ := fun _ => 1
  have aux (s : ℂ) : (mat N z s).det =
      (B.updateRow 0 (A 0)).det + s*(B.updateRow 0 u).det := by
    rw [← det_updateRow_smul, ← det_updateRow_add]
    let M := mat N z s
    have he : B.updateRow 0 (A 0 + s • u) =
        subZero (subZero (subZero (subZero M 1) 2) 3) 4 := by
      ext i j : 2
      fin_cases i <;>
        simp +decide [B, A, M, u, mat, subZero, Matrix.updateRow_apply] <;> ring
    rw [he, det_subZero _ (by decide), det_subZero _ (by decide),
      det_subZero _ (by decide), det_subZero _ (by decide)]
  rw [aux t, aux 0, aux 1]
  ring

private def baseI (N : Fin 5 → Fin 5 → ℤ) (t : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => -((if i = j then 1 else 0) + 2*N i j + t)

private theorem eval_base (N : Fin 5 → Fin 5 → ℤ) (z : ℂ) (t : ℤ) :
    ((baseI N t).charpoly.map (Int.castRingHom ℂ)).eval z = (mat N z t).det := by
  rw [← Matrix.charpoly_map, Matrix.eval_charpoly]
  congr 1
  ext i j : 2
  by_cases h : i = j <;> simp [mat, baseI, h]
  ring

private theorem quinticI (N : Fin 5 → Fin 5 → ℤ) (D : ℤ → ℤ → ℤ)
    (h : ∀ z t : ℤ, (mat N z t).det = (D z t : ℂ)) (z t : ℤ) :
    D z t = z^5 + (baseI N t).charpoly.coeff 4 * z^4 +
      (baseI N t).charpoly.coeff 3 * z^3 + (baseI N t).charpoly.coeff 2 * z^2 +
      (baseI N t).charpoly.coeff 1 * z + (baseI N t).charpoly.coeff 0 := by
  have he : D z t = (baseI N t).charpoly.eval z := by
    apply Int.cast_injective (α := ℂ)
    rw [← h, ← eval_base]
    exact Polynomial.eval_map_apply (p := (baseI N t).charpoly) (Int.castRingHom ℂ) z
  have hm := (baseI N t).charpoly_monic.coeff_natDegree
  simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hm
  rw [he, Polynomial.eval_eq_sum_range]
  simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Finset.sum_range_succ,
    Finset.sum_range_zero, hm]
  ring

private theorem coeff24 (N : Fin 5 → Fin 5 → ℤ) (D : ℤ → ℤ → ℤ)
    (h : ∀ z t : ℤ, (mat N z t).det = (D z t : ℂ)) (t : ℤ) :
    coA D t = 24*(baseI N t).charpoly.coeff 4 ∧
    coB D t = 24*(baseI N t).charpoly.coeff 3 ∧
    coC D t = 24*(baseI N t).charpoly.coeff 2 ∧
    coD D t = 24*(baseI N t).charpoly.coeff 1 ∧
    coE D t = 24*(baseI N t).charpoly.coeff 0 := by
  simp only [coA, coB, coC, coD, coE, quinticI N D h]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem quinticC (N : Fin 5 → Fin 5 → ℤ) (D : ℤ → ℤ → ℤ)
    (h : ∀ z t : ℤ, (mat N z t).det = (D z t : ℂ)) (z : ℂ) (t : ℤ) :
    (mat N z t).det = z^5 + (coA D t : ℂ)/24 * z^4 +
      (coB D t : ℂ)/24 * z^3 + (coC D t : ℂ)/24 * z^2 +
      (coD D t : ℂ)/24 * z + (coE D t : ℂ)/24 := by
  obtain ⟨ha,hb,hc,hd,he⟩ := coeff24 N D h t
  have hm := (baseI N t).charpoly_monic.coeff_natDegree
  simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hm
  rw [ha, hb, hc, hd, he, ← eval_base, Polynomial.eval_eq_sum_range' (n := 6)
    (by apply lt_of_le_of_lt Polynomial.natDegree_map_le
        simp)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.coeff_map,
    hm, Int.coe_castRingHom]
  push_cast
  ring

/-- Exact interpolation of the entire determinant from its 5×2 grid. -/
theorem det_formula (N : Fin 5 → Fin 5 → ℤ) (D : ℤ → ℤ → ℤ)
    (h : ∀ z t : ℤ, (mat N z t).det = (D z t : ℂ)) (z : ℂ) (t : ℝ) :
    (mat N z t).det = z^5 + (lin (coA D) t : ℂ)*z^4 +
      (lin (coB D) t : ℂ)*z^3 + (lin (coC D) t : ℂ)*z^2 +
      (lin (coD D) t : ℂ)*z + lin (coE D) t := by
  have h0 := quinticC N D h z 0
  have h1 := quinticC N D h z 1
  rw [Int.cast_zero] at h0
  rw [Int.cast_one] at h1
  rw [matrixAffine, h0, h1]
  simp only [lin]
  push_cast
  ring

/-- Kronecker substitution. At z = B² and t = B, successive base-B
digits encode the constant and linear terms of each scaled coefficient. -/
theorem pack_value (N : Fin 5 → Fin 5 → ℤ) (D : ℤ → ℤ → ℤ)
    (h : ∀ z t : ℤ, (mat N z t).det = (D z t : ℂ)) (B : ℤ) :
    24 * D (B^2) B =
      coE D 0 + B * ((coE D 1 - coE D 0) + B *
     (coD D 0 + B * ((coD D 1 - coD D 0) + B *
     (coC D 0 + B * ((coC D 1 - coC D 0) + B *
     (coB D 0 + B * ((coB D 1 - coB D 0) + B *
     (coA D 0 + B * ((coA D 1 - coA D 0) + B * 24))))))))) := by
  have hv (z : ℤ) : D z B = D z 0 + (D z 1 - D z 0)*B := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_add, Int.cast_mul, Int.cast_sub, ← h, ← h, ← h, Int.cast_zero, Int.cast_one]
    exact matrixAffine N z B
  obtain ⟨ha,hb,hc,hd,he⟩ := coeff24 N D h 0
  obtain ⟨ha',hb',hc',hd',he'⟩ := coeff24 N D h 1
  rw [hv, quinticI N D h _ 0, quinticI N D h _ 1, ha, hb, hc, hd, he, ha', hb', hc', hd', he']
  ring

end Five

namespace Five

private theorem lap2 (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M.det = det2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  exact Matrix.det_fin_two M

private theorem lap3 (M : Matrix (Fin 3) (Fin 3) ℤ) :
    M.det = det3 (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, lap2, Fin.val_zero, Fin.val_succ,
    pow_zero, pow_succ, one_mul, neg_mul, neg_neg, add_zero, sub_eq_add_neg, add_assoc,
    det3, Matrix.submatrix_apply]
  rfl

private theorem lap4 (M : Matrix (Fin 4) (Fin 4) ℤ) :
    M.det = det4 (M 0 0) (M 0 1) (M 0 2) (M 0 3) (M 1 0) (M 1 1) (M 1 2) (M 1 3) (M 2 0) (M 2 1) (M 2 2) (M 2 3) (M 3 0) (M 3 1) (M 3 2) (M 3 3) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, lap3, Fin.val_zero, Fin.val_succ,
    pow_zero, pow_succ, one_mul, neg_mul, neg_neg, add_zero, sub_eq_add_neg, add_assoc,
    det4, Matrix.submatrix_apply]
  rfl

private theorem lap5 (M : Matrix (Fin 5) (Fin 5) ℤ) :
    M.det = det5 (M 0 0) (M 0 1) (M 0 2) (M 0 3) (M 0 4) (M 1 0) (M 1 1) (M 1 2) (M 1 3) (M 1 4) (M 2 0) (M 2 1) (M 2 2) (M 2 3) (M 2 4) (M 3 0) (M 3 1) (M 3 2) (M 3 3) (M 3 4) (M 4 0) (M 4 1) (M 4 2) (M 4 3) (M 4 4) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, lap4, Fin.val_zero, Fin.val_succ,
    pow_zero, pow_succ, one_mul, neg_mul, neg_neg, add_zero, sub_eq_add_neg, add_assoc,
    det5, Matrix.submatrix_apply]
  rfl

theorem detI_correct (N : Fin 5 → Fin 5 → ℤ) (z t : ℤ) :
    (detI N z t : ℂ) = (mat N (z:ℂ) (t:ℂ)).det := by
  let M : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j =>
    (if i=j then z+1 else 0) + 2*N i j + t
  have h : detI N z t = M.det := by
    rw [lap5]
    simp [M,detI]
  rw [h]
  change (Int.castRingHom ℂ) M.det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [M, mat, apply_ite]

theorem detI_bound (N : Fin 5 → Fin 5 → ℤ) (h : ∀ i j, 0 ≤ N i j ∧ N i j ≤ 1)
    (z t : ℤ) (hz : 0 ≤ z ∧ z ≤ 4) (ht : 0 ≤ t ∧ t ≤ 1) :
    |detI N z t| ≤ 3932160 := by
  let M : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j =>
    (if i=j then z+1 else 0) + 2*N i j + t
  have hM (i j : Fin 5) : |M i j| ≤ 8 := by
    have := h i j
    simp only [M, Matrix.of_apply, abs_le]
    split <;> omega
  have hd : detI N z t = M.det := by
    rw [lap5]
    simp [M,detI]
  rw [hd, Matrix.det_apply']
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin 5), ∏ _ : Fin 5, (8:ℤ) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod]
      exact Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hM _ _)
    _ = 3932160 := by
      rw [Finset.sum_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin]
      decide

end Five

namespace Five

private theorem digit_cons {d : ℤ} (hd : -34359738368 ≤ d ∧ d < 34359738368) (p : ℤ) :
    digit (d + 68719476736*p) = (fun | 0 => d | j+1 => digit p j) := by
  funext n
  cases n with
  | zero =>
    simp only [digit]
    omega
  | succ j =>
    simp only [digit]
    congr 1
    omega

private theorem digit_pair {x y : ℤ} (hx : |x| ≤ 2000000000) (hy : |y| ≤ 2000000000) (p : ℤ) :
    digit (x + 68719476736 * ((y-x) + 68719476736*p)) =
      (fun | 0 => x | j+1 => (fun | 0 => y-x | k+1 => digit p k) j) := by
  simp only [abs_le] at hx hy
  rw [digit_cons (d := x) (by omega), digit_cons (d := y-x) (by omega)]

private theorem digit_bounds (N : Fin 5 → Fin 5 → ℤ)
    (h : ∀ i j, 0 ≤ N i j ∧ N i j ≤ 1)
    (t : ℤ) (ht : 0 ≤ t ∧ t ≤ 1) :
    |coA (detI N) t| ≤ 2000000000 ∧ |coB (detI N) t| ≤ 2000000000 ∧
    |coC (detI N) t| ≤ 2000000000 ∧ |coD (detI N) t| ≤ 2000000000 ∧
    |coE (detI N) t| ≤ 2000000000 := by
  have h0 := abs_le.mp (detI_bound N h 0 t (by decide) ht)
  have h1 := abs_le.mp (detI_bound N h 1 t (by decide) ht)
  have h2 := abs_le.mp (detI_bound N h 2 t (by decide) ht)
  have h3 := abs_le.mp (detI_bound N h 3 t (by decide) ht)
  have h4 := abs_le.mp (detI_bound N h 4 t (by decide) ht)
  simp only [coA, coB, coC, coD, coE, abs_le]
  omega

/-- All ten recovered digits are exact signed integers. -/
theorem extract_correct (N : Fin 5 → Fin 5 → ℤ) (h : ∀ i j, 0 ≤ N i j ∧ N i j ≤ 1) :
    extract N 0 = coE (detI N) 0 ∧ extract N 1 = coE (detI N) 1 - coE (detI N) 0 ∧
    extract N 2 = coD (detI N) 0 ∧ extract N 3 = coD (detI N) 1 - coD (detI N) 0 ∧
    extract N 4 = coC (detI N) 0 ∧ extract N 5 = coC (detI N) 1 - coC (detI N) 0 ∧
    extract N 6 = coB (detI N) 0 ∧ extract N 7 = coB (detI N) 1 - coB (detI N) 0 ∧
    extract N 8 = coA (detI N) 0 ∧ extract N 9 = coA (detI N) 1 - coA (detI N) 0 := by
  have h0 := digit_bounds N h 0 (by decide)
  have h1 := digit_bounds N h 1 (by decide)
  obtain ⟨a,b,c,d,e⟩ := h0
  obtain ⟨a₁,b₁,c₁,d₁,e₁⟩ := h1
  have hv := pack_value N (detI N) (fun z t => (detI_correct N z t).symm) 68719476736
  rw [show (68719476736:ℤ)^2 = 4722366482869645213696 by decide] at hv
  unfold extract
  rw [hv, digit_pair e e₁, digit_pair d d₁, digit_pair c c₁, digit_pair b b₁, digit_pair a a₁]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Five

namespace Five
open Polynomial

/- An odd degree monic real polynomial must cross zero. -/
private theorem oddRoot (p : ℝ[X]) (hm : p.Monic) (n : ℕ)
    (hd : p.natDegree = 2*n+1) : ∃ x : ℝ, p.IsRoot x := by
  by_contra hn
  have hl : 0 ≤ p.leadingCoeff := by rw [hm.leadingCoeff]; norm_num
  have hp := p.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (x := 0)
    (fun y hy => False.elim (hn ⟨y, hy⟩)) hl
  have hq := p.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg (x := 0)
    (fun y hy => False.elim (hn ⟨y, hy⟩)) hl
  have ho : Odd p.natDegree := ⟨n, hd⟩
  have hoi : Odd (p.natDegree : ℤ) := by simpa using ho
  rw [Int.negOnePow_odd _ hoi] at hq
  push_cast at hq
  linarith

private theorem evenRoot (p : ℂ[X]) (n : ℕ)
    (hd : p.natDegree = n+1) : ∃ z : ℂ, p.IsRoot z := by
  apply IsAlgClosed.exists_root
  exact (natDegree_pos_iff_degree_pos.mp (by rw [hd]; omega)).ne'

private theorem stableTwo {a b : ℝ}
    (h : ∀ z : ℂ, z^2+(a:ℂ)*z+b = 0 → z.re < 0) : 0 < a ∧ 0 < b := by
  obtain ⟨z, hz⟩ := evenRoot (X^2 + C (a:ℂ)*X + C (b:ℂ)) 1 (by compute_degree!)
  simp [IsRoot.def] at hz
  have hn := h z hz
  have hn' := h (-(a:ℂ)-z) (by linear_combination hz)
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at hn'
  have hr := congrArg Complex.re hz
  simp only [pow_two, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re] at hr
  exact ⟨by linarith, by nlinarith [mul_pos_of_neg_of_neg hn hn', sq_nonneg z.im]⟩

/- A real quartic splits into two monic real quadratics. When a complex
   root is nonreal, the remainder on division by its real quadratic is a
   real linear expression vanishing there, hence identically zero. -/
private theorem splitFour (a b c d : ℝ) :
    ∃ s t u v : ℝ, a = s+u ∧ b = t+v+s*u ∧ c = s*v+t*u ∧ d = t*v := by
  obtain ⟨z, hz⟩ := evenRoot
    (X^4 + C (a:ℂ)*X^3 + C (b:ℂ)*X^2 + C (c:ℂ)*X + C (d:ℂ)) 3 (by compute_degree!)
  simp [IsRoot.def] at hz
  by_cases hi : z.im = 0
  · let x := z.re
    have hx : x^4+a*x^3+b*x^2+c*x+d = 0 := by
      apply Complex.ofReal_injective
      have hzx : (x:ℂ) = z := by apply Complex.ext <;> simp [x, hi]
      push_cast
      rwa [hzx]
    let A := a+x
    let B := b+x*A
    let D := c+x*B
    have hd : d = -x*D := by dsimp [D, B, A]; linear_combination hx
    obtain ⟨y, hy⟩ := oddRoot (X^3 + C A*X^2 + C B*X + C D)
      (by monicity!) 1 (by compute_degree!)
    simp [IsRoot.def] at hy
    let u := A+y
    let v := B+y*u
    have hD : D = -y*v := by dsimp [v, u]; linear_combination hy
    refine ⟨-x-y, x*y, u, v, ?_, ?_, ?_, ?_⟩
    · dsimp [u, A]; ring
    · dsimp [v, u, B, A]; ring
    · dsimp [D] at hD
      dsimp [v] at hD ⊢
      linear_combination hD
    · rw [hd, hD]; ring
  · let s := -2*z.re
    let t := z.re^2+z.im^2
    let u := a-s
    let v := b-t-s*u
    have ha : a = s+u := by dsimp [u]; ring
    have hb : b = t+v+s*u := by dsimp [v]; ring
    have hq : z^2+(s:ℂ)*z+t = 0 := by
      apply Complex.ext <;> simp [s, t, pow_two, Complex.mul_re, Complex.mul_im] <;> ring
    have hr : ((c-(s*v+t*u):ℝ):ℂ)*z + ((d-t*v:ℝ):ℂ) = 0 := by
      rw [ha, hb] at hz
      push_cast at hz ⊢
      linear_combination hz - (z^2+(u:ℂ)*z+v)*hq
    have he := congrArg Complex.im hr
    simp only [Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, add_zero] at he
    have hc := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hi)
    rw [hc, sub_self, Complex.ofReal_zero, zero_mul, zero_add] at hr
    have hd : d-t*v = 0 := by exact_mod_cast hr
    exact ⟨s, t, u, v, ha, hb, hc, sub_eq_zero.mp hd⟩

private theorem stableFour {a b c d : ℝ}
    (h : ∀ z : ℂ, z^4+(a:ℂ)*z^3+(b:ℂ)*z^2+(c:ℂ)*z+d = 0 → z.re < 0) :
    ∃ s t u v : ℝ, 0 < s ∧ 0 < t ∧ 0 < u ∧ 0 < v ∧
      a = s+u ∧ b = t+v+s*u ∧ c = s*v+t*u ∧ d = t*v := by
  obtain ⟨s, t, u, v, ha, hb, hc, hd⟩ := splitFour a b c d
  have hh (z : ℂ) (hz : (z^2+(s:ℂ)*z+t)*(z^2+(u:ℂ)*z+v) = 0) : z.re < 0 := by
    apply h
    rw [ha, hb, hc, hd]
    push_cast
    linear_combination hz
  have hst := stableTwo (a := s) (b := t) (fun z hz => hh z (mul_eq_zero.mpr (.inl hz)))
  have huv := stableTwo (a := u) (b := v) (fun z hz => hh z (mul_eq_zero.mpr (.inr hz)))
  exact ⟨s, t, u, v, hst.1, hst.2, huv.1, huv.2, ha, hb, hc, hd⟩

/-- Necessary real factorization of a strictly stable monic quintic. -/
theorem factor {a b c d e : ℝ}
    (h : ∀ z : ℂ, z^5+(a:ℂ)*z^4+(b:ℂ)*z^3+(c:ℂ)*z^2+(d:ℂ)*z+e = 0 → z.re < 0) :
    ∃ r s t u v : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧ 0 < u ∧ 0 < v ∧
      a = r+s+u ∧ b = t+v+s*u+r*(s+u) ∧ c = s*v+t*u+r*(t+v+s*u) ∧
      d = t*v+r*(s*v+t*u) ∧ e = r*t*v := by
  obtain ⟨x, hx⟩ := oddRoot (X^5+C a*X^4+C b*X^3+C c*X^2+C d*X+C e)
    (by monicity!) 2 (by compute_degree!)
  simp [IsRoot.def] at hx
  have hx' := h (x:ℂ) (by exact_mod_cast hx)
  let r := -x
  have hr : 0 < r := neg_pos.mpr hx'
  let A := a-r
  let B := b-r*A
  let D := c-r*B
  let E := d-r*D
  have hA : a = r+A := by dsimp [A]; ring
  have hB : b = B+r*A := by dsimp [B]; ring
  have hD : c = D+r*B := by dsimp [D]; ring
  have hE : d = E+r*D := by dsimp [E]; ring
  have he : e = r*E := by dsimp [E, D, B, A, r]; linear_combination hx
  have hh (z : ℂ) (hz : z^4+(A:ℂ)*z^3+(B:ℂ)*z^2+(D:ℂ)*z+E = 0) : z.re < 0 := by
    apply h
    rw [hA, hB, hD, hE, he]
    push_cast
    linear_combination (z+(r:ℂ))*hz
  obtain ⟨s, t, u, v, hs, ht, hu, hv, ha, hb, hc, hd⟩ := stableFour hh
  refine ⟨r, s, t, u, v, hr, hs, ht, hu, hv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA, ha]; ring
  · rw [hB, hb, ha]
  · rw [hD, hc, hb]
  · rw [hE, hd, hc]
  · rw [he, hd]; ring

end Five

namespace Five

/- Start with a monic quartic and append the factor z+r.
The fourth Hurwitz determinant of the quintic is the third determinant
of the quartic times the value of the quartic at r. -/
private theorem appendLinear {a b c d e r A B C D : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (h2 : 0 < A*B-C) (h3 : 0 < C*(A*B-C)-A^2*D)
    (ha : a = r+A) (hb : b = B+r*A) (hc : c = C+r*B)
    (hd : d = D+r*C) (he : e = r*D) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
    0 < a*b-c ∧ 0 < c*(a*b-c)-a*(a*d-e) ∧
    0 < d*(c*(a*b-c)-a*(a*d-e))-e*(b*(a*b-c)-(a*d-e)) := by
  have haux : 0 < B*(A*B-C)-A*D := by
    refine pos_of_mul_pos_right ?_ hA.le
    rw [show A*(B*(A*B-C)-A*D) = (A*B-C)^2 + (C*(A*B-C)-A^2*D) by ring]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) h3
  rw [ha, hb, hc, hd, he]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · rw [show (r+A)*(B+r*A)-(C+r*B) = (A*B-C) + r*A*(r+A) by ring]
    exact add_pos h2 (by positivity)
  · have h : 0 < (C*(A*B-C)-A^2*D) + r*(B*(A*B-C)-A*D) + r^2*(r+A)*(A*B-C) :=
      add_pos (add_pos h3 (mul_pos hr haux)) (mul_pos (by positivity) h2)
    convert h using 1
    ring
  · have h : 0 < (C*(A*B-C)-A^2*D)*(r^4 + A*r^3 + B*r^2 + C*r + D) :=
      mul_pos h3 (by positivity)
    convert h using 1
    ring

/-- Necessary strict coefficient and Hurwitz inequalities for a product of
a linear and two quadratic monic factors with positive coefficients. -/
theorem signs {a b c d e r s t u v : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (ha : a = r+s+u) (hb : b = t+v+s*u+r*(s+u))
    (hc : c = s*v+t*u+r*(t+v+s*u)) (hd : d = t*v+r*(s*v+t*u)) (he : e = r*t*v) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
    0 < a*b-c ∧ 0 < c*(a*b-c)-a*(a*d-e) ∧
    0 < d*(c*(a*b-c)-a*(a*d-e))-e*(b*(a*b-c)-(a*d-e)) := by
  rw [add_assoc] at ha
  rw [mul_assoc] at he
  refine appendLinear (A := s+u) (B := t+v+s*u) (C := s*v+t*u) (D := t*v)
    hr (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_ ha hb hc hd he
  · have h : 0 < s*t + u*v + s*u*(s+u) := by positivity
    convert h using 1
    ring
  · have h : 0 < s*u*((s+u)*(s*v+t*u) + (t-v)^2) := by positivity
    convert h using 1
    ring

end Five

namespace Five

/- Affine coefficients are stored as (constant, slope), and higher degree
polynomials also use increasing degree. Keeping intermediate polynomials
at their true degree makes the kernel's finite computations cheaper. -/
noncomputable def ev (a : ℤ × ℤ) (t : ℝ) : ℝ := (a.1 : ℝ) + a.2 * t

private noncomputable def val2 (p : Quad) (t : ℝ) : ℝ := (p.1 : ℝ) + ev p.2 t * t
private noncomputable def val3 (p : Cubic) (t : ℝ) : ℝ := (p.1 : ℝ) + val2 p.2 t * t
private noncomputable def val4 (p : Quartic) (t : ℝ) : ℝ := (p.1 : ℝ) + val3 p.2 t * t

private theorem hornerStep {i : ℤ} {v t : ℝ} (hi : i ≤ 0) (hv : v ≤ 0) (ht : 0 ≤ t) :
    (i : ℝ) + v * t ≤ 0 :=
  add_nonpos (by exact_mod_cast hi) (mul_nonpos_of_nonpos_of_nonneg hv ht)

private theorem le1_sound {p : ℤ × ℤ} {t : ℝ} (ht : 0 ≤ t) (h : le1 p = true) :
    ev p t ≤ 0 := by
  simp only [le1, Bool.and_eq_true, decide_eq_true_eq] at h
  exact hornerStep h.1 (by exact_mod_cast h.2) ht

private theorem le2_sound {p : Quad} {t : ℝ} (ht : 0 ≤ t) (h : le2 p = true) :
    val2 p t ≤ 0 := by
  simp only [le2, Bool.and_eq_true, decide_eq_true_eq] at h
  exact hornerStep h.1 (le1_sound ht h.2) ht

private theorem le3_sound {p : Cubic} {t : ℝ} (ht : 0 ≤ t) (h : le3 p = true) :
    val3 p t ≤ 0 := by
  simp only [le3, Bool.and_eq_true, decide_eq_true_eq] at h
  exact hornerStep h.1 (le2_sound ht h.2) ht

private theorem le4_sound {p : Quartic} {t : ℝ} (ht : 0 ≤ t) (h : le4 p = true) :
    val4 p t ≤ 0 := by
  simp only [le4, Bool.and_eq_true, decide_eq_true_eq] at h
  exact hornerStep h.1 (le3_sound ht h.2) ht

private theorem ev_mulSub (a b c : ℤ × ℤ) (t : ℝ) :
    val2 (mulSub a b c) t = ev a t * ev b t - 24 * ev c t := by
  simp [val2, mulSub, ev]
  ring

private theorem ev_mul2 (a : ℤ × ℤ) (p : Quad) (t : ℝ) :
    val3 (mul2 a p) t = ev a t * val2 p t := by
  simp [val3, mul2, val2, ev]
  ring

private theorem ev_sub3 (p q : Cubic) (t : ℝ) :
    val3 (sub3 p q) t = val3 p t - val3 q t := by
  simp [val3, sub3, val2, ev]
  ring

private theorem ev_extend2 (p : Quad) (t : ℝ) : val3 (extend2 p) t = 24 * val2 p t := by
  simp [val3, extend2, val2, ev]
  ring

private theorem ev_mul3 (a : ℤ × ℤ) (p : Cubic) (t : ℝ) :
    val4 (mul3 a p) t = ev a t * val3 p t := by
  simp [val4, mul3, val3, val2, ev]
  ring

private theorem ev_sub4 (p q : Quartic) (t : ℝ) :
    val4 (sub4 p q) t = val4 p t - val4 q t := by
  simp [val4, sub4, val3, val2, ev]
  ring

private theorem scaleNonpos {x : ℝ} (h : x ≤ 0) (n : ℕ) : x / 24^n ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg h (pow_nonneg (by norm_num) _)

theorem obstructs (a b c d e : ℤ × ℤ) (t : ℝ) (ht : 0 ≤ t)
    (h : obstruction a b c d e = true)
    (hs : 0 < (ev a t / 24) ∧ 0 < (ev b t / 24) ∧ 0 < (ev c t / 24) ∧ 0 < (ev d t / 24) ∧ 0 < (ev e t / 24) ∧
      0 < (ev a t / 24) * (ev b t / 24) - (ev c t / 24) ∧
      0 < (ev c t / 24) * ((ev a t / 24) * (ev b t / 24) - (ev c t / 24)) - (ev a t / 24) * ((ev a t / 24) * (ev d t / 24) - (ev e t / 24)) ∧
      0 < (ev d t / 24) * ((ev c t / 24) * ((ev a t / 24) * (ev b t / 24) - (ev c t / 24)) - (ev a t / 24) * ((ev a t / 24) * (ev d t / 24) - (ev e t / 24)))
        - (ev e t / 24) * ((ev b t / 24) * ((ev a t / 24) * (ev b t / 24) - (ev c t / 24)) - ((ev a t / 24) * (ev d t / 24) - (ev e t / 24)))) :
    False := by
  obtain ⟨_, hb, hc, hd, he, h₂, h₃, h₄⟩ := hs
  simp only [obstruction, Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact he.not_ge (div_nonpos_of_nonpos_of_nonneg (le1_sound ht h) (by norm_num))
  · exact hb.not_ge (div_nonpos_of_nonpos_of_nonneg (le1_sound ht h) (by norm_num))
  · exact hc.not_ge (div_nonpos_of_nonpos_of_nonneg (le1_sound ht h) (by norm_num))
  · exact hd.not_ge (div_nonpos_of_nonpos_of_nonneg (le1_sound ht h) (by norm_num))
  · apply h₂.not_ge
    have H := scaleNonpos (le2_sound ht h) 2
    rw [ev_mulSub] at H
    ring_nf at H ⊢
    exact H
  · apply h₃.not_ge
    have H := scaleNonpos (le3_sound ht h) 3
    simp only [ev_sub3, ev_mul2, ev_mulSub] at H
    ring_nf at H ⊢
    exact H
  · apply h₄.not_ge
    have H := scaleNonpos (le4_sound ht h) 4
    simp only [ev_sub4, ev_mul3, ev_sub3, ev_mul2, ev_extend2, ev_mulSub] at H
    ring_nf at H ⊢
    exact H

end Five

namespace Five

/-- A strictly stable shifted matrix cannot pass the obstruction test.
The same coefficient pairs are used for every nonnegative value of t. -/
theorem spectral_sound (N : Fin 5 → Fin 5 → ℤ) (h : ∀ i j, 0 ≤ N i j ∧ N i j ≤ 1)
    (t : ℝ) (ht : 0 ≤ t)
    (hs : ∀ z : ℂ, (mat N z t).det = 0 → z.re < 0) : spectral N = false := by
  cases htest : spectral N with
  | false => rfl
  | true =>
    have formula := fun z => det_formula N (detI N) (fun w u => (detI_correct N w u).symm) z t
    obtain ⟨r, s, u, v, w, hr, hs', hu, hv, hw, ha, hb, hc, hd, he⟩ :=
      factor (a := lin (coA (detI N)) t) (b := lin (coB (detI N)) t)
        (c := lin (coC (detI N)) t) (d := lin (coD (detI N)) t) (e := lin (coE (detI N)) t)
        (fun z hz => hs z ((formula z).trans hz))
    have hp := signs hr hs' hu hv hw ha hb hc hd he
    obtain ⟨e₀, e₁, d₀, d₁, c₀, c₁, b₀, b₁, a₀, a₁⟩ := extract_correct N h
    simp only [spectral, a₀, a₁, b₀, b₁, c₀, c₁, d₀, d₁, e₀, e₁] at htest
    exact (obstructs _ _ _ _ _ t ht htest hp).elim

end Five

namespace Five

private theorem walk_at {f : ℕ → Bool} {n : ℕ} (hw : walk f n = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [walk, Bool.and_eq_true] at hw
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h | h
    · exact h.symm ▸ hw.1
    · exact ih hw.2 h

private theorem carry {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  simpa only [ha, Bool.not_true, Bool.false_or] using h

set_option maxHeartbeats 1800000 in
theorem coverage (r : Fin 5 → ℕ) (hr : ∀ i, r i < 32)
    (hd : ∀ i, bit (r i) i.val = 0)
    (hn : ∀ i k : Fin 5, clash i.val (r i) (r k) = false)
    (h : ∀ q : Equiv.Perm (Fin 5), score (encode (relabel q (decode r))) ≤ score r)
    (ht : exceptional r = false) (hs : spectral (decode r) = false) :
    ∀ i, r i = 0 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := keep_all hr hd hn h
  have ha := carry (walk_at prefix_search (r 0) (hr 0)) h0
  have hb := carry (walk_at ha (r 1) (hr 1)) h1
  have hc := carry (walk_at hb (r 2) (hr 2)) h2
  have hmem : (r 0, r 1, r 2) ∈ prefixes := List.contains_iff_mem.mp hc
  have ht3 : tailCheck (r 0) (r 1) (r 2) = true := table_checked (r 0,r 1,r 2) hmem
  unfold tailCheck at ht3
  have hd3 := carry (walk_at ht3 (r 3) (hr 3)) h3
  have he := carry (walk_at hd3 (r 4) (hr 4)) h4
  have eta : rows (r 0) (r 1) (r 2) (r 3) (r 4) = r := by
    funext i
    fin_cases i <;> rfl
  rw [eta, ht, hs, Bool.or_false, Bool.or_false,
    beq_iff_eq] at he
  clear * - he
  intro i
  fin_cases i
  · change r 0 = 0
    omega
  · change r 1 = 0
    omega
  · change r 2 = 0
    omega
  · change r 3 = 0
    omega
  · change r 4 = 0
    omega

/-- A full-support positive equilibrium on five vertices with at least
one missing arc has an active characteristic root with real part at least
(δ−ε)/2. No rationality or nondegeneracy assumption is needed. -/
theorem instability {N : Graph} {ε δ θ : ℝ} {x : Fin 5 → ℝ}
    (hdiag : ∀ i, N i i = 0) (hbits : ∀ i j, N i j = 0 ∨ N i j = 1)
    (he : 0 < ε) (hd : 0 < δ) (hle : ε ≤ 1) (hx : ∀ i, 0 < x i)
    (hfix : ∀ i, x i = θ + ∑ j, weight N ε δ i j * x j)
    (hmiss : ∃ i j, N i j = 1) :
    ∃ z : ℂ, (charMatrix N ε δ z).det = 0 ∧ (δ-ε)/2 ≤ z.re := by
  by_contra! hst
  obtain ⟨p, hmax⟩ := canonical N
  obtain ⟨c, y, t, hc, ht, heq, hs⟩ := physicalBound hdiag hbits he hd hle hfix hst p
  let r := encode (relabel p N)
  have hb : ∀ i j, relabel p N i j = 0 ∨ relabel p N i j = 1 := fun i j => hbits (p i) (p j)
  obtain ⟨hr, hm⟩ := encoding hb
  change decode r = relabel p N at hm
  have hdi : ∀ i, bit (r i) i.val = 0 := by
    intro i
    have hh : decode r i i = 0 := by rw [hm]; exact hdiag (p i)
    exact_mod_cast (show (bit (r i) i.val : ℤ) = 0 from hh)
  have hrow : ∀ i, x (p i) + c * (∑ j, (decode r i j : ℝ) * x (p j)) = y := by
    rw [hm]
    exact heq
  have hx' (i) : 0 < x (p i) := hx _
  have hspec : spectral (decode r) = false := by
    rw [hm]
    refine spectral_sound (relabel p N) ?_ t ht hs
    intro i j
    specialize hb i j
    omega
  have hall := coverage r hr hdi (no_clash hdi hc hx' hrow)
    (by rw [hm]; exact hmax) (no_exception hc hx' hrow) hspec
  obtain ⟨i,j,hij⟩ := hmiss
  have hzero : decode r (p.symm i) (p.symm j) = 0 := by
    rw [decode, hall]
    simp [bit]
  rw [hm] at hzero
  simp [relabel, hij] at hzero

/-- Left to Solve, part (a). On full support there are no outside targets.
The fixed-point equation is written with the threshold explicitly. -/
theorem five_clique (N : Fin 5 → Fin 5 → ℤ) (ε δ θ : ℝ) (x : Fin 5 → ℝ)
    (hdiag : ∀ i, N i i = 0) (hbits : ∀ i j, N i j = 0 ∨ N i j = 1)
    (he : 0 < ε) (hd : 0 < δ) (hl : ε < δ / (1 + δ)) (_hθ : 0 < θ)
    (hx : ∀ i, 0 < x i)
    (hfix : ∀ i, x i = max 0 (θ + ∑ j, weight N ε δ i j * x j))
    (hst : ∀ z : ℂ, (charMatrix N ε δ z).det = 0 → z.re < 0) :
    ∀ i j, N i j = 0 := by
  have hp : 0 < 1+δ := by positivity
  have h1 : ε < 1 := hl.trans ((div_lt_one hp).2 (by linarith))
  have hd' : ε < δ := by linarith [(lt_div_iff₀ hp).1 hl, mul_pos he hd]
  have hrow (i) : x i = θ + ∑ j, weight N ε δ i j * x j := by
    have h := hfix i
    rcases le_total (θ + ∑ j, weight N ε δ i j * x j) 0 with hu | hu
    · rw [max_eq_left hu] at h
      exact ((hx i).ne' h).elim
    · rwa [max_eq_right hu] at h
  intro i j
  rcases hbits i j with h | h
  · exact h
  obtain ⟨z,hz,hr⟩ := instability hdiag hbits he hd h1.le hx hrow ⟨i,j,h⟩
  exact ((hst z hz).not_ge ((half_pos (sub_pos.mpr hd')).le.trans hr)).elim

end Five

/- Left to Solve, CTLN target-free clique problem, part (b).
The graph and activity vector are due to jaykobdetar, PR #54.
This proof derives stability from an exact annihilating polynomial and
a complex half-plane argument. It also proves nondegeneracy on every
principal block. No external data or numerical eigensolver is needed. -/

namespace Nine

open Matrix

/-- The monic degree-nine polynomial evaluated at −A by Horner's rule. -/
noncomputable def horner (A : Matrix (Fin 9) (Fin 9) ℂ) : Matrix (Fin 9) (Fin 9) ℂ :=
  ((((((((-A + (36:ℂ) • 1) * (-A) + (90:ℂ) • 1) * (-A) + (678:ℂ) • 1) * (-A) +
    (1314:ℂ) • 1) * (-A) + (2988:ℂ) • 1) * (-A) + (4593:ℂ) • 1) * (-A) +
    (4113:ℂ) • 1) * (-A) + (3546:ℂ) • 1) * (-A) + (1729:ℂ) • 1

/-- The annihilating polynomial suffices to locate all characteristic roots.
Apply the matrix identity to a nonzero eigenvector of −A. -/
theorem annihilator (A : Matrix (Fin 9) (Fin 9) ℂ) (ha : horner A = 0) (z : ℂ)
    (hz : (z • (1 : Matrix (Fin 9) (Fin 9) ℂ) + A).det = 0) :
    z^9 + 36*z^8 + 90*z^7 + 678*z^6 + 1314*z^5 +
      2988*z^4 + 4593*z^3 + 4113*z^2 + 3546*z + 1729 = 0 := by
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [add_mulVec, smul_mulVec, one_mulVec] at he
  have hneg : (-A) *ᵥ v = z • v := by
    rw [neg_mulVec, eq_neg_of_add_eq_zero_left he]
  have h : horner A *ᵥ v = 0 := by rw [ha, zero_mulVec]
  simp only [horner, add_mulVec, ← mulVec_mulVec, hneg, mulVec_smul,
    smul_mulVec, one_mulVec, smul_smul, ← add_smul] at h
  have H := (smul_eq_zero.mp h).resolve_right hv
  convert H using 1
  ring

end Nine

namespace Nine

/- The nine-neuron witness from jaykobdetar, Left to Solve biology PR #54.
Bit j of row i records the missing input j → i, starting at zero. -/
def masks (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => 160 | 1 => 24 | 2 => 290 | 3 => 128 | 4 => 320
  | 5 => 130 | 6 => 10 | 7 => 272 | _ => 10

def graph (i j : Fin 9) : ℤ := (((masks i >>> j.val) % 2 : ℕ) : ℤ)

def numerator (i : Fin 9) : ℤ :=
  match i.val with
  | 0 => 232 | 1 => 88 | 2 => 400 | 3 => 280 | 4 => 124
  | 5 => 16 | 6 => 196 | 7 => 340 | _ => 196

noncomputable def activity (i : Fin 9) : ℝ := (numerator i : ℝ) / 1729

/-- Four times I − W. -/
def scaled : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j => if i = j then 4 else 3 + 3 * graph i j

theorem is_graph : (∀ i, graph i i = 0) ∧
    (∀ i j, graph i j = 0 ∨ graph i j = 1) := by decide +kernel

theorem missing : graph 0 5 = 1 := by decide +kernel

theorem on_support : ∀ i, 0 < numerator i := by decide +kernel

theorem scaled_rhs : ∀ i, (∑ j, scaled i j * numerator j) = 6916 := by decide +kernel

def intHorner (A : Matrix (Fin 9) (Fin 9) ℤ) : Matrix (Fin 9) (Fin 9) ℤ :=
  ((((((((-A + (36:ℤ) • 1) * (-A) + (90:ℤ) • 1) * (-A) + (678:ℤ) • 1) * (-A) +
    (1314:ℤ) • 1) * (-A) + (2988:ℤ) • 1) * (-A) + (4593:ℤ) • 1) * (-A) +
    (4113:ℤ) • 1) * (-A) + (3546:ℤ) • 1) * (-A) + (1729:ℤ) • 1

def atEntry (A : Matrix (Fin 9) (Fin 9) ℤ) (i j : Fin 9) : ℤ := A i j

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem certificate_entry : ∀ i j : Fin 9, atEntry (intHorner scaled) i j = 0 := by decide +kernel

theorem certificate : intHorner scaled = 0 := by
  ext i j
  exact certificate_entry i j

noncomputable def lifted : Matrix (Fin 9) (Fin 9) ℂ :=
  (Int.castRingHom ℂ).mapMatrix scaled

theorem lifted_cert : horner lifted = 0 := by
  have h := congrArg (Int.castRingHom ℂ).mapMatrix certificate
  simp only [intHorner, map_add, map_neg, map_mul, map_zsmul, map_one, map_zero] at h
  unfold horner lifted
  norm_cast

end Nine

namespace Nine

private theorem det_of_identity_mod_three {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hm : M.map (fun x => (x : ZMod 3)) = 1) :
    M.det ≠ 0 ∧ ∀ k : ι, (M.updateCol k (fun _ => 1)).det ≠ 0 := by
  have aux (n : ℤ) (h : (n : ZMod 3) = 1) : n ≠ 0 := by
    intro hn
    rw [hn, Int.cast_zero] at h
    exact zero_ne_one h
  constructor
  · apply aux
    rw [Int.cast_det, hm, Matrix.det_one]
  · intro k
    apply aux
    rw [Int.cast_det, Matrix.map_updateCol, hm]
    simpa [Function.comp_def, Matrix.one_apply] using
      Matrix.det_updateCol_sum (1 : Matrix ι ι (ZMod 3)) k (fun _ => 1)

/-- The integral scaling of every principal block has nonzero determinant,
including after replacement of any one column by the all-ones vector. -/
theorem global_nondegenerate (A : Matrix (Fin 9) (Fin 9) ℤ)
    (hA : ∀ i j, A i j % 3 = if i = j then 1 else 0) (s : Finset (Fin 9)) :
    (A.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det ≠ 0 ∧
    ∀ k : ↥s, ((A.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).updateCol k
      (fun _ => 1)).det ≠ 0 := by
  apply det_of_identity_mod_three
  ext i j : 2
  rw [Matrix.map_apply, Matrix.submatrix_apply, Matrix.one_apply,
    ← ZMod.intCast_mod (A i.val j.val) 3]
  change (↑(A i.val j.val % 3) : ZMod 3) = _
  rw [hA]
  simp

private theorem unscale {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ)
    (hm : M.det ≠ 0 ∧ ∀ k : ι, (M.updateCol k (fun _ => 1)).det ≠ 0)
    (B : Matrix ι ι ℝ) (hB : ∀ i j, (M i j : ℝ) = 4 * B i j) :
    B.det ≠ 0 ∧ ∀ k : ι, (B.updateCol k (fun _ => 1)).det ≠ 0 := by
  have eq : M.map (fun x => (x : ℝ)) = (4 : ℝ) • B := by
    ext i j : 2
    exact hB i j
  constructor
  · intro h
    apply hm.1
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_zero, Int.cast_det, eq, Matrix.det_smul, h, mul_zero]
  · intro k h
    apply hm.2 k
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_zero, Int.cast_det, Matrix.map_updateCol, eq, Matrix.det_updateCol_smul_left]
    simp only [Function.comp_def, Int.cast_one, h, mul_zero]

/-- Passing from the integral certificate to the real matrix I−W. -/
theorem real_nondegenerate (A : Matrix (Fin 9) (Fin 9) ℤ)
    (hA : ∀ i j, A i j % 3 = if i = j then 1 else 0)
    (B : Matrix (Fin 9) (Fin 9) ℝ) (hB : ∀ i j, (A i j : ℝ) = 4 * B i j)
    (s : Finset (Fin 9)) :
    (B.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det ≠ 0 ∧
    ∀ k : ↥s, ((B.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).updateCol k
      (fun _ => 1)).det ≠ 0 :=
  unscale _ (global_nondegenerate A hA s) _ (fun i j => hB i.val j.val)

end Nine

namespace Nine

/- Routh recurrence. The real inner product of two consecutive entries
is nonnegative on the closed right half-plane, and adjacent entries
cannot vanish simultaneously. Hence the sum of the final pair is nonzero. -/

private def pair (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

private def good (u v : ℂ) : Prop := 0 ≤ pair u v ∧ (u = 0 → v ≠ 0)

private theorem step {z u v w : ℂ} (hz : 0 ≤ z.re) (h : good v w)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e : (a : ℂ) * u = (b : ℂ) * z * v + (c : ℂ) * w) : good u v := by
  constructor
  · apply nonneg_of_mul_nonneg_right _ ha
    have key : a * pair u v = b * z.re * (v.re ^ 2 + v.im ^ 2) + c * pair v w := by
      calc
        a * pair u v = pair ((a : ℂ) * u) v := by
          simp [pair, Complex.mul_re, Complex.mul_im]
          ring
        _ = _ := by rw [e]; simp [pair, Complex.mul_re, Complex.mul_im]; ring
    rw [key]
    exact add_nonneg (mul_nonneg (mul_nonneg hb.le hz)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) (mul_nonneg hc.le h.1)
  · intro hu hv
    have hcw : (c : ℂ) * w ≠ 0 := mul_ne_zero (by exact_mod_cast hc.ne') (h.2 hv)
    exact hcw (by simpa [hu, hv] using e.symm)

private theorem finish {u v : ℂ} (h : good u v) : u + v ≠ 0 := by
  intro he
  have hu : u = -v := eq_neg_of_add_eq_zero_left he
  have h0 := h.1
  simp only [hu, pair, Complex.neg_re, Complex.neg_im] at h0
  have hv : v = 0 := by
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;>
      nlinarith [sq_nonneg v.re, sq_nonneg v.im]
  exact h.2 (by simp [hu, hv]) hv

/-- Strict stability certificate for the polynomial of the scaled
nine-neuron witness. All identities hold over the complex numbers. -/
theorem exclude (z : ℂ) (hz : 0 ≤ z.re) :
    z^9 + 36*z^8 + 90*z^7 + 678*z^6 + 1314*z^5 + 2988*z^4 + 4593*z^3 +
      4113*z^2 + 3546*z + 1729 ≠ 0 := by
  let p2 : ℂ := 482992679537475 * z^2 + 696868448800069
  let p3 : ℂ := 403047107461 * z^3 + 809361714099 * z
  let p4 : ℂ := 1076059948 * z^4 + 5001504357 * z^2 + 4098544359
  let p5 : ℂ := 7111413 * z^5 + 34527587 * z^3 + 30045984 * z
  let p6 : ℂ := 23610 * z^6 + 308466 * z^4 + 1000689 * z^2 + 738283
  let p7 : ℂ := 2562 * z^7 + 44316 * z^5 + 161235 * z^3 + 125927 * z
  let p8 : ℂ := 36 * z^8 + 678 * z^6 + 2988 * z^4 + 4113 * z^2 + 1729
  let p9 : ℂ := z^9 + 90 * z^7 + 1314 * z^5 + 4593 * z^3 + 3546 * z
  have h1 : good z 1 := ⟨by simpa [pair] using hz, fun _ => one_ne_zero⟩
  have h2 : good p2 z := by
    apply step hz h1 1 482992679537475 696868448800069
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p2]
    ring
  have h3 : good p3 p2 := by
    apply step hz h2 482992679537475 403047107461 110044970438017981759145216
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p3, p2]
    ring
  have h4 : good p4 p3 := by
    apply step hz h3 403047107461 1076059948 2370471
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p4, p3, p2]
    ring
  have h5 : good p5 p4 := by
    apply step hz h4 1076059948 7111413 3935
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p5, p4, p3]
    ring
  have h6 : good p6 p5 := by
    apply step hz h5 2370471 7870 427
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p6, p5, p4]
    ring
  have h7 : good p7 p6 := by
    apply step hz h6 3935 427 6
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p7, p6, p5]
    ring
  have h8 : good p8 p7 := by
    apply step hz h7 427 6 1
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p8, p7, p6]
    ring
  have h9 : good p9 p8 := by
    apply step hz h8 36 1 1
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p9, p8, p7]
    ring
  convert finish h9 using 1
  dsimp [p9, p8]
  ring

end Nine

namespace Nine

/-- The real fixed-point matrix I − W. -/
noncomputable def systemMatrix : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - weight graph i j

theorem scaling (i j : Fin 9) : (scaled i j : ℝ) = 4 * systemMatrix i j := by
  by_cases hij : i = j
  · simp [scaled, systemMatrix, weight, hij]
  · rcases is_graph.2 i j with h | h <;> norm_num [scaled, systemMatrix, weight, hij, h]

theorem positive (i : Fin 9) : 0 < activity i := by
  exact div_pos (by exact_mod_cast on_support i) (by norm_num)

theorem equilibrium (i : Fin 9) :
    activity i = max 0 (1 + ∑ j, weight graph i j * activity j) := by
  have h : ∑ j, (scaled i j : ℝ) * (numerator j : ℝ) = 6916 := by
    exact_mod_cast scaled_rhs i
  have hx : activity i - ∑ j, weight graph i j * activity j = 1 := by
    simp only [scaling, systemMatrix, Matrix.of_apply, mul_assoc, ← Finset.mul_sum,
      sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h
    simp only [activity, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    rw [← sub_mul, ← div_eq_mul_inv]
    linarith
  have hr : 1 + ∑ j, weight graph i j * activity j = activity i := by linarith
  rw [hr, max_eq_right (positive i).le]

theorem lifted_eq (z : ℂ) :
    (4*z) • (1 : Matrix (Fin 9) (Fin 9) ℂ) + lifted =
    (4:ℂ) • charMatrix graph z := by
  ext i j : 2
  have h := congrArg (fun u : ℝ => (u : ℂ)) (scaling i j)
  simp only [systemMatrix, Matrix.of_apply, Complex.ofReal_intCast,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat] at h
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.smul_apply]
  change (4*z) * (if i = j then 1 else 0) + (scaled i j : ℂ) =
    4 * ((if i = j then z+1 else 0) - (weight graph i j : ℂ))
  rw [h]
  by_cases he : i = j <;> simp [he]
  ring

theorem stable (z : ℂ) (hz : (charMatrix graph z).det = 0) : z.re < 0 := by
  have h : ((4*z) • (1 : Matrix (Fin 9) (Fin 9) ℂ) + lifted).det = 0 := by
    rw [lifted_eq, Matrix.det_smul, hz, mul_zero]
  by_contra! hn
  apply exclude (4*z) _ (annihilator lifted lifted_cert (4*z) h)
  simp [Complex.mul_re]
  linarith

/-- A uniform certificate for every principal block and every
Cramer determinant at unit drive. This is stronger than the local
fixed-point conditions needed for the full-support witness. -/
theorem all_principal (s : Finset (Fin 9)) :
    (systemMatrix.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det ≠ 0 ∧
    ∀ k : ↥s, ((systemMatrix.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).updateCol k
      (fun _ => 1)).det ≠ 0 := by
  apply real_nondegenerate scaled _ systemMatrix scaling s
  intro i j
  by_cases h : i = j
  · norm_num [scaled, h]
  · rcases is_graph.2 i j with he | he <;> norm_num [scaled, h, he]

theorem standard_weights_legal :
    (0:ℝ) < 1/2 ∧ (0:ℝ) < 1/4 ∧ (1:ℝ)/4 < (1/2)/(1+1/2) := by norm_num

/-- Full-support counterexample at the standard parameters. -/
theorem witness : standardExample graph activity :=
  ⟨is_graph.1, is_graph.2, ⟨0, 5, by decide, missing⟩, positive, equilibrium, stable⟩

theorem part_b : ∃ (N : Fin 9 → Fin 9 → ℤ) (x : Fin 9 → ℝ), standardExample N x :=
  ⟨graph, activity, witness⟩

end Nine

theorem Bio.ctln_target_free_clique_smallest_counterexample.proof :
    type_of% @Bio.ctln_target_free_clique_smallest_counterexample.statement := by
  exact ⟨Five.five_clique, Nine.part_b⟩
