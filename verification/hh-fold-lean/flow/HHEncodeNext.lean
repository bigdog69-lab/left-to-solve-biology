import HHEncodeOps
import HHDyadicMixed

/-!
# Packed products in the Hodgkin–Huxley update

Each call checks the convolution pack once and reads the required
coefficients individually. The final additions and divisions are identical
to those of the scalar recurrence.
-/
namespace HHQ.Pack.Vec4

def sodium (N p : ℕ) (u m h : ℕ → D) : Vec4 :=
  let M := input N m
  let m2 := mul N p M M
  let g := mul N p (mul N p m2 M) (input N h)
  mul N p g (input N (D.shift (-115) p u))

def potassium (N p : ℕ) (u n : ℕ → D) : Vec4 :=
  let L := input N n
  let n2 := mul N p L L
  mul N p (mul N p n2 n2) (input N (D.shift 12 p u))

def nextU (N p hn den : ℕ) (j : D) (u m n h : ℕ → D) : Bool × (ℕ → D) :=
  let a := sodium N p u m h
  let b := potassium N p u n
  (a.ok && b.ok, fun k =>
    let c := D.add (D.add (D.times (read4 a.val k) (-1200)) (D.times (read4 b.val k) (-360)))
      (D.times (u k) (-3))
    let d := if k = 0 then D.add (D.add c (D.times j 10)) (D.scalar (rat p 31839 1000)) else c
    D.scale d hn (10*(k+1)*den))

def nextGate (N p hn den : ℕ) (v : ℕ → D) (a b : Vec4) : Bool × (ℕ → D) :=
  let q := mul N p b (input N v)
  (a.ok && q.ok, fun k => D.scale (D.sub (read4 a.val k) (read4 q.val k)) hn ((k+1)*den))

variable {N p hn den : ℕ} {j : D} {u m n h v A B : ℕ → D} {a b : Vec4}

theorem nextU_eq (hp : p ≤ 192) (hN : N ≤ 1024)
    (ok : (nextU N p hn den j u m n h).1 = true) {k : ℕ} (hk : k < N) :
    (nextU N p hn den j u m n h).2 k = D.nextU p hn den j u m n h k := by
  have ha : (sodium N p u m h).Is
      (D.conv p (D.conv p (D.conv p (D.conv p m m) m) h) (D.shift (-115) p u)) N :=
    mul_is hp hN (mul_is hp hN
      (mul_is hp hN (mul_is hp hN (input_is N m) (input_is N m)) (input_is N m))
      (input_is N h)) (input_is N (D.shift (-115) p u))
  have hb : (potassium N p u n).Is
      (D.conv p (D.conv p (D.conv p n n) (D.conv p n n)) (D.shift 12 p u)) N :=
    mul_is hp hN (mul_is hp hN
      (mul_is hp hN (input_is N n) (input_is N n))
      (mul_is hp hN (input_is N n) (input_is N n))) (input_is N (D.shift 12 p u))
  simp only [nextU,Bool.and_eq_true] at ok
  simp only [nextU,is_read4 (ha ok.1) hk,is_read4 (hb ok.2) hk]
  rfl

theorem nextGate_eq (hp : p ≤ 192) (hN : N ≤ 1024) (ha : a.Is A N) (hb : b.Is B N)
    (ok : (nextGate N p hn den v a b).1 = true) {k : ℕ} (hk : k < N) :
    (nextGate N p hn den v a b).2 k = D.nextGate p hn den v A B k := by
  have hq := mul_is hp hN hb (input_is N v)
  simp only [nextGate,Bool.and_eq_true] at ok
  simp only [nextGate,is_read4 (ha ok.1) hk,is_read4 (hq ok.2) hk]
  rfl

#print axioms nextU_eq
#print axioms nextGate_eq
end HHQ.Pack.Vec4
