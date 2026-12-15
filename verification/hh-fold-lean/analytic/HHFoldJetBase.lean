import HHSpectral

/-!
An outward rounded 4-component affine recurrence computed with
128 fractional bits. Each packed component is a sign bit, a 159-bit
magnitude and a 160-bit radius. Panels store local Jacobians with two
inhomogeneous columns, and the corresponding five global directions.
-/
namespace HHJet
def O : Nat := 2^128
abbrev Ball := Nat × Nat × Nat
def atB (x i : Nat) : Ball :=
  let c := (x >>> (320*i)) % 2^160
  let r := (x >>> (320*i+160)) % 2^160
  (if c%2 = 0 then c/2 else 0, if c%2 = 1 then c/2 else 0, r)
def plus (a b : Ball) : Ball := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def times (a b : Ball) : Ball :=
  (a.1*b.1 + a.2.1*b.2.1, a.1*b.2.1 + a.2.1*b.1,
    (a.1 + a.2.1)*b.2.2 + (b.1 + b.2.1 + b.2.2)*a.2.2)
def inside (a b : Ball) : Bool :=
  decide (a.1 + b.2.1*O + a.2.2 ≤ b.1*O + a.2.1 + b.2.2*O) &&
  decide (b.1*O + a.2.1 + a.2.2 ≤ a.1 + b.2.1*O + b.2.2*O)
def lin (a x i j : Nat) :=
  let prod := fun k => times (atB a (i*6+k)) (atB x (k*5+j))
  let b := if j < 3 then (0,0,0) else atB a (i*6+j+1)
  plus (plus (plus (prod 0) (prod 1)) (plus (prod 2) (prod 3))) (times b (O,0,0))
def passed (a x y : Nat) : Bool :=
  (List.range 4).all fun i => (List.range 5).all fun j =>
    inside (lin a x i j) (atB y (i*5+j))

noncomputable section
def encl (x : ℝ) (a : Ball) : Prop := |x - ((a.1:ℝ)-a.2.1)| ≤ a.2.2
def holds (x : ℝ) (a : Ball) : Prop := encl (x*O) a

variable {x y : ℝ} {a b : Ball}
theorem add (h : encl x a) (g : encl y b) : encl (x+y) (plus a b) := by
  unfold encl at *
  simp only [plus,Nat.cast_add]
  convert! (abs_add_le _ _).trans (add_le_add h g) using 2
  ring

theorem mag (a : Ball) : |(a.1:ℝ)-a.2.1| ≤ (a.1:ℝ)+a.2.1 :=
  (abs_sub _ _).trans (by simp)

theorem mul (h : encl x a) (g : encl y b) : encl (x*y) (times a b) := by
  unfold encl at *
  have v := (abs_sub_abs_le_abs_sub y ((b.1:ℝ)-b.2.1)).trans g
  have u : |y| ≤ (b.1:ℝ) + b.2.1 + b.2.2 := by linarith [mag b]
  have p := mul_le_mul (mag a) g (abs_nonneg _) (by positivity)
  have q := mul_le_mul u h (abs_nonneg _) (by positivity)
  rw [← abs_mul] at p q
  simp only [times,Nat.cast_add,Nat.cast_mul]
  convert! (abs_add_le _ _).trans (add_le_add p q) using 2
  ring

theorem narrow (h : encl (x * O) a) (check : inside a b = true) : encl x b := by
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at check
  have p := (Nat.cast_le (α:=ℝ)).mpr check.1
  have q := (Nat.cast_le (α:=ℝ)).mpr check.2
  simp only [Nat.cast_add,Nat.cast_mul,O,Nat.cast_pow,Nat.cast_ofNat] at p q
  simp only [encl,abs_le,O,Nat.cast_pow,Nat.cast_ofNat] at h ⊢
  constructor <;> linarith

theorem transfer {u v w s x y z t d : ℝ} {a b c e f g h i j r : Ball}
    (p : holds u a) (q : holds v b) (l : holds w c) (m : holds s e)
    (p' : holds x f) (q' : holds y g) (l' : holds z h) (m' : holds t i)
    (pd : holds d j)
    (test : inside (plus (plus (plus (times a f) (times b g)) (plus (times c h) (times e i)))
      (times j (O,0,0))) r = true) :
    holds (u*x + v*y + (w*z + s*t) + d) r := by
  have one : encl (O:ℝ) (O,0,0) := by simp [encl]
  apply narrow _ test
  convert! add (add (add (mul p p') (mul q q')) (add (mul l l') (mul m m'))) (mul pd one) using 1
  ring
end
end HHJet
