import HHDyadicDot
import HHEncloseAlg

/-! Directed arithmetic for four columns of a jet. Products have one final
rounding per output column, including all four mixed contributions. -/
namespace HHQ
open HHAlg
abbrev D := Four B

def Covers (b : D) (p : ℕ) (x : W) : Prop :=
  b.1.1.In p x.1.1 ∧ b.1.2.In p x.1.2 ∧ b.2.1.In p x.2.1 ∧ b.2.2.In p x.2.2

namespace D
def scalar (b : B) : D := ((b,B.zero),(B.zero,B.zero))
def zero := scalar B.zero

def add (a b : D) : D :=
  ((a.1.1.add b.1.1,a.1.2.add b.1.2), (a.2.1.add b.2.1,a.2.2.add b.2.2))

def sub (a b : D) : D :=
  ((a.1.1.sub b.1.1,a.1.2.sub b.1.2), (a.2.1.sub b.2.1,a.2.2.sub b.2.2))

def scale (a : D) (n d : ℤ) : D :=
  ((a.1.1.scale n d,a.1.2.scale n d), (a.2.1.scale n d,a.2.2.scale n d))

def raw (a b : D) : D :=
  ((a.1.1.raw b.1.1, (a.1.1.raw b.1.2).add (a.1.2.raw b.1.1)),
   ((a.1.1.raw b.2.1).add (a.2.1.raw b.1.1),
    (((a.1.1.raw b.2.2).add (a.1.2.raw b.2.1)).add
      (a.2.1.raw b.1.2)).add (a.2.2.raw b.1.1)))

def rnd (a : D) (p : ℕ) : D :=
  ((a.1.1.rnd p,a.1.2.rnd p),(a.2.1.rnd p,a.2.2.rnd p))

def mul (p : ℕ) (a b : D) : D := rnd (raw a b) p

def accum (f : ℕ → D) : ℕ → D
  | 0 => zero
  | n+1 => add (accum f n) (f n)

def conv (p : ℕ) (a b : ℕ → D) (k : ℕ) : D :=
  rnd (accum (fun i => raw (a i) (b (k-i))) (k+1)) p
end D

namespace Covers
variable {a b : D} {x y : W} {p : ℕ}

theorem scalar {b : B} {r : ℝ} (h : b.In p r) : Covers (D.scalar b) p (HHAlg.scalar r) :=
  ⟨h,B.In.zero _,B.In.zero _,B.In.zero _⟩

theorem zero (p : ℕ) : Covers D.zero p 0 := scalar (B.In.zero p)

theorem add (h : Covers a p x) (k : Covers b p y) : Covers (D.add a b) p (x+y) :=
  ⟨h.1.add k.1,h.2.1.add k.2.1,h.2.2.1.add k.2.2.1,h.2.2.2.add k.2.2.2⟩

theorem sub (h : Covers a p x) (k : Covers b p y) : Covers (D.sub a b) p (x-y) :=
  ⟨h.1.sub k.1,h.2.1.sub k.2.1,h.2.2.1.sub k.2.2.1,h.2.2.2.sub k.2.2.2⟩

theorem scale (h : Covers a p x) (n : ℤ) {d : ℤ} (hd : 0 < d) :
    Covers (D.scale a n d) p (((n:ℝ)/d) • x) := by
  have aux {z : ℝ} {b : B} (hb : b.In p z) : (b.scale n d).In p (((n:ℝ)/d) * z) := by
    rw [div_mul_eq_mul_div,mul_comm (n:ℝ)]
    exact hb.scale n hd
  exact ⟨aux h.1,aux h.2.1,aux h.2.2.1,aux h.2.2.2⟩

theorem raw (h : Covers a p x) (k : Covers b p y) :
    Covers (D.raw a b) (2*p) (HHAlg.mul x y) :=
  ⟨h.1.raw k.1, (h.1.raw k.2.1).add (h.2.1.raw k.1),
    (h.1.raw k.2.2.1).add (h.2.2.1.raw k.1),
    (((h.1.raw k.2.2.2).add (h.2.1.raw k.2.2.1)).add
      (h.2.2.1.raw k.2.1)).add (h.2.2.2.raw k.1)⟩

theorem rnd (h : Covers a (2*p) x) : Covers (D.rnd a p) p x :=
  ⟨h.1.rnd,h.2.1.rnd,h.2.2.1.rnd,h.2.2.2.rnd⟩

theorem mul (h : Covers a p x) (k : Covers b p y) : Covers (D.mul p a b) p (HHAlg.mul x y) :=
  (h.raw k).rnd

theorem accum {n : ℕ} {a : ℕ → D} {x : ℕ → W} (h : ∀ i < n, Covers (a i) p (x i)) :
    Covers (D.accum a n) p (∑ i ∈ Finset.range n, x i) := by
  induction n with
  | zero => simpa [D.accum] using zero p
  | succ n ih =>
    rw [D.accum,Finset.sum_range_succ]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega))

theorem conv {k : ℕ} {a b : ℕ → D} {x y : ℕ → W}
    (h : ∀ i ≤ k, Covers (a i) p (x i)) (g : ∀ i ≤ k, Covers (b i) p (y i)) :
    Covers (D.conv p a b k) p (HHAlg.conv x y k) := by
  apply rnd
  apply accum
  intro i hi
  exact (h i (by omega)).raw (g (k-i) (by omega))

#print axioms conv
end Covers
end HHQ
