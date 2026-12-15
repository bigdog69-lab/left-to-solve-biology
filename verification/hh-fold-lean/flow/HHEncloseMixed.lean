import HHEncloseAlg

/-! Exact arithmetic used for the center and mixed variational recurrence. -/
noncomputable section
namespace HHAlg

def shift (v : ℝ) (f : ℕ → W) (k : ℕ) := if k = 0 then f 0 + scalar v else f k

def nextU (t : ℝ) (J : W) (u m n h : ℕ → W) (k : ℕ) :=
  let m2 := conv m m
  let g := conv (conv m2 m) h
  let n2 := conv n n
  let a := conv g (shift (-115) u) k
  let b := conv (conv n2 n2) (shift 12 u) k
  let c := (-1200:ℝ) • a + (-360:ℝ) • b + (-3:ℝ) • u k
  let d := if k = 0 then c + (10:ℝ) • J + scalar (31839/1000) else c
  (t/(10*((k:ℝ)+1))) • d

def nextGate (t : ℝ) (v a b : ℕ → W) (k : ℕ) :=
  (t/((k:ℝ)+1)) • (a k - conv b v k)

def delta (u : ℕ → W) (k : ℕ) := (1/16:ℝ) • (u k - if k = 0 then scalar (u 0).1.1 else 0)

def powers (b : ℕ → W) : ℕ → ℕ → W
  | 0 => fun k => if k = 0 then scalar 1 else 0
  | i+1 => conv b (powers b i)

def evaluate (r : ℕ → ℝ) (u : ℕ → W) (k : ℕ) :=
  ∑ i ∈ Finset.range (k+3), r i • powers (delta u) i k

end HHAlg
