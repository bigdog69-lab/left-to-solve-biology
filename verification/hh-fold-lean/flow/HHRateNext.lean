import HHRateDefs

/-! The four physical-time coefficient updates, before interval rounding. -/
noncomputable section
namespace HHRate
open HHFold

def prod (f g : ℕ → ℝ) (k : ℕ) := ∑ i ∈ Finset.range (k+1), f i * g (k-i)
def shift (v : ℝ) (f : ℕ → ℝ) (k : ℕ) := if k = 0 then f 0 + v else f k

def nextU (t J : ℝ) (u m n h : ℕ → ℝ) (k : ℕ) :=
  let m2 := prod m m
  let g := prod (prod m2 m) h
  let n2 := prod n n
  let a := prod g (shift (-115) u) k
  let b := prod (prod n2 n2) (shift 12 u) k
  let c := a*(-1200) + b*(-360) + u k*(-3)
  let d := if k = 0 then c + J*10 + 31839/1000 else c
  d*t/(10*((k:ℝ)+1))

def scaled (i : Fin 6) (t J : ℝ) (x : Phase) (k : ℕ) :=
  t^k * jet (rhs J) (rows i ∘ Prod.fst) k x

def nextGate (t : ℝ) (v a b : ℕ → ℝ) (k : ℕ) :=
  (a k - prod b v k) * t / ((k:ℝ)+1)

end HHRate
