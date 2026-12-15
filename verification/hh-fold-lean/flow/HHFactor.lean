import HHEncloseMixed
import HHRateNext

/-! Scalar power series used in the computation of all variational columns. -/
noncomputable section
namespace HHAlg

def dr (r : ℕ → ℝ) (i : ℕ) := ((i:ℝ)+1)*r (i+1)

def spw (z : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => if k=0 then 1 else 0
  | i+1 => HHRate.prod z (spw z i)

def sev (r z : ℕ → ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.range (k+1), r i * spw z i k

def factored (r : ℕ → ℝ) (u : ℕ → W) (k : ℕ) :=
  let d := delta u
  let z := fun j => (d j).1.1
  let e := fun j => (d j).1.2
  let n := fun j => (d j).2.1
  let w := fun j => (d j).2.2
  let f := sev r z
  let g := sev (dr r) z
  let h := sev (dr (dr r)) z
  ((f k, HHRate.prod g e k), (HHRate.prod g n k, HHRate.prod g w k + HHRate.prod (HHRate.prod h n) e k))
end HHAlg
