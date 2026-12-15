import HHDyadicPiece

/-! The common truncation index is independent of the requested coefficient
for k ≤ ecoN. Keeping it syntactically fixed lets kernel reduction reuse all
earlier recurrence steps when checking a table. -/
namespace HHQ.Piece
open HHRate

def ecoFast (w : Piece) (p : ℕ) (a v : ℤ) (k : ℕ) : B :=
  if k ≤ w.ecoN then momentQ (p+64) (arg (floorArg (p+64) (a*2^p-v) (10*2^p)))
    (w.endpoint p a 10 v) w.ecoN k else w.eco p a v k

def enFast (w : Piece) (p k : ℕ) : B :=
  B.enclose (w.ecoFast p 10 w.hi k) (w.ecoFast p 10 w.lo k) 64
def emFast (w : Piece) (p k : ℕ) : B :=
  B.enclose (w.ecoFast p 25 w.hi k) (w.ecoFast p 25 w.lo k) 64

theorem ecoFast_eq (w : Piece) (p : ℕ) (a v : ℤ) (k : ℕ) :
    w.ecoFast p a v k = w.eco p a v k := by
  unfold ecoFast
  split
  · rename_i h
    rw [eco, max_eq_right h]
  · rfl

namespace Valid
variable {w : Piece} {p : ℕ} {u : ℝ} (h : w.Valid p)
    (hu : (w.lo:ℝ) ≤ u*2^p ∧ u*2^p ≤ w.hi)
include h hu

theorem enFast (k : ℕ) : (w.enFast p k).In p (ecoef k ((10-u)/10)) := by
  rw [Piece.enFast,ecoFast_eq,ecoFast_eq]
  exact h.en hu k

theorem emFast (k : ℕ) : (w.emFast p k).In p (ecoef k ((25-u)/10)) := by
  rw [Piece.emFast,ecoFast_eq,ecoFast_eq]
  exact h.em hu k

end Valid
end HHQ.Piece
