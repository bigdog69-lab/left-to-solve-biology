import HHRateReadout
import HHTrialRem
import HHDyadicPiece

namespace HHTrial
open HHRate HHQ
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def whole : Piece := ⟨(wideu 0).lo, (wideu 0).hi, 4, 42, 70⟩
def midpoint : ℤ := (wideu 0).c
def leftPiece : Piece := {whole with hi:=midpoint}
def rightPiece : Piece := {whole with lo:=midpoint}
def ready (w : Piece) : Prop :=
  w.Valid 128 ∧ 0 < (w.en 128 0).lo ∧ 0 < (w.em 128 0).lo ∧
  0 < (denTable 128 (w.xh 128) 0).lo
instance (w : Piece) : Decidable (ready w) := by unfold ready; infer_instance

def partialRates (w : Piece) (k : ℕ) (i : Fin 6) : B :=
  tabulate 128 (w.en 128) (w.em 128) (w.xh 128)
    (whole.bn 128) (whole.bm 128) (whole.ah 128) k i

def contained (a b : B) : Bool := decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)

def chk (w : Piece) (k : ℕ) (i : Fin 6) : Bool :=
  contained (partialRates w k i) (wideRates i k)

end HHTrial
