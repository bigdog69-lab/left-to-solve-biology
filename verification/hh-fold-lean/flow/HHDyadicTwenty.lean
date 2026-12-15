import HHDyadicPiece
import HHFastPiece
import HHRateDefs

namespace HHQ
open HHRate

def point20 (p : ℕ) : Piece := ⟨20*2^p,20*2^p,4,42,70⟩
def rates20 (p k : ℕ) (i : Fin 6) : B :=
  let w := point20 p
  tabulate p (w.enFast p) (w.emFast p) (w.xh p) (w.bn p) (w.bm p) (w.ah p) k i

def Ready20 (p : ℕ) : Prop :=
  (point20 p).Valid p ∧ 0 < ((point20 p).enFast p 0).lo ∧
  0 < ((point20 p).emFast p 0).lo ∧ 0 < (denTable p ((point20 p).xh p) 0).lo

instance (p : ℕ) : Decidable (Ready20 p) := by unfold Ready20; infer_instance
end HHQ
