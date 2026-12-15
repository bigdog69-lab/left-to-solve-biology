import FastSeed
import ElevenFiveRows
namespace ElevenFiveSAT
open Resolution
noncomputable section
def db (j : Nat) : Nat := @Bool.rec (fun _ => Nat)
    (@Bool.rec (fun _ => Nat) (fastSeed (Nat.sub j 1)) 3 (Nat.beq j 0))
    (body j) (Nat.ble 30203 j)
theorem initDb : Span seeds db 1 30203 := by
  intro t sat prev j hj
  by_cases z : j = 0
  · exact prev _ (by omega)
  have miss : Nat.ble 30203 j = false :=
    Bool.eq_false_iff.mpr (fun h => Nat.not_le.mpr hj (Nat.ble_eq.mp h))
  have nz : Nat.beq j 0 = false :=
    Bool.eq_false_iff.mpr (fun h => z (Nat.eq_of_beq_eq_true h))
  unfold db
  rw [miss,nz]
  change Yes t (fastSeed (j-1))
  rw [fastSeedEq (j-1) (by omega)]
  exact sat _
end
end ElevenFiveSAT
