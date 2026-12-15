import ElevenFiveCoverage
import ElevenFiveUnsat
namespace ElevenFiveSAT
open Resolution Eleven

/-- The 30202 seed derivations and the resolution certificate rule out
the symmetry-normalized eleven-variable, five-sink screen. -/
theorem impossible (r : Model) : False := by
  apply unsat (asgn r)
  intro i
  by_cases h : i < 30202
  · exact covered r i (Nat.zero_le i) h
  · have same : seeds i = seeds 0 := by simp [seeds,h]
    rw [same]
    exact seed0 r
end ElevenFiveSAT
#print axioms ElevenFiveSAT.impossible

