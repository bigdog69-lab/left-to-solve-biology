import ThreeEnd
import Persistence
import FourCycles.CycleIsolation

/-!
# A four-reaction realization for a rational two-species family

The xy coefficients are both negative. A positive diagonal scaling makes
them equal and one reaction consumes both species. At each other source
a common denominator realizes the two positive coefficients at once.
-/
namespace Chemical.Four
open FourCycles Set
noncomputable section

def kinetic (C F T : ℝ) : FourCycles.Field :=
  ⟨⟨1+T+C,-(13/10+2*C),C,13/10-1-T,0,0⟩,⟨4/5+F,-(1-T+2*F),F,1-4/5-T,0,0⟩⟩
