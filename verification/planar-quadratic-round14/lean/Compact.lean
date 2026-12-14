import Network

namespace Chemical
open QuadraticODE
noncomputable section

/-- Four reactions. All statements in this file hold for arbitrary positive rates. -/
def compactRs (a b c d : ℝ) (A : 0 < a) (B : 0 < b) (C : 0 < c) (D : 0 < d) :
    List Reaction :=
  [⟨.x,(8,1),a,A⟩, ⟨.xx,(3,0),b,B⟩, ⟨.xy,(0,1),c,C⟩, ⟨.yy,(1,0),d,D⟩]

def compactField (a b c d : ℝ) : FourCycles.Field :=
  ⟨⟨b,-c,d,7*a,0,0⟩, ⟨0,0,-2*d,a,0,0⟩⟩

theorem compactFlow (a b c d : ℝ) (A : 0 < a) (B : 0 < b) (C : 0 < c) (D : 0 < d) :
    flow (compactRs a b c d A B C D) = (compactField a b c d).eval := by
  funext z
  apply Prod.ext <;>
    simp [compactRs,flow,term,counts,compactField,FourCycles.Field.eval,FourCycles.Poly.eval] <;> ring

theorem compactH (a b c d : ℝ) : ¬ (compactField a b c d).positiveDefinite := by
  intro h
  have hp := h (1,0) (by simp)
  simp [compactField, FourCycles.Field.H, FourCycles.Field.quad, FourCycles.Field.det,
    FourCycles.Poly.quad, FourCycles.Poly.dx, FourCycles.Poly.dy] at hp

end
end Chemical
