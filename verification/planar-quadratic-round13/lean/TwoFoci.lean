import FourCycles.Geometry
import Network

/-!
# A test of a proposed strengthening

A positive-definite homogeneous Jacobian determinant and inward axes
are compatible with two positive foci. This also happens for fields
realized by integer-rate reactions. Consequently, excluding a mixed
distribution of limit cycles needs an additional argument. There is
no assertion that the example has a cycle.
-/

namespace Chemical.TwoFoci
open FourCycles
noncomputable section

def exampleField : FourCycles.Field :=
  ⟨⟨2,-5,2,-6,0,7⟩,⟨6,-12,4,3,-1,0⟩⟩

def exampleNetwork : List Reaction :=
  [⟨.xx, (3,3), 2, by norm_num⟩,
   ⟨.xy, (0,0), 5, by norm_num⟩,
   ⟨.xy, (1,0), 7, by norm_num⟩,
   ⟨.yy, (1,4), 2, by norm_num⟩,
   ⟨.x, (0,1), 3, by norm_num⟩,
   ⟨.x, (0,0), 3, by norm_num⟩,
   ⟨.y, (0,0), 1, by norm_num⟩,
   ⟨.empty, (1,0), 7, by norm_num⟩]

theorem realization : exampleField.eval = flow exampleNetwork := by
  funext z
  ext <;> norm_num [exampleField, FourCycles.Field.eval, Poly.eval,
    exampleNetwork, flow, term, counts] <;> ring

theorem definite : exampleField.positiveDefinite := by
  intro z hz
  have he : exampleField.H z = 4 * z.1 ^ 2 + 8 * (z.1 - z.2)^2 := by
    simp only [exampleField, FourCycles.Field.H, FourCycles.Field.det,
      FourCycles.Field.quad, Poly.quad, Poly.dx, Poly.dy]
    ring
  rw [he]
  by_cases hx : z.1 = 0
  · have hy : z.2 ≠ 0 := fun h => hz (Prod.ext hx h)
    rw [hx]
    nlinarith [sq_pos_of_ne_zero hy]
  · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (z.1-z.2)]

theorem foci :
    (1,1) ∈ exampleField.good ∧ (3,7) ∈ exampleField.good := by
  norm_num [exampleField, FourCycles.Field.good, FourCycles.Field.eval,
    FourCycles.Field.trace, FourCycles.Field.det, Poly.eval, Poly.dx, Poly.dy, Prod.ext_iff]

theorem counterexample :
    ¬ (∀ F : FourCycles.Field, inward F.eval → F.positiveDefinite →
      ∀ a b : Plane, a ∈ F.good → b ∈ F.good →
      0 < a.1 → 0 < a.2 → 0 < b.1 → 0 < b.2 → a = b) := by
  intro h
  have hi : inward exampleField.eval := by rw [realization]; exact faces _
  have hEq := h exampleField hi definite _ _ foci.1 foci.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hEq

end
end Chemical.TwoFoci
