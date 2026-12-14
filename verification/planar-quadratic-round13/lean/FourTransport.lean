import FourFamily
import FourCanonical
import FourCycles.Perko

/-!
# Transport the three-cycle nest to the rational family

In the inverse affine map the coordinates are
x = 1 + (5u + w)/4 and y = 1 + u. Time is unchanged.
-/
namespace Chemical.Four
open FourCycles FourCycles.Perko
noncomputable section

def inverseBasis : Mat := ⟨5/4,1/4,1,0⟩

theorem field_transport (C F T : ℝ) (z : Plane) :
    (kinetic C F T).eval (inverseBasis.apply z + (1,1)) =
      inverseBasis.apply ((canonical C F T).eval z) := by
  apply Prod.ext <;>
    simp [inverseBasis,Mat.apply,kinetic,canonical,FourCycles.Field.eval,Poly.eval] <;> ring

def transport (C F T : ℝ) : Conjugacy (canonical C F T) (kinetic C F T) :=
  affine_conjugacy _ _ inverseBasis (by norm_num [inverseBasis,Mat.det])
    (1,1) (field_transport C F T)

theorem transport3 (C F T : ℝ) :
    ((canonical C F T).nest 0).encard = ((kinetic C F T).nest (1,1)).encard := by
  have ho : (transport C F T).map 0 = (1,1) := by
    change inverseBasis.apply 0 + (1,1) = _
    simp [inverseBasis,Mat.apply]
  rw [(transport C F T).nest_count, ho]

#print axioms Chemical.Four.transport3
end
end Chemical.Four
