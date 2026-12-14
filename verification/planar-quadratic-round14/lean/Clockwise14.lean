import FourCycles.Counting
import FourCycles.ChordRotation

/-!
# Clockwise motion about an enclosed mark

Gerko's strict angular inequality in a radial frame applies to every
orbit point, including all horizontal and vertical tangencies.
-/

namespace Chemical.Nests
open FourCycles Set

theorem strict_clockwise {F : FourCycles.Field} {p : Plane} (L : Loop F)
    (hp : p ∈ F.marks) (hx : F.Y.dx p < 0) (hs : Surrounds (range L.z) p)
    (t : ℝ) : wedge (L.z t - p) (F.eval (L.z t)) < 0 := by
  obtain ⟨B,hB⟩ := radial_frame F
  have hch : L.z t ∈ B.chords L := ⟨t,t,rfl,rfl,le_rfl,le_rfl⟩
  have hne : L.z t ≠ p := fun he => hs.1 ⟨t,he⟩
  have he := ((disk_marks F).subset_good hp).1
  exact neg_of_mul_pos_right (B.chords_angular hB L hs he hch hne) hx.le

#print axioms Chemical.Nests.strict_clockwise
end Chemical.Nests
