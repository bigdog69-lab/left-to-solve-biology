import RootDrop
import Slice14
import SliceSign

/-!
# Exclusion via the upper root of each vertical slice

Combine the vertical tangent orientation, the scalar flux comparison
and the monotone quantity along the putative periodic orbit.
-/

namespace Chemical.Nests
open FourCycles Chemical.Three Set

theorem Ordered.root_exclusion {F : FourCycles.Field} {p q : Plane}
    (h : Ordered F p q) (hS : Slice F) (L : Loop F)
    (hs : Surrounds (range L.z) p) (hp : ∀ t, Pos (L.z t)) : False := by
  apply root_drop L
  intro t hn
  apply hS.sign (hp t).1 (hp t).2 hn
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · exact ⟨_,(hp t).2,le_rfl,hlt.le⟩
  obtain ⟨w,hw,hw',hw''⟩ := h.negative_below L hs hp hS.d t hgt
  exact ⟨w, hw, hw'.le, hw''⟩

#print axioms Chemical.Nests.Ordered.root_exclusion
end Chemical.Nests
