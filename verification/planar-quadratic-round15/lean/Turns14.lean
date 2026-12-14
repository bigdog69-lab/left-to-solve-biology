import OrderedBase
import FourCycles.Curvature

/-!
# Orientation of the enclosing orbit

Gerko's nonvanishing curvature and radial slope determine the orientation
of a loop from the focus it encloses. In particular every vertical tangent
around the first ordered equilibrium has strictly positive P_y.
-/

namespace Chemical.Nests
open FourCycles Chemical.Three Set
variable {F : FourCycles.Field} {p q : Plane}

theorem Ordered.clockwise (h : Ordered F p q) (L : Loop F)
    (hs : Surrounds (range L.z) p) (t : ℝ) : F.curvature (L.z t) < 0 := by
  obtain ⟨B,hB⟩ := radial_frame F
  have hc := B.y_cont.comp L.continuous
  have hf := (B.slope_cont F).comp hc
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := B.surrounds_level hs
  obtain ⟨s,hs'⟩ := intermediate_value_univ l r hc ⟨hl.le,hr.le⟩
  have hneg : B.slope F (B.y (L.z s)) < 0 := by
    change B.y (L.z s) = B.y p at hs'
    rw [hs',B.slope_eq hB]
    exact neg_of_mul_pos_right (good_rotation h.hp B.nonzero) h.px.le
  obtain ⟨u,hu⟩ := Frame.Loop_min L _ B.y_cont
  have hmin : IsLocalMin (fun v => B.y (L.z v)) u := Filter.Eventually.of_forall hu
  have hv := hmin.hasDerivAt_eq_zero (B.y_deriv L u)
  have hn : F.rotation (L.z u) B.v < 0 := by
    rw [← B.slope_eq hB]
    by_contra! hn
    obtain ⟨a,ha⟩ := intermediate_value_univ s u hf ⟨hneg.le,hn⟩
    exact B.slope_ne hB L a ha
  let c := B.x (F.eval (L.z u))
  have he : F.eval (L.z u) = (c * B.v.1, c * B.v.2) := by
    simpa [hv,Frame.point,c] using (B.point_xy (F.eval (L.z u))).symm
  have heq : F.curvature (L.z u) = c^2 * F.rotation (L.z u) B.v := by
    rw [Field.curvature,he]
    dsimp [Field.rotation,Poly.tangent]
    ring
  have hnon : F.curvature (L.z u) ≤ 0 :=
    heq.trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn.le)
  by_contra! hh
  obtain ⟨w,hw⟩ := intermediate_value_univ u t (F.curvature_cont.comp L.continuous) ⟨hnon,hh⟩
  exact L.curvature_ne w hw

theorem Ordered.turn (h : Ordered F p q) (L : Loop F)
    (hs : Surrounds (range L.z) p) (t : ℝ) (hx : F.X.eval (L.z t) = 0) :
    0 < F.X.dy (L.z t) := by
  have hn := h.clockwise L hs t
  change (F.eval (L.z t)).1 = 0 at hx
  unfold Field.curvature Field.rotation Poly.tangent at hn
  rw [hx] at hn
  by_contra! hz
  linarith only [hn,mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg (F.eval (L.z t)).2)]

#print axioms Chemical.Nests.Ordered.turn
end Chemical.Nests
