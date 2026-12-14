import Goel72

/-!
# Two separated positive limit cycles exhaust the plane

Every positive cycle has an enclosed equilibrium. Disjoint interiors
make the two equilibria distinct, so the two-nest theorem applies.
Neither a product bound nor a restriction on the rates is required
beyond the definition of a channel.
-/
namespace PlanarOrderTwo
open Chemical Chemical.Nests

theorem toApart {rs : List Channel} (hs : twoSeparated rs) :
    Apart (flow (rs.map lift)) := by
  unfold twoSeparated at hs
  rw [← of_field (lift_field rs), ← Three.network_eval] at hs
  rw [← Three.network_eval]
  obtain ⟨Γ,hΓ,Δ,hΔ,hne,hd,hi⟩ := hs
  obtain ⟨a,ha,_,hsa⟩ := Three.mark hΓ
  obtain ⟨b,hb,_,hsb⟩ := Three.mark hΔ
  refine ⟨Γ,hΓ,Δ,hΔ,hne,hd,hi,a,b,?_,ha.1,hb.1,hsa,hsb⟩
  rintro rfl
  exact Set.disjoint_left.mp hi hsa hsb

theorem all_two (rs : List Channel) (hs : twoSeparated rs) :
    (positiveLimitCycles rs).encard = 2 := by
  rw [← of_field (lift_field rs)]
  exact (toApart hs).two

theorem all_plane_two (rs : List Channel) (hs : twoSeparated rs) :
    (QuadraticODE.cycles (field rs)).encard = 2 := by
  rw [← lift_field rs]
  exact (toApart hs).global_two

theorem all_plane_positive (rs : List Channel) (hs : twoSeparated rs) :
    QuadraticODE.cycles (field rs) = positiveLimitCycles rs := by
  obtain ⟨Γ,Δ,_,hp,hq,_⟩ := (toApart hs).pair
  rw [← of_field (lift_field rs), ← lift_field rs]
  exact hp.trans hq.symm

#print axioms PlanarOrderTwo.all_two
#print axioms PlanarOrderTwo.all_plane_two
#print axioms PlanarOrderTwo.all_plane_positive
end PlanarOrderTwo
