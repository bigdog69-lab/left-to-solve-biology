import ThreeResolved
import FourCycles.RegularBand
import FourCycles.PhysicalRetention
import FourCycles.CycleIsolation

/-!
# A positive limit cycle excludes every other positive periodic orbit

Whenever one of these fields has an isolated positive cycle, every
forward return germ on every positive periodic orbit has multiplier
strictly between zero and one. Gerko's section results then imply
hyperbolicity, isolation and persistence under coefficient changes.
-/
namespace Chemical.Three
open FourCycles Set Filter
open scoped Topology
variable {rs : List Reaction} {Γ Δ : Orbit}

theorem forward_derivative (hl : rs.length ≤ 3)
    (ho : (positiveCycles (flow rs)).Nonempty) (hpos : ∀ p ∈ Γ, Pos p)
    {P : ℝ → ℝ} {r : ℝ} (hr : ReturnAt (network rs) Γ P r) :
    deriv P r ∈ Ioo 0 1 := by
  obtain ⟨T,ht,z,hz,hper,rfl,hno,hd⟩ := hr.multiplier
  rw [hd]
  exact (unique_attracting hl ho).2.multiplier ht hz hper
    (fun t => hpos _ (mem_range_self t)) hno

theorem hyperbolic (hl : rs.length ≤ 3)
    (ho : (positiveCycles (flow rs)).Nonempty)
    (hp : (network rs).PeriodicOrbit Γ) (hpos : ∀ p ∈ Γ, Pos p) :
    (network rs).hyperbolic Γ := by
  obtain ⟨s⟩ := Retention.section_exists hp
  exact ⟨_,_,s.return_at hp,(forward_derivative hl ho hpos (s.return_at hp)).2.ne⟩

/-- Isolation of the second orbit is not a hypothesis. -/
theorem only_periodic (hl : rs.length ≤ 3) (hc : Γ ∈ positiveCycles (flow rs))
    (hp : (network rs).PeriodicOrbit Δ) (hpos : ∀ p ∈ Δ, Pos p) :
    Γ = Δ := by
  have hh := hyperbolic hl ⟨Γ,hc⟩ hp hpos
  apply encard_le_one_iff.mp (threeUpper rs hl) Γ Δ hc
  rw [← network_eval]
  exact ⟨((network rs).mem_cycles_iff_pointIsolated Δ).mp (Confinement.hyperbolic_cycle hh),hpos⟩

theorem persists_in {F : FourCycles.Field} (hh : F.hyperbolic Γ)
    {U : Set Plane} (hu : IsOpen U) (hsub : Γ ⊆ U) :
    ∀ᶠ c in 𝓝 (Flow.coefficients F), ∃ C, C ∈ (Flow.field c).cycles ∧
      (Flow.field c).hyperbolic C ∧ C ⊆ U := by
  have hp : F.PeriodicOrbit Γ := by obtain ⟨P,r,h,_⟩ := hh; exact h.periodic
  obtain ⟨s⟩ := Retention.section_exists hp
  have hs := s.near_cycle hu hsub (s.positive hp)
  obtain ⟨V,hv,W,hw,hp'⟩ := mem_nhds_prod_iff.mp hs
  filter_upwards [hv,s.simple_persists hh hw] with c hc hw'
  obtain ⟨x,hx,hz,hd⟩ := hw'
  obtain ⟨C,hC,hhC,hCU,_⟩ := hp' (show (c,x) ∈ V ×ˢ W from ⟨hc,hx⟩) hz hd
  exact ⟨C,hC,hhC,hCU⟩

theorem robust (hl : rs.length ≤ 3) (ho : (positiveCycles (flow rs)).Nonempty) :
    ∀ᶠ c in 𝓝 (Flow.coefficients (network rs)), (positiveCycles (Flow.field c).eval).Nonempty := by
  obtain ⟨Γ,hc⟩ := ho
  have hh : (network rs).hyperbolic Γ := by
    apply hyperbolic hl ⟨Γ,hc⟩ _ hc.2
    rw [← network_eval] at hc
    exact hc.1.1
  have hu : IsOpen {p : Plane | Pos p} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  filter_upwards [persists_in hh hu (fun _ hp => hc.2 _ hp)] with c hc'
  obtain ⟨C,hC,_,hU⟩ := hc'
  exact ⟨C,((Flow.field c).mem_cycles_iff_pointIsolated C).mp hC,fun _ h => hU h⟩

#print axioms forward_derivative
#print axioms only_periodic
#print axioms robust
end Chemical.Three
