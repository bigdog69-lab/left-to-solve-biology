import Persistence
import Mathlib.Topology.Ultrafilter

/-!
# Two-sided trajectories in the omega-limit set

Fix one ultrafilter approaching a given limit point. Every time translate of
the original trajectory has a limit along that same ultrafilter. Forward
dependence on the initial state then identifies each segment of the resulting
curve, including negative-time segments, as a genuine solution.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Set Filter Function Topology Metric

/-- A complete trajectory through a cluster point, all of whose points
are themselves cluster points. -/
theorem Forward.through_limit {m b : ℝ} {f : ℝ → State} {S : Set State}
    (h : Forward m b f) (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (hs : IsCompact S) (hp : ∀ p ∈ S, Positive m b p)
    (hf : ∀ t, 0 ≤ t → f t ∈ S) {p : State} (cl : MapClusterPt p atTop f) :
    ∃ g : ℝ → State, g 0 = p ∧ (∀ t, MapClusterPt (g t) atTop f) ∧
      (∀ t, HasDerivAt g (field m b (g t)) t) := by
  obtain ⟨U,hU,lim⟩ := mapClusterPt_iff_ultrafilter.mp cl
  have top (s : ℝ) : Tendsto (fun t : ℝ => t+s) (U : Filter ℝ) atTop :=
    (tendsto_atTop_add_const_right atTop s tendsto_id).mono_left hU
  have compact (s : ℝ) : ∃ q ∈ S, Tendsto (fun t : ℝ => f (t+s)) (U : Filter ℝ) (𝓝 q) := by
    have ev : ∀ᶠ t in (U : Filter ℝ), f (t+s) ∈ S :=
      ((top s).eventually (eventually_ge_atTop 0)).mono fun t ht => hf _ ht
    exact hs.ultrafilter_le_nhds (U.map (fun t => f (t+s))) (le_principal_iff.mpr ev)
  choose g hg conv using compact
  have zero : g 0 = p :=
    tendsto_nhds_unique (conv 0) (by simpa only [add_zero] using lim)
  have mem (s : ℝ) : MapClusterPt (g s) atTop f :=
    MapClusterPt.of_comp (u := f) (top s) (conv s).mapClusterPt
  refine ⟨g,zero,mem,?_⟩
  intro t
  let s := t-1
  let w := flow b m (g s)
  obtain ⟨dw,iw⟩ := flow_exists hm hb hb' (hp (g s) (hg s))
  have cmp (u : ℝ) (hu : s ≤ u) : g u = w (u-s) := by
    apply tendsto_nhds_unique (conv u)
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨δ,hd,near⟩ := dw.near (sub_nonneg.mpr hu) he
    filter_upwards [Metric.tendsto_nhds.mp (conv s) δ hd,
      (top s).eventually (eventually_ge_atTop 0)] with r hr hpos
    have init : dist (f (0+(r+s))) (w 0) < δ := by
      rw [zero_add,show w 0 = g s from iw]
      exact hr
    have e := near _ (h.shift hpos) init
    rw [show u-s+(r+s) = r+u by ring] at e
    exact e
  have lt : s < t := by unfold s; linarith
  have eq : g =ᶠ[𝓝 t] fun u => w (u-s) := by
    filter_upwards [lt_mem_nhds lt] with u hu using cmp u hu.le
  rw [cmp t lt.le]
  exact ((dw (t-s) (sub_nonneg.mpr lt.le)).comp_sub_const t s).congr_of_eventuallyEq eq

/-- The cluster set is nonempty, compact, positively and negatively invariant,
and contained in every compact set containing the original trajectory. -/
theorem Forward.omega {m b : ℝ} {f : ℝ → State} {S : Set State}
    (h : Forward m b f) (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (hs : IsCompact S) (hp : ∀ p ∈ S, Positive m b p)
    (hf : ∀ t, 0 ≤ t → f t ∈ S) :
    ∃ K : Set State, K ⊆ S ∧ IsCompact K ∧ K.Nonempty ∧
      (∀ p ∈ K, ∀ U : Set State, IsOpen U → p ∈ U → ∃ t : ℝ, 0 ≤ t ∧ f t ∈ U) ∧
      ∀ p ∈ K, ∃ g : ℝ → State, g 0 = p ∧ (∀ t, g t ∈ K) ∧
        (∀ t, HasDerivAt g (field m b (g t)) t) := by
  let K : Set State := {p | MapClusterPt p atTop f}
  have ev : ∀ᶠ t in atTop, f t ∈ S := (eventually_ge_atTop 0).mono hf
  have sub : K ⊆ S := fun _ hp' => hs.isClosed.mem_of_mapClusterPt hp' ev
  obtain ⟨p,_,cl⟩ := hs.exists_mapClusterPt_of_frequently ev.frequently
  refine ⟨K,sub,hs.of_isClosed_subset isClosed_setOfPred_clusterPt sub,⟨p,cl⟩,?_,
    fun _ hq => h.through_limit hm hb hb' hs hp hf hq⟩
  intro q hq U hU hu
  have many := mapClusterPt_iff_frequently.mp hq U (hU.mem_nhds hu)
  obtain ⟨t,ht,ht'⟩ := (many.and_eventually (eventually_ge_atTop 0)).exists
  exact ⟨t,ht',ht⟩

#print axioms Forward.omega
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
