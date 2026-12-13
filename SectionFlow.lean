import ReturnMap
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
Construct a Poincaré map by the implicit function theorem applied to
the flow near a period. Use a linear coordinate system with the velocity
as the last basis vector. Only the transverse block of the monodromy is
diagonal in these coordinates. The phase component is unrestricted.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Set Filter Function Topology

/-- Flow and spectral data at a cycle. The differential is taken jointly
in the initial point and time. There is no return map among the inputs. -/
structure FlowJet {m b : ℝ} (c : Cycle m b) (r : ℝ) where
  T : ℝ
  posT : 0 < T
  period : c.state T = c.state 0
  φ : State × ℝ → State
  solves : ∀ᶠ p in 𝓝 (c.state 0),
    Forward m b (fun t => φ (p,t)) ∧ φ (p,0) = p
  D : State × ℝ →L[ℝ] State
  deriv : HasStrictFDerivAt φ D (c.state 0, T)
  e : State ≃L[ℝ] Section × ℝ
  tangent : e (field m b (c.state 0)) = (0,1)
  q : ℝ
  hr : 0 < r
  hq : q ≤ r
  determinant : 0 < q*r
  transverse : ∀ y : Section, (e (D (e.symm (y,0),0))).1 = (r*y.1, q*y.2)

namespace FlowJet

theorem value {m b r : ℝ} {c : Cycle m b} (H : FlowJet c r) : H.φ (c.state 0,H.T) = c.state 0 := by
  obtain ⟨sol,ini⟩ := H.solves.self_of_nhds
  have hc : Forward m b c.state := fun t _ => c.deriv t
  exact (sol.eq_on hc ini H.T H.posT.le).trans H.period

theorem time_column {m b r : ℝ} {c : Cycle m b} (H : FlowJet c r) (t : ℝ) : H.e (H.D (0,t)) = (0,t) := by
  have hv := H.deriv.hasFDerivAt.comp_hasDerivAt_of_eq H.T
    ((hasDerivAt_const H.T (c.state 0)).prodMk (hasDerivAt_id' H.T)) rfl
  have hv' := H.solves.self_of_nhds.1 H.T H.posT.le
  have ht : H.D (0,1) = field m b (c.state 0) := (hv.unique hv').trans
    (congrArg (field m b) H.value)
  calc
    _ = H.e (H.D (t • ((0,1) : State × ℝ))) := by simp
    _ = _ := by rw [map_smul,map_smul,ht,H.tangent]; simp

def moving {m b r : ℝ} {c : Cycle m b} (H : FlowJet c r) (z : State × ℝ) : Section × ℝ := H.e (H.φ z - c.state 0)
def linear {m b r : ℝ} {c : Cycle m b} (H : FlowJet c r) := H.e.toContinuousLinearMap ∘L H.D

theorem d_moving {m b r : ℝ} {c : Cycle m b} (H : FlowJet c r) : HasStrictFDerivAt H.moving H.linear (c.state 0,H.T) :=
  H.e.hasStrictFDerivAt.comp _ (H.deriv.sub_const (c.state 0))

theorem moving_base {m b r : ℝ} {c : Cycle m b} (H : FlowJet c r) : H.moving (c.state 0,H.T) = 0 := by
  simp only [moving,H.value,sub_self,map_zero]

/-- The time derivative of the last coordinate is exactly one.
The implicit function gives an intersection time near T. -/
theorem hit_time {m b r : ℝ} {c : Cycle m b} (H : FlowJet c r) : ∃ (u : State → ℝ) (u' : State →L[ℝ] ℝ),
    u (c.state 0) = H.T ∧ HasFDerivAt u u' (c.state 0) ∧
      ∀ᶠ p in 𝓝 (c.state 0), (H.moving (p,u p)).2 = 0 := by
  let A := ContinuousLinearMap.snd ℝ Section ℝ ∘L H.linear
  have hi : (A ∘L .inr ℝ State ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ ℝ, ?_⟩
    apply ContinuousLinearMap.ext
    intro t
    exact (congrArg Prod.snd (H.time_column t)).symm
  have h : HasStrictFDerivAt (fun z => (H.moving z).2) A (c.state 0,H.T) :=
    H.d_moving.snd
  refine ⟨h.implicitFunctionOfProdDomain hi, _,
    (h.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi).self_of_nhds.mp rfl,
    (h.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).hasFDerivAt, ?_⟩
  filter_upwards [h.eventually_apply_implicitFunctionOfProdDomain hi] with p hp
  exact hp.trans (congrArg Prod.snd H.moving_base)

def sectionAt {m b r : ℝ} {c : Cycle m b} (H : FlowJet c r) (y : Section) : State := H.e.symm (y,0) + c.state 0
def L {m b r : ℝ} {c : Cycle m b} (H : FlowJet c r) : Section →L[ℝ] State := H.e.symm.toContinuousLinearMap ∘L .inl ℝ Section ℝ

theorem d_section {m b r : ℝ} {c : Cycle m b} (H : FlowJet c r) : HasFDerivAt H.sectionAt H.L 0 :=
  (H.e.symm.hasFDerivAt.comp _ (hasFDerivAt_prodMk_left (0:Section) (0:ℝ))).add_const _

theorem center {m b r : ℝ} {c : Cycle m b} (H : FlowJet c r) : H.sectionAt 0 = c.state 0 := by
  change H.e.symm 0 + c.state 0 = _
  rw [map_zero,zero_add]

theorem readout {m b r : ℝ} {c : Cycle m b} (H : FlowJet c r) {p : State} {t : ℝ} (h : (H.moving (p,t)).2 = 0) :
    H.φ (p,t) = H.sectionAt (H.moving (p,t)).1 := by
  unfold sectionAt
  rw [show ((H.moving (p,t)).1,(0:ℝ)) = H.moving (p,t) from Prod.ext rfl h.symm]
  simp only [moving,ContinuousLinearEquiv.symm_apply_apply,sub_add_cancel]

/-- The time correction makes no contribution to the transverse derivative.
Its image under the moving differential has first component zero. -/
theorem transverse_linear {m b r : ℝ} {c : Cycle m b} (H : FlowJet c r) (y : Section) (t : ℝ) :
    (H.linear (H.L y,t)).1 = (r*y.1,H.q*y.2) := by
  change (H.e (H.D (H.e.symm (y,0),t))).1 = _
  rw [show (H.e.symm (y,0),t) = (H.e.symm (y,0),(0:ℝ)) + ((0 : State),t) by simp,
    map_add, map_add,H.time_column,Prod.fst_add,add_zero]
  exact H.transverse y

theorem chart {m b r : ℝ} {c : Cycle m b} (H : FlowJet c r) : Nonempty (ReturnChart c r) := by
  obtain ⟨u,u',hu,hdu,zero⟩ := H.hit_time
  let F := fun p => (H.moving (p,u p)).1
  let B := (ContinuousLinearMap.fst ℝ Section ℝ ∘L H.linear) ∘L
    ((ContinuousLinearMap.id ℝ State).prod u')
  have hf : HasFDerivAt F B (c.state 0) := by
    have h : HasFDerivAt (fun z => (H.moving z).1)
        (ContinuousLinearMap.fst ℝ Section ℝ ∘L H.linear) (c.state 0,u (c.state 0)) := by
      rw [hu]
      exact H.d_moving.hasFDerivAt.fst
    exact h.comp (f := fun x => (x,u x)) (c.state 0) ((hasFDerivAt_id _).prodMk hdu)
  have hf' : HasFDerivAt F B (H.sectionAt 0) := by rw [H.center]; exact hf
  have hT := H.posT
  refine ⟨⟨H.sectionAt,F,0,H.center,?_,H.d_section.continuousAt,hf'.continuousAt,
    H.T/2,H.T+H.T,by linarith,by linarith,?_,B ∘L H.L,hf'.comp _ H.d_section,
    H.q,H.hr,H.hq,H.determinant,?_⟩⟩
  · unfold F
    rw [H.center,hu,H.moving_base]
    rfl
  · rw [H.center]
    have htime : ∀ᶠ p in 𝓝 (c.state 0), u p ∈ Ioo (H.T/2) (H.T+H.T) :=
      hdu.continuousAt.tendsto.eventually (Ioo_mem_nhds
        (by rw [hu]; linarith) (by rw [hu]; linarith))
    filter_upwards [htime,zero,H.solves] with p ht hz hp
    intro w hw hw0
    refine ⟨u p,⟨ht.1.le,ht.2.le⟩,?_⟩
    have hpos : 0 ≤ u p := ((half_pos hT).trans ht.1).le
    exact (hw.eq_on hp.1 (hw0.trans hp.2.symm) _ hpos).trans (H.readout hz)
  · intro y
    exact H.transverse_linear y (u' (H.L y))

end FlowJet

/-- Sufficient global data via a local solution operator near one period
and convergence on the open quadrant in the plane v = 0. -/
structure FlowData (m b : ℝ) (C : ℝ → ℝ → Prop) : Prop where
  smith : ∀ p ∈ plane m b, ∃ (w : ℝ → State) (c : Cycle m b),
    Forward m b w ∧ w 0 = start p ∧ Tends w c
  jets : ∀ c : Cycle m b, ∃ r : ℝ, C m r ∧ Nonempty (FlowJet c r)

theorem FlowData.toReturnData {m b : ℝ} {C : ℝ → ℝ → Prop} (h : FlowData m b C) : ReturnData m b C := by
  refine ⟨h.smith,?_⟩
  intro c
  obtain ⟨r,hr,⟨H⟩⟩ := h.jets c
  exact ⟨r,hr,H.chart⟩

theorem FlowData.toData {m b : ℝ} {C : ℝ → ℝ → Prop} (h : FlowData m b C) : Data m b C :=
  h.toReturnData.toData

#print axioms FlowJet.time_column
#print axioms FlowJet.hit_time
#print axioms FlowJet.chart
#print axioms FlowData.toData

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
