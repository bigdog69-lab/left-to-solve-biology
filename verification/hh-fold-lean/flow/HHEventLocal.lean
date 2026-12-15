import HHEventDefs
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Smoothness of a first transverse arrival

For any fixed-time flow which is jointly C² in the duration, initial
condition and current, transverse section crossing yields a C² arrival
time. When a trajectory has a bracket of strictly rising voltage, the
implicit time must coincide with the crossing chosen anywhere in this
bracket. No differentiability of the timing choice is assumed.
-/
noncomputable section
open Set Filter Topology

namespace HHShooting
open HHFold (rhs Step)

abbrev StartData := ℝ × Phase

/-- The endpoint of a trajectory and its smoothness in elapsed time and
initial data. The hypotheses are instantiated from the autonomous flow
theorem by adjoining a constant current coordinate. -/
structure FlowCalculus (F : StartData × ℝ → Phase) : Prop where
  smooth : ∀ {p : StartData} {T} {γ}, Step p.1 T γ → γ 0 = p.2 → ContDiffAt ℝ 2 F (p,T)
  value : ∀ {p : StartData} {T} {γ}, Step p.1 T γ → γ 0 = p.2 → F (p,T) = γ T

namespace FlowCalculus

variable {F : StartData × ℝ → Phase} {p : StartData} {Y : StartData → Phase}
  {L T U : ℝ} {γ : ℝ → Phase}

theorem fixed (flow : FlowCalculus F)
    (h : ∀ᶠ q in 𝓝 p, FixedSegment q T (Y q)) : ContDiffAt ℝ 2 Y p := by
  obtain ⟨_,d,init,_⟩ := h.self_of_nhds
  have c := flow.smooth (p:=p) d init
  have a : ContDiffAt ℝ 2 (fun q : StartData => (q,T)) p := contDiffAt_id.prodMk contDiffAt_const
  apply (c.comp p a).congr_of_eventuallyEq
  filter_upwards [h] with q hq
  obtain ⟨g,dg,i,e⟩ := hq
  exact (flow.value (p:=q) dg i |>.trans e).symm

theorem before (flow : FlowCalculus F) (d : Step p.1 U γ) (init : γ 0 = p.2)
    (ht : 0 < T) (tu : T ≤ U) :
    ContDiffAt ℝ 2 F (p,T) ∧ F (p,T) = γ T := by
  have d' : Step p.1 T γ := ⟨ht,fun t a => d.ode _ ⟨a.1,a.2.trans tu⟩⟩
  exact ⟨flow.smooth d' init,flow.value d' init⟩

def voltage (F : StartData × ℝ → Phase) (u : StartData × ℝ) := (F u).1

theorem time_derivative (flow : FlowCalculus F)
    (d : Step p.1 U γ) (init : γ 0 = p.2) (ht : T ∈ Ioo 0 U) :
    HasDerivAt (fun t => voltage F (p,t)) (rhs p.1 (γ T)).1 T := by
  apply (d.voltage (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t h
  exact congrArg Prod.fst (flow.before (p:=p) d init h.1 h.2.le).2

private theorem time_invertible {G : StartData × ℝ → ℝ} {v : ℝ}
    (c : ContDiffAt ℝ 2 G (p,T)) (d : HasDerivAt (fun t => G (p,t)) v T)
    (pos : 0 < v) :
    (fderiv ℝ G (p,T) ∘L .inr ℝ StartData ℝ).IsInvertible := by
  have ins : HasFDerivAt (fun t : ℝ => (p,t))
      (ContinuousLinearMap.inr ℝ StartData ℝ) T :=
    (hasFDerivAt_const (𝕜:=ℝ) p T).prodMk (hasFDerivAt_id _)
  have q := (c.differentiableAt (by decide)).hasFDerivAt.comp T ins
  rw [q.unique d.hasFDerivAt]
  exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 v pos.ne'),rfl⟩

/-- A smooth choice of the arrival time near a single crossing. -/
theorem time (flow : FlowCalculus F)
    (d : Step p.1 U γ) (init : γ 0 = p.2) (ht : T ∈ Ioo 0 U)
    (cross : (γ T).1 = 20) (pos : 0 < (rhs p.1 (γ T)).1) :
    ∃ τ : StartData → ℝ, τ p = T ∧ ContDiffAt ℝ 2 τ p ∧
      ∀ᶠ q in 𝓝 p, (F (q,τ q)).1 = 20 := by
  obtain ⟨c,v⟩ := flow.before (p:=p) d init ht.1 ht.2.le
  have cv : ContDiffAt ℝ 2 (voltage F) (p,T) := c.fst
  have inv := time_invertible cv (flow.time_derivative d init ht) pos
  have nz : (2 : WithTop ℕ∞) ≠ 0 := by decide
  refine ⟨cv.implicitFunction nz inv, cv.implicitFunction_apply_self nz inv,
    cv.contDiffAt_implicitFunction nz inv, ?_⟩
  filter_upwards [cv.eventually_apply_implicitFunction nz inv] with q hq
  exact hq.trans ((congrArg Prod.fst v).trans cross)

theorem unique_crossing (d : Step p.1 U γ) (l : 0 ≤ L)
    (up : ∀ t ∈ Icc L U, 0 < (rhs p.1 (γ t)).1) :
    StrictMonoOn (fun t => (γ t).1) (Icc L U) := by
  have sub : Icc L U ⊆ Icc 0 U := Icc_subset_Icc_left l
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (d.cont.mono sub)
  intro t ht
  have mem := interior_subset ht
  rw [(d.voltage (sub mem)).deriv]
  exact up _ mem

/-- The arc could choose any solution in the bracket. Positivity forces
it to agree locally with the C² implicit solution. -/
theorem arrival (flow : FlowCalculus F) (l : 0 ≤ L)
    (h : ∀ᶠ q in 𝓝 p, ArrivalSegment q L U (Y q)) : ContDiffAt ℝ 2 Y p := by
  obtain ⟨g,d,init,up,t,ht,cross,_⟩ := h.self_of_nhds
  have ht' := l.trans_lt ht.1
  obtain ⟨τ,eq,ct,near⟩ := flow.time (p:=p) d init ⟨ht',ht.2⟩ cross
    (up _ (Ioo_subset_Icc_self ht))
  have stays : ∀ᶠ q in 𝓝 p, τ q ∈ Ioo L U :=
    ct.continuousAt.eventually (isOpen_Ioo.eventually_mem (eq.symm ▸ ht))
  have a : ContDiffAt ℝ 2 (fun q => (q,τ q)) p := contDiffAt_id.prodMk ct
  have b : ContDiffAt ℝ 2 F (p,τ p) := by
    rw [eq]; exact (flow.before (p:=p) d init ht' ht.2.le).1
  apply (b.comp p a).congr_of_eventuallyEq
  filter_upwards [h,stays,near] with q hq sq vq
  obtain ⟨f,df,fs,inc,s,hs,vs,fe⟩ := hq
  have ve := (flow.before (p:=q) df fs (l.trans_lt sq.1) sq.2.le).2
  rw [ve] at vq
  have se := (unique_crossing (p:=q) df l inc).injOn
    (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self sq) (vs.trans vq.symm)
  exact fe.symm.trans ((congrArg f se).trans ve.symm)

end FlowCalculus

theorem PhysicalFlows.smooth_of_flow {A : Arcs} {z : HHBound.V}
    (h : PhysicalFlows A z) {F : StartData × ℝ → Phase} (flow : FlowCalculus F) :
    ArcSmooth A z := by
  intro k hk
  rcases h k hk with ⟨_,T,v⟩ | ⟨_,L,U,l,v⟩
  · exact flow.fixed v
  · exact flow.arrival l v

#print axioms PhysicalFlows.smooth_of_flow

end HHShooting
