import HHWindow
import HHMesh
import HHGlobal
import HHEvent
import HHFinal

/-!
# Canonical trajectories of the 1952 equations at the shooting nodes

The first 47 arcs have fixed durations. Arc 47 selects an arrival within
the prescribed bracket. Its fallback value is immaterial whenever the
interval tests succeed. The fixed-time statements below are unconditional.
-/
noncomputable section
open Set Filter Topology Metric
namespace HHActual
open HHShooting HHWindow HHMesh
open HHBound (V radius)

/-- Every point of every input box has a physical trajectory for any
positive duration, including the entire arrival bracket. -/
theorem exists_step {k : ℕ} {p : Input} (hk : k < 48) (hp : p ∈ window k)
    {T : ℝ} (ht : 0 < T) :
    ∃ γ, γ 0 = p.2 ∧ HHFold.Step p.1 T γ ∧
      ∀ t ∈ Icc 0 T, HHFold.InBox (γ t) :=
  HHFold.step_exists (current hp) (physical hk hp) ht

/-- A joint C² theorem on each input box, including the final one. -/
theorem smooth_time {k : ℕ} {p : Input} (hk : k < 48) (hp : p ∈ window k)
    {T : ℝ} (ht : 0 < T) : ContDiffAt ℝ 2 physicalEnd (p,T) := by
  obtain ⟨γ,e,s,_⟩ := exists_step hk hp ht
  exact physical_flow.smooth s e

open Classical in
def last (p : Input) : Phase :=
  if h : ∃ y, ArrivalSegment p lower upper y then h.choose else 0

def arcs : Arcs := fun k j x =>
  if k = 47 then last (j,x) else physicalEnd ((j,x),ticks k)

theorem ordinary_eq {k : ℕ} (hk : k < 47) (p : Input) :
    joint arcs k p = physicalEnd (p,ticks k) := by
  simp only [joint,arcs,if_neg hk.ne,Prod.mk.eta]

theorem ordinary {k : ℕ} (hk : k < 47) {p : Input} (hp : p ∈ window k) :
    FixedSegment p (ticks k) (joint arcs k p) := by
  have h : k < 48 := by omega
  obtain ⟨γ,e,s,_⟩ := exists_step h hp (ticks_pos h)
  exact ⟨γ,s,e,((ordinary_eq hk p).trans (physical_flow.value s e)).symm⟩

theorem ordinary_smooth {k : ℕ} (hk : k < 47) {p : Input} (hp : p ∈ window k) :
    ContDiffAt ℝ 2 (joint arcs k) p := by
  have h : k < 48 := by omega
  have t : ContDiffAt ℝ 2 (fun u : Input => (u,ticks k)) p :=
    contDiffAt_id.prodMk contDiffAt_const
  have reg := (smooth_time h hp (ticks_pos h)).comp p t
  apply reg.congr_of_eventuallyEq
  filter_upwards with u
  exact ordinary_eq hk u

theorem arrival_unique {p : Input} {y w : Phase}
    (h : ArrivalSegment p lower upper y) (g : ArrivalSegment p lower upper w) :
    y = w := by
  obtain ⟨f,df,fs,up,t,ht,v,e⟩ := h
  obtain ⟨a,da,as',_,s,hs,u,r⟩ := g
  have eq := HHFold.step_unique df da (fs.trans as'.symm)
  have ft := eq (show s ∈ Icc 0 upper from ⟨lower_nonneg.trans hs.1.le,hs.2.le⟩)
  have ts := (FlowCalculus.unique_crossing (p:=p) df lower_nonneg up).injOn
    (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs)
    (v.trans ((congrArg Prod.fst ft).trans u).symm)
  exact e.symm.trans ((congrArg f ts).trans (ft.trans r))

theorem last_eq {p : Input} {y} (h : ArrivalSegment p lower upper y) :
    joint arcs 47 p = y := by
  have e : ∃ z, ArrivalSegment p lower upper z := ⟨_,h⟩
  change last p = y
  rw [last,dif_pos e]
  exact arrival_unique e.choose_spec h

/-- These inequalities concern only the state of actual trajectories at
specified times. No derivative, smoothness or crossing predicate occurs. -/
def StateBounds : Prop :=
  ∀ k < 48, ∀ p ∈ window k, (k = 0 → p.2.1 = 20) → ∀ γ, HHFold.Step p.1 (duration k) γ →
    γ 0 = p.2 → Bounds k γ

theorem track (H : StateBounds) {k : ℕ} (hk : k < 48)
    {p : Input} (hp : p ∈ window k) (hs : k = 0 → p.2.1 = 20) : Track k p := by
  obtain ⟨γ,e,s,_⟩ := exists_step hk hp (duration_pos hk)
  exact ⟨γ,s,e,H k hk p hp hs γ s e⟩

theorem terminal (H : StateBounds) {p : Input} (hp : p ∈ window 47) :
    ArrivalSegment p lower upper (joint arcs 47 p) := by
  obtain ⟨y,s,_⟩ := HHMesh.arrival (track H (by decide) hp (by simp)) (current hp)
  rw [last_eq s]
  exact s

theorem joint_regular (H : StateBounds) {z : V} (hz : z ∈ closedBall trial radius) :
    ArcSmooth arcs z := by
  apply PhysicalFlows.smooth
  intro k hk
  by_cases e : k = 47
  · subst k
    exact Or.inr ⟨rfl,lower,upper,lower_nonneg,(near hz 47).mono fun p hp => terminal H hp⟩
  · have h : k < 47 := by omega
    exact Or.inl ⟨h,ticks k,(near hz k).mono fun p hp => ordinary h hp⟩

theorem nodes (H : StateBounds) {z : V} (hz : z ∈ closedBall trial radius) :
    NodeSteps arcs z := by
  intro k hk
  filter_upwards [near hz k] with p hp
  intro hs
  change HHFold.Run p.1 p.2 (joint arcs k p) (k = 47)
  by_cases e : k = 47
  · subst k
    obtain ⟨y,s,r⟩ := HHMesh.arrival (track H hk hp hs) (current hp)
    rw [last_eq s,eq_self]
    exact r
  · have h : k < 47 := by omega
    obtain ⟨y,⟨γ,s,g,v⟩,r⟩ := HHMesh.fixed h (track H hk hp hs) (current hp) hs
    rw [ordinary_eq h,physical_flow.value s g,v,eq_false e]
    exact r

/-- The maps in this theorem are fixed by the vector field, times and
section. No choice of a smooth extension or approximate map is an input. -/
theorem fold_of_boxes (s : StateBounds) (c : HHRaw.CenterBoxes arcs)
    (d : ∀ z ∈ closedBall trial radius, HHRaw.FlightBoxes arcs z) :
    HHFold.Target :=
  HHRaw.fold_from_arcs (A:=arcs) ⟨fun _ hz => joint_regular s hz, c, d, fun _ hz _ => nodes s hz⟩

#print axioms HHActual.exists_step
#print axioms HHActual.smooth_time
#print axioms HHActual.ordinary_smooth
#print axioms HHActual.nodes
#print axioms HHActual.fold_of_boxes
end HHActual
