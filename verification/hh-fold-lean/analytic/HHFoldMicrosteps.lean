import HHFoldArcSmooth

/-!
# First-return tests for the individual Taylor steps

These tests follow the five alternatives used by fold_box in run.py.
An upward departure from the section may start the first step. Only the
terminal step is allowed to stop on the rising section. The tube estimates
and the existence of the solution on each step remain inputs.
-/
noncomputable section
open Set Filter Topology
namespace HHFold

structure Step (J T : ℝ) (γ : ℝ → Phase) : Prop where
  pos : 0 < T
  ode : ∀ s ∈ Icc 0 T, HasDerivAt γ (rhs J (γ s)) s

namespace Step
variable {J T : ℝ} {γ : ℝ → Phase}

theorem voltage (h : Step J T γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => (γ s).1) (rhs J (γ t)).1 t := by
  simpa using (h.ode t ht).hasFDerivAt.fst.hasDerivAt

theorem cont (h : Step J T γ) : ContinuousOn (fun s => (γ s).1) (Icc 0 T) :=
  fun _ ht => (h.voltage ht).continuousAt.continuousWithinAt

def RisingTube (J T : ℝ) (γ : ℝ → Phase) : Prop :=
  ∀ t ∈ Icc 0 T, 0 < (rhs J (γ t)).1

theorem climbs (h : Step J T γ) (up : RisingTube J T γ) :
    StrictMonoOn (fun s => (γ s).1) (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cont
  intro t ht
  have inside := interior_subset ht
  rw [(h.voltage inside).deriv]
  exact up t inside

def Clear (J T : ℝ) (γ : ℝ → Phase) : Prop :=
  (∀ t ∈ Icc 0 T, 20 < (γ t).1) ∨
  (∀ t ∈ Icc 0 T, (γ t).1 < 20) ∨
  (∀ t ∈ Icc 0 T, (rhs J (γ t)).1 < 0) ∨
  (RisingTube J T γ ∧ 20 ≤ (γ 0).1) ∨
  (RisingTube J T γ ∧ (γ T).1 < 20)

theorem excludes (h : Step J T γ) (check : Clear J T γ) {s : ℝ} (hs : s ∈ Ioc 0 T) :
    ¬ rising J (γ s) := by
  have inside : s ∈ Icc 0 T := ⟨hs.1.le,hs.2⟩
  rintro ⟨heq,hpos⟩
  rcases check with a|b|d|⟨u,l⟩|⟨u,r⟩
  · exact (a s inside).ne' heq
  · exact (b s inside).ne heq
  · exact (d s inside).not_ge hpos.le
  · exact (l.trans_lt (h.climbs u (left_mem_Icc.mpr h.pos.le) inside hs.1)).ne' heq
  · exact ((h.climbs u).monotoneOn inside (right_mem_Icc.mpr h.pos.le) hs.2 |>.trans_lt r).ne heq

theorem safe (h : Step J T γ) (check : Clear J T γ) :
    Flight J (γ 0) (γ T) ∧ ¬ rising J (γ T) :=
  ⟨⟨T,h.pos,γ,rfl,rfl,h.ode,fun _ hs => h.excludes check ⟨hs.1,hs.2.le⟩⟩,
    h.excludes check ⟨h.pos,le_rfl⟩⟩

theorem arrival (h : Step J T γ) (up : RisingTube J T γ) (lo : (γ 0).1 < 20)
    (hi : 20 < (γ T).1) :
    ∃! s : ℝ, s ∈ Ioo 0 T ∧ rising J (γ s) ∧ Flight J (γ 0) (γ s) := by
  obtain ⟨s,hs,he⟩ := intermediate_value_Ioo h.pos.le h.cont (show 20 ∈ Ioo _ _ from ⟨lo,hi⟩)
  have inside := Ioo_subset_Icc_self hs
  refine ⟨s,⟨hs,⟨he,up s inside⟩,s,hs.1,γ,rfl,rfl,?_,?_⟩,?_⟩
  · exact fun _ ht => h.ode _ ⟨ht.1,ht.2.trans hs.2.le⟩
  · intro t ht ht'
    have lt := h.climbs up ⟨ht.1.le,ht.2.le.trans hs.2.le⟩ inside ht.2
    exact lt.ne (ht'.1.trans he.symm)
  · rintro t ⟨ht,cross,_⟩
    exact (h.climbs up).injOn (Ioo_subset_Icc_self ht) inside (cross.1.trans he.symm)

end Step

end HHFold

namespace HHFold

/-- A nonempty list of steps, ending at the rising section exactly when
`terminal` holds. A final time selected by the projection is identified by
its voltage equation. -/
inductive Run (J : ℝ) : Phase → Phase → Prop → Prop
  | single {T : ℝ} {γ : ℝ → Phase} (h : Step J T γ) (clear : Step.Clear J T γ) :
      Run J (γ 0) (γ T) False
  | finish {T t : ℝ} {γ : ℝ → Phase} (h : Step J T γ) (up : Step.RisingTube J T γ)
      (ht : t ∈ Ioo 0 T) (event : (γ t).1 = 20) : Run J (γ 0) (γ t) True
  | cons {a b c : Phase} {terminal : Prop}
      (l : Run J a b False) (r : Run J b c terminal) : Run J a c terminal

theorem Run.sound {J : ℝ} {a b : Phase} {last : Prop} (h : Run J a b last) :
    Flight J a b ∧ (rising J b ↔ last) := by
  induction h with
  | single h c =>
    exact ⟨(h.safe c).1,iff_false_intro (h.safe c).2⟩
  | @finish T t γ h up ht event =>
    have inside := Ioo_subset_Icc_self ht
    have r : rising J (γ t) := ⟨event, up t inside⟩
    refine ⟨⟨t,ht.1,γ,rfl,rfl,?_,?_⟩,iff_true_intro r⟩
    · exact fun _ hs => h.ode _ ⟨hs.1,hs.2.trans ht.2.le⟩
    · intro s hs hs'
      have lt := h.climbs up ⟨hs.1.le,hs.2.le.trans ht.2.le⟩ inside hs.2
      exact lt.ne (hs'.1.trans event.symm)
  | cons _ _ l r => exact ⟨l.1.append r.1 l.2.mp,r.2⟩

end HHFold

namespace HHShooting
open HHFold (Run)
open HHBound (V)

/-- Separate tube checks at each node. At node zero the state starts
on the 20 mV section. Each other node allows all voltage coordinates. -/
def NodeSteps (A : Arcs) (z : V) : Prop :=
  ∀ k : ℕ, k < 48 → ∀ᶠ q in 𝓝 (z 3,state z k),
    (k = 0 → q.2.1 = 20) → Run q.1 q.2 (A k q.1 q.2) (k = 47)

theorem physical_from_steps {A : Arcs} {z : V} (h : ArcSmooth A z)
    (zero : residual A z = 0) (nodes : NodeSteps A z) :
    ∀ᶠ p in 𝓝 (start z), HHFold.ArcPhysical A p := by
  have step (k : ℕ) (lk : k ≤ 48) :
      ContDiffAt ℝ 2 (fun p : Point => orbit A p.2 k p.1) (start z) := by
    induction k with
    | zero => exact contDiffAt_const.prodMk contDiffAt_fst
    | succ k ih =>
      have hh := h k (by omega)
      rw [← (transport zero (arc_partial h) k (by omega)).1] at hh
      exact hh.comp (start z) (contDiffAt_snd.prodMk (ih (by omega)))
  have all : ∀ᶠ p in 𝓝 (start z), ∀ i : Fin 48,
      Run p.2 (orbit A p.2 i.val p.1) (orbit A p.2 (i.val+1) p.1) (i.val = 47) := by
    rw [eventually_all]
    intro i
    have loc := nodes i.val i.isLt
    rw [← (transport zero (arc_partial h) i.val (by omega)).1] at loc
    have td : Tendsto (fun p : Point => (p.2, orbit A p.2 i.val p.1)) (𝓝 (start z))
        (𝓝 (z 3,orbit A (z 3) i.val (start z).1)) :=
      (continuousAt_snd.prodMk (step i.val i.isLt.le).continuousAt).tendsto
    filter_upwards [td.eventually loc] with p hp
    apply hp
    intro eq
    change (orbit A p.2 i.val p.1).1 = 20
    rw [eq]; rfl
  filter_upwards [all] with p r
  refine ⟨fun k hk => (r ⟨k,hk⟩).sound.1,?_,(r 47).sound.2.mpr rfl⟩
  intro k hk lk hr
  have bad : k - 1 = 47 := (r ⟨k-1,by omega⟩).sound.2.mp (by
    change HHFold.rising p.2 (orbit A p.2 (k-1+1) p.1)
    rw [Nat.sub_add_cancel hk]
    exact hr)
  omega

#print axioms HHShooting.physical_from_steps
#print axioms HHFold.Step.arrival
end HHShooting
