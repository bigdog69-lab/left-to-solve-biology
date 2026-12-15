import HHActual
import HHEventJets

/-!
# Fixed-duration jets suffice for the physical inequalities

The time of arrival need not be differentiable in the hypotheses. For the
terminal node the first variation is projected along the HH vector field.
The mixed derivative includes both time-state terms and the acceleration.
-/
noncomputable section
open Metric Set Filter Topology
namespace HHActual
open HHShooting HHMesh HHJet HHRaw
open HHBound (V radius)

/-- Stop at a prescribed time or at the given section in the final bracket. -/
def Stop (k : ℕ) (T : ℝ) (x : Phase) : Prop :=
  if k = 47 then T ∈ Ioo lower upper ∧ x.1 = 20 else T = ticks k

def firstOut (k : ℕ) (J : ℝ) (x a : Phase) : Phase :=
  if k = 47 then Event.project (HHFold.rhs J x) a else a

def secondOut (k : ℕ) (J : ℝ) (x : Phase) (a b c : StartData) : Phase :=
  if k = 47 then Event.mixed (J,x) a b c else c.2

/-- The last step may stop early. The state and both derivatives are
identified at the same physical time. -/
theorem sample (s : StateBounds) {z : V} (hz : z ∈ closedBall trial radius)
    {k : ℕ} (hk : k < 48) (u v : StartData) :
    let p : StartData := (z 3,state z k)
    ∃ (T : ℝ) (γ : ℝ → Phase), HHFold.Step p.1 T γ ∧ γ 0 = p.2 ∧ Stop k T (γ T) ∧
      joint arcs k p = γ T ∧
      fderiv ℝ (joint arcs k) p u = firstOut k p.1 (γ T) (D1 p T (u,0)).2 ∧
      fderiv ℝ (fderiv ℝ (joint arcs k)) p u v =
        secondOut k p.1 (γ T) (D1 p T (u,0)) (D1 p T (v,0)) (D2 p T (u,0) (v,0)) := by
  intro p
  by_cases h : k = 47
  · subst k
    have a : ∀ᶠ q in 𝓝 p, ArrivalSegment q lower upper (joint arcs 47 q) :=
      (HHWindow.near hz 47).mono fun _ hp => terminal s hp
    obtain ⟨γ,d,init,speed,t,ht,vlt,e⟩ := a.self_of_nhds
    have jet := arrival_jets lower_nonneg a d init ht vlt (speed t (Ioo_subset_Icc_self ht)) u v
    exact ⟨t,γ,d.initial (lower_nonneg.trans_lt ht.1) ht.2.le,init,
      by simpa only [Stop, if_true] using And.intro ht vlt, e.symm, jet⟩
  · have hl : k < 47 := by omega
    have a : ∀ᶠ q in 𝓝 p, FixedSegment q (ticks k) (joint arcs k q) :=
      (HHWindow.near hz k).mono fun _ hp => ordinary hl hp
    obtain ⟨γ,d,init,e⟩ := a.self_of_nhds
    refine ⟨ticks k,γ,d,init,by simp only [Stop,if_neg h],e.symm,?_⟩
    simpa only [firstOut,secondOut,if_neg h] using HHShooting.fixed_jets a u v

def CenterResult (k : ℕ) (x a : Phase) : Prop :=
  ∀ i < 4, ∀ q < 2, ¬(k = 47 ∧ i = 0) →
    encl ((2:ℝ)^192 * (row i (if q = 0 then x else firstOut k (trial 3) x a)
      - row i (destination k q))) (pick (dst k i q) f0)

def ColumnResult (k j : ℕ) (J : ℝ) (x : Phase) (a b c : StartData) : Prop :=
  ∀ i < 4, ∀ q < 2, ¬(k = 47 ∧ i = 0) →
    holds (row i (if q = 0 then firstOut k J x a.2 else secondOut k J x a b c))
      (pull k i j q)

def centerDirection (z : V) (k : ℕ) : StartData := (0,variation z k)

def CenterAtTime : Prop :=
  ∀ k < 48, ∀ T γ, HHFold.Step (trial 3) T γ → γ 0 = state trial k → Stop k T (γ T) →
    CenterResult k (γ T) (D1 (trial 3,state trial k) T (centerDirection trial k,0)).2

def ColumnsAtTime : Prop :=
  ∀ z ∈ closedBall trial radius, ∀ k < 48, ∀ j < 5, ¬(k = 0 ∧ j = 0) →
    ∀ T γ, HHFold.Step (z 3) T γ → γ 0 = state z k → Stop k T (γ T) →
    let p : StartData := (z 3,state z k)
    let u := drive k j
    let v := centerDirection z k
    ColumnResult k j (z 3) (γ T) (D1 p T (u,0)) (D1 p T (v,0)) (D2 p T (u,0) (v,0))

theorem center_of_time (s : StateBounds) (c : CenterAtTime) : CenterBoxes arcs := by
  have hz : trial ∈ closedBall trial radius :=
    mem_closedBall_self (by norm_num [radius])
  intro k hk i hi q hq ok
  obtain ⟨T,γ,d,init,h,e,a,_⟩ := sample s hz hk (centerDirection trial k) 0
  unfold centerDirection at a
  unfold imageAt d1
  rw [e,a]
  exact c k hk T γ d init h i hi q hq ok

theorem columns_of_time (s : StateBounds) (f : ColumnsAtTime) {z : V}
    (hz : z ∈ closedBall trial radius) : FlightBoxes arcs z := by
  intro k hk i hi j hj q hq ok g
  obtain ⟨T,γ,d,init,h,_,a,b⟩ := sample s hz hk (drive k j) (centerDirection z k)
  unfold centerDirection at b
  unfold elem d1
  rw [a,b]
  exact f z hz k hk j hj ok T γ d init h i hi q hq g

theorem fold_of_times (s : StateBounds) (c : CenterAtTime) (f : ColumnsAtTime) :
    HHFold.Target :=
  fold_of_boxes s (center_of_time s c) (fun _ hz => columns_of_time s f hz)

#print axioms HHActual.sample
#print axioms HHActual.fold_of_times
end HHActual
