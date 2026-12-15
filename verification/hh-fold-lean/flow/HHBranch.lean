import HHIO
import HHMeshBounds
import HHJetLists
import HHEventClock
import HHEventTargets
import HHEventCurrent
import HHSchedule

/-!
# From Taylor coefficient enclosures to the local saddle-node

All proofs below use trajectories for the full integration interval. On the
last arc, uniqueness identifies their restrictions through the first return,
so the enclosure is available on both sides of the event.
-/
noncomputable section
open Set Metric HHShooting HHActual HHMesh HHVar HHBundle HHRaw HHArrival
open HHBound (V radius)
namespace HHJoint

/-- Pointwise arithmetic over boxes. No hypotheses on undetermined flows. -/
structure Coefficients : Prop where
  state : HHMesh.Coefficients
  pair : ∀ k < 48, CertList 192 (centerField (trial 3)) pairRead (pairRows k)
  quad : ∀ z ∈ closedBall trial radius, ∀ k < 48, ∀ j < 5, ¬(k = 0 ∧ j = 0) →
    CertList 128 (mixedField (z 3) (drive k j).1) quadRead (quadRows k j)

/-- The dyadic polynomial enclosure checks and time-step linkage. -/
def Records : Prop := ∀ P k c : ℕ, P = 128 ∨ P = 192 →
  k < 48 → c < HHBundle.columns P → checkList P k (data P k c) = true

structure SectionChecks : Prop where
  center {r : ℝ} {x a : Phase}
    (hr : timeC.In 192 r) (s : x.1 = 20)
    (hx : Bounded 192 (ending 192 0) r x)
    (ha : Bounded 192 (ending 192 1) r a) :
    CenterResult 47 x a
  panel {z : V} {r : ℝ} {x : Phase} {a b c : StartData} {j : ℕ}
    (hz : z ∈ closedBall trial radius) (hj : j < 5)
    (hr : timeD.In 128 r) (s : x.1 = 20)
    (ea : a.1 = (HHRaw.drive 47 j).1) (eb : b.1 = 0)
    (hx : Bounded 128 (ending 128 0) r x)
    (ha : Bounded 128 (ending 128 (2+j)) r a.2)
    (hb : Bounded 128 (ending 128 1) r b.2)
    (hc : Bounded 128 (ending 128 (7+j)) r c.2) :
    ColumnResult 47 j (z 3) x a b c

variable (w : SectionChecks) (v : Records) (h : Coefficients)
include w v h

theorem pairs : PairFlights := by
  intro k hk T ht f f0 run stop
  have ok (i) : checkList 192 k (pairRows k i) = true := by
    cases i
    · exact v 192 k 0 (.inr rfl) hk (by decide)
    · exact v 192 k 1 (.inr rfl) hk (by decide)
  have cert := h.pair k hk
  have sm := smooth_center (trial 3)
  by_cases last : k = 47
  · subst k
    simp only [Stop,if_true] at stop
    have ht' := stop.1
    have h20 := stop.2
    have ht0 : trial ∈ closedBall trial radius := mem_closedBall_self (by norm_num [radius])
    obtain ⟨γ,d,a,up,_⟩ := HHActual.terminal (state_bounds h.state)
      (HHWindow.near ht0 47).self_of_nhds
    obtain ⟨g,g0,_,x,dg⟩ := center_trace (p:=(trial 3,state trial 47)) d a (variation trial 47)
    have e : f T = g T := HHFlow.trajectory_unique (sm.of_le (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) run
      (fun t u => dg t ⟨u.1,u.2.trans ht'.2.le⟩) (f0.trans g0.symm) (right_mem_Icc.mpr ht.le)
    rw [e] at h20 ⊢
    have init : Starts 192 pairRead (front ∘ pairRows 47) (g 0) := by
      rw [g0]; exact pair_start hk
    have b := bounded_at_time false ok cert sm init dg
    have mono := FlowCalculus.unique_crossing (p:=(trial 3,state trial 47)) d lower_nonneg up
    have c : (γ T).1 = 20 := by rw [← x T]; exact h20
    obtain ⟨r,hr,eq,t⟩ := bracketC mono ht' c (fun r hr => by
      rw [← x]; exact b r hr false)
    have u := b r hr
    rw [← eq] at u
    exact w.center t h20 (u false) (u true)
  · simp only [Stop,if_neg last] at stop
    subst T
    have span := span_of_check (ok false)
    rw [duration,if_neg last] at span
    exact pair_out (by omega) (HHVar.finish false ok cert sm span
      (by rw [f0]; exact pair_start hk) run)

theorem panels : QuadFlights := by
  intro z hz k hk j hj nz T ht f f0 run stop
  have ok (i) : checkList 128 k (quadRows k j i) = true := by
    apply v 128 k _ (.inl rfl) hk
    rcases i with ⟨u,w⟩
    cases u <;> cases w <;> simp only [quadIndex,HHBundle.columns] <;> norm_num <;> omega
  have cert := h.quad z hz k hk j hj nz
  have sm := smooth_mixed (z 3) (drive k j).1
  by_cases last : k = 47
  · subst k
    simp only [Stop,if_true] at stop
    have ht' := stop.1
    have h20 := stop.2
    obtain ⟨γ,d,a,up,_⟩ := HHActual.terminal (state_bounds h.state)
      (HHWindow.near hz 47).self_of_nhds
    obtain ⟨g,g0,_,x,dg⟩ := mixed_trace (p:=(z 3,state z 47)) d a (drive 47 j) (variation z 47)
    have e : f T = g T := HHFlow.trajectory_unique (sm.of_le (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) run
      (fun t u => dg t ⟨u.1,u.2.trans ht'.2.le⟩) (f0.trans g0.symm) (right_mem_Icc.mpr ht.le)
    rw [e] at h20 ⊢
    have init : Starts 128 quadRead (front ∘ quadRows 47 j) (g 0) := by
      rw [g0]; exact quad_start hk hj nz hz
    have b := bounded_at_time (false,false) ok cert sm init dg
    have mono := FlowCalculus.unique_crossing (p:=(z 3,state z 47)) d lower_nonneg up
    have c : (γ T).1 = 20 := by rw [← x T]; exact h20
    obtain ⟨r,hr,eq,t⟩ := bracketD mono ht' c (fun r hr => by
      rw [← x]; exact b r hr (false,false))
    have u := b r hr
    rw [← eq] at u
    exact w.panel (a:=((drive 47 j).1,(g T).1.2)) (b:=(0,(g T).2.1)) (c:=(0,(g T).2.2))
      hz hj t h20 rfl rfl (u (false,false)) (u (false,true)) (u (true,false)) (u (true,true))
  · simp only [Stop,if_neg last] at stop
    subst T
    have span := span_of_check (ok (false,false))
    rw [duration,if_neg last] at span
    exact quad_out (by omega) hj nz (HHVar.finish (false,false) ok cert sm span
      (by rw [f0]; exact quad_start hk hj nz hz) run)

theorem fold : HHFold.Target :=
  fold_of_integrations (state_bounds h.state) (pairs w v h) (panels w v h)

#print axioms HHJoint.fold
end HHJoint
