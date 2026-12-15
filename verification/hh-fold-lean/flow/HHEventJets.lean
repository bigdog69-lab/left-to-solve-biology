import HHEventChain
import HHEndpointTime

/-!
# Arrival correction of the first and mixed second variations

The last arc stops at voltage 20, whereas the ODE jets stop at a fixed
duration. The formula in `arrival_jets` uses only those fixed-duration
jets, the value of the HH field and its first derivative. It eliminates
both unknown derivatives of the hitting time. The mixed term includes
the acceleration and both time-state cross terms.
-/
noncomputable section
open Set Filter Topology
namespace HHShooting

namespace Event

def timeShift (f x : Phase) : ℝ := -x.1 / f.1

def project (f x : Phase) : Phase := x + timeShift f x • f

/-- The input vectors a,b are first variations of the augmented flow
at fixed duration, and c is the corresponding mixed second variation.
The acceleration is the field derivative applied to the field itself. -/
def mixed (q a b c : StartData) : Phase :=
  let f := augmented q
  let d := fderiv ℝ augmented q
  let s := timeShift f.2 a.2
  let t := timeShift f.2 b.2
  project f.2 (c.2 + s • (d b).2 + t • (d a).2 + (s * t) • (d f).2)

variable {p : StartData} {Y : StartData → Phase} {T L U : ℝ} {γ : ℝ → Phase}
    {τ : StartData → ℝ}

private theorem same_time (f x : Phase) (s : ℝ) (pos : 0 < f.1)
    (h : (x + s • f).1 = 0) : s = timeShift f x := by
  change x.1 + s * f.1 = 0 at h
  exact (eq_div_iff pos.ne').mpr (eq_neg_of_add_eq_zero_right h)

theorem time_rules (d : HHFold.Step p.1 T γ) (i : γ 0 = p.2) :
    let q := (p.1,γ T)
    D1 p T (0,1) = augmented q ∧
    (∀ a, D2 p T a (0,1) = fderiv ℝ augmented q (D1 p T a)) ∧
    (∀ b, D2 p T (0,1) b = fderiv ℝ augmented q (D1 p T b)) := by
  intro q
  have h0 : (p.1,γ 0) = p := Prod.ext rfl i
  have dt := HHFlow.d_time smooth_augmented d.pos (lifted (p:=p) d)
  have dr := HHFlow.d_time_right smooth_augmented d.pos (lifted (p:=p) d)
  have dl := HHFlow.d_time_left smooth_augmented d.pos (lifted (p:=p) d)
  rw [h0] at dt dr dl
  exact ⟨dt,dr,dl⟩

private theorem add_time (u : StartData) (r : ℝ) :
    ((u,r) : TimeInput) = (u,0) + r • ((0,1) : TimeInput) := by
  ext <;> simp

theorem first (d : HHFold.Step p.1 T γ) (i : γ 0 = p.2)
    (pos : 0 < (HHFold.rhs p.1 (γ T)).1)
    (c : ContDiffAt ℝ 2 τ p) (val : τ p = T)
    (matchY : Y =ᶠ[𝓝 p] fun q => physicalEnd (q,τ q))
    (u : StartData) (flat : (fderiv ℝ Y p u).1 = 0) :
    fderiv ℝ τ p u = timeShift (HHFold.rhs p.1 (γ T)) (D1 p T (u,0)).2 ∧
    fderiv ℝ Y p u = project (HHFold.rhs p.1 (γ T)) (D1 p T (u,0)).2 := by
  have e := (chain (smooth_at d i) c val matchY u u).1
  rw [add_time u (fderiv ℝ τ p u), map_add, map_smul, (time_rules d i).1,
    Prod.snd_add, Prod.smul_snd] at e
  rw [e] at flat
  have v := same_time _ _ _ pos flat
  rw [e,v]
  exact ⟨rfl,rfl⟩

private theorem expand (d : HHFold.Step p.1 T γ) (i : γ 0 = p.2) (u v : StartData)
    (r s t : ℝ) :
    let q := (p.1,γ T)
    let f := augmented q
    let B := fderiv ℝ augmented q
    (D1 p T (0,r) + D2 p T (u,s) (v,t)).2 =
      ((D2 p T (u,0) (v,0)).2 + s • (B (D1 p T (v,0))).2 +
      t • (B (D1 p T (u,0))).2 + (s * t) • (B f).2) + r • f.2 := by
  intro q f B
  obtain ⟨dt,dr,dl⟩ := time_rules d i
  rw [add_time 0 r,add_time u s,add_time v t]
  simp only [map_add,map_smul,add_apply,smul_apply,
    show ((0:StartData),(0:ℝ)) = (0:TimeInput) from rfl, zero_add,
    dr,dl,dt,Prod.snd_add,Prod.smul_snd,smul_add, smul_smul, mul_comm t s]
  dsimp only [B,f,q]
  abel

theorem second (d : HHFold.Step p.1 T γ) (i : γ 0 = p.2)
    (pos : 0 < (HHFold.rhs p.1 (γ T)).1)
    (c : ContDiffAt ℝ 2 τ p) (val : τ p = T)
    (matchY : Y =ᶠ[𝓝 p] fun q => physicalEnd (q,τ q))
    (u v : StartData)
    (fu : (fderiv ℝ Y p u).1 = 0) (fv : (fderiv ℝ Y p v).1 = 0)
    (flat : (fderiv ℝ (fderiv ℝ Y) p u v).1 = 0) :
    fderiv ℝ (fderiv ℝ Y) p u v = mixed (p.1,γ T) (D1 p T (u,0))
      (D1 p T (v,0)) (D2 p T (u,0) (v,0)) := by
  have e := (chain (smooth_at d i) c val matchY u v).2
  rw [(first d i pos c val matchY u fu).1, (first d i pos c val matchY v fv).1,
    expand d i] at e
  rw [e] at flat
  have ht := same_time _ _ _ pos flat
  rw [e,ht]
  rfl

end Event

/-- Identify the event Jacobian and the mixed Hessian from fixed-duration
jets of the physical ODE. Neither time variation is an input. -/
theorem arrival_jets {p : StartData} {Y : StartData → Phase} {T L U : ℝ} {γ : ℝ → Phase}
    (l : 0 ≤ L) (h : ∀ᶠ q in 𝓝 p, ArrivalSegment q L U (Y q))
    (d : HHFold.Step p.1 U γ) (i : γ 0 = p.2) (ht : T ∈ Ioo L U)
    (cross : (γ T).1 = 20) (pos : 0 < (HHFold.rhs p.1 (γ T)).1) (u v : StartData) :
    fderiv ℝ Y p u = Event.project (HHFold.rhs p.1 (γ T)) (D1 p T (u,0)).2 ∧
    fderiv ℝ (fderiv ℝ Y) p u v = Event.mixed (p.1,γ T) (D1 p T (u,0))
      (D1 p T (v,0)) (D2 p T (u,0) (v,0)) := by
  obtain ⟨τ,c,val,germ⟩ := Event.event_germ l h d i ht cross pos
  have smooth := physical_flow.arrival l h
  have fixed : ∀ᶠ q in 𝓝 p, (Y q).1 = 20 := by
    filter_upwards [h] with q hq
    obtain ⟨_,_,_,_,_,_,at20,fin⟩ := hq
    rw [← fin]; exact at20
  have hu := Event.voltage_zero smooth fixed u v
  have hv := Event.voltage_zero smooth fixed v v
  have dt : HHFold.Step p.1 T γ :=
    ⟨l.trans_lt ht.1,fun _ w => d.ode _ ⟨w.1,w.2.trans ht.2.le⟩⟩
  exact ⟨(Event.first dt i pos c val germ u hu.1).2,
    Event.second dt i pos c val germ u v hu.1 hv.1 hu.2⟩

#print axioms arrival_jets
end HHShooting
