import AdjointFamily
import Continuation
import Arcs
import Universal
import ShiftedPeriod
import Spectrum
import Compact
import Ordered
import Rise
import Window
import Depth
import CrestBound
import Minimum
import RisingBarrier

/-!
# The ordered-gain reduction, using the exact proposed statement type

This file proves a conditional theorem. It uses the *type* of the project's
declaration only. In particular it cannot supply a proof under the project's
unconditional proof guard. See Inputs below for the remaining obligations.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.RoundNine
open Function Filter Topology Widen Bridge Continuation

/-- The reference period of the physical family is primitive. -/
def Primitive {b : ℝ} {M R : Path} (f : Physical.Family b M R) : Prop :=
  ∀ s : ℝ, 0 < s → (∀ t, f.X (0,t+s) = f.X (0,t) ∧
    f.v (0,t+s) = f.v (0,t) ∧ f.a (0,t+s) = f.a (0,t)) → f.T ≤ s

theorem sign {m b u : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2) (hm : 1 < m)
    (upper : m ≤ 11*(1-b)) (p : Physical.Raw b m u) (h : Phase.Two p.v p.T)
    (hrate : Periodic p.rate p.T) : u < 0 := by
  let w := p.data.variation
  obtain ⟨d,mid,⟨arc⟩⟩ := Phase.choose_phase (o := p.data.orbit) h
  let o := Phase.shift p.data.orbit d
  let z := Phase.vary w d
  have motion : Motion o m := fun t => p.data.motion (t+d)
  have product : o.p = b*(1-b) := rfl
  have jet : PeriodicJet z := Phase.jet p.data.jet d
  have lower := slope_lower o (by linarith only [hb'] : b < 1) product
  have s1 := o.ordered_barrier hb hb' product (positive_U o) lower motion
  have hhi := o.upper_ratio hb hb' product (positive_U o) lower motion
  have s2 := Rise.bound z hb hb' product hm upper motion jet arc hhi s1
  have neg := NewWeight.negative z hb hb' product hm upper motion jet arc s1 s2
  have eq := (Phase.translate (z := w) hrate d).trans p.data.multiplier
  exact eq ▸ neg

/-- Solving a shooting equation must give actual smooth trajectories,
with a positive solution on minors and its adjoint. The implicit curve,
its orientation, the variation and the sign of the derivative are derived. -/
structure Local (b : ℝ) (C : ℝ → ℝ → Prop) : Prop where
  unstable : ∀ m r, 1 < m → C m r → 1 < r → ∃ s : Shot C Prod.fst m r, AtUnstable s
  neutral : ∀ m, 1 < m → C m 1 → ∃ s : Shot C (fun x => x.2.2.2) m 1, AtNeutral s b ∧
    ∀ γ, s.Curve γ → ∃ f : Physical.Family b (fun t => (γ t).2.2.2) (s.ρ ∘ γ),
      Nonempty (Orientation.AdjointFamily f) ∧ Primitive f

theorem charts {b : ℝ} {C : ℝ → ℝ → Prop} (hb : 0 < b) (hb' : b ≤ 1/2)
    (a : Local b C) (high : ∀ m r, 11*(1-b) ≤ m → C m r → r < 1) : GainCharts C := by
  constructor
  · intro m r hm hc hr
    obtain ⟨s,h⟩ := a.unstable m r hm hc hr
    exact Continuation.unstable hr h
  intro m hm hc
  have upper : m ≤ 11*(1-b) := le_of_not_gt fun h => (lt_irrefl _) (high m 1 h.le hc)
  obtain ⟨s,k,realize⟩ := a.neutral m hm hc
  obtain ⟨γ,hγ⟩ := neutral_curve k
  obtain ⟨hr,reg,links⟩ := s.along hγ
  obtain ⟨f,⟨adj⟩,primitive⟩ := realize γ hγ
  obtain ⟨θ,hθ⟩ := adj.factor
  let M := fun t => (γ t).2.2.2
  let R := s.ρ ∘ γ
  have hm0 : M 0 = m := by unfold M; rw [hγ.1]; exact s.pm
  have hM : HasDerivAt M 0 0 := by
    simpa only [hr,sub_self,mul_zero] using hθ.self_of_nhds.2
  have hR := (reg.differentiableAt (by simp)).hasDerivAt
  have two := Cone.two hm hb (by linarith only [hb']) (f.cycle hm0) f.posT
    (fun t => ⟨f.perX.base_per t,f.perv.base_per t,f.pera.base_per t⟩) primitive
  refine ⟨M, R, θ, _, hm0, hr, hR, ?_, links.and hθ⟩
  exact sign hb hb' hm upper (f.raw hM hR hm0 hr) two (fun _ => rfl)

/-- Here the predicate records a physical periodic solution with least period.
A nonnegative solution with positive first component of the system on minors is part of the witness. -/
def cycles (b m ρ : ℝ) : Prop :=
  ∃ (c : Basins.Cycle m b) (T : ℝ), Shooting.fundamental c T ∧
    Nonempty (HighGain.Minors b T ρ c.x)

theorem ascent {a h T : ℝ} {u v w : Path}
    (z : HighGain.FastCycle a h T u v w)
    (hh : 0 < h) (ha : h ≤ a) (hal : a ≤ 1/11) : HighGain.Ascent h u v w := by
  obtain ⟨l,hl,hlw,hlr,hr,_⟩ := z.rise hh ha (z.depth hh ha hal)
  have bar := z.barrier_of_rise hh ha hal hl hlw hlr hr
  have nc : ∀ t ∈ Set.Icc l 0, 0 ≤ v t - h*w t := by
    intro t ht
    rcases ht.1.eq_or_lt with he|htl
    · exact he ▸ hlr.ge
    rcases ht.2.eq_or_lt with he|htr
    · subst t
      have hb := bar 0 ht (by rw [z.w0]; norm_num)
      rw [z.w0] at hb ⊢
      linarith only [hb]
    exact (hr t ⟨htl,htr⟩).le
  obtain ⟨hc,hv,σ,hs,hσ,h⟩ := z.crest_bound hh ha hl hlw.le hlr nc bar
  rw [z.w0,mul_one] at hv
  exact ⟨⟨l,hlw.le⟩,hc,hv,σ,hs.2,hσ,h⟩

theorem high {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2)
    (m r : ℝ) (hm : 11*(1-b) ≤ m) (h : cycles b m r) : r < 1 := by
  obtain ⟨c,T,⟨pos,per,least⟩,⟨f⟩⟩ := h
  have hm1 : 1 < m := by linarith only [hb',hm]
  have hm0 : 0 < m := by linarith only [hm1]
  obtain ⟨X,v,w,⟨g⟩,z,hx⟩ := f.fast hm1 hb (by linarith only [hb']) c.eqs pos per least
  have hh := div_pos hb hm0
  have ha := div_le_div_of_nonneg_right (show b ≤ 1-b by linarith only [hb']) hm0.le
  have hal : (1-b)/m ≤ 1/11 := (div_le_iff₀ hm0).mpr (by linarith only [hm])
  exact g.stable hb hb' hm hx z (ascent z hh ha hal)

/-- Flow, spectrum and smooth shooting data for the actual scalar cycles.
The gain strip begins at lo. These data include no uniqueness or stability hypothesis. -/
structure Inputs (lo b : ℝ) where
  globalFlow : Basins.SpectralData lo b (cycles b)
  shooting : Shooting.Model b (cycles b) lo
  continuation : Local b (cycles b)

/-- Only the shooting and continuation data are needed to rule out
a failing multiplier. No global convergence theorem is used here. -/
theorem strict {m b : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b ≤ 1/2)
    (model : Shooting.Model b (cycles b) m) (localData : Local b (cycles b))
    {r : ℝ} (c : cycles b m r) : r < 1 := by
  by_contra! fail
  exact no_failing_gain (charts hb hb' localData (high hb hb')) hm
    (Shooting.compact hm model.data (high hb hb')) ⟨m,le_rfl,r,c,fail⟩

theorem project
    (build : ∀ m b : ℝ, 1 < m → 0 < b → b ≤ 1/2 → Nonempty (Inputs m b)) :
    (type_of% @Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.statement) := by
  rw [project_iff_ordered]
  intro m b hm hb hb'
  obtain ⟨d⟩ := build m b hm hb hb'
  by_contra bad
  obtain ⟨r,c,hr⟩ := Basins.failure hm hb (by linarith only [hb']) d.globalFlow.toData bad
  exact hr.not_gt (strict hm hb hb' d.shooting d.continuation c)

#print axioms sign
#print axioms charts
#print axioms high
#print axioms strict
#print axioms project
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.RoundNine
