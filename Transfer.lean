import Transition
import Flow

/-!
# Action of the signed-minor flow on positive initial data

The scalar coefficient is extended constantly to negative time. This
makes it continuous on the line. The resulting operator on a positive
interval agrees with that of any cycle through the same initial state.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Function Set

def transfer (b m : ℝ) (p : State) (t : ℝ) : State →L[ℝ] State :=
  transition b (fun u => (flow b m p (max u 0)).1) t

theorem Forward.clamped {m b : ℝ} {f : ℝ → State} (h : Forward m b f) :
    Continuous (fun u => (f (max u 0)).1) := by
  have hc : ContinuousOn f (Ici 0) := fun u hu => (h u hu).continuousAt.continuousWithinAt
  exact (hc.comp_continuous (continuous_id.max continuous_const) (fun u => le_max_right u 0)).fst

theorem transfer_deriv {m b t : ℝ} {p : State} (hf : Forward m b (flow b m p))
    (w : State) (ht : 0 ≤ t) :
    HasDerivAt (fun u => transfer b m p u w)
      (minor b (flow b m p t).1 (transfer b m p t w)) t := by
  exact (transition_deriv b hf.clamped w t).congr_deriv
    (by simp only [max_eq_left ht,transfer])

theorem transfer_zero {m b : ℝ} {p : State} (hf : Forward m b (flow b m p)) (w : State) :
    transfer b m p 0 w = w := transition_zero b hf.clamped w

theorem transfer_strong {m b t : ℝ} {p : State} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (hp : Positive m b p) (ht : 0 < t) : Perron.Strong (transfer b m p t).toLinearMap := by
  obtain ⟨hf,h₀⟩ := flow_exists hm hb hb' hp
  apply transition_strong hb hb' _ hf.clamped ht
  intro u
  exact (hf.positive hb hb' (h₀.symm ▸ hp) _ (le_max_right u 0)).1

theorem Cycle.positive {m b : ℝ} (c : Cycle m b) (hb : 0 < b) (t : ℝ) :
    Positive m b (c.state t) := by
  obtain ⟨hx,hv,ha⟩ := c.eqs.1 t
  exact ⟨hx,sub_pos.mpr hv,sub_pos.mpr ((div_lt_iff₀ hb).mpr
    (by simpa only [Cycle.state,mul_comm b] using ha))⟩

theorem Cycle.flow_eq {m b : ℝ} (c : Cycle m b) (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    {t : ℝ} (ht : 0 ≤ t) : flow b m (c.state 0) t = c.state t := by
  obtain ⟨hf,h₀⟩ := flow_exists hm hb hb' (c.positive hb 0)
  exact hf.eq_on (fun u _ => c.deriv u) h₀ _ ht

theorem transfer_eq {m b t : ℝ} (c : Cycle m b) (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (ht : 0 ≤ t) : transfer b m (c.state 0) t = transition b c.x t := by
  have hf := (flow_exists hm hb hb' (c.positive hb 0)).1
  have hc : Continuous c.x :=
    continuous_iff_continuousAt.mpr fun u => (c.eqs.2.1 u).1.continuousAt
  apply ContinuousLinearMap.ext
  intro w
  apply minor_eqOn (b := b) (T := t) (X := c.x) hc
    (f := fun u => transfer b m (c.state 0) u w) (g := fun u => transition b c.x u w)
    _ (fun u _ => transition_deriv b hc w u)
    ((transfer_zero hf w).trans (transition_zero b hc w).symm) (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  intro u hu
  apply (transfer_deriv hf w hu.1).congr_deriv
  rw [c.flow_eq hm hb hb' hu.1]
  rfl

/-- A given Floquet witness and the canonical smooth eigenvalue agree. -/
theorem identify {m b T r : ℝ} (c : Cycle m b) (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (ht : Shooting.fundamental c T) (w : HighGain.Minors b T r c.x) :
    (Perron.eig (transfer b m (c.state 0) T)).1 = r := by
  let f := fun t => ((w.x t,w.n t,w.r t) : State)
  have df (t : ℝ) : HasDerivAt f (minor b (c.x t) (f t)) t :=
    (w.eqs t).1.prodMk ((w.eqs t).2.1.prodMk (w.eqs t).2.2)
  have hf : f T = r • f 0 := by
    obtain ⟨e₁,e₂,e₃⟩ := w.per 0
    rw [zero_add] at e₁ e₂ e₃
    exact Prod.ext e₁ (Prod.ext e₂ e₃)
  have hc : Continuous c.x :=
    continuous_iff_continuousAt.mpr fun u => (c.eqs.2.1 u).1.continuousAt
  have h0 : 0 ≤ f 0 := ⟨(w.pos 0).1.le,(w.pos 0).2⟩
  have hn : f 0 ≠ 0 := fun e => (w.pos 0).1.ne' (congrArg Prod.fst e)
  have hp : 0 < r := by
    have eq : w.x T = r*w.x 0 := congrArg Prod.fst hf
    exact pos_of_mul_pos_left (eq ▸ (w.pos T).1) (w.pos 0).1.le
  have hv := (FloquetPower.extend hb hb' (fun t => (c.eqs.1 t).1) hc ht.1
    (fun t => (ht.2.1 t).1) hp f df h0 hn hf).1 0
  have he : transfer b m (c.state 0) T (f 0) = r • f 0 := by
    rw [transfer_eq c hm hb hb' ht.1.le]
    exact (congrFun (minor_unique hc (transition_deriv b hc (f 0)) df
      (transition_zero b hc (f 0))) T).trans hf
  have h := transfer_strong hm hb hb' (c.positive hb 0) ht.1
  obtain ⟨hs,hu,_,hu'⟩ := Perron.eig_spec h
  exact le_antisymm (Perron.compare h hu hu' hp hv he) (Perron.compare h hv he hs hu hu')

#print axioms transfer_eq
#print axioms transfer_strong
#print axioms identify
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
