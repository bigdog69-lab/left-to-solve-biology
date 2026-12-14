import FloquetPower
import Perron

/-!
A concrete leading multiplier for every positive periodic coefficient.
No smoothness or spectral selection of that multiplier is presumed.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Function Set

/-- The time-t linear map for the signed minors. Only continuous coefficients
are used, but the declaration is total to allow differentiation of families. -/
def transition (b : ℝ) (X : Path) (t : ℝ) : State →L[ℝ] State := by
  classical
  by_cases h : Continuous X
  · let φ := fun w => (minor_exists b h w).choose
    have ds (w : State) := (minor_exists b h w).choose_spec
    refine LinearMap.toContinuousLinearMap ?_
    refine { toFun := fun w => φ w t, map_add' := ?_, map_smul' := ?_ }
    · intro u v
      have hd (s : ℝ) : HasDerivAt (fun z => φ u z + φ v z)
          (minor b (X s) (φ u s + φ v s)) s :=
        (((ds u).1 s).add ((ds v).1 s)).congr_deriv (map_add (minorOp b (X s)) _ _).symm
      have hi : φ (u+v) 0 = φ u 0 + φ v 0 := by
        simp only [φ,(ds _).2]
      exact congrFun (minor_unique h (ds (u+v)).1 hd hi) t
    intro r v
    have hd (s : ℝ) : HasDerivAt (fun z => r • φ v z)
        (minor b (X s) (r • φ v s)) s :=
      (((ds v).1 s).const_smul r).congr_deriv (map_smul (minorOp b (X s)) r _).symm
    have hi : φ (r • v) 0 = r • φ v 0 := by simp only [φ,(ds _).2]
    exact congrFun (minor_unique h (ds (r • v)).1 hd hi) t
  exact 0

theorem transition_apply (b : ℝ) {X : Path} (hc : Continuous X) (w : State) (t : ℝ) :
    transition b X t w = (minor_exists b hc w).choose t := by
  unfold transition
  rw [dif_pos hc]
  rfl

theorem transition_deriv (b : ℝ) {X : Path} (hc : Continuous X) (w : State) (t : ℝ) :
    HasDerivAt (fun u => transition b X u w) (minor b (X t) (transition b X t w)) t := by
  simp only [transition_apply b hc]
  exact (minor_exists b hc w).choose_spec.1 t

theorem transition_zero (b : ℝ) {X : Path} (hc : Continuous X) (w : State) :
    transition b X 0 w = w := by
  rw [transition_apply b hc]
  exact (minor_exists b hc w).choose_spec.2

theorem transition_strong {b T : ℝ} {X : Path} (hb : 0 < b) (hb' : b < 1)
    (hx : ∀ t, 0 < X t) (hc : Continuous X) (ht : 0 < T) :
    Perron.Strong (transition b X T).toLinearMap := by
  intro w hw hn
  exact FloquetPower.positive hb hb' hx (fun u => transition b X u w)
    (fun u _ => transition_deriv b hc w u) (by rw [transition_zero b hc]; exact hw)
    (by rw [transition_zero b hc]; exact hn) _ ht

theorem transition_lift {b T r : ℝ} {X : Path} (hb : 0 < b) (hb' : b < 1)
    (hx : ∀ t, 0 < X t) (hc : Continuous X) (ht : 0 < T) (hp : Periodic X T)
    {v : State} (hr : 0 < r) (hv : Perron.Pos v) (he : transition b X T v = r • v) :
    Nonempty (HighGain.Minors b T r X) := by
  apply FloquetPower.lift hb hb' hx hc ht hp hr (fun u => transition b X u v)
    (transition_deriv b hc v)
  · rw [transition_zero b hc]; exact hv.nonneg
  · rw [transition_zero b hc]; exact hv.ne_zero
  rw [transition_zero b hc]; exact he

theorem positive_multiplier {b T : ℝ} {X : Path} (hb : 0 < b) (hb' : b < 1)
    (hx : ∀ t, 0 < X t) (hc : Continuous X) (ht : 0 < T) (hp : Periodic X T) :
    ∃ r : ℝ, 0 < r ∧ Nonempty (HighGain.Minors b T r X) := by
  obtain ⟨r,v,hr,hv,he⟩ := Perron.eigen (transition_strong hb hb' hx hc ht)
  exact ⟨r,hr,transition_lift hb hb' hx hc ht hp hr hv he⟩

theorem multiplier {b m : ℝ} (hb : 0 < b) (hb' : b < 1) (c : Cycle m b)
    (T : ℝ) (ht : Shooting.fundamental c T) :
    ∃ r : ℝ, Nonempty (HighGain.Minors b T r c.x) := by
  have hx := fun t => (c.eqs.1 t).1
  have hc : Continuous c.x :=
    continuous_iff_continuousAt.mpr fun t => (c.eqs.2.1 t).1.continuousAt
  obtain ⟨r,v,hr,hv,he⟩ := Perron.eigen (transition_strong hb hb' hx hc ht.1)
  exact ⟨r, transition_lift hb hb' hx hc ht.1 (fun t => (ht.2.1 t).1) hr hv he⟩

#print axioms multiplier
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
