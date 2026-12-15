import HHMeshInput
import HHActual

/-!
# From bounds on local Taylor coefficients to the canonical physical mesh

The local inequalities are evaluated at single states. The conclusion
applies to every actual trajectory for the allowed initial states.
-/
noncomputable section
open Set HHFold
namespace HHMesh

private theorem split_step {J T L : ℝ} {γ : ℝ → Phase} (traj : Step J T γ)
    {w out : Box} {B : List Box}
    (hl : 0 ≤ L) (he : L+w.time ≤ T) (pos : 0 < w.len)
    (ok : w.check out B = true) (c : w.Cert B J (γ L)) :
    (∀ t ∈ Icc (0:ℝ) w.time, w.In (γ (L+t))) ∧ out.In (γ (L+w.time)) := by
  obtain ⟨δ,init,ode,tube,last⟩ := Box.step pos c ok
  have eq := step_unique ode (traj.shift hl (Box.pos pos) he) (by simpa using init)
  constructor
  · intro t ht
    change w.In ((fun s => γ (L+s)) t)
    rw [← eq ht]
    exact tube t ht
  · change out.In ((fun s => γ (L+s)) w.time)
    rw [← eq (right_mem_Icc.mpr (Box.pos pos).le)]
    exact last

private theorem chain {J T : ℝ} {γ : ℝ → Phase} (traj : Step J T γ)
    {L : ℝ} {ws : List Box} {ns : List ℕ} {out : Box}
    (hl : 0 ≤ L) (he : L + span ws ≤ T)
    (ok : valid ws ns out = true) (c : Local J ws ns)
    (initial : (entry ns out).In (γ L)) :
    Enclosed γ L ws ∧ out.In (γ (L + span ws)) := by
  induction ws generalizing L ns with
  | nil =>
    cases ns with
    | nil => simpa [Enclosed,span,entry] using initial
    | cons => simp [valid] at ok
  | cons w ws ih =>
    cases ns with
    | nil => simp [valid] at ok
    | cons n ns =>
      rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_iff] at ok
      rw [Local] at c
      rw [entry] at initial
      have sl : span (w::ws) = w.time + span ws := by simp [span]
      rw [sl,← add_assoc] at he ⊢
      have ext : 0 ≤ span ws := by
        unfold span
        exact List.sum_nonneg (by
          intro x hx
          obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
          unfold Box.time
          positivity)
      obtain ⟨here,e⟩ := split_step traj hl ((le_add_of_nonneg_right ext).trans he)
         ok.1.1 ok.1.2 (c.1 _ initial)
      obtain ⟨rest,q⟩ := ih (add_nonneg hl (Box.pos ok.1.1).le) he ok.2 c.2 e
      exact ⟨⟨here,rest⟩,q⟩

def Coefficients : Prop :=
  ∀ J : ℝ, |J - HHShooting.trial 3| ≤ HHWindow.width →
    (∀ k < 48, Local J (prefixBoxes k) (packets k)) ∧
    ∀ x, (output 47).In x → endBox.Cert (table lastPacket) J x

theorem state_bounds (h : Coefficients) : HHActual.StateBounds := by
  intro k hk p hp hs γ s g
  have current : |p.1 - HHShooting.trial 3| ≤ HHWindow.width := by
    change dist p (HHShooting.trial 3,HHShooting.state HHShooting.trial k) ≤ HHWindow.width at hp
    rw [Prod.dist_eq,max_le_iff] at hp
    exact (Real.dist_eq _ _).symm ▸ hp.1
  obtain ⟨ordinary,last⟩ := h p.1 current
  have he : 0 + span (prefixBoxes k) ≤ duration k := by
    rw [zero_add,duration]
    split
    · subst k; exact le_add_of_nonneg_right (Box.pos checked_end.1).le
    · exact le_rfl
  have init := input hk hp hs
  rw [←g] at init
  obtain ⟨enc,e⟩ := chain s le_rfl he (checked_packets hk) (ordinary k hk) init
  rw [zero_add] at e
  refine ⟨enc,?_⟩
  intro hv
  subst k
  have le : lower + endBox.time ≤ duration 47 := by
    rw [duration, if_pos rfl]; exact le_rfl
  have ⟨tube,endpt⟩ := split_step s lower_nonneg le checked_end.1 checked_last (last _ e)
  exact ⟨tube, before_eq ▸ e.1, after_eq ▸ endpt.1⟩

#print axioms state_bounds
end HHMesh
