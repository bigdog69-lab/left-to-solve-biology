import HHFoldMicrosteps

/-! A trajectory translated to the local clock of an integration step. -/
noncomputable section
open Set
namespace HHFold.Step
variable {J U : ℝ} {γ : ℝ → Phase}

theorem shift (h : Step J U γ) {L T : ℝ} (hl : 0 ≤ L) (ht : 0 < T) (he : L+T ≤ U) :
    Step J T (fun t => γ (L+t)) := by
  refine ⟨ht, ?_⟩
  intro s hs
  have hmem : L+s ∈ Icc (0:ℝ) U :=
    ⟨add_nonneg hl hs.1, (add_le_add_right hs.2 _).trans he⟩
  have d := (h.ode (L+s) hmem).scomp s ((hasDerivAt_id' s).const_add L)
  rw [one_smul] at d
  exact d

theorem restrict (h : Step J U γ) {L H : ℝ} (hl : 0 ≤ L) (ht : L < H) (he : H ≤ U) :
    Step J (H-L) (fun t => γ (L+t)) :=
  h.shift hl (sub_pos.mpr ht) (by simpa using he)

end HHFold.Step
