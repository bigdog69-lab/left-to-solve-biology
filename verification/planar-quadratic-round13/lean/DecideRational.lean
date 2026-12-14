import ThreeDecide
import PositiveRational

/-!
# A test on source and product counts alone

No rates need to be provided to the decision procedure. A passing list
admits a choice of positive rational rates giving exactly one positive
limit cycle. A failing list with at most three entries never admits a
positive limit cycle, even allowing arbitrary positive real rates.
-/
namespace Chemical.Three

private noncomputable def unitRates (l : List Channel) : List Reaction :=
  l.map fun a => ⟨a.1,a.2,1,one_pos⟩

private theorem unit_skeleton (l : List Channel) : skeleton (unitRates l) = l := by
  simp [skeleton,unitRates,List.map_map,Function.comp_def]

theorem decision (l : List Channel) (hl : l.length ≤ 3) :
    (canOscillate l = true ↔ ∃ rs, skeleton rs = l ∧ (positiveCycles (flow rs)).Nonempty) ∧
    (canOscillate l = true ↔ ∃ rs, skeleton rs = l ∧ RationalRates rs ∧
      (positiveCycles (flow rs)).encard = 1) := by
  have hs : (unitRates l).length ≤ 3 := by simpa [unitRates] using hl
  have h := canOscillate_iff _ hs
  have hq := h.trans (rational_iff _ hs)
  unfold Oscillates at h
  rw [unit_skeleton] at h hq
  refine ⟨h,hq.trans ⟨?_,?_⟩⟩
  · rintro ⟨rs,he,hr,ho⟩
    have hrlen : rs.length ≤ 3 := by simpa [skeleton] using (congrArg List.length he).trans_le hl
    exact ⟨rs,he,hr,le_antisymm (threeUpper _ hrlen) (Set.one_le_encard_iff_nonempty.mpr ho)⟩
  · rintro ⟨rs,he,hr,ho⟩
    exact ⟨rs,he,hr,Set.one_le_encard_iff_nonempty.mp ho.ge⟩

#print axioms Chemical.Three.decision
end Chemical.Three
