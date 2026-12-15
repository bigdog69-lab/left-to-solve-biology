import ElevenBound
import ElevenQuadAll

namespace Eleven
open AndNetSinks

/-- A counterexample below the twelve-variable witness can be taken to
have exactly eleven vertices, with five sinks for the positive arcs. -/
theorem lastPair {V : Type} [DecidableEq V] {P N : V → V → Prop}
    (d : Disjoint P N) (clean : Clean P N) (bad : ∀ x, ¬ Fixed P N x)
    (mi : Minimal P N) (vs : List V) (allV : ∀ i, i ∈ vs) (short : vs.length < 12) :
    vs.length = 11 ∧
      (∃ e, Labels (AndNetSaturation.rows P N) 11 5 e) ∧
      ∃ A G D, Screen 11 5 A G D := by
  obtain ⟨le,m,cases,⟨e,lab⟩,s⟩ := onlyEleven d clean bad mi vs allV short
  rcases cases with rfl|rfl
  · exact False.elim ((lifts114 d clean bad mi vs allV e lab).elim ElevenQuadSAT.impossible)
  · exact ⟨by omega,⟨e,lab⟩,s⟩

/-- It suffices to exclude the final labelled case. -/
theorem of_last (reject : ∀ {V : Type} [DecidableEq V] {P N : V → V → Prop},
      Disjoint P N → Clean P N → (∀ x, ¬ Fixed P N x) → Minimal P N →
      (vs : List V) → (∀ i, i ∈ vs) → vs.length = 11 →
      (e : Fin 11 → V) → Labels (AndNetSaturation.rows P N) 11 5 e →
      ∀ A G D, Screen 11 5 A G D → False) :
    MinimumTwelve := by
  refine ⟨?_,Ruet.witness⟩
  intro n P N d h bad
  have aux : ∀ {V : Type} [DecidableEq V] {P N : V → V → Prop},
      Disjoint P N → Clean P N → (∀ x, ¬ Fixed P N x) → Minimal P N →
      (vs : List V) → (∀ i, i ∈ vs) → 12 ≤ vs.length := by
    intro V inst P N d clean bad mi vs allV
    apply Classical.byContradiction
    intro no
    obtain ⟨len,⟨e,lab⟩,A,G,D,s⟩ := lastPair d clean bad mi vs allV (by omega)
    exact reject d clean bad mi vs allV len e lab A G D s
  simpa using lift_bound aux d (clean_iff_no_simple.mpr h) bad (List.finRange n) List.mem_finRange

theorem one_remaining (q115 : Reject 11 5) : MinimumTwelve := by
  apply of_last
  intro V inst P N d clean bad mi vs allV len e lab
  exact q115

end Eleven
#print axioms Eleven.lastPair
#print axioms Eleven.of_last
#print axioms Eleven.one_remaining
