import TriBound
import ElevenTriAll

namespace Eleven
open AndNetSinks

/-- The only still viable orders and sink counts for a minimal clean
counterexample under twelve vertices are (10,4), (11,4), (11,5). -/
theorem noThree {V : Type} [DecidableEq V] {P N : V → V → Prop}
    (d : Disjoint P N) (clean : Clean P N) (bad : ∀ x, ¬ Fixed P N x)
    (mi : Minimal P N) (vs : List V) (allV : ∀ i, i ∈ vs) (short : vs.length < 12) :
    ∃ n m, n ≤ vs.length ∧
      (n=10 ∧ m=4 ∨ n=11 ∧ m=4 ∨ n=11 ∧ m=5) ∧
      (∃ e, Labels (AndNetSaturation.rows P N) n m e) ∧
      ∃ A G D, Screen n m A G D := by
  obtain ⟨n,m,le,cases,⟨e,lab⟩,s⟩ := pruned d clean bad mi vs allV short
  refine ⟨n,m,le,?_,⟨e,lab⟩,s⟩
  by_cases last : n = 11 ∧ m = 3
  · rcases last with ⟨rfl,rfl⟩
    exact False.elim ((lifts113 d clean bad mi vs allV e lab).elim ElevenTriSAT.impossible)
  omega

theorem three_remaining (q104 : Reject 10 4) (q114 : Reject 11 4) (q115 : Reject 11 5) :
    MinimumTwelve := by
  refine ⟨?_,Ruet.witness⟩
  intro n P N d h bad
  have aux : ∀ {V : Type} [DecidableEq V] {P N : V → V → Prop},
      Disjoint P N → Clean P N → (∀ x, ¬ Fixed P N x) → Minimal P N →
      (vs : List V) → (∀ i, i ∈ vs) → 12 ≤ vs.length := by
    intro V inst P N d clean bad mi vs allV
    apply Classical.byContradiction
    intro no
    obtain ⟨n,m,_,cases,_,A,G,D,s⟩ := noThree d clean bad mi vs allV (by omega)
    have excludes : Reject n m := by
      rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
    exact excludes A G D s
  simpa using lift_bound aux d (clean_iff_no_simple.mpr h) bad (List.finRange n) List.mem_finRange

end Eleven
#print axioms Eleven.noThree
#print axioms Eleven.three_remaining
