import AllTriBound
import TenQuadAll

namespace Eleven
open AndNetSinks

/-- A minimal clean counterexample of order below twelve would
have eleven vertices and either four or five positive sinks. -/
theorem onlyEleven {V : Type} [DecidableEq V] {P N : V → V → Prop}
    (d : Disjoint P N) (clean : Clean P N) (bad : ∀ x, ¬ Fixed P N x)
    (mi : Minimal P N) (vs : List V) (allV : ∀ i, i ∈ vs) (short : vs.length < 12) :
    11 ≤ vs.length ∧ ∃ m, (m=4 ∨ m=5) ∧
      (∃ e, Labels (AndNetSaturation.rows P N) 11 m e) ∧
      ∃ A G D, Screen 11 m A G D := by
  obtain ⟨n,m,le,cases,⟨e,lab⟩,s⟩ := noThree d clean bad mi vs allV short
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact False.elim ((lifts104 d clean bad mi vs allV e lab).elim TenQuadSAT.impossible)
  · exact ⟨le,4,.inl rfl,⟨e,lab⟩,s⟩
  · exact ⟨le,5,.inr rfl,⟨e,lab⟩,s⟩

theorem bracket11 :
    (∀ (n : Nat) (P N : Fin n → Fin n → Prop), Disjoint P N →
      NoSimpleNegativeCycle P N → (∀ x, ¬ Fixed P N x) → 11 ≤ n) ∧
    (∃ P N : Fin 12 → Fin 12 → Prop,
      Disjoint P N ∧ NoSimpleNegativeCycle P N ∧ ∀ x, ¬ Fixed P N x) := by
  refine ⟨?_,Ruet.witness⟩
  intro n P N d h bad
  have aux : ∀ {V : Type} [DecidableEq V] {P N : V → V → Prop},
      Disjoint P N → Clean P N → (∀ x, ¬ Fixed P N x) → Minimal P N →
      (vs : List V) → (∀ i, i ∈ vs) → 11 ≤ vs.length := by
    intro V inst P N d clean bad mi vs allV
    by_cases h : vs.length < 12
    · exact (onlyEleven d clean bad mi vs allV h).1
    omega
  simpa using lift_bound aux d (clean_iff_no_simple.mpr h) bad (List.finRange n) List.mem_finRange

theorem two_remaining (q114 : Reject 11 4) (q115 : Reject 11 5) :
    MinimumTwelve := by
  refine ⟨?_,Ruet.witness⟩
  intro n P N d h bad
  have aux : ∀ {V : Type} [DecidableEq V] {P N : V → V → Prop},
      Disjoint P N → Clean P N → (∀ x, ¬ Fixed P N x) → Minimal P N →
      (vs : List V) → (∀ i, i ∈ vs) → 12 ≤ vs.length := by
    intro V inst P N d clean bad mi vs allV
    apply Classical.byContradiction
    intro no
    obtain ⟨_,m,cases,_,A,G,D,s⟩ := onlyEleven d clean bad mi vs allV (by omega)
    rcases cases with rfl|rfl
    · exact q114 A G D s
    · exact q115 A G D s
  simpa using lift_bound aux d (clean_iff_no_simple.mpr h) bad (List.finRange n) List.mem_finRange

end Eleven
#print axioms Eleven.onlyEleven
#print axioms Eleven.bracket11
#print axioms Eleven.two_remaining
