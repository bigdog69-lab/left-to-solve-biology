import NineAll
import Small

namespace Eleven
open AndNetSinks

/-- Unconditional bracket on the exact catalogue minimum after excluding
nine variables by a checked proof of unsatisfiability. -/
theorem bracket10 :
    (∀ (n : Nat) (P N : Fin n → Fin n → Prop), Disjoint P N →
      NoSimpleNegativeCycle P N → (∀ x, ¬ Fixed P N x) → 10 ≤ n) ∧
    (∃ P N : Fin 12 → Fin 12 → Prop,
      Disjoint P N ∧ NoSimpleNegativeCycle P N ∧ ∀ x, ¬ Fixed P N x) := by
  refine ⟨?_,Ruet.witness⟩
  intro n P N d c bad
  simpa using ten_of_nine Five.small5 NineSAT.impossible d (clean_iff_no_simple.mpr c) bad
    (List.finRange n) List.mem_finRange

/-- The remaining finite exclusions. -/
theorem five_remaining (q103 : Reject 10 3) (q104 : Reject 10 4)
    (q113 : Reject 11 3) (q114 : Reject 11 4) (q115 : Reject 11 5) :
    MinimumTwelve := by
  refine ⟨?_,Ruet.witness⟩
  intro n P N d h bad
  have aux : ∀ {V : Type} [DecidableEq V] {P N : V → V → Prop},
      Disjoint P N → Clean P N → (∀ x, ¬ Fixed P N x) → Minimal P N →
      (vs : List V) → (∀ i, i ∈ vs) → 12 ≤ vs.length := by
    intro V inst P N d clean bad mi vs allV
    obtain ⟨n,m,le,lo,hi,e,lab⟩ := canonical (b:=5) Five.small5 d clean bad mi vs allV
    apply Classical.byContradiction
    intro no
    have ten : 10 ≤ n := by
      apply Classical.byContradiction
      intro short
      have nn : n = 9 := by omega
      have mm : m = 3 := by omega
      subst n m
      exact (lifts d clean bad mi vs allV e lab).elim NineSAT.impossible
    obtain ⟨A,G,D,s⟩ := screen d clean bad mi vs allV e lab
    have excludes : Reject n m := by
      have cases : n=10 ∧ m=3 ∨ n=10 ∧ m=4 ∨ n=11 ∧ m=3 ∨ n=11 ∧ m=4 ∨ n=11 ∧ m=5 := by omega
      rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
    exact excludes A G D s
  simpa using lift_bound aux d (clean_iff_no_simple.mpr h) bad (List.finRange n) List.mem_finRange
end Eleven
#print axioms Eleven.bracket10
#print axioms Eleven.five_remaining
