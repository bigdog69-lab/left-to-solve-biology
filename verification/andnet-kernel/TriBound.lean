import Ten
import TenTriAll

namespace Eleven
open AndNetSinks

/-- A minimal counterexample of order at most eleven must have one
of four dimensions and sink counts. It admits the corresponding screen. -/
theorem pruned {V : Type} [DecidableEq V] {P N : V → V → Prop}
    (d : Disjoint P N) (clean : Clean P N) (bad : ∀ x, ¬ Fixed P N x)
    (mi : Minimal P N) (vs : List V) (allV : ∀ i, i ∈ vs) (short : vs.length < 12) :
    ∃ n m, n ≤ vs.length ∧
      (n=10 ∧ m=4 ∨ n=11 ∧ m=3 ∨ n=11 ∧ m=4 ∨ n=11 ∧ m=5) ∧
      (∃ e, Labels (AndNetSaturation.rows P N) n m e) ∧
      ∃ A G D, Screen n m A G D := by
  obtain ⟨n,m,le,lo,hi,e,lab⟩ := canonical (b:=5) Five.small5 d clean bad mi vs allV
  refine ⟨n,m,le,?_,⟨e,lab⟩,screen d clean bad mi vs allV e lab⟩
  by_cases small : n ≤ 9
  · have nn : n = 9 := by omega
    have mm : m = 3 := by omega
    subst n m
    exact False.elim ((lifts d clean bad mi vs allV e lab).elim NineSAT.impossible)
  by_cases last : n = 10 ∧ m = 3
  · rcases last with ⟨rfl,rfl⟩
    exact False.elim ((lifts103 d clean bad mi vs allV e lab).elim TenTriSAT.impossible)
  omega

theorem four_remaining (q104 : Reject 10 4)
    (q113 : Reject 11 3) (q114 : Reject 11 4) (q115 : Reject 11 5) :
    MinimumTwelve := by
  refine ⟨?_,Ruet.witness⟩
  intro n P N d h bad
  have aux : ∀ {V : Type} [DecidableEq V] {P N : V → V → Prop},
      Disjoint P N → Clean P N → (∀ x, ¬ Fixed P N x) → Minimal P N →
      (vs : List V) → (∀ i, i ∈ vs) → 12 ≤ vs.length := by
    intro V inst P N d clean bad mi vs allV
    apply Classical.byContradiction
    intro no
    obtain ⟨n,m,_,cases,_,A,G,D,s⟩ := pruned d clean bad mi vs allV (by omega)
    have excludes : Reject n m := by
      rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
    exact excludes A G D s
  simpa using lift_bound aux d (clean_iff_no_simple.mpr h) bad (List.finRange n) List.mem_finRange

end Eleven
#print axioms Eleven.pruned
#print axioms Eleven.four_remaining
