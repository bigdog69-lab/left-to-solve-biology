import ElevenFiveFormula
import ElevenFiveSeeds
namespace ElevenFiveSAT
open Eleven Resolution
def Block (r : Model) (a b : Nat) :=
  ∀ i, a ≤ i → i < b → Yes (asgn r) (seeds i)

theorem combine {r a b c} (p : Block r a b) (q : Block r b c) : Block r a c := by
  intro i u v
  by_cases h : i < b
  · exact p i u h
  · exact q i (Nat.le_of_not_gt h) v

theorem unit {r a} (q : Yes (asgn r) (seeds a)) : Block r a (a+1) := by
  intro i u v
  have hi : i = a := by omega
  exact hi.symm ▸ q
end ElevenFiveSAT

