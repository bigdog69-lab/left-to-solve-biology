import GoelModel

/-! # A single public target containing the sharp counts and intermediate bounds

The first conjunct is Goel's Open Question 7.2. The second removes
only the product restriction. The other clauses record what happens
as the product limit changes.
-/
namespace PlanarOrderTwo

def reactionMinima : Prop :=
  sharpMinimum (fun rs => productBound rs 3) 7 ∧
  sharpMinimum (fun _ => True) 5 ∧
  (∀ rs : List Channel, productBound rs 4 → twoSeparated rs → 6 ≤ rs.length) ∧
  (∃ rs : List Channel, rs.length = 6 ∧ productBound rs 5 ∧ rationalRates rs ∧
    twoSeparated rs ∧ (positiveLimitCycles rs).encard = 2) ∧
  (∀ m : ℕ, 7 ≤ m → sharpMinimum (fun rs => productBound rs m) 5)

end PlanarOrderTwo
