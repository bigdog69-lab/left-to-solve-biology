import GoelModel
import Mathlib.Data.Finset.Card

/-!
# Sharp product-size classification for two separated positive limit cycles

Each directed channel contributes one to the length. Reusing an input
does not add another distinct input. The same differential equation
attains all of the finite minima and the unrestricted one.
-/
namespace PlanarOrderTwo

def inputCount (rs : List Channel) : ℕ :=
  (rs.map Channel.substrate).toFinset.card

/-- The thresholds apply only when the product limit is at least three. -/
def threshold (d : ℕ) : ℕ :=
  if d = 3 then 7 else if d = 4 then 6 else 5

def realizes (v : Point → Point) (d : ℕ) (rs : List Channel) : Prop :=
  field rs = v ∧ productBound rs d ∧ rs.length = threshold d ∧
    inputCount rs = 5 ∧ rationalRates rs ∧ twoSeparated rs ∧
    (positiveLimitCycles rs).encard = 2

def separatedClassification : Prop :=
  (∀ rs : List Channel, twoSeparated rs → 5 ≤ inputCount rs ∧ 5 ≤ rs.length) ∧
  (∀ d : ℕ, ∀ rs : List Channel, productBound rs d → twoSeparated rs →
      3 ≤ d ∧ threshold d ≤ rs.length) ∧
  (∃ v : Point → Point, ∀ d : ℕ, 3 ≤ d → ∃ rs : List Channel, realizes v d rs)

end PlanarOrderTwo
