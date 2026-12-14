import Mathlib.Data.ENat.Lattice
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Finset.Card

/-!
# Proposed target for the planar order-two problem

Only Mathlib is used for the definitions. Each list entry is one channel.
The reaction vectors and the orbit images are explicit.
-/
namespace PlanarOrderTwo
noncomputable section

abbrev Point := ℝ × ℝ

structure Channel where
  substrate : ℕ × ℕ
  product : ℕ × ℕ
  rate : ℝ
  order : substrate.1 + substrate.2 ≤ 2
  positive : 0 < rate

def velocity (r : Channel) (z : Point) : Point :=
  let w := r.rate * z.1 ^ r.substrate.1 * z.2 ^ r.substrate.2
  (w * ((r.product.1 : ℝ) - r.substrate.1),
   w * ((r.product.2 : ℝ) - r.substrate.2))

def field (rs : List Channel) (z : Point) : Point :=
  (rs.map fun r => velocity r z).sum

def closedOrbit (rs : List Channel) (Γ : Set Point) : Prop :=
  ∃ z : ℝ → Point, (∀ t, HasDerivAt z (field rs (z t)) t) ∧
    (∃ s t, z s ≠ z t) ∧ (∃ T : ℝ, 0 < T ∧ Function.Periodic z T) ∧ Set.range z = Γ

def positiveLimitCycles (rs : List Channel) : Set (Set Point) :=
  {Γ | (closedOrbit rs Γ ∧ ∃ U : Set Point, IsOpen U ∧ Γ ⊆ U ∧
     ∀ Δ, closedOrbit rs Δ → (Δ ∩ U).Nonempty → Δ = Γ) ∧
    ∀ z ∈ Γ, 0 < z.1 ∧ 0 < z.2}

def goal : Prop :=
  (∀ rs : List Channel, (positiveLimitCycles rs).encard ≤ 3) ∧
  ∃ rs : List Channel, (∀ r ∈ rs, ∃ q : ℚ, (q : ℝ) = r.rate) ∧
    (positiveLimitCycles rs).encard = 3

end
end PlanarOrderTwo

/-! # Goel, Open Question 7.2

The targets below use only Mathlib and raw count pairs. A cycle's
inside consists of points in bounded components of its complement.
Both cycles, including their entire images, must be strictly positive.
-/
namespace PlanarOrderTwo
open Set

def inside (Γ : Set Point) : Set Point :=
  {p | p ∉ Γ ∧ Bornology.IsBounded (connectedComponentIn Γᶜ p)}

def twoSeparated (rs : List Channel) : Prop :=
  ∃ Γ ∈ positiveLimitCycles rs, ∃ Δ ∈ positiveLimitCycles rs,
    Γ ≠ Δ ∧ Disjoint Γ Δ ∧ Disjoint (inside Γ) (inside Δ)

def productBound (rs : List Channel) (d : ℕ) : Prop :=
  ∀ r ∈ rs, r.product.1 + r.product.2 ≤ d

def rationalRates (rs : List Channel) : Prop :=
  ∀ r ∈ rs, ∃ q : ℚ, (q : ℝ) = r.rate

/-- The sharp minimum, allowing positive real rates for necessity.
A list of exactly the required length attains it at rational rates
and has exactly two positive limit cycles in total. -/
def sharpMinimum (allowed : List Channel → Prop) (n : ℕ) : Prop :=
  (∀ rs : List Channel, allowed rs → twoSeparated rs → n ≤ rs.length) ∧
    ∃ rs : List Channel, rs.length = n ∧ allowed rs ∧ rationalRates rs ∧
      twoSeparated rs ∧ (positiveLimitCycles rs).encard = 2

def goel72 : Prop := sharpMinimum (fun rs => productBound rs 3) 7

end PlanarOrderTwo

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

namespace PlanarOrderTwo

def allLimitCycles (rs : List Channel) : Set (Set Point) :=
  {Γ | closedOrbit rs Γ ∧ ∃ U : Set Point, IsOpen U ∧ Γ ⊆ U ∧
     ∀ Δ, closedOrbit rs Δ → (Δ ∩ U).Nonempty → Δ = Γ}

/-- Complete classification. The last clause applies to all realizations,
including those with more reactions than the minimum. -/
def completeClassification : Prop :=
  separatedClassification ∧
  (∀ rs : List Channel, productBound rs 2 → positiveLimitCycles rs = ∅) ∧
  (∀ rs : List Channel, twoSeparated rs →
    allLimitCycles rs = positiveLimitCycles rs ∧ (allLimitCycles rs).encard = 2)

end PlanarOrderTwo

theorem Bio.planar_two_nest_minimum.statement : PlanarOrderTwo.completeClassification := by sorry
