import S2Model
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Bounded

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
