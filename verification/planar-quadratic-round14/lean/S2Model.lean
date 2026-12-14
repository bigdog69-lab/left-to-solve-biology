import Mathlib.Data.ENat.Lattice
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Set.Card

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
