import Mathlib

namespace CTLN
abbrev V := Fin 22

def src : V → Fin 6 → V := ![
  ![3,4,5,7,12,19],
  ![3,4,8,9,13,16],
  ![0,3,6,12,16,19],
  ![4,5,8,12,17,18],
  ![7,9,13,14,16,21],
  ![1,2,6,8,15,20],
  ![3,9,10,11,16,19],
  ![5,10,11,12,14,19],
  ![2,10,11,15,16,20],
  ![2,5,7,10,13,19],
  ![3,4,11,12,15,19],
  ![0,2,14,16,20,21],
  ![1,6,8,9,13,15],
  ![2,5,10,16,17,18],
  ![0,5,12,17,18,19],
  ![1,2,6,9,17,18],
  ![5,9,12,14,17,20],
  ![1,5,10,11,18,19],
  ![0,2,6,7,9,21],
  ![1,8,13,15,16,20],
  ![2,3,4,9,12,17],
  ![0,5,7,12,14,19]]

/-- Net input from active representatives. The mask R is 1 for a missing arc
and 0 for a present arc or the diagonal. The diagonal correction uses own = x i
for an active representative and own = 0 for an inactive neuron. -/
noncomputable def inputRow {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Fintype (T i)] (θ ε δ : ℝ) (x : ι → ℝ) (own : ℝ) (R : ∀ i, T i → ℝ) : ℝ :=
  θ + (1-ε)*own + ∑ i, ∑ j, ((-1+ε) - (ε+δ)*R i j)*x i

def absent (v w : V) : Prop := ∃ b, src v b = w

instance (v w : V) : Decidable (absent v w) := by unfold absent; infer_instance

noncomputable def absent_re (v w : V) : ℝ := if absent v w then 1 else 0

/-- Missing arc between two neurons of one block. Distinct clones of the
same position do not connect. The diagonal mask is zero. -/
noncomputable def miss (v : V) (c : Fin 3) (w : V) (r : Fin 3) : ℝ :=
  absent_re v w + if w = v ∧ r ≠ c then 1 else 0

/-- A support on k copies of the tripled 22-vertex graph. Its active
representatives are indexed by Fin (n i) in each block i. The equations
use the diagonal correction in inputRow. Cross-block arcs are all present.
For the spectrum the eigenvalue is in original time units. -/
def Stable {k : ℕ} (θ ε δ : ℝ) (S : Fin k → V → Fin 3 → Prop) : Prop :=
  ∃ (n : Fin k → ℕ) (p : ∀ i, Fin (n i) → V) (r : ∀ i, Fin (n i) → Fin 3),
    (∀ i, Function.Injective (p i)) ∧
    (∀ i v c, S i v c ↔ ∃ j, p i j = v ∧ r i j = c) ∧
    (∃ x : Fin k → ℝ, (∀ i, 0 < x i) ∧
      (0 < k → inputRow θ ε δ x 0 (fun _ _ => 1 : ∀ a, Fin (n a) → ℝ) < 0) ∧
      ∀ i v c, let R := fun a (b : Fin (n a)) =>
          if a = i then miss v c (p a b) (r a b) else 0
        (S i v c → inputRow θ ε δ x (x i) R = x i) ∧
        (¬ S i v c → inputRow θ ε δ x 0 R < 0)) ∧
    (∀ z : ℂ, 0 ≤ z.re → ∀ u : ∀ i, Fin (n i) → ℂ,
      (∀ i j, z * u i j + (ε : ℂ) * (u i j + ((1 + δ/ε : ℝ) : ℂ) *
        ∑ b, (absent_re (p i j) (p i b) : ℂ) * u i b) +
        (1 - (ε : ℂ)) * (∑ a, ∑ b, u a b) = 0) → ∀ i j, u i j = 0)

abbrev Space (n : ℕ) := ((Fin (n/66) × V × Fin 3) ⊕ Fin (n%66))

def padded {n : ℕ} (S : Fin (n/66) → V → Fin 3 → Prop) : Set (Space n) :=
  { a | match a with
        | Sum.inl (i,v,c) => S i v c
        | Sum.inr _ => False }

end CTLN

open CTLN

theorem Bio.ctln_stable_support_growth.statement :
    ∀ θ ε δ : ℝ, 0 < θ → 0 < ε → ε < 1 → 0 < δ → δ / ε ≤ 23 / 10 →
    ∃ F : ∀ n : ℕ, Set (Set (Space n)),
      (∀ n, Nat.card (F n) = (3^22+3^6)^(n/66)) ∧
      (∀ n, 66 ≤ n → Fintype.card (Space n) = n ∧
        ∀ U ∈ F n, ∃ S, U = padded S ∧ Stable θ ε δ S) ∧
      (3:ℝ)^((1:ℝ)/3) < ((3:ℝ)^22+3^6)^((1:ℝ)/66) ∧
      ((3:ℝ)^22+3^6)^((1:ℝ)/66) ≤ Filter.liminf
        (fun n : ℕ => (Nat.card (F n):ℝ)^(1/(n:ℝ))) Filter.atTop := by sorry
