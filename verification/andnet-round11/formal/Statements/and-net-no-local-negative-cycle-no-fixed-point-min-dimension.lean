namespace Retained

abbrev State (V : Type) := V → Bool

abbrev Net (V : Type) := State V → State V

abbrev Signed (V : Type) := V → Bool → V → Bool → Prop

def put {V : Type} [DecidableEq V] (x : State V) (i : V) (a : Bool) : State V :=
  fun j => if j = i then a else x j

/-- Signed two-sheet graph. The edge is positive iff a = b.
The two tests evaluate exactly the endpoints of the i-edge through x. -/
def Arc {V : Type} [DecidableEq V] (f : Net V) (x : State V) : Signed V := fun i a j b =>
  f (put x i a) j = b ∧ f (put x i (!a)) j = !b

inductive Walk {V : Type} (E : Signed V) : Signed V where
  | step {i j : V} {a b : Bool} : E i a j b → Walk E i a j b
  | join {i j k : V} {a b c : Bool} :
      Walk E i a j b → Walk E j b k c → Walk E i a k c

/-- A negative closed walk contains a negative cycle by splitting at repeats. -/
def Local {V : Type} [DecidableEq V] (f : Net V) : Prop := ∀ x i a, ¬ Walk (Arc f x) i a i (!a)

def Fixed {V : Type} (f : Net V) : Prop := ∃ x, f x = x

/-- A row is a partial sign assignment, so a variable cannot appear with
both polarities in one row. Empty conjunctions are allowed. -/
abbrev Rows (V : Type) := V → V → Option Bool

def Realizes {V : Type} (L : Rows V) (f : Net V) : Prop :=
  ∀ x j, f x j = true ↔ ∀ k c, L j k = some c → x k = c

def Side {V : Type} (L : Rows V) (k : V) (c : Bool) : Prop :=
  ∃ j i d, i ≠ k ∧ L j i = some d ∧ L j k = some c

def Mixed {V : Type} (L : Rows V) (k : V) := Side L k true ∧ Side L k false

/-- The small-dimensional input from Tonello, Farcot and Chaouiya (2018).
This is an explicit hypothesis, never an axiom or a computed answer. -/
def SmallCases : Prop :=
  ∀ (U : Type) [DecidableEq U] (us : List U), us.length ≤ 5 → (∀ i, i ∈ us) →
    ∀ g : Net U, Local g → Fixed g

end Retained

namespace AndNetSinks

/-- One AND gate, including the empty conjunction. -/
def On {V : Type} (P N : V → V → Prop) (x : V → Prop) (j : V) : Prop :=
  (∀ i, P i j → x i) ∧ (∀ i, N i j → ¬ x i)

def Fixed {V : Type} (P N : V → V → Prop) (x : V → Prop) : Prop :=
  ∀ j, x j ↔ On P N x j

def Toggle {V : Type} (x : V → Prop) (i j : V) : Prop :=
  (j = i ∧ ¬ x j) ∨ (j ≠ i ∧ x j)

/-- The finite-difference test for a local arc. -/
def Active {V : Type} (P N : V → V → Prop) (x : V → Prop) (i j : V) : Prop :=
  ¬ (On P N x j ↔ On P N (Toggle x i) j)

/-- The Boolean index is true exactly for an odd number of negative arcs. -/
inductive Walk {V : Type} (P N : V → V → Prop) (x : V → Prop) :
    V → V → Bool → Prop where
  | nil (i : V) : Walk P N x i i false
  | pos {i j k : V} {d : Bool} : P i j → Active P N x i j →
      Walk P N x j k d → Walk P N x i k d
  | neg {i j k : V} {d : Bool} : N i j → Active P N x i j →
      Walk P N x j k d → Walk P N x i k (!d)

/-- Absence of local negative closed walks, equivalently absence of local
    negative cycles by splitting a walk at a repeated vertex. -/
def Clean {V : Type} (P N : V → V → Prop) : Prop :=
  ∀ (x : V → Prop) (i : V), ¬ Walk P N x i i true

def Disjoint {V : Type} (P N : V → V → Prop) : Prop :=
  ∀ (i j : V), P i j → ¬ N i j

/-- One local signed arc. True denotes an inhibitory arc. -/
def Edge {V : Type} (P N : V → V → Prop) (x : V → Prop)
    (i j : V) (s : Bool) : Prop :=
  Active P N x i j ∧ (if s then N i j else P i j)

/-- Record each traversed arc's source in order, excluding the last
    endpoint. For a closed walk, the trace is simple exactly when
    that list is duplicate-free. Sign parity uses Boolean inequality. -/
inductive Trace {V : Type} (P N : V → V → Prop) (x : V → Prop) :
    V → V → List V → Bool → Prop where
  | nil (i : V) : Trace P N x i i [] false
  | step {i j k : V} {s t : Bool} {l : List V} :
      Edge P N x i j s → Trace P N x j k l t → Trace P N x i k (i :: l) (s != t)

def NoSimpleNegativeCycle {V : Type} (P N : V → V → Prop) : Prop :=
  ∀ (x : V → Prop) (i : V) (l : List V), l.Nodup → ¬ Trace P N x i i l true

end AndNetSinks

/-- Two reductions and an explicit upper bound for minimum dimension.
First, project an AND counterexample to any set covering the mixed side inputs.
Second, if the five-bit theorem holds, every AND counterexample has size ≥ 9.
Third, a counterexample exists at size 12 unconditionally. This is an auxiliary contract. It does not assert the exact minimum. -/
theorem Bio.and_net_no_local_negative_cycle_no_fixed_point_min_dimension.statement :
    (∀ (V : Type) [DecidableEq V] (L : Retained.Rows V) (f : Retained.Net V),
      Retained.Realizes L f → Retained.Local f → ¬ Retained.Fixed f →
      ∀ (R : V → Prop), (∀ k, Retained.Mixed L k → R k) →
      ∀ vs : List V, (∀ i, i ∈ vs) →
        ∃ g : Retained.Net (Subtype R), Retained.Local g ∧ ¬ Retained.Fixed g) ∧
    (Retained.SmallCases → ∀ (n : Nat) (P N : Fin n → Fin n → Prop),
      AndNetSinks.Disjoint P N → AndNetSinks.NoSimpleNegativeCycle P N →
      (∀ x, ¬ AndNetSinks.Fixed P N x) → 9 ≤ n) ∧
    (∃ P N : Fin 12 → Fin 12 → Prop, AndNetSinks.Disjoint P N ∧
      AndNetSinks.NoSimpleNegativeCycle P N ∧ ∀ x, ¬ AndNetSinks.Fixed P N x) := by
  sorry
