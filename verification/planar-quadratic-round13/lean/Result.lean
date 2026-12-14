import Solution
import Instances
import Attain
import Rationality
import Compact

/-!
Application of the registered quadratic bound.

`allOrderTwo`, `exactOnceAttained` and `sharp` require the external distribution
hypothesis. The example upper bounds are unconditional.
-/
namespace Chemical
open QuadraticODE

theorem allOrderTwo (goel : goelB) (rs : List Reaction) :
    (positiveCycles (flow rs)).encard ≤ 3 :=
  applyBounds Palomar.bound goel rs

theorem exactOnceAttained (goel : goelB) (rs : List Reaction)
    (three : 3 ≤ (positiveCycles (flow rs)).encard) :
    (positiveCycles (flow rs)).encard = 3 :=
  le_antisymm (allOrderTwo goel rs) three

theorem smallFourBound : (positiveCycles smallFour.eval).encard ≤ 3 :=
  smallFourUpper Palomar.bound

theorem fiveBound : (positiveCycles boundedFive.eval).encard ≤ 3 :=
  boundedFiveUpper Palomar.bound

theorem fourFamilyBound (l r k A B : ℝ) :
    (cycles (sparseFour l r k A B).eval).encard ≤ 3 :=
  QuadraticODE.corollary_1_2 _ (fourH l r k A B)

theorem sixFamilyBound (l r k A C w : ℝ) :
    (cycles (strictSix l r k A C w).eval).encard ≤ 3 :=
  QuadraticODE.corollary_1_2 _ (sixH l r k A C w)

/-- The four-reaction topology with products of size at most nine has
at most three cycles in the entire plane for every positive rate choice. -/
theorem compactBound (a b c d : ℝ) (A : 0 < a) (B : 0 < b) (C : 0 < c) (D : 0 < d) :
    (cycles (flow (compactRs a b c d A B C D))).encard ≤ 3 := by
  rw [compactFlow]
  exact QuadraticODE.corollary_1_2 _ (compactH a b c d)

/-- A concrete network attains exactly three cycles with rational rates.
The network is defined by the Shi chart. No extra distribution hypothesis. -/
theorem exactThree :
    (∀ r ∈ realize chartField, ∃ q : ℚ, (q : ℝ) = r.rate) ∧
    (∀ r ∈ realize chartField, r.dst.1 + r.dst.2 ≤ 3) ∧
    (positiveCycles (flow (realize chartField))).encard = 3 :=
  ⟨rationalRates, boundedProducts, exactChart Palomar.bound⟩

/-- Sharp chemical maximum, conditional only on Goel's distribution statement. -/
theorem sharp (goel : goelB) :
    (∀ rs, (positiveCycles (flow rs)).encard ≤ 3) ∧
    (∃ rs, (positiveCycles (flow rs)).encard = 3) :=
  ⟨allOrderTwo goel, realize chartField, exactThree.2.2⟩

#print Chemical.goelB
#print Chemical.positiveCycles
#print Chemical.allOrderTwo
#print axioms Chemical.allOrderTwo
#print axioms Chemical.exactOnceAttained
#print axioms Chemical.smallFourBound
#print axioms Chemical.fiveBound
#print axioms Chemical.fourFamilyBound
#print axioms Chemical.sixFamilyBound
#print Chemical.exactThree
#print Chemical.sharp
#print axioms Chemical.compactBound
#print axioms Chemical.reachesThree
#print axioms Chemical.exactThree
#print axioms Chemical.sharp
end Chemical
