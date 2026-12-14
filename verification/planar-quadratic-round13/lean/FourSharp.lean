import FourKinetic
import FourTransport
import FourBarrier
import ThreeResolved
import Sharp13

/-!
# Four reactions are necessary and sufficient for the maximum

The explicit rational construction uses unrestricted integer products.
It is independent of the smaller numerical example from the previous round.
-/
namespace Chemical.Four
open Three
noncomputable section

theorem rational_params : 0 < CC ∧ 0 < FF ∧ |TT| < 1/10 := by
  norm_num [CC,FF,TT,step,abs_lt]

def witnessNetwork : List Reaction :=
  reactions CC FF TT rational_params.1 rational_params.2.1 rational_params.2.2

theorem witness_length : witnessNetwork.length = 4 := rfl

theorem witness_rational : RationalRates witnessNetwork :=
  rational CC FF TT rational_params.1 rational_params.2.1 rational_params.2.2

theorem witness_three : (positiveCycles (flow witnessNetwork)).encard = 3 := by
  refine le_antisymm (upperTwo _) ?_
  have h := lower3
  rw [transport3] at h
  exact h.trans (realize CC FF TT rational_params.1 rational_params.2.1 rational_params.2.2)

/-- Minimum to reach at least N positive cycles, for N = 2 or 3. -/
theorem minimum (N : ℕ∞) (hN : 2 ≤ N) (hM : N ≤ 3) :
    IsLeast {n : ℕ | ∃ rs : List Reaction, rs.length = n ∧
      N ≤ (positiveCycles (flow rs)).encard} 4 ∧
    IsLeast {n : ℕ | ∃ rs : List Reaction, rs.length = n ∧ RationalRates rs ∧
      N ≤ (positiveCycles (flow rs)).encard} 4 :=
  ⟨fourSufficient witness_length hN (hM.trans witness_three.ge),
    fourSufficientRat witness_length witness_rational hN (hM.trans witness_three.ge)⟩

theorem minimum_for_maximum :
    IsLeast {n : ℕ | ∃ rs : List Reaction, rs.length = n ∧
      (positiveCycles (flow rs)).encard = 3} 4 :=
  ⟨⟨witnessNetwork,witness_length,witness_three⟩, by
    rintro _ ⟨rs,rfl,h⟩
    exact fourNecessary rs ((show (2 : ℕ∞) ≤ 3 by norm_num).trans h.ge)⟩

#print axioms Chemical.Four.witness_three
#print axioms Chemical.Four.minimum
#print axioms Chemical.Four.minimum_for_maximum
end
end Chemical.Four
