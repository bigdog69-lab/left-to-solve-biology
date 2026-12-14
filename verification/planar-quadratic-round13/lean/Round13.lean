import S2Bridge
import GoelA
import FourSharp
import FourDigits
import PositiveRational
import TraceRates
import TwoFoci
import SlopeTest

/-!
# Statement-level summary

The minimum is also stated in raw count coordinates, using only the
proposed public vocabulary. Neither result needs a dynamical hypothesis.
-/
namespace PlanarOrderTwo
open Chemical

theorem three_channel_bound (rs : List Channel) (hn : rs.length ≤ 3) :
    (positiveLimitCycles rs).encard ≤ 1 := by
  rw [← of_field (lift_field rs)]
  exact Three.threeUpper _ (by simpa using hn)

theorem sharp_count :
    (∀ rs : List Channel, (positiveLimitCycles rs).encard ≤ 3) ∧
    (∀ rs : List Channel, 2 ≤ (positiveLimitCycles rs).encard → 4 ≤ rs.length) ∧
    ∃ rs : List Channel, rs.length = 4 ∧
      (∀ r ∈ rs, ∃ q : ℚ, (q : ℝ) = r.rate) ∧ (positiveLimitCycles rs).encard = 3 := by
  refine ⟨solved.1, ?_, Four.witnessNetwork.map lower, ?_, ?_, ?_⟩
  · intro rs h
    rw [← of_field (lift_field rs)] at h
    simpa using Three.fourNecessary _ h
  · rw [List.length_map, Four.witness_length]
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact Four.witness_rational a ha
  · rw [← of_field (lower_field Four.witnessNetwork).symm, Four.witness_three]

#print axioms PlanarOrderTwo.solved
#print axioms PlanarOrderTwo.three_channel_bound
#print axioms PlanarOrderTwo.sharp_count
#print axioms Chemical.goelA
#print axioms Chemical.goelB_unconditional
#print axioms Chemical.S2_eq_three
#print axioms Chemical.optionA_impossible
#print axioms Chemical.Three.oscillates_iff
#print axioms Chemical.Three.displayed_no_orbit
#print axioms Chemical.Three.minimumThree
#print axioms Chemical.Three.minimumFourBounded
#print axioms Chemical.Three.threeSharp
#print axioms Chemical.Three.only_periodic
#print axioms Chemical.Three.rational_iff
#print axioms Chemical.Four.minimum
#print axioms Chemical.Four.witness_three
#print axioms Chemical.Four.product_sizes
end PlanarOrderTwo
