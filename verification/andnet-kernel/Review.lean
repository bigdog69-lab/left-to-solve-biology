import Catalogue
import ElevenBound

/-- The lower bound in the direct finite-difference formulation, with
no finite verification left as an assumption of this interval result. -/
theorem Bio.AndNet.current_bound : Bio.AndNet.ExampleIn 12 ∧
    ∀ n, Bio.AndNet.ExampleIn n → 11 ≤ n := Bio.AndNet.translate Eleven.bracket11
#print axioms Bio.AndNet.current_bound
