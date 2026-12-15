import Review
import Twelve

/-- An AND-net with no fixed point and no local negative cycle exists
in dimension twelve, and every such AND-net has dimension at least twelve. -/
theorem Bio.AndNet.exact_minimum : Bio.AndNet.Minimum 12 :=
  Bio.AndNet.translate_exact Eleven.minimum_twelve

theorem Bio.and_net_no_local_negative_cycle_no_fixed_point_min_dimension.proof :
    Bio.AndNet.Minimum 12 := Bio.AndNet.exact_minimum

#print axioms Bio.AndNet.exact_minimum
#print axioms Bio.and_net_no_local_negative_cycle_no_fixed_point_min_dimension.proof
