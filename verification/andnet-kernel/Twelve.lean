import Last
import ElevenFiveAll

namespace Eleven

/-- Exact minimum in the catalogue formulation. The last remaining
eleven-vertex case is excluded by the five-sink refutation. -/
theorem minimum_twelve : MinimumTwelve := by
  apply of_last
  intro V inst P N d clean bad mi vs allV len e lab A G D s
  exact (lifts115 d clean bad mi vs allV e lab).elim ElevenFiveSAT.impossible

end Eleven
#print axioms Eleven.minimum_twelve
