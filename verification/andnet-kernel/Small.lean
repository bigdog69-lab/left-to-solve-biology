import Csym
import Cmin2

namespace Five
/-- Every Boolean map with at most five coordinates and no local negative
cycle has a fixed point. The two proof branches exhaust the cases in which
a state has a unique active coordinate, or every state has at least two. -/
theorem small5 : Retained.SmallCases :=
  finish (n := 5) (by decide) sym.impossible min2.impossible
end Five
