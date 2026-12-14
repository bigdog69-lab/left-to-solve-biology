import ThreeCross
import PositiveUpper
import Coppel
import Compact

/-!
# What remains for the minimum reaction count

The first input is the finite-strip Liénard criterion (Zegeling).
The second input is a lower bound for the concrete four-channel network
in the accompanying interval certificate. Each input is stated separately.
-/

namespace Chemical.Three
open QuadraticODE Set
noncomputable section

/-- The only imported analytic assertion here is the finite-strip
criterion. The source reduction, normalization and tests are checked. -/
theorem upperOne (hz : Positive.FiniteZegeling)
    (rs : List Reaction) (hl : rs.length ≤ 3) :
    (positiveCycles (flow rs)).encard ≤ 1 := by
  rcases eq_empty_or_nonempty (positiveCycles (flow rs)) with he|ho
  · simp [he]
  obtain ⟨b,c,d,e,x,y,k,H⟩ := reduce hl ho
  rcases H with ⟨h,_,hm⟩|⟨h,_,hm⟩
  · have n : Positive.Nine c d e := ⟨h.hc,h.hd.le,h.trace,h.focus,h.arith⟩
    exact hm.trans (n.upper (Positive.fromFinite hz))
  · have t : Positive.Ten c d e := ⟨h.hc,h.trace,h.det⟩
    exact hm.trans (t.upper (Positive.fromFinite hz))

theorem needFour (hz : Positive.FiniteZegeling) (rs : List Reaction)
    (h : 2 ≤ (positiveCycles (flow rs)).encard) : 4 ≤ rs.length := by
  by_contra! hn
  have : (2:ℕ∞) ≤ 1 := h.trans (upperOne hz rs (by omega))
  norm_num at this

/-- Rational four-channel example with largest product of size nine.
The lower bound is the output of the separate return-map calculation. -/
def compact9 : List Reaction :=
  compactRs (2778/5047) 1 (258820/76657) (14306700/119924401)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def RationalRates (rs : List Reaction) := ∀ r ∈ rs, ∃ q : ℚ, (q : ℝ) = r.rate

theorem compact9_rates : RationalRates compact9 := by
  intro r hr
  simp only [compact9,compactRs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact ⟨2778/5047,by norm_num⟩
  · exact ⟨1,by norm_num⟩
  · exact ⟨258820/76657,by norm_num⟩
  · exact ⟨14306700/119924401,by norm_num⟩

def Compact9Certificate : Prop := 3 ≤ (positiveCycles (flow compact9)).encard

/-- The minimal channel count for at least two or at least three
isolated positive cycles, even with rates restricted to rationals. -/
theorem minimumFour (hz : Positive.FiniteZegeling) (hc : Compact9Certificate)
    {N : ℕ∞} (h2 : 2 ≤ N) (h3 : N ≤ 3) :
    IsLeast {n : ℕ | ∃ rs : List Reaction, rs.length = n ∧ RationalRates rs ∧
      N ≤ (positiveCycles (flow rs)).encard} 4 := by
  refine ⟨⟨compact9,rfl,compact9_rates,h3.trans hc⟩,?_⟩
  rintro _ ⟨rs,rfl,_,hr⟩
  exact needFour hz rs (h2.trans hr)

theorem minimumFourReal (hz : Positive.FiniteZegeling) (hc : Compact9Certificate)
    {N : ℕ∞} (h2 : 2 ≤ N) (h3 : N ≤ 3) :
    IsLeast {n : ℕ | ∃ rs : List Reaction, rs.length = n ∧
      N ≤ (positiveCycles (flow rs)).encard} 4 := by
  refine ⟨⟨compact9,rfl,h3.trans hc⟩,?_⟩
  rintro _ ⟨rs,rfl,hr⟩
  exact needFour hz rs (h2.trans hr)

#print axioms Chemical.Three.upperOne
#print axioms Chemical.Three.minimumFour
#print axioms Chemical.Three.minimumFourReal
end
end Chemical.Three
