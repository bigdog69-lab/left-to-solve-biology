import ThreeMultiplier
import PositiveAttracting

/-!
# The sharp three-reaction theorem in the project model

There is at most one positive limit cycle. When it exists, the
nontrivial multiplier of any primitive positive periodic orbit lies in
(0,1). This uses the two-arc argument and requires no Liénard theorem
as a hypothesis. A matching four-channel example with at least N
cycles suffices for the corresponding exact minimum.
-/
namespace Chemical.Three
open FourCycles Set
noncomputable section

theorem unique_attracting {rs : List Reaction} (hl : rs.length ≤ 3)
    (ho : (positiveCycles (flow rs)).Nonempty) :
    (positiveCycles (flow rs)).encard ≤ 1 ∧ Attracting (network rs) := by
  obtain ⟨b,c,d,e,x,y,k,H⟩ := reduce hl ho
  rcases H with ⟨h,s,hm⟩|⟨h,s,hm⟩
  · rw [←f9_eval] at s
    have ha := Nine.attracting h
    exact ⟨hm.trans (h.unique ha),ordered_attracting (s.attracting ha)⟩
  · rw [←f10_eval] at s
    have ha := Ten.attracting h
    exact ⟨hm.trans (h.unique ha),ordered_attracting (s.attracting ha)⟩

theorem threeUpper (rs : List Reaction) (hl : rs.length ≤ 3) :
    (positiveCycles (flow rs)).encard ≤ 1 := by
  rcases eq_empty_or_nonempty (positiveCycles (flow rs)) with he|ho
  · simp [he]
  exact (unique_attracting hl ho).1

theorem threeMultiplier {rs : List Reaction} (hl : rs.length ≤ 3)
    (ho : (positiveCycles (flow rs)).Nonempty)
    {z : ℝ → Plane} {T : ℝ} (ht : 0 < T)
    (hz : ∀ t, HasDerivAt z (flow rs (z t)) t)
    (hp : Function.Periodic z T) (hpos : ∀ t, Pos (z t))
    (hno : ∀ t ∈ Ioo 0 T, z t ≠ z 0) :
    Real.exp (∫ t in 0..T, (network rs).trace (z t)) ∈ Ioo 0 1 := by
  rw [←network_eval] at hz
  exact (unique_attracting hl ho).2.multiplier ht hz hp hpos hno

theorem fourNecessary (rs : List Reaction)
    (h : 2 ≤ (positiveCycles (flow rs)).encard) : 4 ≤ rs.length := by
  by_contra! hn
  have : (2:ℕ∞) ≤ 1 := h.trans (threeUpper rs (by omega))
  norm_num at this

theorem fourSufficient {rs : List Reaction} (hn : rs.length = 4)
    {N : ℕ∞} (h2 : 2 ≤ N) (h : N ≤ (positiveCycles (flow rs)).encard) :
    IsLeast {n : ℕ | ∃ ts : List Reaction, ts.length = n ∧
      N ≤ (positiveCycles (flow ts)).encard} 4 := by
  refine ⟨⟨rs,hn,h⟩,?_⟩
  rintro _ ⟨ts,rfl,hr⟩
  exact fourNecessary ts (h2.trans hr)

theorem fourSufficientRat {rs : List Reaction} (hn : rs.length = 4)
    (hq : RationalRates rs) {N : ℕ∞} (h2 : 2 ≤ N)
    (h : N ≤ (positiveCycles (flow rs)).encard) :
    IsLeast {n : ℕ | ∃ ts : List Reaction, ts.length = n ∧ RationalRates ts ∧
      N ≤ (positiveCycles (flow ts)).encard} 4 := by
  refine ⟨⟨rs,hn,hq,h⟩,?_⟩
  rintro _ ⟨ts,rfl,_,hr⟩
  exact fourNecessary ts (h2.trans hr)

theorem minimumFourCompact (hc : Compact9Certificate)
    {N : ℕ∞} (h2 : 2 ≤ N) (h3 : N ≤ 3) :
    IsLeast {n : ℕ | ∃ rs : List Reaction, rs.length = n ∧ RationalRates rs ∧
      N ≤ (positiveCycles (flow rs)).encard} 4 ∧
    IsLeast {n : ℕ | ∃ rs : List Reaction, rs.length = n ∧
      N ≤ (positiveCycles (flow rs)).encard} 4 :=
  ⟨fourSufficientRat rfl compact9_rates h2 (h3.trans hc),
    fourSufficient (rs := compact9) rfl h2 (h3.trans hc)⟩

/-- The sharp upper bound is attained at positive rational rates. -/
theorem threeSharp :
    (∀ rs : List Reaction, rs.length ≤ 3 → (positiveCycles (flow rs)).encard ≤ 1) ∧
    ∃ rs : List Reaction, rs.length = 3 ∧ RationalRates rs ∧
      (positiveCycles (flow rs)).encard = 1 := by
  obtain ⟨rs,hl,hq,ho⟩ := minimumThree.1
  exact ⟨threeUpper,rs,hl,hq,le_antisymm (threeUpper rs hl.le) (one_le_encard_iff_nonempty.mpr ho)⟩

#print axioms Chemical.Three.threeSharp
#print axioms Chemical.Three.threeMultiplier
#print axioms Chemical.Three.fourNecessary
#print axioms Chemical.Three.minimumFourCompact
end
end Chemical.Three
