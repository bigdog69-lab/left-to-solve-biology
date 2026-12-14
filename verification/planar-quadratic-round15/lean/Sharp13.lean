import Distribution13
import WeakChart
import NoCenter

/-!
# The exact chemical Hilbert number for order two

The distribution conclusion is a theorem here. It is used together with
the single-nest bound and the rational network from Result.
-/
noncomputable section
namespace Chemical

theorem centers13 : CenterExclusion := by
  intro p hq hk hA hθ ha hb m hm hu
  exact FourCycles.Positive.noCenterMark p hq hk hA hθ ha hb hm hu

theorem charts13 : ChartExistence := by
  intro F a b ha hb hne hp
  exact weak_chart ha hb hne hp

/-- A third equilibrium anywhere in the plane suffices. -/
theorem third_equilibrium_distribution {F : FourCycles.Field} {a b z : FourCycles.Plane}
    (ha : a ∈ F.marks) (hb : b ∈ F.marks) (hab : a ≠ b)
    (hz : F.eval z = 0) (hza : z ≠ a) (hzb : z ≠ b) :
    (F.nest a).encard = 1 ∧ (F.nest b).encard = 1 :=
  extra_equilibrium centers13 charts13 ha hb hab hz hza hzb

/-- The distribution conclusion of Goel's Corollary B. -/
theorem goelB_unconditional : goelB := from_charts centers13 charts13

theorem upperTwo (rs : List Reaction) : (positiveCycles (flow rs)).encard ≤ 3 :=
  allOrderTwo goelB_unconditional rs

theorem optionA_impossible : ¬ ∃ rs : List Reaction, 4 ≤ (positiveCycles (flow rs)).encard := by
  rintro ⟨rs,h⟩
  have : (4 : ℕ∞) ≤ 3 := h.trans (upperTwo rs)
  norm_num at this

theorem quadraticChemicalHilbert :
    (∀ rs : List Reaction, (positiveCycles (flow rs)).encard ≤ 3) ∧
    ∃ rs : List Reaction, (∀ r ∈ rs, ∃ q : ℚ, (q : ℝ) = r.rate) ∧
      (positiveCycles (flow rs)).encard = 3 :=
  ⟨upperTwo, realize chartField, exactThree.1, exactThree.2.2⟩

def S2 : ℕ∞ := ⨆ rs : List Reaction, (positiveCycles (flow rs)).encard

theorem S2_eq_three : S2 = 3 :=
  le_antisymm (iSup_le upperTwo)
    (exactThree.2.2.ge.trans (le_iSup (fun rs => (positiveCycles (flow rs)).encard)
      (realize chartField)))

#print Chemical.goelB
#print axioms Chemical.third_equilibrium_distribution
#print axioms Chemical.goelB_unconditional
#print axioms Chemical.optionA_impossible
#print axioms Chemical.quadraticChemicalHilbert
#print axioms Chemical.S2_eq_three
end Chemical
end
