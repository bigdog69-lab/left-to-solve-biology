import PositiveNine
import Trace
import Mathlib.Tactic.FunProp

/-!
# A counterexample to the monotonicity shortcut

The derivative of the quotient in (9) need not be positive on the
left interval. This file characterizes the failure in the exceptional
case and gives a six-molecule product that realizes it. It makes no
assertion of periodicity at the example's rates.
-/
namespace Chemical.SlopeTest
open Chemical.Positive Chemical.Trace QuadraticODE Filter Set
open scoped Topology
noncomputable section

private def weighted (c d x : ℝ) :=
  (1-c-d) * x^3 / (x-1)^2 + (2*c+d)*x - 2*c*d

private theorem identity {x : ℝ} (c d : ℝ) (hx : 0 < x) (hx' : x < 1) :
    x^3 * deriv (Q9 c d 0) x = weighted c d x := by
  have hn := sub_ne_zero.mpr hx'.ne
  unfold Q9 weighted
  rw [(diffRaw hx.ne' hx'.ne).deriv]
  field_simp
  ring

private theorem rising {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (ht : 0 < 1-c-d)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    weighted c d a < weighted c d b := by
  have hs : 0 < (b-1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hb.ne)
  have hs' : (b-1)^2 ≤ (a-1)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hb),sq_nonneg (b-a)]
  unfold weighted
  apply sub_lt_sub_right
  apply add_lt_add_of_le_of_lt
  · exact div_le_div₀ (by have := ha.trans hab; positivity) (by gcongr) hs hs'
  exact mul_lt_mul_of_pos_left hab (by positivity)

theorem badSlope_iff {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (ht : 0 < 1-c-d) :
    (∃ x : ℝ, c/(1+c) < x ∧ x < 1 ∧ deriv (Q9 c d 0) x < 0) ↔
    c*(2-c) < d*(1+c) := by
  let r := c/(1+c)
  have hp : 0 < 1+c := by positivity
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have h1 : r-1 ≠ 0 := sub_ne_zero.mpr hr'.ne
  have h0 : weighted c d r = c*(c*(2-c)-d*(1+c)) := by
    have hz : r-1 = -1/(1+c) := by unfold r; field_simp; ring
    unfold weighted
    rw [hz]
    unfold r
    field_simp
    ring
  constructor
  · rintro ⟨x,hx,hx',h⟩
    have ha := hr.trans hx
    have hneg := mul_neg_of_pos_of_neg (pow_pos ha 3) h
    rw [identity c d ha hx'] at hneg
    have H := (rising hc hd ht hr hx hx').trans hneg
    rw [h0] at H
    exact sub_neg.mp (neg_of_mul_neg_right H hc.le)
  intro h
  have hneg : weighted c d r < 0 := by
    rw [h0]
    exact mul_neg_of_pos_of_neg hc (sub_neg.mpr h)
  have hh : ContinuousAt (weighted c d) r := by
    unfold weighted
    fun_prop (disch := exact pow_ne_zero 2 h1)
  have hev : ∀ᶠ x in 𝓝[>] r, weighted c d x < 0 :=
    (hh.eventually (gt_mem_nhds hneg)).filter_mono nhdsWithin_le_nhds
  have hi : ∀ᶠ x in 𝓝[>] r, x ∈ Ioo r 1 := Ioo_mem_nhdsGT hr'
  obtain ⟨x,hx,hx'⟩ := (hi.and hev).exists
  have ha := hr.trans hx.1
  rw [← identity c d ha hx.2] at hx'
  exact ⟨x,hx.1,hx.2,neg_of_mul_neg_right hx' (pow_pos ha 3).le⟩

/-- With positive integer gains b and m and c = bm/(a-2), a negative
left slope forces the product of the 2X reaction to contain at least
six molecules. -/
theorem minimal {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (ht : 0 < 1-c-d)
    {a b m : ℕ} (hb : 0 < b) (hm : 0 < m)
    (he : c*((a:ℝ)-2) = (b:ℝ)*m)
    (bad : ∃ x : ℝ, c/(1+c) < x ∧ x < 1 ∧ deriv (Q9 c d 0) x < 0) :
    6 ≤ a+b := by
  have H := (badSlope_iff hc hd ht).mp bad
  have hm' : 1 ≤ (b:ℝ)*m := by exact_mod_cast Nat.mul_pos hb hm
  have h4 : (4:ℝ) < a := by
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith only [H,mul_pos ht (show 0 < 1+c by positivity),he,hm']
  have ht' : 4 < a := by exact_mod_cast h4
  omega

def exampleNetwork : List Reaction :=
  [⟨.xx, (5,1), 1/3, by norm_num⟩, ⟨.xy, (0,1), 2, by norm_num⟩,
   ⟨.y, (1,0), 1/2, by norm_num⟩]

theorem realization (z : Point) :
    flow exampleNetwork (z.1,(2/3)*z.2) =
    ((sys9 (1/3) (1/2) 0 z).1, (2/3)*(sys9 (1/3) (1/2) 0 z).2) := by
  ext <;> norm_num [exampleNetwork, flow, term, counts, sys9, affineY] <;> ring

theorem test :
    Nine (1/3) (1/2) 0 ∧ (1/3:ℝ)/(1+1/3) < 4/15 ∧ (4/15:ℝ) < 1 ∧
    deriv (Q9 (1/3) (1/2) 0) (4/15) = 75/242 - 75/64 ∧
    deriv (Q9 (1/3) (1/2) 0) (4/15) < 0 := by
  refine ⟨by constructor <;> norm_num, by norm_num, by norm_num, ?_⟩
  unfold Q9
  rw [(diffRaw (x := 4/15) (by norm_num) (by norm_num)).deriv]
  norm_num

#print axioms badSlope_iff
#print axioms minimal
#print axioms realization
#print axioms test
end
end Chemical.SlopeTest
