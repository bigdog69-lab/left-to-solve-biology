import Positive
import Mathlib.Tactic.FunProp

/-!
# All scalar hypotheses of the finite-strip Liénard criteria

`Tests` uses the actual quotient f/g at the points away from the
equilibrium where it is needed. We restrict to analytic f and g, which
ensures the continuity and local flow properties on every finite strip. At most one matching pair gives the two
alternatives of Zegeling, *Nests of limit cycles in quadratic systems*,
Theorem 3.1 (none) and Theorem 3.3(iv)(b) (one). In the latter case the
right derivative condition proved here holds on the entire right side.

This file proves the scalar tests on finite strips large enough to
contain any prescribed bounded subinterval of the natural strip.
The step from these tests to a bound on cycles is a dynamical theorem.
-/

namespace Chemical.Matching
open Set Filter
open scoped Topology

/-- The scalar tests on one finite strip. -/
def Tests (l u : ℝ) (F f g : ℝ → ℝ) : Prop :=
  l < 1 ∧ 1 < u ∧ F 1 = 0 ∧ F l ≤ F u ∧ ContinuousOn F (Icc l u) ∧
  (∀ x ∈ Ioo l u, HasDerivAt F (f x) x) ∧
  (∀ x ∈ Icc l u, AnalyticAt ℝ f x) ∧ (∀ x ∈ Icc l u, AnalyticAt ℝ g x) ∧ g 1 = 0 ∧
  (∀ x ∈ Ioo l u, x ≠ 1 → 0 < (x-1) * g x) ∧
  (∃ y ∈ Ioo l 1, f y = 0 ∧ ∀ x ∈ Ioo l u, x ≠ y → (x-y) * f x < 0) ∧
  (∀ ⦃a b c d : ℝ⦄, b < u → d < u → Pair l F (f/g) a b → Pair l F (f/g) c d →
    a = c ∧ b = d) ∧
  (∀ x ∈ Ioo 1 u, 0 < deriv (fun z => (f z / g z) * F z) x)

/-- For any desired lower and upper bounds, take a finite strip
containing them and satisfying the tests. -/
def Ready (r : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, ∀ l u : ℝ, r < l → 1 < u →
    ∃ L U : ℝ, r < L ∧ L < l ∧ u < U ∧ Tests L U F f g

namespace Well
variable {r scale : ℝ} {F f g q : ℝ → ℝ}
variable (w : Well r scale F f g q)
include w

private theorem scaleEq {x : ℝ} (hx : r < x) (hn : x ≠ 1) :
    q x = scale * (f x / g x) := by
  have hg : g x ≠ 0 := hn.lt_or_gt.elim (fun h => (w.left x hx h).ne)
    (fun h => (w.right x h).ne')
  rw [← mul_div_assoc, w.ratio x hx hn, mul_div_cancel_right₀ _ hg]

private theorem scalePair {L a b : ℝ} (hl : r < L) (p : Pair L F (f/g) a b) :
    Pair r F q a b := by
  obtain ⟨ha, ha', hb, hF, hh⟩ := p
  refine ⟨hl.trans ha, ha', hb, hF, ?_⟩
  rw [w.scaleEq (hl.trans ha) ha'.ne, w.scaleEq (w.domain.trans hb) hb.ne']
  exact congrArg (scale * ·) hh

private theorem scaleDerivative {x : ℝ} (hx : 1 < x)
    (h : 0 < deriv (fun z => q z * F z) x) :
    0 < deriv (fun z => (f z / g z) * F z) x := by
  have he : (fun z => q z * F z) =ᶠ[𝓝 x] (fun z => scale * (f z / g z * F z)) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    have hz' : 1 < z := hz
    rw [w.scaleEq (w.domain.trans hz') hz'.ne', mul_assoc]
  rw [he.deriv_eq, deriv_const_mul_field] at h
  exact pos_of_mul_pos_right h w.positive.le

theorem ready (hF : F 1 = 0)
    (hf : ∀ x, r < x → AnalyticAt ℝ f x) (hg : ∀ x, r < x → AnalyticAt ℝ g x)
    (hg₁ : g 1 = 0)
    (hleft : ∀ l m : ℝ, r < l → l ≤ 1 → ∃ x, r < x ∧ x < l ∧ F x < m)
    (criteria :
      (∀ ⦃a b p q' : ℝ⦄, Pair r F q a b → Pair r F q p q' → a = p ∧ b = q') ∧
      (∀ x : ℝ, 1 < x → 0 < deriv (fun z => q z * F z) x)) : Ready r f g := by
  refine ⟨F, ?_⟩
  intro l u hl hu
  let U := u+1
  obtain ⟨L, hrL, hLl, hLU⟩ := hleft (min l 1) (min (F U) 0)
    (lt_min hl w.domain) (min_le_right _ _)
  have hL := (lt_min_iff.mp hLl).2
  have hU : 1 < U := by unfold U; linarith
  refine ⟨L, U, hrL, (lt_min_iff.mp hLl).1, by unfold U; linarith,
    hL, hU, hF, (lt_min_iff.mp hLU).1.le, ?_, ?_, ?_, ?_, hg₁, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => (w.primitive z (hrL.trans_le hz.1)).hasDerivAt.continuousAt.continuousWithinAt
  · exact fun z hz => (w.primitive z (hrL.trans hz.1)).hasDerivAt
  · exact fun z hz => (hf z (hrL.trans_le hz.1))
  · exact fun z hz => (hg z (hrL.trans_le hz.1))
  · intro x hx hn
    rcases hn.lt_or_gt with hm|hp
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hm) (w.left x (hrL.trans hx.1) hm)
    exact mul_pos (sub_pos.mpr hp) (w.right x hp)
  · obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope F f hL
      (fun z hz => (w.primitive z (hrL.trans_le hz.1)).hasDerivAt.continuousAt.continuousWithinAt)
      (fun z hz => (w.primitive z (hrL.trans hz.1)).hasDerivAt)
    have hft : 0 < f t := by
      rw [ht', hF]
      exact div_pos (sub_pos.mpr (lt_min_iff.mp hLU).2) (sub_pos.mpr hL)
    obtain ⟨y,hy,he⟩ := intermediate_value_Ioo' ht.2.le (f := f)
      (fun z hz => (hf z ((hrL.trans ht.1).trans_le hz.1)).continuousAt.continuousWithinAt)
      (show (0:ℝ) ∈ Ioo (f 1) (f t) from ⟨w.trace,hft⟩)
    have hLy := ht.1.trans hy.1
    refine ⟨y,⟨hLy,hy.2⟩,he,?_⟩
    intro x hx hn
    have hmx := mem_Ioi.mpr (hrL.trans hx.1)
    have hmy := mem_Ioi.mpr (hrL.trans hLy)
    rcases hn.lt_or_gt with hm | hp
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr hm) (he.symm.trans_lt (w.falling hmx hmy hm))
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hp) ((w.falling hmy hmx hp).trans_eq he)
  · exact fun _ _ _ _ _ _ h k => criteria.1 (w.scalePair hrL h) (w.scalePair hrL k)
  · exact fun x hx => w.scaleDerivative hx.1 (criteria.2 x hx.1)

end Well
end Chemical.Matching

namespace Chemical.Positive
open Chemical.Matching

private theorem partBound {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    -a*(t-1) ≤ a := by linarith only [mul_nonneg ha ht.le]

theorem Nine.leftEnd {c d e : ℝ} (h : Nine c d e) (l m : ℝ) (hl : c/(1+c) < l) (hl' : l ≤ 1) :
    ∃ x, c/(1+c) < x ∧ x < l ∧ F9 c d e x < m := by
  have hc := h.hc
  have hp : 0 < 1+c := by positivity
  have hD := h.determinant
  have hA := (h.stripPos hl).2
  let k := (m*(1+c)^2-(1+e))/((1+c)*d+e)
  let a := min ((1+c)*l-c) (Real.exp k) / 2
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < min ((1+c)*l-c) (Real.exp k) := by unfold a at *; linarith only [ha]
  have hall : a < (1+c)*l-c := (lt_min_iff.mp ha').1
  have ha1 : a < 1 := by linarith only [hall,mul_le_mul_of_nonneg_left hl' hp.le]
  refine ⟨(a+c)/(1+c), (div_lt_div_iff_of_pos_right hp).mpr (by linarith),
    (div_lt_iff₀ hp).mpr (by linarith only [hall]), ?_⟩
  have hlog : Real.log a < k := (Real.log_lt_iff_lt_exp ha).mpr (lt_min_iff.mp ha').2
  have hlog' := (lt_div_iff₀ hD).mp hlog
  have he : 0 < 1+e := by
    linarith only [hD, mul_pos hp h.trace, sq_nonneg c]
  have hneg : c^2*(1-1/a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg _) (sub_nonpos.mpr ((one_le_div ha).mpr ha1.le))
  unfold F9
  dsimp only
  rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel_right]
  apply (div_lt_iff₀ (sq_pos_of_pos hp)).mpr
  linarith only [partBound he.le ha,hlog',hneg]

theorem Ten.leftEnd {c d e : ℝ} (h : Ten c d e) (l m : ℝ) (hl : 0 < l) (_hl' : l ≤ 1) :
    ∃ x, 0 < x ∧ x < l ∧ F10 c e x < m := by
  have hc := h.hc
  have he : 0 < 1-e := by linarith only [hc, h.trace]
  let K := |m*(1+c)| + (1-e) + c + 1
  have hk : 0 < K := by unfold K; positivity
  let a := min l (c/K) / 2
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < min l (c/K) := by unfold a at *; linarith only [ha]
  have hd := (lt_div_iff₀ hk).mp (lt_min_iff.mp ha').2
  have hk' : K < c/a := (lt_div_iff₀ ha).mpr (by linarith)
  refine ⟨a,ha,(lt_min_iff.mp ha').1,?_⟩
  apply (div_lt_iff₀ (show 0 < 1+c by positivity)).mpr
  have hh := partBound he.le ha
  rw [show e-1 = -(1-e) by ring, mul_sub c, mul_one, ← mul_div_assoc, mul_one]
  unfold K at hk'
  linarith only [hk',hh,neg_le_abs (m*(1+c))]

theorem Nine.ready {c d e : ℝ} (h : Nine c d e) :
    Ready (c/(1+c)) (f9 c d e) (g9 c d e) := by
  apply (h.well h.primitive).ready (by simp [F9]) _ _ _ h.leftEnd (test9 h)
  · intro x hx
    have hp := (h.stripPos hx).2
    have hc := h.hc
    unfold f9
    fun_prop (disch := positivity)
  · intro x hx
    have hp := (h.stripPos hx).2
    unfold g9 restoring
    fun_prop (disch := positivity)
  · simp [g9,restoring]

theorem Ten.ready {c d e : ℝ} (h : Ten c d e) :
    Ready 0 (f10 c e) (g10 c d e) := by
  apply (h.well (fun x hx => tenPrimitive _ _ _ h.hc hx)).ready (by simp [F10]) _ _ _
    h.leftEnd (test10 h)
  · intro x hx
    have hc := h.hc
    unfold f10
    fun_prop (disch := positivity)
  · intro x hx
    have hc := h.hc
    unfold g10
    fun_prop (disch := positivity)
  · simp [g10]

#print axioms Nine.ready
#print axioms Ten.ready
end Chemical.Positive
