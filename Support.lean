import Reduction
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real

/-!
A necessary condition in the plane of trough coordinate and log filter product.

This file proves the supporting-direction argument from its compactness and
local orbit hypotheses. A local chart may be chosen separately at each point.
There is no assumption of global injectivity, or of a nonzero gradient.
-/
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle
open Set Filter Topology

abbrev Plane := ℝ × ℝ

def linearForm (a b : ℝ) (x : Plane) := a*x.1 + b*x.2

def lineAt (x : Plane) (u v t : ℝ) : Plane := (x.1 + t*u, x.2 + t*v)

/-- S is the projection of cycles with multiplier at least one. F is a
local defining function, for example a fixed positive constant times
the gain derivative in the trough coordinate. At zero, the relation records which
first derivatives of F are realized by neutral cycles above x. -/
def ChartData (S : Set Plane) (neutral : Plane → ℝ → ℝ → Prop) : Prop :=
  ∀ x ∈ S, ∃ (F : Plane → ℝ) (g h : ℝ), F x ≤ 0 ∧
    (F x = 0 → neutral x g h) ∧
    ∀ u v : ℝ, HasDerivAt (fun t => F (lineAt x u v t)) (g*u+h*v) 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), F (lineAt x u v t) ≤ 0 → lineAt x u v t ∈ S

private theorem direction {S : Set Plane} {x : Plane} {a b u v g h : ℝ}
    {F : Plane → ℝ} (hx : IsMaxOn (linearForm a b) S x) (hn : F x ≤ 0)
    (hd : HasDerivAt (fun t => F (lineAt x u v t)) (g*u+h*v) 0)
    (hc : ∀ᶠ t in 𝓝[>] (0:ℝ), F (lineAt x u v t) ≤ 0 → lineAt x u v t ∈ S)
    (hu : 0 < a*u+b*v) : F x = 0 ∧ 0 ≤ g*u+h*v := by
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < F (lineAt x u v t) := by
    filter_upwards [hc, self_mem_nhdsWithin] with t hmem ht
    by_contra! hle
    have hmax := isMaxOn_iff.mp hx _ (hmem hle)
    change 0 < t at ht
    simp only [linearForm, lineAt] at hmax
    linarith only [hmax, mul_pos ht hu]
  have line0 : lineAt x u v 0 = x := by simp [lineAt]
  have lim : Tendsto (fun t => F (lineAt x u v t)) (𝓝[>] 0) (𝓝 (F (lineAt x u v 0))) :=
    hd.continuousAt.continuousWithinAt
  rw [line0] at lim
  refine ⟨le_antisymm hn (ge_of_tendsto lim (hp.mono fun _ hpos => hpos.le)), ?_⟩
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [hp, self_mem_nhdsWithin] with t hpos ht
  change 0 < t at ht
  simp only [zero_add, line0, smul_eq_mul]
  exact mul_nonneg (inv_pos.mpr ht).le (sub_nonneg.mpr (hn.trans hpos.le))

/-- Every prescribed outward ray is met, allowing its origin.
The support point in S is supplied as well. -/
theorem neutral_support {S : Set Plane} {neutral : Plane → ℝ → ℝ → Prop}
    (hc : IsCompact S) (hne : S.Nonempty) (data : ChartData S neutral)
    (a b : ℝ) (hab : 0 < a*a+b*b) :
    ∃ x ∈ S, IsMaxOn (linearForm a b) S x ∧
      ∃ r : ℝ, 0 ≤ r ∧ neutral x (r*a) (r*b) := by
  have cont : Continuous (linearForm a b) :=
    (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn hne cont.continuousOn
  obtain ⟨F, g, h, hn, hzero, lines⟩ := data x hx
  have test (u v : ℝ) (hu : 0 < a*u+b*v) : F x = 0 ∧ 0 ≤ g*u+h*v :=
    direction hmax hn (lines u v).1 (lines u v).2 hu
  obtain ⟨hz, hdot⟩ := test a b hab
  have allT (t : ℝ) : 0 ≤ g*a+h*b + t*(h*a-g*b) := by
    have pos : 0 < a*(a-t*b)+b*(b+t*a) := by linarith only [hab]
    linarith only [(test _ _ pos).2]
  have hcross : h*a-g*b = 0 := by
    by_contra hne'
    have bad := allT ((-1-(g*a+h*b))/(h*a-g*b))
    rw [div_mul_cancel₀ _ hne'] at bad
    linarith only [bad]
  let r := (g*a+h*b)/(a*a+b*b)
  have hga : r*a = g := by
    unfold r
    rw [div_mul_eq_mul_div, div_eq_iff hab.ne']
    linarith only [congrArg (fun x : ℝ => x*b) hcross]
  have hhb : r*b = h := by
    unfold r
    rw [div_mul_eq_mul_div, div_eq_iff hab.ne']
    linarith only [congrArg (fun x : ℝ => x*a) hcross]
  exact ⟨x, hx, hmax, r, div_nonneg hdot hab.le, by rw [hga, hhb]; exact hzero hz⟩

/-- Conditional route back to the exact project type. The dynamical
compactness, chart, failure and exclusion inputs are explicit hypotheses.
The statement's placeholder is never used as a proof. -/
theorem project_of_missing_ray {S : Set Plane} {neutral : Plane → ℝ → ℝ → Prop}
    (hc : IsCompact S) (data : ChartData S neutral)
    (failure : ∀ m r : ℝ, 1 < m → 0 < r → r < 1 → ¬Reduced m r → S.Nonempty)
    (a b : ℝ) (hab : 0 < a*a+b*b)
    (exclude : ∀ x ∈ S, ∀ r : ℝ, 0 ≤ r → ¬neutral x (r*a) (r*b)) :
    (type_of% @Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.statement) := by
  rw [project_iff_reduced]
  intro m r hm hr hr'
  by_contra hn
  obtain ⟨x, hx, _, k, hk, hntr⟩ :=
    neutral_support hc (failure m r hm hr hr' hn) data a b hab
  exact exclude x hx k hk hntr

#print axioms neutral_support
#print axioms project_of_missing_ray

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle
