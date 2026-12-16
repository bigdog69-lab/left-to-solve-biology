# A large-parameter theorem for Nicholson’s equation

The theorem `Nicholson.Tail.Wide.original` gives convergence to $\log q$ for $c=\log q-1\ge1000$ and $0<c\tau\le1.53$. In the same namespace `strip` also proves strict gap placement for $1.501\le c\tau\le1.53$. The theorems `first_box`, `finite`, `evidence` and `infinite` give an explicit rational box, every finite prefix, the numeric claim and an infinite-area set respectively. All are unconditional in the stated parameters.

The source uses Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From a checkout with that Mathlib available, run

```sh
sed -n '/^```lean$/,/^```$/p' notes/nicholson-blowflies-smith-conjecture/bigdog69-lab-1.md | sed '1d;$d' > /tmp/NicholsonLarge.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false /tmp/NicholsonLarge.lean
```

The companion evidence README gives the reduction, independent interval computation, area convention and credit for the strategy drawn from [PR 666](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/666).

```lean
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Ultrafilter
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Choose
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic


/- Core.lean -/
section
/- The scalar equation on positive trajectories. All times and parameters are real. -/
open Real Set Filter Topology
noncomputable section
namespace Nicholson

def birth (K z : ℝ) : ℝ := z * exp (K - z)

def Equation (K τ : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → HasDerivAt x (-x t + birth K (x (t - τ))) t

def Entire (K τ : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (-x t + birth K (x (t - τ))) t

def Positive (x : ℝ → ℝ) : Prop := ∀ t : ℝ, 0 < t → 0 < x t

theorem birth_deriv (K z : ℝ) :
    HasDerivAt (birth K) ((1-z) * exp (K-z)) z := by
  unfold birth
  convert (hasDerivAt_id' z).mul (((hasDerivAt_id' z).const_sub K).exp) using 1
  all_goals first | rfl | ring

theorem birth_cont (K : ℝ) : Continuous (birth K) :=
  continuous_iff_continuousAt.mpr fun z => (birth_deriv K z).continuousAt

theorem birth_cap (K z : ℝ) : birth K z ≤ exp (K-1) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (z-1)) (exp_pos (K-z)).le
  rw [← Real.exp_add, show z - 1 + (K-z) = K-1 by ring, sub_add_cancel] at h
  exact h

theorem birth_fixed (K : ℝ) : birth K K = K := by simp [birth]

theorem birth_grow {K z : ℝ} (hp : 0 < z) (hlt : z < K) : z < birth K z := by
  unfold birth
  exact lt_mul_of_one_lt_right hp (Real.one_lt_exp_iff.mpr (sub_pos.mpr hlt))

theorem birth_shrink {K z : ℝ} (hp : 0 < z) (hlt : K < z) : birth K z < z := by
  unfold birth
  exact mul_lt_of_lt_one_right hp (Real.exp_lt_one_iff.mpr (sub_neg.mpr hlt))

theorem birth_anti (K : ℝ) : AntitoneOn (birth K) (Ici 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (birth_cont K).continuousOn
    (fun z _ => (birth_deriv K z).differentiableAt.differentiableWithinAt)
  intro z hz
  rw [(birth_deriv K z).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (interior_subset hz)) (exp_pos _).le

theorem birth_slope (K : ℝ) : Monotone (fun z => birth K z + exp (K-2)*z) := by
  apply monotone_of_hasDerivAt_nonneg (f' := fun z => (1-z)*exp (K-z) + exp (K-2)*1)
  · exact fun z => (birth_deriv K z).add ((hasDerivAt_id' z).const_mul _)
  intro z
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (z-2)) (exp_pos (K-z)).le
  rw [← Real.exp_add, show z-2+(K-z)=K-2 by ring] at h
  change (0 : ℝ) ≤ (1-z)*exp (K-z) + exp (K-2)*1
  linarith

/-- Integrating-factor comparison on an interval. -/
theorem force_lower {x : ℝ → ℝ} {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt x (-x t + f t) t)
    (hl : ∀ t ∈ Icc a b, B ≤ f t) :
    exp (a-b) * (x a-B) ≤ x b-B := by
  have he : ∀ t ∈ Icc a b, HasDerivAt (fun v => exp (v-b)*(x v-B))
      (exp (t-b)*(f t-B)) t := by
    intro t ht
    convert (((hasDerivAt_id' t).sub_const b).exp).mul ((hd t ht).sub_const B) using 1
    all_goals first | rfl | ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (f := fun v => exp (v-b)*(x v-B)) (f' := fun t => exp (t-b)*(f t-B))
    (fun t ht => (he t ht).continuousAt.continuousWithinAt)
    (fun t ht => (he t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hl t (interior_subset ht))))
  simpa using hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem force_upper {x : ℝ → ℝ} {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt x (-x t + f t) t)
    (hu : ∀ t ∈ Icc a b, f t ≤ B) :
    x b-B ≤ exp (a-b) * (x a-B) := by
  have hn : ∀ t ∈ Icc a b, HasDerivAt (fun v => -x v) (- -x t + -f t) t := by
    intro t ht
    convert (hd t ht).neg using 1
    all_goals first | rfl | ring
  have h := force_lower (f := fun t => -f t) (B := -B) hab hn (fun t ht => neg_le_neg (hu t ht))
  linarith

/-- At a minimum that need not be interior, use the derivative from the left. -/
theorem min_left_deriv {x : ℝ → ℝ} {a t s d : ℝ} (has : a < s) (hst : s ≤ t)
    (hm : IsMinOn x (Icc a t) s) (hd : HasDerivAt x d s) : d ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds has)] with y hy hay
  have hy' : y < s := hy
  have hxy : x s ≤ x y := hm (show y ∈ Icc a t from ⟨le_of_lt hay, hy'.le.trans hst⟩)
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (sub_nonpos.mpr hy'.le)

variable {K τ : ℝ} {x : ℝ → ℝ}

/-- A positive trajectory stays a uniform distance above zero on the tail. -/
theorem persistence (hK : 0 < K) (ht : 0 < τ) (hx : Positive x) (hd : Equation K τ x) :
    ∃ a b : ℝ, 0 < a ∧ ∀ᶠ t in atTop, x t ∈ Icc a b := by
  let s := 1 + τ
  have hs : 0 < s := by unfold s; linarith
  have con : ∀ t : ℝ, ContinuousOn x (Icc s t) := by
    intro t u hu
    exact (hd u (hs.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨v,hv,hvm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show s ≤ s+τ by linarith)) (con (s+τ))
  let a := min (x v) (exp (-τ)*K)
  have ha : 0 < a := lt_min (hx _ (hs.trans_le hv.1)) (mul_pos (exp_pos _) hK)
  refine ⟨a, max (x s) (exp (K-1)), ha, ?_⟩
  filter_upwards [eventually_ge_atTop s] with t ht'
  have hd' : ∀ u ∈ Icc s t, HasDerivAt x (-x u + birth K (x (u-τ))) u :=
    fun u hu => hd _ (hs.trans_le hu.1)
  constructor
  · obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht') (con t)
    apply le_trans _ (hm (right_mem_Icc.mpr ht'))
    by_contra! hlt
    have hl : s + τ < u := by
      by_contra! hle
      exact hlt.not_ge (le_trans (min_le_left _ _) (hvm (show u ∈ Icc s (s+τ) from ⟨hu.1,hle⟩)))
    have h0 : s ≤ u - τ := by linarith
    have h1 : u - τ ≤ u := by linarith
    have h2 : x u ≤ x (u-τ) := hm (show u-τ ∈ Icc s t from ⟨h0,h1.trans hu.2⟩)
    have hp := hx (u-τ) (hs.trans_le h0)
    have he := force_lower (x := x) (f := fun z => birth K (x (z-τ))) (B := 0) h1
      (fun z hz => hd' z ⟨h0.trans hz.1,hz.2.trans hu.2⟩) (by
        intro z hz
        have hz' := h0.trans hz.1
        exact mul_nonneg (hx _ (by unfold s at hz'; linarith)).le (exp_pos _).le)
    rw [sub_zero,sub_zero,show u-τ-u = -τ by ring] at he
    have hz : x (u-τ) < K := lt_of_mul_lt_mul_left
      (he.trans_lt (hlt.trans_le (min_le_right _ _))) (exp_pos _).le
    have hd0 := min_left_deriv (show s < u by linarith) hu.2 hm (hd' u hu)
    linarith [birth_grow hp hz]
  · have hh := force_upper (f := fun z => birth K (x (z-τ))) ht' hd'
      (fun _ _ => birth_cap K _)
    have he : exp (s-t) ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht')
    rcases le_total (x s) (exp (K-1)) with h|h
    · apply le_trans _ (le_max_right _ _)
      linarith [mul_nonpos_of_nonneg_of_nonpos (exp_pos (s-t)).le (sub_nonpos.mpr h)]
    · apply le_trans _ (le_max_left _ _)
      linarith [mul_le_of_le_one_left (sub_nonneg.mpr h) he]

end Nicholson
end

end

/- Compact.lean -/
section
/-!
For a scalar delay equation, take a limit of translates at any prescribed
cluster value. All fixed offsets use the same ultrafilter on late times.
The mean value theorem gives equicontinuity on the tail. This gives joint
convergence in offset and base time, including for the derivative, so the
entire limit solves the original equation pointwise.
-/

open Filter Set Topology
namespace Nicholson

variable {x f : ℝ → ℝ} {τ K a b : ℝ}

/-- An eventual bound on a trajectory gives an eventual Lipschitz estimate. -/
theorem dde_tail_lipschitz
    (hf : Continuous f)
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt x (-x t + f (x (t - τ))) t)
    (hbd : ∀ᶠ t in atTop, x t ∈ Icc a b) :
    ∃ T C : ℝ, ∀ s ≥ T, ∀ t ≥ T, dist (x s) (x t) ≤ C * dist s t := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  have hs : Tendsto (fun t : ℝ => t - τ) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      (tendsto_atTop_add_const_right (atTop : Filter ℝ) (-τ) tendsto_id)
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℝ)).and (hbd.and (hs.eventually hbd)))
  refine ⟨T, A + B, ?_⟩
  intro s hs' t ht
  rw [dist_eq_norm, dist_eq_norm]
  apply (convex_Ici T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun u => -x u + f (x (u - τ))) _ _ ht hs'
  · exact fun u hu => (hd u (hT u hu).1).hasDerivWithinAt
  · intro u hu
    apply (norm_add_le _ _).trans
    rw [norm_neg]
    exact add_le_add (hA _ (hT u hu).2.1) (hB _ (hT u hu).2.2)

/-- A common limiting filter for an orbit and all its translates. -/
theorem dde_translate_limit (hbd : ∀ᶠ t in atTop, x t ∈ Icc a b)
    (U : Ultrafilter ℝ) (hU : (U : Filter ℝ) ≤ atTop) :
    ∃ y : ℝ → ℝ, ∀ s, y s ∈ Icc a b ∧
      Tendsto (fun t => x (t + s)) (U : Filter ℝ) (𝓝 (y s)) := by
  have hp (s : ℝ) : ∃ z ∈ Icc a b, Tendsto (fun t => x (t+s)) (U : Filter ℝ) (𝓝 z) := by
    have ht : Tendsto (fun t : ℝ => t + s) (U : Filter ℝ) atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.mono_left hU)
    exact isCompact_Icc.ultrafilter_le_nhds' (U.map (fun t => x (t+s))) (ht.eventually hbd)
  choose y hy using hp
  exact ⟨y, hy⟩

/-- The equicontinuity estimate upgrades fixed-offset convergence to joint convergence. -/
theorem dde_translate_joint {l : Filter ℝ} {y : ℝ → ℝ} {C T : ℝ}
    (hL : ∀ s ≥ T, ∀ t ≥ T, dist (x s) (x t) ≤ C * dist s t)
    (hTop : l ≤ atTop)
    (hy : ∀ s, Tendsto (fun t => x (t + s)) l (𝓝 (y s)))
    {ι : Type*} {p : Filter ι} {u v : ι → ℝ} {s : ℝ}
    (hu : Tendsto u p l) (hv : Tendsto v p (𝓝 s)) :
    Tendsto (fun i => x (u i + v i)) p (𝓝 (y s)) := by
  have hu' := hu.mono_right hTop
  have hne : ∀ᶠ i in p, T ≤ u i + v i ∧ T ≤ u i + s := by
    filter_upwards [hu'.eventually (eventually_ge_atTop (T - s + 1)),
      hv.eventually (lt_mem_nhds (show s - 1 < s by linarith))] with i hui hvi
    exact ⟨by linarith, by linarith⟩
  have hd : Tendsto (fun i => dist (x (u i + v i)) (x (u i + s))) p (𝓝 0) := by
    have hv' : Tendsto (fun i => C * dist (v i) s) p (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.1 hv).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv'
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hne] with i hi
    simpa only [dist_add_left] using hL _ hi.1 _ hi.2
  exact (tendsto_iff_of_dist hd).2 ((hy s).comp hu)

/-- Translated limits still satisfy the delay equation at every real time. -/
theorem dde_translate_deriv {l : Filter ℝ} [NeBot l] {y : ℝ → ℝ} {C T : ℝ}
    (hf : Continuous f)
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt x (-x t + f (x (t - τ))) t)
    (hL : ∀ s ≥ T, ∀ t ≥ T, dist (x s) (x t) ≤ C * dist s t)
    (hTop : l ≤ atTop)
    (hy : ∀ s, Tendsto (fun t => x (t + s)) l (𝓝 (y s))) :
    ∀ s, HasDerivAt y (-y s + f (y (s - τ))) s := by
  have ly (u v : ℝ) : dist (y u) (y v) ≤ C * dist u v := by
    apply le_of_tendsto ((hy u).dist (hy v))
    filter_upwards [(eventually_ge_atTop (T - u)).filter_mono hTop,
      (eventually_ge_atTop (T - v)).filter_mono hTop] with i hi hj
    simpa only [dist_add_left] using hL (i+u) (by linarith) (i+v) (by linarith)
  have cy : Continuous y := by
    rw [continuous_iff_continuousAt]
    intro s
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h : Tendsto (fun z => C * dist z s) (𝓝 s) (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.1 (tendsto_id (x := 𝓝 s))).const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => dist_nonneg) (fun v => ly v s)
  intro s
  let F : ℝ → ℝ → ℝ := fun t u => x (t + u)
  let F' : ℝ → ℝ → ℝ := fun t u => -x (t + u) + f (x (t + (u - τ)))
  let g' : ℝ → ℝ := fun u => -y u + f (y (u - τ))
  apply hasDerivAt_of_tendstoUniformlyOnFilter (f := F) (f' := F') (g' := g') (l := l)
  · have tf : Tendsto (@Prod.fst ℝ ℝ) (l ×ˢ 𝓝 s) l := tendsto_fst
    have ts : Tendsto (@Prod.snd ℝ ℝ) (l ×ˢ 𝓝 s) (𝓝 s) := tendsto_snd
    have h0 := dde_translate_joint hL hTop hy tf ts
    have hτ := dde_translate_joint hL hTop hy tf (ts.sub_const τ)
    have hF : Tendsto (fun p : ℝ × ℝ => F' p.1 p.2) (l ×ˢ 𝓝 s) (𝓝 (g' s)) :=
      h0.neg.add ((hf.tendsto _).comp hτ)
    have cg : Continuous g' := cy.neg.add (hf.comp (cy.comp (continuous_id.sub continuous_const)))
    rw [tendstoUniformlyOnFilter_iff_tendsto]
    exact (((cg.tendsto s).comp ts).prodMk_nhds hF).mono_right (nhds_le_uniformity _)
  · have tf : Tendsto (@Prod.fst ℝ ℝ) (l ×ˢ 𝓝 s) atTop := tendsto_fst.mono_right hTop
    have ts : Tendsto (@Prod.snd ℝ ℝ) (l ×ˢ 𝓝 s) (𝓝 s) := tendsto_snd
    filter_upwards [tf.eventually (eventually_ge_atTop (1 - s)),
      ts.eventually (lt_mem_nhds (show s - 1 < s by linarith))] with p hp hq
    have h := (hd (p.1 + p.2) (by linarith)).comp_const_add p.1 p.2
    simpa only [F, F', mul_one, ← add_sub_assoc, Function.comp_def] using h
  · exact Eventually.of_forall hy

/-- Every cluster value is the current value on a complete bounded trajectory.
    Every point on that trajectory is also a cluster value. -/
theorem exists_entire_of_cluster {z : ℝ}
    (hf : Continuous f)
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt x (-x t + f (x (t - τ))) t)
    (hbd : ∀ᶠ t in atTop, x t ∈ Icc a b) (hz : MapClusterPt z atTop x) :
    ∃ y : ℝ → ℝ, y 0 = z ∧ (∀ t, MapClusterPt (y t) atTop x) ∧
      (∀ t, HasDerivAt y (-y t + f (y (t - τ))) t) := by
  obtain ⟨U, hu, hU⟩ := mapClusterPt_iff_ultrafilter.1 hz
  obtain ⟨T, C, hL⟩ := dde_tail_lipschitz hf hd hbd
  obtain ⟨y,hy⟩ := dde_translate_limit hbd U hu
  refine ⟨y, tendsto_nhds_unique ?_ hU, ?_, dde_translate_deriv hf hd hL hu (fun s => (hy s).2)⟩
  · simpa only [add_zero] using (hy 0).2
  · intro t
    have ht : Tendsto (fun q : ℝ => q + t) (U : Filter ℝ) atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.mono_left hu)
    exact MapClusterPt.of_comp ht (hy t).2.mapClusterPt

theorem exists_cluster_ne
    (hbd : ∀ᶠ t in atTop, x t ∈ Icc a b) (hn : ¬ Tendsto x atTop (𝓝 K)) :
    ∃ z, MapClusterPt z atTop x ∧ z ≠ K := by
  by_contra h
  apply hn
  exact isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hbd fun z _ hz =>
    Classical.byContradiction fun hne => h ⟨z, hz, hne⟩

theorem dde_cluster_compact
    (hbd : ∀ᶠ t in atTop, x t ∈ Icc a b) :
    IsCompact {z | MapClusterPt z atTop x} ∧ {z | MapClusterPt z atTop x}.Nonempty := by
  have hsub : {z | MapClusterPt z atTop x} ⊆ Icc a b :=
    fun _ hz => isClosed_Icc.mem_of_mapClusterPt hz hbd
  obtain ⟨z, _, hz⟩ := (isCompact_Icc (a := a) (b := b)).exists_mapClusterPt
    (f := atTop) (u := x) (le_principal_iff.2 hbd)
  exact ⟨isCompact_Icc.of_isClosed_subset isClosed_setOfPred_clusterPt hsub, z, hz⟩

theorem exists_dde_cluster_extrema (hbd : ∀ᶠ t in atTop, x t ∈ Icc a b) :
    ∃ m M, a ≤ m ∧ M ≤ b ∧ MapClusterPt m atTop x ∧ MapClusterPt M atTop x ∧
      ∀ z, MapClusterPt z atTop x → z ∈ Icc m M := by
  obtain ⟨hc, hn⟩ := dde_cluster_compact hbd
  obtain ⟨m, hm, hl⟩ := hc.exists_isMinOn hn continuous_id.continuousOn
  obtain ⟨M, hM, hu⟩ := hc.exists_isMaxOn hn continuous_id.continuousOn
  exact ⟨m, M, (isClosed_Icc.mem_of_mapClusterPt hm hbd).1,
    (isClosed_Icc.mem_of_mapClusterPt hM hbd).2, hm, hM, fun _ hz => ⟨hl hz, hu hz⟩⟩

/-- A nonconverging orbit has a bounded entire limit on which the distance
    to the candidate equilibrium attains its largest cluster value at zero. -/
theorem exists_entire_abs_max
    (hf : Continuous f)
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt x (-x t + f (x (t - τ))) t)
    (hbd : ∀ᶠ t in atTop, x t ∈ Icc a b) (hn : ¬ Tendsto x atTop (𝓝 K)) :
    ∃ y : ℝ → ℝ, y 0 ≠ K ∧ (∀ t, y t ∈ Icc a b) ∧
      (∀ t, HasDerivAt y (-y t + f (y (t - τ))) t) ∧ (∀ t, |y t - K| ≤ |y 0 - K|) := by
  obtain ⟨hc, hne⟩ := dde_cluster_compact hbd
  obtain ⟨v,hv,hvK⟩ := exists_cluster_ne hbd hn
  obtain ⟨z, hz, hm⟩ := hc.exists_isMaxOn hne
    (show Continuous (fun u : ℝ => |u - K|) from (continuous_id.sub continuous_const).abs).continuousOn
  obtain ⟨y, h0, hy, hy'⟩ := exists_entire_of_cluster hf hd hbd hz
  refine ⟨y, ?_, fun t => isClosed_Icc.mem_of_mapClusterPt (hy t) hbd, hy', ?_⟩
  · rw [h0]
    exact sub_ne_zero.1 (abs_pos.1 (lt_of_lt_of_le (abs_pos.2 (sub_ne_zero.2 hvK)) (hm hv)))
  · intro t
    rw [h0]
    exact hm (hy t)

theorem exists_entire_of_not_tendsto
    (hf : Continuous f)
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt x (-x t + f (x (t - τ))) t)
    (hbd : ∀ᶠ t in atTop, x t ∈ Icc a b) (hn : ¬ Tendsto x atTop (𝓝 K)) :
    ∃ y : ℝ → ℝ, y 0 ≠ K ∧ (∀ t, y t ∈ Icc a b) ∧
      (∀ t, HasDerivAt y (-y t + f (y (t - τ))) t) := by
  obtain ⟨y, h0, hy, hy', _⟩ := exists_entire_abs_max hf hd hbd hn
  exact ⟨y, h0, hy, hy'⟩

end Nicholson

end

/- Extrema.lean -/
section
open Real Set Filter Topology
noncomputable section
namespace Nicholson
variable {K τ : ℝ} {x : ℝ → ℝ}

/-- Two entire limiting trajectories, possibly different, realizing the limiting extremes. -/
structure Extremes (K τ m M : ℝ) (l u : ℝ → ℝ) : Prop where
  pos : 0 < m
  lo : m < K
  hi : K < M
  lm : l 0 = m
  uM : u 0 = M
  lb : ∀ t, l t ∈ Icc m M
  ub : ∀ t, u t ∈ Icc m M
  ld : Entire K τ l
  ud : Entire K τ u
  lstat : birth K (l (-τ)) = m
  ustat : birth K (u (-τ)) = M
  lprev : K < l (-τ)
  uprev : u (-τ) < K
  cap : M ≤ exp (K-1)

theorem extremes_of_not_convergent (hK : 0 < K) (ht : 0 < τ)
    (hx : Positive x) (hd : Equation K τ x) (hn : ¬ Tendsto x atTop (𝓝 K)) :
    ∃ m M l u, Extremes K τ m M l u := by
  obtain ⟨a,b,ha,hbd⟩ := persistence hK ht hx hd
  obtain ⟨m,M,ham,_,hmc,hMc,hlu⟩ := exists_dde_cluster_extrema hbd
  obtain ⟨l,hl,hcl,hld⟩ := exists_entire_of_cluster (birth_cont K) hd hbd hmc
  obtain ⟨u,hu,hcu,hud⟩ := exists_entire_of_cluster (birth_cont K) hd hbd hMc
  have hlb := fun t => hlu _ (hcl t)
  have hub := fun t => hlu _ (hcu t)
  have hm : 0 < m := ha.trans_le ham
  have hmin : IsLocalMin l 0 := Eventually.of_forall fun t => hl.trans_le (hlb t).1
  have hmax : IsLocalMax u 0 := Eventually.of_forall fun t => (hub t).2.trans_eq hu.symm
  have hs := hmin.hasDerivAt_eq_zero (hld 0)
  have hr := hmax.hasDerivAt_eq_zero (hud 0)
  rw [zero_sub,hl] at hs
  rw [zero_sub,hu] at hr
  have hls : birth K (l (-τ)) = m := by linarith
  have hus : birth K (u (-τ)) = M := by linarith
  have hml := (hlb (-τ)).1
  have hum := (hub (-τ)).2
  have hlp : m < K → K < l (-τ) := by
    intro h
    rcases lt_trichotomy (l (-τ)) K with hlt|he|hgt
    · linarith [birth_grow (hm.trans_le hml) hlt]
    · rw [he,birth_fixed] at hls; linarith
    · exact hgt
  have hup : K < M → u (-τ) < K := by
    intro h
    rcases lt_trichotomy (u (-τ)) K with hlt|he|hgt
    · exact hlt
    · rw [he,birth_fixed] at hus; linarith
    · linarith [birth_shrink (hK.trans hgt) hgt]
  obtain ⟨z,hz,hne⟩ := exists_cluster_ne hbd hn
  have hlo : m < K := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact (hlu z hz).1.trans_lt h
    · exact (hub (-τ)).1.trans_lt (hup (h.trans_le (hlu z hz).2))
  have hhi := (hlp hlo).trans_le (hlb (-τ)).2
  exact ⟨m,M,l,u,hm,hlo,hhi,hl,hu,hlb,hub,hld,hud,hls,hus,hlp hlo,hup hhi,
    hus.symm.trans_le (birth_cap K _)⟩

variable {m M : ℝ} {l u : ℝ → ℝ}

theorem Extremes.maximal (h : Extremes K τ m M l u) :
    ∃ y, Entire K τ y ∧ (∀ t, y t ∈ Icc m M) ∧ y 0 ≠ K ∧
      (∀ t, |y t-K| ≤ |y 0-K|) := by
  rcases le_total (M-K) (K-m) with hle|hle
  · refine ⟨l,h.ld,h.lb,h.lm.trans_lt h.lo |>.ne,?_⟩
    intro t
    rw [h.lm, abs_of_neg (sub_neg.mpr h.lo), abs_le]
    constructor <;> linarith [(h.lb t).1,(h.lb t).2]
  · refine ⟨u,h.ud,h.ub,ne_of_gt (h.hi.trans_eq h.uM.symm),?_⟩
    intro t
    rw [h.uM, abs_of_pos (sub_pos.mpr h.hi), abs_le]
    constructor <;> linarith [(h.ub t).1,(h.ub t).2]

theorem Extremes.lower (h : Extremes K τ m M l u) (hk : 2 ≤ K)
    (he : exp (K-1) ≤ 3) : 1 ≤ m := by
  have h1 : 1 ≤ l (-τ) := by linarith [h.lprev]
  have h2 : l (-τ) ≤ 3 := (h.lb _).2.trans (h.cap.trans he)
  rw [← h.lstat]
  apply le_trans _ (birth_anti K h1 (show 1 ≤ (3 : ℝ) by norm_num) h2)
  have hx : exp (-1) ≤ exp (K-3) := exp_le_exp.mpr (by linarith)
  rw [exp_neg] at hx
  have hh := (inv_le_iff_one_le_mul₀ (exp_pos 1)).mp hx
  unfold birth
  nlinarith [exp_pos (K-3), exp_one_lt_three]

/-- Finite-delay convergence by comparison with the global lower slope of the birth map. -/
theorem small_gain (hK : 0 < K) (ht : 0 < τ)
    (hx : Positive x) (hd : Equation K τ x)
    (hgain : let L := max 1 (exp (K-2))
             (1-exp (-τ))*L < 1+exp (-τ)/L) : Tendsto x atTop (𝓝 K) := by
  by_contra hn
  obtain ⟨m,M,l,u,h⟩ := extremes_of_not_convergent hK ht hx hd hn
  let L := max 1 (exp (K-2))
  let D := max (K-m) (M-K)
  have hD : 0 < D := lt_of_lt_of_le (sub_pos.mpr h.lo) (le_max_left _ _)
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : exp (K-2) ≤ L := le_max_right _ _
  have hLp : 0 < L := by linarith
  have hDm : K-m ≤ D := le_max_left _ _
  have hDM : M-K ≤ D := le_max_right _ _
  have hdL := le_mul_of_one_le_left hD.le hL
  have hε := exp_pos (-τ)
  have hs : ∀ z, z ≤ K → birth K z - K ≤ L*(K-z) := by
    intro z hz
    have hs := birth_slope K hz
    dsimp only at hs
    rw [birth_fixed] at hs
    linarith [mul_le_mul_of_nonneg_right hL' (sub_nonneg.mpr hz)]
  have hs' : ∀ z, K ≤ z → K - birth K z ≤ L*(z-K) := by
    intro z hz
    have hs := birth_slope K hz
    dsimp only at hs
    rw [birth_fixed] at hs
    linarith [mul_le_mul_of_nonneg_right hL' (sub_nonneg.mpr hz)]
  have hb : ∀ z ∈ Icc m M, birth K z ∈ Icc (K-L*D) (K+L*D) := by
    intro z hz
    have hp := h.pos.trans_le hz.1
    rcases lt_trichotomy z K with hh|hh|hh
    · constructor
      · linarith [birth_grow hp hh, hz.1]
      · linarith [hs z hh.le, mul_le_mul_of_nonneg_left
          (show K-z ≤ D by linarith [hz.1]) hLp.le]
    · rw [hh,birth_fixed]
      constructor <;> linarith
    · constructor
      · linarith [hs' z hh.le, mul_le_mul_of_nonneg_left
          (show z-K ≤ D by linarith [hz.2]) hLp.le]
      · linarith [birth_shrink hp hh,hz.2]
  change (1-exp (-τ))*L < 1+exp (-τ)/L at hgain
  have hbad := mul_lt_mul_of_pos_right hgain hD
  rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc] at hbad
  rcases max_choice (K-m) (M-K) with he|he
  · have hv := force_lower (x := l) (f := fun t => birth K (l (t-τ)))
      (B := K-L*D) (show -τ ≤ 0 by linarith) (fun t _ => h.ld t)
      (fun t _ => (hb _ (h.lb (t-τ))).1)
    rw [sub_zero,h.lm] at hv
    have ha : D/L ≤ l (-τ)-K := (div_le_iff₀ hLp).mpr (by
      have hh := hs' _ h.lprev.le
      rw [h.lstat] at hh
      change D = _ at he
      linarith)
    change D = _ at he
    linarith [mul_le_mul_of_nonneg_left ha hε.le]
  · have hv := force_upper (x := u) (f := fun t => birth K (u (t-τ)))
      (B := K+L*D) (show -τ ≤ 0 by linarith) (fun t _ => h.ud t)
      (fun t _ => (hb _ (h.ub (t-τ))).2)
    rw [sub_zero,h.uM] at hv
    have ha : D/L ≤ K-u (-τ) := (div_le_iff₀ hLp).mpr (by
      have hh := hs _ h.uprev.le
      rw [h.ustat] at hh
      change D = _ at he
      linarith)
    change D = _ at he
    linarith [mul_le_mul_of_nonneg_left ha hε.le]

theorem smith_le_two (hK : 0 < K) (hk : K ≤ 2) (ht : 0 < τ)
    (hx : Positive x) (hd : Equation K τ x) : Tendsto x atTop (𝓝 K) := by
  apply small_gain hK ht hx hd
  simp only [max_eq_left (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hk)), mul_one, div_one]
  linarith [exp_pos (-τ)]

end Nicholson
end

end

/- Gap.lean -/
section
/-!
A short two-delay obstruction to nonconstant complete limiting trajectories.
At a largest deviation D, the state one delay earlier must be near the opposite
extremum. The state two delays earlier cannot also be there. This improves
the integrating-factor estimate over a fixed initial tenth of the last delay.
-/

namespace Nicholson
open Real Set

private theorem gap_mvt {y d : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t, HasDerivAt y (d t) t) (hab : a < b) :
    ∃ s ∈ Ioo a b, d s * (b-a) = y b - y a := by
  have hc : Continuous y := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope y d hab hc.continuousOn (fun t _ => hd t)
  exact ⟨s, hs, (eq_div_iff (sub_pos.mpr hab).ne').mp he⟩

private theorem gap_lower {y d : ℝ → ℝ} {a b m : ℝ}
    (hd : ∀ t, HasDerivAt y (d t) t) (hab : a < b)
    (hm : ∀ s ∈ Ioo a b, m ≤ d s) :
    m * (b-a) ≤ y b - y a := by
  obtain ⟨s, hs, he⟩ := gap_mvt hd hab
  exact (mul_le_mul_of_nonneg_right (hm s hs) (sub_pos.mpr hab).le).trans_eq he

private theorem gap_exp {τ : ℝ} (hτ : τ ≤ 7604 / 1000) : 496 / 1000000 ≤ exp (-τ) := by
  have h1 : (367879 / 1000000 : ℝ) ≤ exp (-1) := by
    linarith only [Real.exp_neg_one_gt_d9]
  have h2 : (1 + 396 / 32000 : ℝ) ≤ exp (396 / 32000) := by
    linarith only [Real.add_one_le_exp (396 / 32000)]
  have h3 := mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 8)
      (pow_le_pow_left₀ (by norm_num) h2 32)
      (by positivity) (by positivity)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add] at h3
  refine le_trans ?_ (h3.trans (Real.exp_le_exp.mpr ?_))
  · norm_num
  · norm_num; linarith only [hτ]

private def gapSector (y z : ℝ) : Prop :=
  (0 ≤ y ∧ -(1001004/1000000) * y ≤ z ∧ z ≤ 0) ∨
  (y < 0 ∧ 0 ≤ z ∧ z ≤ -(1001004/1000000) * y)

private theorem gap_sector {K x : ℝ} (hK : K ∈ Set.Icc (2001/1000 : ℝ) (2001001/1000000))
    (hx : 1 ≤ x) :
    gapSector (x-K) (x * exp (K-x) - K) := by
  let f (z : ℝ) := z * exp (K-z)
  let d (z : ℝ) := (1-z) * exp (K-z)
  have hd : ∀ t, HasDerivAt f (d t) t := by
    intro t
    have he := (hasDerivAt_id' t).mul (((hasDerivAt_id' t).const_sub K).exp)
    unfold f d
    convert! he using 1
    ring
  have h1 : 1 ≤ K := by linarith only [hK.1]
  have hL : exp (K-2) ≤ 1001004/1000000 := by
    apply le_trans (Real.exp_le_exp.mpr (show K - 2 ≤ 1001/1000000 by linarith only [hK.2]))
    apply le_trans (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    norm_num
  have hd' : ∀ z, 1 ≤ z → -(1001004/1000000) ≤ d z ∧ d z ≤ 0 := by
    intro z hz
    have h2 : z-1 ≤ exp (z-2) := by linarith only [Real.add_one_le_exp (z-2)]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (K-z)).le
    rw [← Real.exp_add, show (z-2)+(K-z) = K-2 by ring] at h3
    unfold d
    exact ⟨by linarith only [h3, hL],
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hz]) (Real.exp_pos _).le⟩
  have hfK : f K = K := by simp [f]
  rcases lt_trichotomy x K with hk|rfl|hk
  · obtain ⟨s,hs,he⟩ := gap_mvt hd hk
    have hs' := hd' s (hx.trans hs.1.le)
    have a := mul_le_mul_of_nonneg_right hs'.1 (sub_pos.mpr hk).le
    have b := mul_le_mul_of_nonneg_right hs'.2 (sub_pos.mpr hk).le
    rw [hfK] at he
    change d s * (K-x) = K - x * exp (K-x) at he
    exact Or.inr ⟨sub_neg.mpr hk, by linarith only [he,b], by linarith only [he,a]⟩
  · simp [gapSector]
  · obtain ⟨s,hs,he⟩ := gap_mvt hd hk
    have hs' := hd' s (h1.trans hs.1.le)
    have a := mul_le_mul_of_nonneg_right hs'.1 (sub_pos.mpr hk).le
    have b := mul_le_mul_of_nonneg_right hs'.2 (sub_pos.mpr hk).le
    rw [hfK] at he
    change d s * (x-K) = x * exp (K-x) - K at he
    exact Or.inl ⟨(sub_pos.mpr hk).le, by linarith only [he,a], by linarith only [he,b]⟩

private theorem gap_flip {u z : ℝ} (h : gapSector u z) : gapSector (-u) (-z) := by
  rcases h with ⟨hu, hl, hh⟩ | ⟨hu, hl, hh⟩
  · rcases hu.eq_or_lt with he | he
    · subst u
      left
      exact ⟨by norm_num, by linarith, by linarith⟩
    · right
      exact ⟨by linarith, by linarith, by linarith⟩
  · left
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem gap_stationary {τ : ℝ} {y g : ℝ → ℝ}
    (hτ : τ ∈ Set.Icc (7602/1000 : ℝ) (7604/1000))
    (hd : ∀ t, HasDerivAt y (-y t + g (t-τ)) t)
    (hg : ∀ s, gapSector (y s) (g s))
    (hm : ∀ t, |y t| ≤ y 0) (hD : 0 < y 0) : False := by
  let D := y 0
  have hb : ∀ t, -D ≤ y t ∧ y t ≤ D := fun t => abs_le.mp (hm t)
  have hmc : IsLocalMax y 0 := Filter.Eventually.of_forall (fun t => (hb t).2)
  have h0 := hmc.hasDerivAt_eq_zero (hd 0)
  rw [zero_sub] at h0
  have h1 : y (-τ) ≤ -(998/1000) * D := by
    rcases hg (-τ) with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
      dsimp [D] <;> linarith only [h, hD, h0]
  have hforce : ∀ t, -2 * D ≤ g t ∧ g t ≤ (1001004/1000000)*D := by
    intro t
    obtain ⟨hlo, hhi⟩ := hb t
    rcases hg t with ⟨h, hl, hu⟩ | ⟨h, hl, hu⟩ <;> constructor <;>
      linarith only [hlo, hhi, h, hl, hu]
  have hfall : ∀ a b : ℝ, a < b → -3*D*(b-a) ≤ y b - y a := by
    intro a b hab
    apply gap_lower hd hab
    intro s _
    linarith only [(hb s).2, (hforce (s-τ)).1]
  have h2 : -D/3 < y (-τ-τ) := by
    by_contra! h
    have hl : D/2 * (-τ - (-τ-1/10)) ≤ y (-τ) - y (-τ-1/10) := by
      apply gap_lower hd (by linarith)
      intro s hs
      have ha := hfall (s-τ) (-τ-τ) (by linarith only [hs.2])
      have hm' : 0 < D := hD
      have hda := mul_le_mul_of_nonneg_left hs.1.le hm'.le
      have hs' : y (s-τ) < 0 := by linarith only [h, ha, hda, hm']
      have hp : 0 ≤ g (s-τ) := by
        rcases hg (s-τ) with h' | h'
        · exact (not_le.mpr hs' h'.1).elim
        · exact h'.2.1
      have hac := hfall s (-τ) hs.2
      linarith only [h1, hac, hda, hp, hm']
    have hm' : 0 < D := hD
    linarith only [hl, h1, (hb (-τ-1/10)).1, hm']
  have hg' : ∀ s ∈ Ioo (-τ) (-τ+1/10), g (s-τ) ≤ (2/3)*D := by
    intro s hs
    have hfall' := hfall (-τ-τ) (s-τ) (by linarith only [hs.1])
    have hm' : 0 < D := hD
    have hda := mul_le_mul_of_nonneg_left hs.2.le hm'.le
    have hh : -(19/30)*D ≤ y (s-τ) := by linarith only [h2,hfall',hda]
    rcases hg (s-τ) with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> linarith only [h, hh, hm']
  let L : ℝ := 1001004/1000000
  let z (t : ℝ) := exp t * (L*D - y t)
  let dz (t : ℝ) := exp t * (L*D - g (t-τ))
  have hz : ∀ t, HasDerivAt z (dz t) t := by
    intro t
    unfold z dz
    convert! (Real.hasDerivAt_exp t).mul ((hd t).const_sub (L*D)) using 1
    ring
  have hm' : 0 < D := hD
  have h3 : (exp (-τ) * (D / 3)) * ((-τ+1/10) - -τ) ≤ z (-τ+1/10) - z (-τ) := by
    apply gap_lower hz (by linarith)
    intro t ht
    apply mul_le_mul (Real.exp_le_exp.mpr ht.1.le) _ (by positivity) (Real.exp_pos _).le
    dsimp [L]
    linarith only [hg' t ht, hm']
  have h4 : 0 * (0 - (-τ + 1/10)) ≤ z 0 - z (-τ+1/10) := by
    apply gap_lower hz (by linarith only [hτ.1])
    intro t _
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hforce (t-τ)).2)
  have h5 : exp (-τ) * ((1998/1000)*D) ≤ z (-τ) := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    dsimp [L]
    linarith only [h1, hm']
  have h6 : z 0 = (1004/1000000)*D := by
    simp only [z, exp_zero, one_mul, L, D]
    ring
  have hv := mul_le_mul_of_nonneg_right (gap_exp hτ.2) hm'.le
  linarith only [h3,h4,h5,h6,hv,hm']

/-- A strict LTT-gap rectangle with no nontrivial complete solution in the
    decreasing feedback range whose largest absolute departure occurs at 0. -/
theorem gap_impossible {x : ℝ → ℝ} {K τ : ℝ}
    (hK : K ∈ Set.Icc (2001/1000 : ℝ) (2001001/1000000))
    (hτ : τ ∈ Set.Icc (7602/1000 : ℝ) (7604/1000)) (hb : ∀ t, 1 ≤ x t)
    (hd : ∀ t, HasDerivAt x (-x t + x (t-τ) * Real.exp (K - x (t-τ))) t)
    (hmax : ∀ t, |x t - K| ≤ |x 0 - K|) : x 0 = K := by
  let y (t : ℝ) := x t - K
  let g (t : ℝ) := x t * exp (K-x t) - K
  have hg : ∀ s, gapSector (y s) (g s) := fun s => gap_sector hK (hb s)
  have hy : ∀ t, HasDerivAt y (-y t + g (t-τ)) t := by
    intro t
    unfold y g
    convert! (hd t).sub_const K using 1
    ring
  rcases lt_trichotomy (x 0) K with h|h|h
  · have hy' : ∀ t, HasDerivAt (fun s => -y s) (- -y t + -g (t-τ)) t := by
      intro t
      convert! (hy t).neg using 1
      ring
    have hm : ∀ t, |-y t| ≤ -y 0 := by
      intro t
      rw [abs_neg]
      simpa only [y, abs_of_neg (sub_neg.mpr h)] using hmax t
    exact (gap_stationary hτ hy' (fun t => gap_flip (hg t)) hm
      (neg_pos.mpr (sub_neg.mpr h))).elim
  · exact h
  · have hm : ∀ t, |y t| ≤ y 0 := by
      intro t
      simpa only [y, abs_of_pos (sub_pos.mpr h)] using hmax t
    exact (gap_stationary hτ hy hg hm (sub_pos.mpr h)).elim

end Nicholson

end

/- Region.lean -/
section
open Real Set Filter Topology
noncomputable section
namespace Nicholson

def LTT (c : ℝ) := c * log ((c^2+c)/(c^2+1))
def hopf (c : ℝ) := arccos (-1 / c) / √(c^2-1)

def InGap (c τ : ℝ) : Prop := 1 < c ∧ 0 < τ ∧ exp (-τ) < LTT c ∧ τ < hopf c

def Attracts (c τ : ℝ) : Prop := ∀ x, Positive x → Equation (1+c) τ x →
    Tendsto x atTop (𝓝 (1+c))

def CertifiedOn (c₀ c₁ τ₀ τ₁ : ℝ) : Prop :=
  ∀ c ∈ Icc c₀ c₁, ∀ τ ∈ Icc τ₀ τ₁, InGap c τ ∧ Attracts c τ

theorem ltt_bound {c : ℝ} (hc : 1 < c) : (c-1)/(c+1) ≤ LTT c := by
  have hp : 0 < c := by linarith
  have h := one_sub_inv_le_log_of_pos (show 0 < (c^2+c)/(c^2+1) by positivity)
  unfold LTT
  rw [inv_div] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h hp.le)
  apply le_of_eq
  field_simp
  ring

theorem hopf_bound {c τ : ℝ} (hc : 1 < c) (hu : c ≤ 2) (_ht : 0 < τ)
    (hs : τ^2*(c^2-1) < 4) : τ < hopf c := by
  have hp : 0 < c := by linarith
  have hq : 0 < c^2-1 := by nlinarith
  have hl : 2 ≤ arccos (-1/c) := by
    have ha : -1/c ≤ cos (π - π/3) := by
      rw [cos_pi_sub,cos_pi_div_three]
      apply (div_le_iff₀ hp).mpr
      linarith
    have hh := arccos_le_arccos ha
    rw [arccos_cos (by linarith [pi_pos]) (by linarith [pi_pos])] at hh
    linarith [Real.pi_gt_three]
  apply (lt_div_iff₀ (Real.sqrt_pos.mpr hq)).mpr
  apply lt_of_lt_of_le _ hl
  have ha : (τ * √(c^2-1))^2 < 4 := by rw [mul_pow,sq_sqrt hq.le]; exact hs
  nlinarith

theorem gap_rect {a b d e c τ : ℝ} (ha : 1 < a) (hb : b ≤ 2) (hd : 0 < d)
    (hl : c ∈ Icc a b) (hr : τ ∈ Icc d e)
    (h1 : (a+1)/(a-1) < exp d) (h2 : e^2 * (b^2-1) < 4) : InGap c τ := by
  have hc := ha.trans_le hl.1
  have ht := hd.trans_le hr.1
  refine ⟨hc,ht,?_,hopf_bound hc (hl.2.trans hb) ht ?_⟩
  · have h1' := h1.trans_le (exp_le_exp.mpr hr.1)
    apply lt_of_lt_of_le _ (ltt_bound hc)
    rw [exp_neg]
    have hpos : 0 < a-1 := by linarith
    have hm := (div_lt_iff₀ hpos).mp h1'
    have hp : 0 < c+1 := by linarith
    rw [inv_lt_iff_one_lt_mul₀ (exp_pos τ), div_mul_eq_mul_div, lt_div_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_exp ht.le)) (sub_nonneg.mpr hl.1)]
  · apply lt_of_le_of_lt _ h2
    have hq : 0 < c^2-1 := by nlinarith
    have hc' : 0 < c := by linarith
    gcongr
    · exact hr.2
    · exact hl.2

theorem cap_short {K : ℝ} (hk : K ≤ 202 / 100) : exp (K-1) ≤ 3 := by
  apply le_trans (b := exp (1+2/100)) (exp_le_exp.mpr (by linarith))
  rw [exp_add]
  apply le_trans (mul_le_mul exp_one_lt_d9.le
    (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 2/100) (by norm_num))
    (exp_pos _).le (by norm_num))
  norm_num

theorem no_extreme_implies_attraction {c τ : ℝ} (hc : 1 < c) (ht : 0 < τ)
    (hu : c ≤ 102 / 100)
    (he : ∀ y : ℝ → ℝ, (∀ t, 1 ≤ y t) → Entire (1+c) τ y →
      (∀ t, |y t-(1+c)| ≤ |y 0-(1+c)|) → y 0 = 1+c) : Attracts c τ := by
  intro x hp hd
  by_contra hn
  obtain ⟨m,M,l,u,h⟩ := extremes_of_not_convergent (by linarith : 0 < 1+c) ht hp hd hn
  obtain ⟨y,hy,hb,hne,hmax⟩ := h.maximal
  have hm := h.lower (by linarith) (cap_short (by linarith))
  exact hne (he y (fun t => hm.trans (hb t).1) hy hmax)

theorem small_strict_box :
    CertifiedOn (1001/1000) (1001001/1000000) (7602/1000) (7604/1000) := by
  intro c hc τ ht
  have he : ((1001/1000:ℝ)+1)/(1001/1000-1) < exp (7602/1000) := by
    have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 602/1000) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at h1
    have h := mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 7) h1
      (by norm_num) (by positivity)
    rw [← exp_nat_mul,← exp_add] at h
    norm_num at h ⊢
    linarith only [h]
  have g := gap_rect (by norm_num) (by norm_num) (by norm_num) hc ht he (by norm_num)
  refine ⟨g,no_extreme_implies_attraction g.1 g.2.1 (by linarith [hc.2]) ?_⟩
  intro y hb hd hmax
  apply gap_impossible _ ht hb hd hmax
  constructor <;> linarith [hc.1,hc.2]

theorem medium_geometry {c τ : ℝ} (hc : c ∈ Icc (101/100 : ℝ) (102/100))
    (ht : τ ∈ Icc (54/10 : ℝ) (95/10)) : InGap c τ := by
  apply gap_rect (by norm_num) (by norm_num) (by norm_num) hc ht _ (by norm_num)
  have h := mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 5)
      (add_one_le_exp (4/10)) (by norm_num) (by positivity)
  rw [← exp_nat_mul, ← exp_add] at h
  norm_num at h ⊢
  linarith only [h]
end Nicholson
end

end

/- WideGap.lean -/
section
/-!
For c ≥ 1000, the entire product strip [1.501, 1.53] is strictly
beyond the LTT curve and below first Hopf. The estimate uses one positive
term of the logarithmic expansion and a quadratic exponential bound.
-/
noncomputable section
open Real Set
namespace Nicholson.Tail.Wide

theorem ltt_lower {c : ℝ} (hc : 1 < c) :
    2*c*(c-1)/(2*c^2+c+1) ≤ LTT c := by
  have hpos : 0 < c := zero_lt_one.trans hc
  let x := (c-1)/(2*c^2+c+1)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hc.le) (by positivity)
  have hx' : x < 1 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have he : (1+x)/(1-x) = (c^2+c)/(c^2+1) := by
    have hh : 0 < 1-x := by linarith
    rw [div_eq_div_iff hh.ne' (by positivity)]
    unfold x
    field_simp
    ring
  have hl := Real.sum_range_le_log_div hx hx' 1
  rw [he] at hl
  norm_num at hl
  unfold LTT
  rw [mul_div_assoc]
  change 2*c*x ≤ _
  linarith only [mul_le_mul_of_nonneg_left hl hpos.le]

theorem product_lower {c τ : ℝ} (hc : 1000 ≤ c) (hl : 1501/1000 ≤ c*τ) :
    exp (-τ) < LTT c := by
  have hp : 0 < c := by linarith
  have h1 : 1 < c := by linarith
  have h2 : 0 < c-1 := by linarith
  have ht : 0 < τ := pos_of_mul_pos_right (by linarith only [hl] : 0 < c*τ) hp.le
  have he := Real.sum_le_exp_of_nonneg ht.le 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hs : 9/4 ≤ (c*τ)^2 := by nlinarith only [hl]
  have hv : 9/4*(999/1000) ≤ c*τ^2*(c-1) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hc,mul_le_mul_of_nonneg_right hs h2.le]
  rw [exp_neg]
  apply lt_of_lt_of_le _ (ltt_lower h1)
  rw [inv_lt_iff_one_lt_mul₀ (exp_pos τ),div_mul_eq_mul_div,
    lt_div_iff₀ (by positivity)]
  have ht' := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*c*(c-1) by positivity)
  linarith only [ht',hv,hc,mul_le_mul_of_nonneg_right hl h2.le]

theorem product_upper {c τ : ℝ} (hc : 1 < c) (ht : 0 < τ)
    (hu : c*τ ≤ 1530/1000) : τ < hopf c := by
  have hp : 0 < c := zero_lt_one.trans hc
  have hs : 0 < c^2-1 := by nlinarith
  have hs' : √(c^2-1) ≤ c := by
    nlinarith only [sq_sqrt hs.le,sqrt_nonneg (c^2-1),hp]
  have hn : π/2 ≤ arccos (-1/c) := by
    rw [← arccos_zero]
    exact arccos_le_arccos (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le)
  unfold hopf
  rw [lt_div_iff₀ (sqrt_pos.mpr hs)]
  linarith only [hn,mul_le_mul_of_nonneg_left hs' ht.le,hu,pi_gt_d2]

theorem gap_sharp {c τ : ℝ} (hc : 1000 ≤ c)
    (hl : 1501/1000 ≤ c*τ) (hu : c*τ ≤ 1530/1000) : InGap c τ := by
  have h1 : 1 < c := by linarith
  have ht : 0 < τ := pos_of_mul_pos_right (by linarith only [hl] : 0 < c*τ)
    (by linarith : 0 ≤ c)
  exact ⟨h1,ht,product_lower hc hl,product_upper h1 ht hu⟩

theorem gap {c τ : ℝ} (hc : 1000 ≤ c)
    (hl : 1505/1000 ≤ c*τ) (hu : c*τ ≤ 1530/1000) : InGap c τ :=
  gap_sharp hc (by linarith) hu

end Nicholson.Tail.Wide
end

end

/- WideArea.lean -/
section
/-! A geometric family of rational rectangles in the tail. Adjacent closed
    boxes may share a vertical segment, whose area is zero. The area statement
    holds for every finite prefix. -/
noncomputable section
open Set MeasureTheory
namespace Nicholson.Tail.Wide

def column (k : ℕ) : ℝ := 1000*(101/100)^k
def low (k : ℕ) : ℝ := 1501/1000 / column k
def high (k : ℕ) : ℝ := 1530/1000 / column (k+1)

def tile (k : ℕ) : Set (ℝ × ℝ) :=
  Icc (column k) (column (k+1)) ×ˢ Icc (low k) (high k)

def region (n : ℕ) : Set (ℝ × ℝ) := {p | ∃ k < n, p ∈ tile k}

theorem column_pos (k : ℕ) : 0 < column k := by unfold column; positivity

theorem column_step (k : ℕ) : column (k+1) = column k * (101/100) := by
  rw [column,column,pow_succ,mul_assoc]

theorem column_lt (k : ℕ) : column k < column (k+1) := by
  rw [column_step]
  linarith only [column_pos k]

theorem column_mono : Monotone column :=
  (strictMono_nat_of_lt_succ column_lt).monotone

theorem column_ge (k : ℕ) : 1000 ≤ column k := by
  simpa only [column,pow_zero,mul_one] using column_mono (Nat.zero_le k)

theorem height_pos (k : ℕ) : low k < high k := by
  rw [low, high, div_lt_div_iff₀ (column_pos k) (column_pos _),column_step]
  linarith only [column_pos k]

theorem tile_product {k : ℕ} {c τ : ℝ} (h : (c,τ) ∈ tile k) :
    1000 ≤ c ∧ 1501 / 1000 ≤ c*τ ∧ c*τ ≤ 1530 / 1000 := by
  change c ∈ Icc (column k) (column (k+1)) ∧ τ ∈ Icc (low k) (high k) at h
  have hp := column_pos k
  have ht : 0 < τ := lt_of_lt_of_le (show 0 < low k by unfold low; positivity) h.2.1
  have hl := (div_le_iff₀ hp).mp h.2.1
  have hu := (le_div_iff₀ (column_pos _)).mp h.2.2
  rw [mul_comm] at hl hu
  exact ⟨(column_ge k).trans h.1.1,
    hl.trans (mul_le_mul_of_nonneg_right h.1.1 ht.le),
    (mul_le_mul_of_nonneg_right h.1.2 ht.le).trans hu⟩

theorem tile_area (k : ℕ) :
    volume (tile k) = ENNReal.ofReal (1399/10100000) := by
  rw [tile,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr (column_lt k).le)]
  have hp := column_pos k
  congr 1
  rw [low,high,column_step]
  field_simp
  ring

theorem region_succ (n : ℕ) : region (n+1) = region n ∪ tile n := by
  ext p
  change (∃ k < n+1, p ∈ tile k) ↔ (∃ k < n, p ∈ tile k) ∨ p ∈ tile n
  constructor
  · rintro ⟨k,hk,hp⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl|rfl
    · exact Or.inl ⟨k,hl,hp⟩
    · exact Or.inr hp
  · rintro (⟨k,hk,hp⟩|hp)
    · exact ⟨k,Nat.lt_succ_of_lt hk,hp⟩
    · exact ⟨n,Nat.lt_succ_self _,hp⟩

theorem region_zero : region 0 = ∅ := by ext p; simp [region]

theorem region_measurable (n : ℕ) : MeasurableSet (region n) := by
  induction n with
  | zero => rw [region_zero]; exact MeasurableSet.empty
  | succ n ih =>
    rw [region_succ]
    exact ih.union (measurableSet_Icc.prod measurableSet_Icc)

theorem edge_zero (n : ℕ) : volume (region n ∩ tile n) = 0 := by
  have h : volume (({column n} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]
  apply measure_mono_null _ h
  rintro p ⟨⟨k,hk,hpk⟩,hpn⟩
  exact ⟨le_antisymm (hpk.1.2.trans (column_mono (Nat.succ_le_of_lt hk))) hpn.1.1,
    mem_univ _⟩

theorem region_area (n : ℕ) :
    volume (region n) = ENNReal.ofReal ((n:ℝ)*1399/10100000) := by
  induction n with
  | zero => simp [region_zero]
  | succ n ih =>
    have ht : MeasurableSet (tile n) := measurableSet_Icc.prod measurableSet_Icc
    have h := measure_union_add_inter (μ := volume) (region n) ht
    rw [edge_zero,add_zero] at h
    rw [region_succ,h,ih,tile_area,← ENNReal.ofReal_add (by positivity) (by positivity)]
    push_cast
    congr 1
    ring

def rationalTile (k : ℕ) : Prop :=
  ∃ a b d e : ℚ, a < b ∧ d < e ∧
    tile k = Icc (a:ℝ) (b:ℝ) ×ˢ Icc (d:ℝ) (e:ℝ) ∧ CertifiedOn a b d e

variable (ha : ∀ c τ : ℝ, 1000 ≤ c → 1501/1000 ≤ c*τ → c*τ ≤ 1530/1000 → Attracts c τ)
include ha

theorem tile_sound (k : ℕ) : CertifiedOn (column k) (column (k+1)) (low k) (high k) := by
  intro c hc τ ht
  obtain ⟨hc',hl,hu⟩ := tile_product (c := c) (τ := τ) (k := k) ⟨hc,ht⟩
  exact ⟨gap_sharp hc' hl hu,ha c τ hc' hl hu⟩

theorem rational_certified (k : ℕ) : rationalTile k := by
  let b : ℕ → ℚ := fun j => 1000*(101/100)^j
  let d : ℚ := 1501/1000 / b k
  let e : ℚ := 1530/1000 / b (k+1)
  have hb (j : ℕ) : (b j:ℝ) = column j := by unfold b column; push_cast; rfl
  have hd : (d:ℝ) = low k := by unfold d low; push_cast; rw [hb]
  have he : (e:ℝ) = high k := by unfold e high; push_cast; rw [hb]
  refine ⟨b k,b (k+1),d,e,?_,?_,?_,?_⟩
  · have h := column_lt k
    rw [←hb,←hb] at h
    exact_mod_cast h
  · have h := height_pos k
    rw [←hd,←he] at h
    exact_mod_cast h
  · rw [hb,hb,hd,he,tile]
  · rw [hb,hb,hd,he]
    exact tile_sound ha k

theorem certified (n : ℕ) :
    MeasurableSet (region n) ∧
    volume (region n) = ENNReal.ofReal ((n:ℝ)*1399/10100000) ∧
    (∀ k < n, rationalTile k) ∧
    (∀ c τ, (c,τ) ∈ region n → InGap c τ ∧ Attracts c τ) := by
  refine ⟨region_measurable n,region_area n, fun k _ => rational_certified ha k, ?_⟩
  rintro c τ ⟨k,_,h⟩
  exact tile_sound ha k c h.1 τ h.2

theorem arbitrarily_large (v : ℝ) :
    ∃ n : ℕ, ENNReal.ofReal v < volume (region n) ∧
    (∀ k < n, rationalTile k) ∧
    (∀ c τ, (c,τ) ∈ region n → InGap c τ ∧ Attracts c τ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max v 0 * 10100000/1399)
  obtain ⟨_,h,hq,hg⟩ := certified ha n
  refine ⟨n,?_,hq,hg⟩
  have hp : 0 < (n:ℝ)*1399/10100000 := by linarith [le_max_right v (0:ℝ)]
  rw [h,ENNReal.ofReal_lt_ofReal_iff hp]
  linarith [le_max_left v (0:ℝ)]

end Nicholson.Tail.Wide
end

end

/- WideInfinite.lean -/
section
/-! The countable union of rational tiles is measurable and has infinite
    area. The proof uses only the exact finite areas and monotonicity. -/
noncomputable section
open Set MeasureTheory
namespace Nicholson.Tail.Wide

def tiledRegion : Set (ℝ × ℝ) := ⋃ k : ℕ, tile k

theorem tiled_measurable : MeasurableSet tiledRegion :=
  MeasurableSet.iUnion fun _ => measurableSet_Icc.prod measurableSet_Icc

theorem tiled_area : volume tiledRegion = ⊤ := by
  by_contra h
  obtain ⟨n,hn⟩ := exists_nat_gt ((volume tiledRegion).toReal * 10100000/1399)
  have hs : region n ⊆ tiledRegion := by
    rintro p ⟨k,_,hk⟩
    exact mem_iUnion.mpr ⟨k,hk⟩
  have hm := measure_mono (μ := volume) hs
  rw [region_area] at hm
  have ht := ENNReal.toReal_mono h hm
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  linarith only [ht,hn]

theorem certified_infinite
    (ha : ∀ c τ : ℝ, 1000 ≤ c → 1501/1000 ≤ c*τ → c*τ ≤ 1530/1000 → Attracts c τ) :
    MeasurableSet tiledRegion ∧ volume tiledRegion = ⊤ ∧
    (∀ k, rationalTile k) ∧
    (∀ c τ, (c,τ) ∈ tiledRegion → InGap c τ ∧ Attracts c τ) := by
  refine ⟨tiled_measurable,tiled_area,rational_certified ha,?_⟩
  intro c τ h
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  exact tile_sound ha k c hk.1 τ hk.2

end Nicholson.Tail.Wide
end

end

/- Profile.lean -/
section
/-!
The stationary profile test for Nicholson's equation.
Backward time is measured in units of one delay. All inequalities
below use real-valued signals. No periodicity assumption is used.
-/

open Set Filter

namespace Nicholson

/-- Nonlinear term after changing the direction of time and scaling the amplitude. -/
noncomputable def profileG (a r z : ℝ) : ℝ :=
  ((1+r)*(Real.exp (a*z)-1) - r*a*z*Real.exp (a*z))/a

/-- Backward profile associated to either face of an asymmetric enclosure.
The stationarity identity follows from the extremum rather than an
assumption on the relative timing of two extrema. -/
theorem profile_faces {c τ a b : ℝ} {x : ℝ → ℝ} (hc : 0 < c) (hτ : 0 < τ) (ha : 0 < a)
    (hD : ∀ t, HasDerivAt x (-x t + (x (t - τ)) * Real.exp ((1+c) - x (t - τ))) t)
    (hb : ∀ t, 1+c-x t ∈ Icc (-b*a) a)
    (he : 1+c-x 0 = a ∨ 1+c-x 0 = -b*a) :
    ∃ y : ℝ → ℝ, (∀ t, y t ∈ Icc (-b) 1) ∧ (y 0 = 1 ∨ y 0 = -b) ∧
      (c⁻¹*y 0 + profileG a c⁻¹ (y 1) = 0) ∧
      (∀ t, HasDerivAt y (c*τ*(c⁻¹*y t + profileG a c⁻¹ (y (t+1)))) t) ∧
      (∀ n : ℕ, ContDiff ℝ n y) := by
  let y : ℝ → ℝ := fun t => ((1+c)-x (-τ*t))/a
  have hbd : ∀ t, y t ∈ Icc (-b) 1 := by
    intro t
    exact ⟨(le_div_iff₀ ha).mpr (hb _).1, (div_le_iff₀ ha).mpr (by simpa using (hb (-τ*t)).2)⟩
  have hex : y 0 = 1 ∨ y 0 = -b := by
    simp only [y, mul_zero, div_eq_iff ha.ne', one_mul]
    exact he
  have hdy : ∀ t, HasDerivAt y (c*τ*(c⁻¹*y t + profileG a c⁻¹ (y (t+1)))) t := by
    intro t
    have ht : HasDerivAt (fun v : ℝ => -τ * v) (-τ) t := by
      simpa using (hasDerivAt_id' t).const_mul (-τ)
    have hd := (((hD (-τ*t)).comp t ht).const_sub (1+c)).div_const a
    convert hd using 1 <;> try rfl
    simp only [y, profileG, show -τ * (t+1) = -τ*t - τ by ring, mul_div_cancel₀ _ ha.ne']
    field_simp
    ring
  have hs : c*τ*(c⁻¹*y 0 + profileG a c⁻¹ (y (0+1))) = 0 := by
    rcases hex with h | h
    · have hm : IsLocalMax y 0 := Filter.Eventually.of_forall fun t =>
        h.symm ▸ (hbd t).2
      exact hm.hasDerivAt_eq_zero (hdy 0)
    · have hm : IsLocalMin y 0 := Filter.Eventually.of_forall fun t =>
        h.symm ▸ (hbd t).1
      exact hm.hasDerivAt_eq_zero (hdy 0)
  simp only [zero_add] at hs
  refine ⟨y, hbd, hex, (mul_eq_zero.mp hs).resolve_left (mul_pos hc hτ).ne', hdy, ?_⟩
  intro n
  have hd : Differentiable ℝ y := fun t => (hdy t).differentiableAt
  induction n with
  | zero => simpa using hd.continuous
  | succ n ih =>
    have heq : deriv y = fun t => c*τ*(c⁻¹*y t + profileG a c⁻¹ (y (t+1))) :=
      funext fun t => (hdy t).deriv
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨hd, ?_, ?_⟩
    · simp
    rw [heq]
    unfold profileG
    fun_prop

theorem profile_bounds {c τ a : ℝ} {x : ℝ → ℝ} (hc : 0 < c) (hτ : 0 < τ) (ha : 0 < a)
    (hD : ∀ t, HasDerivAt x (-x t + (x (t - τ)) * Real.exp ((1+c) - x (t - τ))) t)
    (hb : ∀ t, |1+c-x t| ≤ a) (he : |1+c-x 0| = a) :
    ∃ y : ℝ → ℝ, (∀ t, |y t| ≤ 1) ∧ |y 0| = 1 ∧
      (c⁻¹*y 0 + profileG a c⁻¹ (y 1) = 0) ∧
      (∀ t, HasDerivAt y (c*τ*(c⁻¹*y t + profileG a c⁻¹ (y (t+1)))) t) ∧
      (∀ n : ℕ, ContDiff ℝ n y) := by
  obtain ⟨y, hbox, hface, hs, hd, hc⟩ := profile_faces (b := 1) hc hτ ha hD
    (fun t => by simpa using abs_le.mp (hb t)) (by simpa using eq_or_eq_neg_of_abs_eq he)
  refine ⟨y, fun t => abs_le.mpr (hbox t), ?_, hs, hd, hc⟩
  rcases hface with h|h <;> simp [h]

namespace Profile
open Polynomial

/-- A differentiable function with n+1 distinct zeros has a zero in
its n-th derivative. Applied on the full real line, including the
extra node used to extract the interpolation remainder. -/
theorem rolle_many (n : ℕ) (f : ℝ → ℝ) (s : Finset ℝ) (hs : s.card = n+1)
    (hc : ContDiff ℝ n f) (hz : ∀ x ∈ s, f x = 0) :
    ∃ y : ℝ, iteratedDeriv n f y = 0 := by
  induction n generalizing f s with
  | zero =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    exact ⟨x, by simpa using hz x hx⟩
  | succ n ih =>
    have hn := Finset.card_pos.mp (show 0 < s.card by omega)
    let m := s.max' hn
    have hm : m ∈ s := s.max'_mem hn
    let q := s.erase m
    have step : ∀ x ∈ q, ∃ y, deriv f y = 0 ∧ x < y ∧ ∀ z ∈ s, x < z → y < z := by
      intro x hx
      obtain ⟨hxm,hxs⟩ := Finset.mem_erase.mp hx
      let t := s.filter fun j => x < j
      have ht : t.Nonempty :=
        ⟨m, Finset.mem_filter.mpr ⟨hm, lt_of_le_of_ne (s.le_max' _ hxs) hxm⟩⟩
      obtain ⟨hts, hxt⟩ := Finset.mem_filter.mp (t.min'_mem ht)
      obtain ⟨y, hy, hfy⟩ := exists_deriv_eq_zero hxt hc.continuous.continuousOn
        ((hz x hxs).trans (hz _ hts).symm)
      exact ⟨y, hfy, hy.1, fun z hzs hxz => hy.2.trans_le
        (t.min'_le _ (Finset.mem_filter.mpr ⟨hzs, hxz⟩))⟩
    choose! y hy using step
    have hij : StrictMonoOn y (↑q : Set ℝ) := by
      intro x hx z hz hxz
      exact ((hy x hx).2.2 z (Finset.mem_of_mem_erase hz) hxz).trans (hy z hz).2.1
    have hcard : (q.image y).card = n+1 := by
      rw [Finset.card_image_of_injOn hij.injOn, show q = s.erase m from rfl,
        Finset.card_erase_of_mem hm, hs]
      omega
    rw [Nat.cast_succ, contDiff_succ_iff_deriv] at hc
    rw [iteratedDeriv_succ']
    refine ih _ _ hcard hc.2.2 ?_
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact (hy x hx).1

theorem iterated_poly (p : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun x => p.eval x) = fun t => (Polynomial.derivative^[n] p).eval t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun x => (Polynomial.hasDerivAt _ x).deriv

theorem iterated_nodal (s : Finset ℝ) :
    Polynomial.derivative^[s.card] (Lagrange.nodal s id) =
      Polynomial.C (s.card.factorial : ℝ) := by
  have hd : (Lagrange.nodal s id - X^s.card).degree < ↑s.card := by
    have he : (Lagrange.nodal s id).degree = (X^s.card : Polynomial ℝ).degree := by simp
    have hl : (Lagrange.nodal s id).leadingCoeff = (X^s.card : Polynomial ℝ).leadingCoeff :=
      Eq.trans Lagrange.nodal_monic (Eq.symm (monic_X_pow _))
    simpa using degree_sub_lt_left he Lagrange.nodal_ne_zero hl
  have h := iterate_derivative_eq_zero_of_degree_lt hd
  rw [iterate_derivative_sub, sub_eq_zero, iterate_derivative_X_pow_eq_C_mul,
    Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one] at h
  exact h

theorem poly_cd (p : Polynomial ℝ) (n : ℕ) :
    ContDiff ℝ n (fun x => p.eval x) := by
  simpa using p.contDiff_aeval (𝕜 := ℝ) n

/-- Exact nodal product in the interpolation error, without replacing it by a
power of the stencil diameter. The nodes need not lie inside the panel. -/
theorem lagrange_error (s : Finset ℝ) (f : ℝ → ℝ) (D : ℝ)
    (hf : ContDiff ℝ s.card f) (hd : ∀ t, |iteratedDeriv s.card f t| ≤ D) (x : ℝ) :
    |f x - (Lagrange.interpolate s id f).eval x| ≤
      D / (s.card.factorial : ℝ) * |(Lagrange.nodal s id).eval x| := by
  let p := Lagrange.interpolate s id f
  let q := Lagrange.nodal s (id : ℝ → ℝ)
  have hp : ∀ i ∈ s, p.eval i = f i := fun i hi =>
    Lagrange.eval_interpolate_at_node f (Set.injOn_id (↑s : Set ℝ)) hi
  have hq : ∀ i ∈ s, q.eval i = 0 := fun i hi => Lagrange.eval_nodal_at_node (v := id) hi
  by_cases hx : x ∈ s
  · change |f x - p.eval x| ≤ D / (s.card.factorial : ℝ) * |q.eval x|
    simp [hp x hx, hq x hx]
  have hq0 : q.eval x ≠ 0 := Lagrange.eval_nodal_not_at_node (fun i hi hi' =>
    hx ((show x = i from hi').symm ▸ hi))
  let k := (f x - p.eval x)/q.eval x
  let g := fun t => f t - p.eval t - k*q.eval t
  have hg : ContDiff ℝ s.card g :=
    (hf.sub (poly_cd p _)).sub (contDiff_const.mul (poly_cd q _))
  have hzero : ∀ t ∈ insert x s, g t = 0 := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · simp only [g, k, div_mul_cancel₀ _ hq0, sub_self]
    · simp [g, hp t ht, hq t ht]
  obtain ⟨y,hy⟩ := rolle_many s.card g (insert x s) (Finset.card_insert_of_notMem hx) hg hzero
  have hpg : p.degree < s.card := Lagrange.degree_interpolate_lt f (Set.injOn_id (↑s : Set ℝ))
  have heq : iteratedDeriv s.card f y - 0 - k * (s.card.factorial : ℝ) = 0 := by
    unfold g at hy
    rw [iteratedDeriv_fun_sub (hf.sub (poly_cd p _)).contDiffAt
      ((contDiff_const (c := k)).mul (poly_cd q _)).contDiffAt, iteratedDeriv_fun_sub hf.contDiffAt
      (poly_cd p _).contDiffAt, iteratedDeriv_const_mul k (poly_cd q _).contDiffAt,
      iterated_poly, iterate_derivative_eq_zero_of_degree_lt hpg, iterated_poly,
      show derivative^[s.card] q = _ from iterated_nodal s] at hy
    simp only [eval_zero, eval_C] at hy
    exact hy
  have hpos : 0 < (s.card.factorial : ℝ) := by positivity
  have hk : |k| ≤ D / (s.card.factorial : ℝ) := by
    rw [le_div_iff₀ hpos]
    have hb := hd y
    rw [show iteratedDeriv s.card f y = k * (s.card.factorial : ℝ) by linarith,
      abs_mul, abs_of_pos hpos] at hb
    exact hb
  have hfinal := mul_le_mul_of_nonneg_right hk (abs_nonneg (q.eval x))
  rw [← abs_mul, show k * q.eval x = f x - p.eval x from div_mul_cancel₀ _ hq0] at hfinal
  exact hfinal

/-- Signed linear functional produced by integrating a stencil interpolant. -/
noncomputable def quadrature (s : Finset ℝ) (l r : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ s, f i * (∫ t in l..r, (Lagrange.basis s id i).eval t)

/-- The error coefficient is independent of the trajectory. -/
noncomputable def panelCost (s : Finset ℝ) (l r : ℝ) : ℝ :=
  (∫ t in l..r, |(Lagrange.nodal s id).eval t|) / (s.card.factorial : ℝ)

theorem integrate_interpolate (s : Finset ℝ) (f : ℝ → ℝ) (l r : ℝ) :
    (∫ t in l..r, (Lagrange.interpolate s id f).eval t) = quadrature s l r f := by
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, eval_mul, eval_C]
  rw [intervalIntegral.integral_finsetSum
    (f := fun i t => f i * (Lagrange.basis s id i).eval t)
    (fun i _ => (continuous_const.mul (poly_cd _ 0).continuous).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, quadrature]

theorem quadrature_error (s : Finset ℝ) (l r : ℝ) (hl : l ≤ r)
    (y : ℝ → ℝ) (D : ℝ) (hf : ContDiff ℝ s.card (deriv y))
    (hy : Differentiable ℝ y) (hd : ∀ t, |iteratedDeriv (s.card+1) y t| ≤ D) :
    |y r - y l - quadrature s l r (deriv y)| ≤ D * panelCost s l r := by
  have hq := (poly_cd (Lagrange.interpolate s id (deriv y)) 0).continuous
  have hp := (poly_cd (Lagrange.nodal s (id : ℝ → ℝ)) 0).continuous
  have hi : (∫ t in l..r, deriv y t) = y r - y l :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hy x).hasDerivAt)
      (hf.continuous.intervalIntegrable _ _)
  rw [← hi, ← integrate_interpolate,
    ← intervalIntegral.integral_sub (hf.continuous.intervalIntegrable l r)
      (hq.intervalIntegrable l r)]
  have hi2 : D * panelCost s l r =
      ∫ t in l..r, D / (s.card.factorial : ℝ) * |(Lagrange.nodal s id).eval t| := by
    rw [intervalIntegral.integral_const_mul, panelCost]
    ring
  rw [hi2]
  refine (intervalIntegral.abs_integral_le_integral_abs hl).trans
    (intervalIntegral.integral_mono_on hl ((hf.continuous.sub hq).abs.intervalIntegrable l r)
      ((continuous_const.mul hp.abs).intervalIntegrable l r) ?_)
  rw [iteratedDeriv_succ'] at hd
  exact fun t _ => lagrange_error s (deriv y) D hf hd t


/-- Every derivative of the Nicholson profile feedback has an explicit formula. -/
theorem feedback_deriv {a : ℝ} (ha : 0 < a) (r : ℝ) (n : ℕ) (z : ℝ) :
    iteratedDeriv (n+1) (profileG a r) z =
      a^n * (1 - n*r - r*(a*z)) * Real.exp (a*z) := by
  have hz : HasDerivAt (fun w : ℝ => a*w) a z := by
    simpa using (hasDerivAt_id' z).const_mul a
  induction n generalizing z with
  | zero =>
    have hz2 : HasDerivAt (fun w : ℝ => r*a*w) (r*a) z := by
      simpa using (hasDerivAt_id' z).const_mul (r*a)
    have h := (((hz.exp.sub_const 1).const_mul (1+r)).sub
      (hz2.mul hz.exp)).div_const a
    rw [iteratedDeriv_one]
    change deriv (fun w => ((1+r)*(Real.exp (a*w)-1)-r*a*w*Real.exp (a*w))/a) z = _
    refine h.deriv.trans ?_
    field_simp
    ring
  | succ n ih =>
    have e : iteratedDeriv (n+1) (profileG a r) =
        fun t => a^n * (1 - n*r - r*(a*t)) * Real.exp (a*t) := by
      funext t
      exact ih t (by simpa using (hasDerivAt_id' t).const_mul a)
    have h := (((hz.const_mul r).const_sub (1 - n*r)).const_mul (a^n)).mul hz.exp
    rw [iteratedDeriv_succ, e, Nat.cast_succ, pow_succ]
    refine h.deriv.trans ?_
    ring

/-- Scalar inequalities for finitely many derivative orders. The partition sum
is the ungrouped form of the Bell polynomial recurrence. -/
structure Bounds (a r s b : ℝ) (N : ℕ) (F D : ℕ → ℝ) : Prop where
  first : ∀ u v, u ∈ Icc (-b) 1 → v ∈ Icc (-b) 1 →
    |s*(r*u + profileG a r v)| ≤ D 1
  gain : ∀ j : ℕ, j+1 < N → ∀ z ∈ Icc (-b) (1 : ℝ),
    |s| * |a^j * (1 - j*r - r*(a*z)) * Real.exp (a*z)| ≤ F (j+1)
  step : ∀ m : ℕ, 0 < m → m < N → |s| * (|r| * D m) +
    (∑ c : OrderedFinpartition m, F c.length * ∏ j, D (c.partSize j)) ≤ D (m+1)

/-- Propagate the scalar estimates to the entire trajectory. -/
theorem derivative_bounds {a r s b : ℝ} {N : ℕ} {F D : ℕ → ℝ} {y : ℝ → ℝ}
    (ha : 0 < a) (hb : ∀ t, y t ∈ Icc (-b) 1)
    (hy : ∀ t, HasDerivAt y (s*(r*y t + profileG a r (y (t+1)))) t)
    (hc : ∀ n : ℕ, ContDiff ℝ n y) (H : Bounds a r s b N F D) :
    ∀ n : ℕ, 0 < n → n ≤ N → ∀ t, |iteratedDeriv n y t| ≤ D n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hN t
    obtain _|m := n
    · omega
    have heq : deriv y = fun t => s*(r*y t + profileG a r (y (t+1))) :=
      funext fun t => (hy t).deriv
    by_cases hm : m = 0
    · subst m
      rw [iteratedDeriv_one, heq]
      exact H.first _ _ (hb t) (hb _)
    have hm0 : 0 < m := by omega
    have hg : ContDiff ℝ m (profileG a r) := by unfold profileG; fun_prop
    let g : ℝ → ℝ := fun v => y (v+1)
    have hgc : ContDiff ℝ m g := by
      have h := hc m
      unfold g
      fun_prop
    rw [iteratedDeriv_succ', heq, iteratedDeriv_const_mul_field]
    change |s * iteratedDeriv m (fun z => r * y z + (profileG a r ∘ g) z) t| ≤ _
    rw [iteratedDeriv_fun_add ((contDiff_const (c := r)).mul (hc m)).contDiffAt
      (hg.comp hgc).contDiffAt, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_eq_sum_orderedFinpartition hg.contDiffAt hgc.contDiffAt le_rfl,
      abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg s)) ?_
    rw [mul_add, abs_mul]
    refine le_trans ?_ (H.step m hm0 (by omega))
    refine add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (ih m (by omega) hm0 (by omega) t) (abs_nonneg r)) (abs_nonneg s)) ?_
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg s)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun c _ => ?_)
    rw [abs_mul, Finset.abs_prod, ← mul_assoc]
    have hgain : |s| * |iteratedDeriv c.length (profileG a r) (g t)| ≤ F c.length := by
      have hj := c.length_pos hm0
      have hj' := c.length_le
      generalize c.length = k at *
      obtain _|j := k
      · omega
      rw [feedback_deriv ha]
      exact H.gain j (by omega) _ (hb _)
    refine mul_le_mul hgain (Finset.prod_le_prod (fun _ _ => abs_nonneg _) ?_)
      (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
      ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans hgain)
    intro j _
    have hj := c.partSize_le j
    unfold g
    rw [iteratedDeriv_comp_add_const]
    exact ih _ (by omega) (c.partSize_pos j) (by omega) (t+1)

/-- One quadrature panel. The samples are indexed by exact, possibly
nonuniform, normalized backward times. -/
structure Panel where
  l : ℝ
  r : ℝ
  nodes : Finset ℝ
  ordered : l ≤ r

/-- The residual as a linear functional of states and transformed states. -/
noncomputable def residual (a r s : ℝ) (y : ℝ → ℝ) (p : Panel) : ℝ :=
  y p.r - y p.l - quadrature p.nodes p.l p.r
    (fun t => s * (r * y t + profileG a r (y (t+1))))

noncomputable def cost (D : ℕ → ℝ) (p : Panel) : ℝ :=
  D (p.nodes.card+1) * panelCost p.nodes p.l p.r

noncomputable def obsCost (D : ℕ → ℝ) (w : Finset ℝ) (t : ℝ) : ℝ :=
  D w.card / (w.card.factorial : ℝ) * |(Lagrange.nodal w id).eval t|

/-- An arbitrary signed combination of residuals and the stationarity term. -/
noncomputable def score {ι : Type*} (a r s : ℝ) (y : ℝ → ℝ)
    (I : Finset ι) (P : ι → Panel) (w : ι → ℝ) (μ : ℝ) : ℝ :=
  (∑ i ∈ I, w i * residual a r s y (P i)) + μ * (r * y 0 + profileG a r (y 1))

noncomputable def budget {ι : Type*} (D : ℕ → ℝ)
    (I : Finset ι) (P : ι → Panel) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ I, |w i| * cost D (P i)

/-- A pair of one-sided derivative bounds verified with scalar intervals. -/
def Speed (a r s b rise fall : ℝ) : Prop :=
  ∀ u v, u ∈ Icc (-b) 1 → v ∈ Icc (-b) 1 →
    s*(r*u + profileG a r v) ∈ Icc (-fall) rise

/-- Sample enclosure relative to the bracket at the delayed extremum. -/
def travel (rise fall t z : ℝ) : Set ℝ :=
  Icc (z + min ((t-1)*rise) ((t-1)*(-fall)))
      (z + max ((t-1)*rise) ((t-1)*(-fall)))

theorem travel_bound {a r s b : ℝ} {y : ℝ → ℝ}
    (hb : ∀ t, y t ∈ Icc (-b) 1)
    (hy : ∀ t, HasDerivAt y (s*(r*y t + profileG a r (y (t+1)))) t)
    (rise fall : ℝ) (h : Speed a r s b rise fall) (t : ℝ) :
    y t ∈ travel rise fall t (y 1) := by
  have hx (v : ℝ) := h _ _ (hb v) (hb (v+1))
  have him : Monotone (fun u => y u - u*(-fall)) :=
    monotone_of_hasDerivAt_nonneg
      (f' := fun u => s*(r*y u + profileG a r (y (u+1))) - 1*(-fall))
      (fun u => (hy u).sub ((hasDerivAt_id' u).mul_const (-fall)))
      (fun u => by rw [one_mul]; exact sub_nonneg.mpr (hx u).1)
  have hip : Monotone (fun u => u*rise - y u) :=
    monotone_of_hasDerivAt_nonneg
      (f' := fun u => 1*rise - s*(r*y u + profileG a r (y (u+1))))
      (fun u => ((hasDerivAt_id' u).mul_const rise).sub (hy u))
      (fun u => by rw [one_mul]; exact sub_nonneg.mpr (hx u).2)
  rcases le_total t 1 with ht|ht
  · have ha := hip ht
    have hb' := him ht
    dsimp only at ha hb'
    constructor
    · linarith [min_le_left ((t-1)*rise) ((t-1)*(-fall))]
    · linarith [le_max_right ((t-1)*rise) ((t-1)*(-fall))]
  · have ha := hip ht
    have hb' := him ht
    dsimp only at ha hb'
    constructor
    · linarith [min_le_right ((t-1)*rise) ((t-1)*(-fall))]
    · linarith [le_max_left ((t-1)*rise) ((t-1)*(-fall))]

/-- The constraint system involves only values of the samples at the indicated
nodes and their translates by one, with no regularity assumptions. -/
structure Admissible (a r s b : ℝ) (N : ℕ) (D : ℕ → ℝ) (y : ℝ → ℝ) : Prop where
  box : ∀ t, y t ∈ Icc (-b) 1
  face : y 0 = 1 ∨ y 0 = -b
  stationary : r * y 0 + profileG a r (y 1) = 0
  secant : ∀ rise fall, Speed a r s b rise fall → ∀ t, y t ∈ travel rise fall t (y 1)
  panel : ∀ p : Panel, p.nodes.card < N → |residual a r s y p| ≤ cost D p
  obs : ∀ (w : Finset ℝ), 0 < w.card → w.card ≤ N → ∀ t,
    |y t - (Lagrange.interpolate w id y).eval t| ≤ obsCost D w t

/-- Every normalized stationary trajectory yields simultaneous bounds on
all stencils. -/
theorem admissible_samples {a r s b : ℝ} {N : ℕ} {F D : ℕ → ℝ} {y : ℝ → ℝ}
    (ha : 0 < a) (hb : ∀ t, y t ∈ Icc (-b) 1)
    (hface : y 0 = 1 ∨ y 0 = -b) (hstat : r*y 0 + profileG a r (y 1) = 0)
    (hy : ∀ t, HasDerivAt y (s*(r*y t + profileG a r (y (t+1)))) t)
    (hc : ∀ n : ℕ, ContDiff ℝ n y) (H : Bounds a r s b N F D) :
    Admissible a r s b N D y := by
  have hd := derivative_bounds ha hb hy hc H
  refine ⟨hb,hface,hstat,travel_bound hb hy,?_,?_⟩
  · intro p hp
    have h : ContDiff ℝ p.nodes.card (deriv y) := by
      have h' := hc (p.nodes.card+1)
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at h'
      exact h'.2.2
    have heq : deriv y = fun t => s*(r*y t + profileG a r (y (t+1))) :=
      funext fun t => (hy t).deriv
    have hres := quadrature_error p.nodes _ _ p.ordered y _ h
      (fun t => (hy t).differentiableAt) (hd (p.nodes.card+1) (by omega) hp)
    rw [heq] at hres
    exact hres
  · intro w hw hN t
    exact lagrange_error w y _ (hc _) (hd _ hw hN) t

theorem Admissible.weighted {ι : Type*} {a r s b : ℝ} {N : ℕ} {D : ℕ → ℝ}
    {y : ℝ → ℝ} (H : Admissible a r s b N D y)
    (I : Finset ι) (P : ι → Panel) (w : ι → ℝ) (μ : ℝ)
    (hP : ∀ i ∈ I, (P i).nodes.card < N) :
    |score a r s y I P w μ| ≤ budget D I P w := by
  rw [score, H.stationary, mul_zero, add_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (H.panel _ (hP i hi)) (abs_nonneg _)

/-- In particular a dual vector bounded strictly below the negative error
budget is an exact obstruction to the proposed samples. -/
theorem Admissible.lp_impossible {ι : Type*} {a r s b : ℝ} {N : ℕ} {D : ℕ → ℝ}
    {y : ℝ → ℝ} (H : Admissible a r s b N D y)
    (I : Finset ι) (P : ι → Panel) (w : ι → ℝ) (μ : ℝ)
    (hP : ∀ i ∈ I, (P i).nodes.card < N)
    (hcut : score a r s y I P w μ + budget D I P w < 0) : False := by
  have h := (abs_le.mp (H.weighted I P w μ hP)).1
  linarith

/-- The observation point may be chosen freely. It need not be a true peak.
Rounded interpolation coefficients are permitted with an explicit error. -/
theorem Admissible.off_grid {ι : Type*} {a r s b : ℝ} {N : ℕ} {D : ℕ → ℝ}
    {y : ℝ → ℝ} (H : Admissible a r s b N D y)
    (I : Finset ι) (P : ι → Panel) (w : ι → ℝ) (μ : ℝ)
    (hP : ∀ i ∈ I, (P i).nodes.card < N) (U : Finset ℝ)
    (hU : 0 < U.card) (hUN : U.card ≤ N) (t : ℝ) (coeff : ℝ → ℝ)
    (δ : ℝ) (hδ : ∀ i ∈ U, |(Lagrange.basis U id i).eval t - coeff i| ≤ δ) :
    |y t - ((∑ i ∈ U, y i * coeff i) + score a r s y I P w μ)| ≤
      obsCost D U t + U.card * (max b 1 * δ) + budget D I P w := by
  let f := (Lagrange.interpolate U id y).eval t
  have herr : |f - (∑ i ∈ U, y i * coeff i)| ≤ U.card * (max b 1 * δ) := by
    unfold f
    simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, eval_mul, eval_C]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ U, max b 1 * δ := by
        apply Finset.sum_le_sum
        intro i hi
        have hyi : |y i| ≤ max b 1 := abs_le.mpr
          ⟨(neg_le_neg (le_max_left _ _)).trans (H.box i).1,
            (H.box i).2.trans (le_max_right _ _)⟩
        rw [← mul_sub, abs_mul]
        exact mul_le_mul hyi (hδ i hi) (abs_nonneg _) ((abs_nonneg _).trans hyi)
      _ = _ := by simp
  rw [show y t - ((∑ i ∈ U, y i * coeff i) + score a r s y I P w μ) =
       (y t - f + (f - (∑ i ∈ U, y i * coeff i))) + -score a r s y I P w μ by ring]
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (H.obs U hU hUN t) herr)) ?_)
  rw [abs_neg]
  exact H.weighted I P w μ hP


end Profile

end Nicholson

end

/- ProfileTime.lean -/
section
/-! The exponential time coordinate and variation of constants for phase bounds. -/
open Real Set
noncomputable section
namespace Nicholson.Caps

def vtime (r t : ℝ) := (1 - exp (-r*t))/r

lemma vtime_zero (r : ℝ) : vtime r 0 = 0 := by simp [vtime]

lemma vtime_deriv {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (vtime r) (exp (-r*t)) t := by
  convert (((((hasDerivAt_id' t).const_mul (-r)).exp).const_sub 1).div_const r) using 1 <;> try rfl
  field_simp

lemma vtime_mono {r : ℝ} (hr : 0 < r) : Monotone (vtime r) :=
  monotone_of_hasDerivAt_nonneg (vtime_deriv hr) (fun _ => (exp_pos _).le)

lemma vtime_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) : 0 ≤ vtime r t := by
  simpa only [vtime_zero] using vtime_mono hr ht

lemma one_sub_vtime {r : ℝ} (hr : 0 < r) (t : ℝ) :
    1-r*vtime r t = exp (-r*t) := by
  rw [vtime, mul_div_cancel₀ _ hr.ne']
  ring

lemma vtime_comp {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    vtime r (a+b) = vtime r a + (1-r*vtime r a)*vtime r b := by
  rw [one_sub_vtime hr]
  unfold vtime
  rw [mul_add, exp_add]
  ring

lemma exists_vtime {r v : ℝ} (hr : 0 < r) (hv : 0 ≤ v) (hp : r*v < 1) :
    ∃ t, 0 ≤ t ∧ vtime r t = v := by
  have h : 0 < 1-r*v := by linarith
  refine ⟨-log (1-r*v)/r, div_nonneg (neg_nonneg.mpr
    (log_nonpos h.le (by linarith [mul_nonneg hr.le hv]))) hr.le, ?_⟩
  rw [vtime, show -r * (-log (1-r*v)/r) = log (1-r*v) by field_simp,
    exp_log h, div_eq_iff hr.ne']
  ring

theorem variation_lower {r a b C : ℝ} {y y' : ℝ → ℝ} (hr : 0 < r) (hab : a ≤ b)
    (hd : ∀ t, HasDerivAt y (y' t) t) (hf : ∀ t ∈ Icc a b, r*y t + C ≤ y' t) :
    y a + vtime r (b-a)*C ≤ exp (-r*(b-a))*y b := by
  let g (t : ℝ) := exp (-r*(t-a))*y t - vtime r (t-a)*C
  have hg (t : ℝ) : HasDerivAt g (exp (-r*(t-a))*(y' t - (r*y t + C))) t := by
    have ha := (hasDerivAt_id' t).sub_const a
    convert ((((ha.const_mul (-r)).exp).mul (hd t)).sub
      (((vtime_deriv hr (t-a)).comp t ha).mul_const C)) using 1 <;> try rfl
    ring
  have H : MonotoneOn g (Icc a b) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)).continuousOn
    (fun t _ => (hg t).hasDerivWithinAt)
    (fun t ht => mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hf t (interior_subset ht))))
  have hm := H (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [g, sub_self, mul_zero, exp_zero, one_mul, vtime_zero, zero_mul, sub_zero] at hm
  linarith

theorem variation_upper {r a b C : ℝ} {y y' : ℝ → ℝ} (hr : 0 < r) (hab : a ≤ b)
    (hd : ∀ t, HasDerivAt y (y' t) t) (hf : ∀ t ∈ Icc a b, y' t ≤ r*y t + C) :
    exp (-r*(b-a))*y b ≤ y a + vtime r (b-a)*C := by
  have h := variation_lower (C := -C) hr hab (fun t => (hd t).neg)
    (fun t ht => by rw [Pi.neg_apply]; linarith [hf t ht])
  simp only [Pi.neg_apply] at h
  linarith

end Nicholson.Caps

end
end

/- ProfilePropagation.lean -/
section
/-!
Conditional height bounds in the phase algorithm.
The input functions y and z are the two consecutive delayed samples
in backward physical time. The proof applies to any such complete pair.
-/

open Real Set
noncomputable section
namespace Nicholson.Caps

/-- The loss L is valid whenever the next delayed value is at least p. -/
def Loss (y z : ℝ → ℝ) (A p L : ℝ) : Prop :=
  ∀ t, p ≤ z t → y t ≤ A-L

variable {y z z' J : ℝ → ℝ} {A B p d r r₀ R K L i j : ℝ}

lemma Loss.initial (hy : ∀ t, y t ≤ A) (z : ℝ → ℝ) (p : ℝ) : Loss y z A p 0 :=
  fun t _ => by simpa using hy t

/-- Number of units in the exponential coordinate needed to move from
p+d to p under the worst allowed negative forcing. -/
theorem persistence_interval (hr : 0 < r) (hd : 0 ≤ d) (hK : r*(p+d) < K)
    (hz : ∀ t, HasDerivAt z (z' t) t) (hbound : ∀ t, r*z t-K ≤ z' t)
    {t : ℝ} (h : p+d ≤ z t) :
    ∃ b, t ≤ b ∧ vtime r (b-t) = d/(K-r*p) ∧ ∀ a ∈ Icc t b, p ≤ z a := by
  have hkp : 0 < K-r*p := by linarith [mul_nonneg hr.le hd]
  have hq : r*(d/(K-r*p)) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ hkp]
    linarith
  obtain ⟨u,hu,he⟩ := exists_vtime hr (div_nonneg hd hkp.le) hq
  refine ⟨t+u, by linarith, by rw [add_sub_cancel_left, he], ?_⟩
  intro a ha
  have hv := vtime_mono hr (show a-t ≤ u by linarith [ha.2])
  rw [he, le_div_iff₀ hkp] at hv
  have hvar := variation_lower (C := -K) hr ha.1 hz (fun w _ => by
    simpa only [sub_eq_add_neg] using hbound w)
  apply le_of_mul_le_mul_left _ (exp_pos (-r*(a-t)))
  rw [← one_sub_vtime hr] at hvar ⊢
  linarith only [hv,hvar,h]

/-- Convert a rounded update into a polynomial inequality for the actual
loss increment. No sign assumption on the old height A-L is needed. -/
lemma loss_increment (h₀ : r₀ ≤ r) (hR : r ≤ R) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hd : 0 ≤ d) (hi : 0 < i) (hK : 0 < K-r*p) (hj : j ≤ J p)
    (hcheck : i*(K-min (r₀*p) (R*p)) ≤ d*max 0 (r₀*A+j-R*L)) :
    i ≤ d/(K-r*p)*(r*(A-L)+J p) := by
  have hmin : min (r₀*p) (R*p) ≤ r*p := by
    rcases le_total 0 p with hp | hp
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right h₀ hp)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hR hp)
  have hraw := (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hmin K) hi.le).trans hcheck
  have hs : 0 < r₀*A+j-R*L := by
    by_contra! hn
    rw [max_eq_left hn, mul_zero] at hraw
    exact (mul_pos hi hK).not_ge hraw
  rw [max_eq_right hs.le] at hraw
  rw [div_mul_eq_mul_div, le_div_iff₀ hK]
  exact hraw.trans (mul_le_mul_of_nonneg_left
    (by linarith [mul_le_mul_of_nonneg_right h₀ hA, mul_le_mul_of_nonneg_right hR hL]) hd)

/-- One certified iteration of the first loop in phase. -/
theorem Loss.step (h : Loss y z A p L)
    (hr : 0 < r) (h₀ : r₀ ≤ r) (hR : r ≤ R) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hd : 0 ≤ d) (hp : -B ≤ p) (hp' : p+d ≤ A) (hK : R*A < K)
    (hy : ∀ t, HasDerivAt y (r*y t + J (z t)) t)
    (hz : ∀ t, HasDerivAt z (z' t) t) (hbound : ∀ t, r*z t-K ≤ z' t)
    (hbox : ∀ t, z t ∈ Icc (-B) A) (hm : MonotoneOn J (Icc (-B) A))
    (hj : j ≤ J p) (hcheck : i*(K-min (r₀*p) (R*p)) ≤ d*max 0 (r₀*A+j-R*L)) :
    Loss y z A (p+d) (L+i) := by
  intro t ht
  rcases le_or_gt i 0 with hi | hi
  · linarith [h t (by linarith)]
  have hK' := (mul_le_mul_of_nonneg_left hp' hr.le).trans_lt
    ((mul_le_mul_of_nonneg_right hR hA).trans_lt hK)
  obtain ⟨b,hb,he,hz'⟩ := persistence_interval hr hd hK' hz hbound ht
  have hinc := loss_increment h₀ hR hA hL hd hi
    (show 0 < K-r*p by linarith [mul_nonneg hr.le hd]) hj hcheck
  have hav := variation_lower (C := J p) hr hb hy (fun a ha =>
    add_le_add_right (hm ⟨hp,by linarith⟩ (hbox a) (hz' a ha)) _)
  have hend := hav.trans (mul_le_mul_of_nonneg_left
    (h b (hz' b (right_mem_Icc.mpr hb))) (exp_pos _).le)
  rw [← one_sub_vtime hr,he] at hend
  linarith only [hend,hinc]

/-- A passed conditional cut provides the local speed bound at any
trajectory point at or above the test height. -/
theorem Loss.speed {l V : ℝ} (h : Loss y z A p L) (hp : p ∈ Icc (-B) A)
    (hbox : ∀ t, z t ∈ Icc (-B) A) (hm : MonotoneOn J (Icc (-B) A))
    (hV : J p ≤ V) (hcut : A-L < l) :
    ∀ t, l ≤ y t → J (z t) ≤ V := by
  intro t ht
  exact (hm (hbox t) hp (le_of_not_ge fun hz => by linarith [h t hz])).trans hV


variable {l u V w w' ε : ℝ}

/-- Lower bound for the first passage time to height l. The bound
is vacuously true if the height is never reached. -/
def Passage (r : ℝ) (y : ℝ → ℝ) (l w : ℝ) : Prop :=
  ∀ t, 0 ≤ t → l ≤ y t → w ≤ vtime r t

lemma Passage.initial (hr : 0 < r) (y : ℝ → ℝ) (l : ℝ) :
    Passage r y l 0 := fun _ ht _ => vtime_nonneg hr ht

lemma last_crossing {b : ℝ} (hy : Continuous y) (hb : 0 ≤ b)
    (h₀ : y 0 ≤ l) (h₁ : l ≤ y b) :
    ∃ a ∈ Icc 0 b, y a = l ∧ ∀ t ∈ Icc a b, l ≤ y t := by
  have he : (Icc 0 b ∩ {t | y t = l}).Nonempty := by
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hb hy.continuousOn
      (show l ∈ Icc (y 0) (y b) from ⟨h₀,h₁⟩)
    exact ⟨t,ht,he⟩
  obtain ⟨a,⟨ha,ha'⟩,hma⟩ := (isCompact_Icc.inter_right
    (isClosed_eq hy continuous_const)).exists_isMaxOn he (continuousOn_id)
  change y a = l at ha'
  refine ⟨a,ha,ha',?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc ht.2 hy.continuousOn
    (show l ∈ Icc (y t) (y b) from ⟨hlt.le,h₁⟩)
  have hxa : x ≤ a := hma (a := x) ⟨⟨ha.1.trans (ht.1.trans hx.1), hx.2⟩, hxe⟩
  have hta := le_antisymm (hx.1.trans hxa) ht.1
  exact hlt.ne (hta ▸ ha')

/-- Composition is monotone in the first elapsed time, even when
the upper speed used in the checker has been clipped to ε. -/
lemma passage_increment {a b : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hlu : l ≤ u) (hε : 0 < ε)
    (hab : a ≤ b) (ha : w ≤ vtime r a)
    (hinc : u-l ≤ vtime r (b-a)*(r*u+V))
    (hcheck : (w'-w)*max ε (R*u+V) ≤ (1-R*w)*(u-l)) :
    w' ≤ vtime r b := by
  have hv := vtime_nonneg hr (sub_nonneg.mpr hab)
  have hpos : 0 ≤ 1-r*w := by
    have h := one_sub_vtime hr a
    linarith [exp_pos (-r*a),mul_le_mul_of_nonneg_left ha hr.le]
  have hvel : r*u+V ≤ max ε (R*u+V) :=
    (add_le_add_left (mul_le_mul_of_nonneg_right hR hu) _).trans (le_max_right _ _)
  have hs := hcheck.trans ((mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hR hw) 1) (sub_nonneg.mpr hlu)).trans
    (mul_le_mul_of_nonneg_left (hinc.trans (mul_le_mul_of_nonneg_left hvel hv)) hpos))
  rw [← mul_assoc] at hs
  have hs' := le_of_mul_le_mul_right hs (lt_of_lt_of_le hε (le_max_left _ _))
  have hcomp := vtime_comp hr a (b-a)
  rw [add_sub_cancel] at hcomp
  have hlate : 0 ≤ 1 - r * vtime r (b-a) := by rw [one_sub_vtime hr]; exact (exp_pos _).le
  linarith only [hs', hcomp, mul_le_mul_of_nonneg_right ha hlate]

/-- The second loop of phase. The displayed check is polynomial after
the choice of the clipped speed, and allows downward time rounding. -/
theorem Passage.step (h : Passage r y l w)
    (hr : 0 < r) (hR : r ≤ R) (hw : 0 ≤ w) (hu : 0 ≤ u) (hlu : l ≤ u)
    (hε : 0 < ε) (h₀ : y 0 ≤ l)
    (hy : ∀ t, HasDerivAt y (r*y t + J (z t)) t)
    (hspeed : ∀ t, l ≤ y t → J (z t) ≤ V)
    (hcheck : (w'-w)*max ε (R*u+V) ≤ (1-R*w)*(u-l)) :
    Passage r y u w' := by
  intro b hb hbu
  have hc : Continuous y := continuous_iff_continuousAt.mpr (fun t => (hy t).continuousAt)
  obtain ⟨a,ha,he,haf⟩ := last_crossing hc hb h₀ (hlu.trans hbu)
  have hv := variation_upper (C := V) hr ha.2 hy
    (fun t ht => add_le_add_right (hspeed t (haf t ht)) _)
  have hs := (mul_le_mul_of_nonneg_left hbu (exp_pos _).le).trans hv
  rw [← one_sub_vtime hr, he] at hs
  exact passage_increment hr hR hw hu hlu hε ha.2 (h a ha.1 he.ge)
    (by linarith only [hs]) hcheck


open MeasureTheory
variable {s H C C' I : ℝ}

lemma exp_integral (hr : 0 < r) {a b : ℝ} (hab : a ≤ b) (C : ℝ) :
    (∫ t in Icc a b, exp (-r*t)*C) = (vtime r b-vtime r a)*C := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_mul_const]
  have h : Continuous (fun t => exp (-r*t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => vtime_deriv hr t) (h.intervalIntegrable _ _)]

/-- A single step of height C starting when transformed time reaches w.
Its integral in ordinary time, weighted by the integrating factor, is
bounded by (H-w)*C including the case where w lies beyond the horizon. -/
theorem step_mass (hr : 0 < r) (hs : 0 ≤ s) (hH : vtime r s ≤ H)
    (hw : w ∈ Icc 0 H) (hC : 0 ≤ C) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Icc 0 s) ∧
      (∫ t in Icc 0 s, g t) ≤ (H-w)*C ∧ (∀ t, 0 ≤ g t) ∧
      ∀ t, w ≤ vtime r t → g t = exp (-r*t)*C := by
  have hmono : StrictMono (vtime r) := strictMono_of_deriv_pos (fun t =>
    by rw [(vtime_deriv hr t).deriv]; exact exp_pos _)
  have hp : r*min w (vtime r s) < 1 := by
    linarith only [one_sub_vtime hr s,exp_pos (-r*s),
      mul_le_mul_of_nonneg_left (min_le_right w (vtime r s)) hr.le]
  obtain ⟨a,ha,he⟩ := exists_vtime hr (le_min hw.1 (vtime_nonneg hr hs)) hp
  have has : a ≤ s := hmono.le_iff_le.mp (he.trans_le (min_le_right _ _))
  have hc : Continuous (fun t => exp (-r*t)*C) := by fun_prop
  refine ⟨(Ici a).indicator (fun t => exp (-r*t)*C),
    (hc.integrableOn_Icc).indicator measurableSet_Ici, ?_, ?_, ?_⟩
  · have hset : Icc 0 s ∩ Ici a = Icc a s := by
      ext t
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ha.trans h.1,h.2⟩,h.1⟩⟩
    rw [setIntegral_indicator measurableSet_Ici,hset,exp_integral hr has,he]
    apply mul_le_mul_of_nonneg_right _ hC
    rcases min_choice w (vtime r s) with h | h <;> rw [h] <;> linarith [hw.2]
  · intro t
    exact Set.indicator_nonneg (fun u _ => mul_nonneg (exp_pos _).le hC) _
  · intro t ht
    exact Set.indicator_of_mem (show t ∈ Ici a from
      hmono.le_iff_le.mp (he.trans_le ((min_le_left _ _).trans ht))) _

/-- Invariant for the integral of the staircase. Above the current
height l the current endpoint bound C is retained, to permit adding
just the difference between consecutive upper bounds. -/
def Stair (r s : ℝ) (y J : ℝ → ℝ) (l C I : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, IntegrableOn f (Icc 0 s) ∧ (∫ t in Icc 0 s, f t) ≤ I ∧
    ∀ t ∈ Icc 0 s, (y t ≤ l → exp (-r*t)*J (y t) ≤ f t) ∧
      (l ≤ y t → exp (-r*t)*C ≤ f t)

lemma Stair.initial (hr : 0 < r) (hs : 0 ≤ s) (hH : vtime r s ≤ H)
    (hC : 0 ≤ C) (hl : l ∈ Icc (-B) A) (hbox : ∀ t, y t ∈ Icc (-B) A)
    (hm : MonotoneOn J (Icc (-B) A)) (hJ : J l ≤ C) :
    Stair r s y J l C (H*C) := by
  have hc : Continuous (fun t => exp (-r*t)*C) := by fun_prop
  refine ⟨_,hc.integrableOn_Icc,?_,fun t _ => ⟨fun ht =>
    mul_le_mul_of_nonneg_left ((hm (hbox t) hl ht).trans hJ) (exp_pos _).le,
    fun _ => le_rfl⟩⟩
  rw [exp_integral hr hs,vtime_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right hH hC

theorem Stair.step (h : Stair r s y J l C I)
    (hr : 0 < r) (hs : 0 ≤ s) (hH : vtime r s ≤ H)
    (hw : w ∈ Icc 0 H) (hp : Passage r y l w) (hlu : l ≤ u)
    (hu : u ∈ Icc (-B) A) (hbox : ∀ t, y t ∈ Icc (-B) A)
    (hm : MonotoneOn J (Icc (-B) A)) (hCJ : J u ≤ C') (hC : C ≤ C') :
    Stair r s y J u C' (I+(H-w)*(C'-C)) := by
  obtain ⟨f,hf,hI,hf'⟩ := h
  obtain ⟨g,hg,hg',hg₀,hgw⟩ := step_mass hr hs hH hw (sub_nonneg.mpr hC)
  refine ⟨f+g,hf.add hg,?_,?_⟩
  · simp only [Pi.add_apply]; rw [integral_add hf hg]
    exact add_le_add hI hg'
  intro t ht
  rw [Pi.add_apply]
  have high (hl : l ≤ y t) : exp (-r*t)*C' ≤ f t + g t := by
    rw [hgw t (hp t ht.1 hl)]
    linarith only [(hf' t ht).2 hl]
  refine ⟨fun htu => ?_,fun hut => high (hlu.trans hut)⟩
  rcases le_total (y t) l with hl | hl
  · exact ((hf' t ht).1 hl).trans (le_add_of_nonneg_right (hg₀ t))
  · exact (mul_le_mul_of_nonneg_left ((hm (hbox t) hu htu).trans hCJ)
      (exp_pos _).le).trans (high hl)

theorem Stair.finish (h : Stair r s y J A C I) (hs : 0 ≤ s)
    (hbox : ∀ t, y t ≤ A) (hc : Continuous (fun t => J (y t))) :
    (∫ t in (0 : ℝ)..s, exp (-r*t)*J (y t)) ≤ I := by
  obtain ⟨f,hf,hI,hf'⟩ := h
  have hg : Continuous (fun t => exp (-r*t)*J (y t)) :=
    Continuous.mul (by fun_prop) hc
  rw [intervalIntegral.integral_of_le hs, ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_mono_on hg.integrableOn_Icc hf measurableSet_Icc
    (fun t ht => (hf' t ht).1 (hbox t))).trans hI

end Nicholson.Caps

end
end

/- ProfileClose.lean -/
section
/-!
The two stationary faces, finite stencil feasibility and global attraction.
All quantifiers over the candidate sample vector have finite index sets.
The choice of the amplitude may depend on the limiting trajectories.
-/
open Real Set Filter Topology
noncomputable section
namespace Nicholson.Profile

/-- Touch either face of the common enclosure. Both limiting trajectories
are bounded by it. The minimizing face need not be unique. -/
theorem touching {K m M A : ℝ} {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 A))
    (hm : m < K) (hmA : K-m ≤ A) (hMA : M-K ≤ b A * A) :
    ∃ a ∈ Ioc 0 A, K-m ≤ a ∧ M-K ≤ b a * a ∧
      (K-m = a ∨ M-K = b a * a) := by
  let f : ℝ → ℝ := fun a => min (a-(K-m)) (b a * a-(M-K))
  have Apos : 0 ≤ A := (sub_pos.mpr hm).le.trans hmA
  have hf : ContinuousOn f (Icc 0 A) := by
    unfold f; fun_prop
  have hf0 : f 0 < 0 := (min_le_left _ _).trans_lt (by linarith)
  have hfA : 0 ≤ f A := le_min (by linarith) (by linarith)
  obtain ⟨a,⟨ha,hA⟩,he⟩ := intermediate_value_Icc Apos hf
    (show 0 ∈ Icc (f 0) (f A) from ⟨hf0.le,hfA⟩)
  have hapos := lt_of_le_of_ne ha (by intro h; subst a; exact hf0.ne he)
  unfold f at he
  obtain ⟨hl,hu⟩ := le_min_iff.mp he.ge
  refine ⟨a,⟨hapos,hA⟩, by linarith, by linarith, ?_⟩
  rcases min_choice (a-(K-m)) (b a*a-(M-K)) with h|h
  · left; linarith
  · right; linarith

/-- An ordinary finite sampling design. Times may include off-grid targets. -/
structure Grid where
  times : Finset ℝ
  panels : Finset ℕ
  panel : ℕ → Panel
  observations : Finset ℕ
  target : ℕ → ℝ
  stencil : ℕ → Finset ℝ

/-- All queried data are present, and derivative bounds cover their orders. -/
structure Grid.Valid (g : Grid) (N : ℕ) : Prop where
  origin : 0 ∈ g.times
  delayed : 1 ∈ g.times
  panel_order : ∀ i ∈ g.panels, (g.panel i).nodes.card < N
  ends : ∀ i ∈ g.panels, (g.panel i).l ∈ g.times ∧ (g.panel i).r ∈ g.times
  samples : ∀ i ∈ g.panels, ∀ t ∈ (g.panel i).nodes, t ∈ g.times ∧ t+1 ∈ g.times
  obs_order : ∀ i ∈ g.observations, 0 < (g.stencil i).card ∧ (g.stencil i).card ≤ N
  query : ∀ i ∈ g.observations, g.target i ∈ g.times
  points : ∀ i ∈ g.observations, g.stencil i ⊆ g.times

def Grid.atTime (g : Grid) (v : ↥g.times → ℝ) (t : ℝ) : ℝ :=
  if ht : t ∈ g.times then v ⟨t,ht⟩ else 0

/-- A purely finite-dimensional feasibility problem in the sample values. -/
structure Grid.Feasible (g : Grid) (a r s b : ℝ) (D : ℕ → ℝ) (v : ↥g.times → ℝ) : Prop where
  box : ∀ j, v j ∈ Icc (-b) 1
  face : g.atTime v 0 = 1 ∨ g.atTime v 0 = -b
  stationary : r*g.atTime v 0 + profileG a r (g.atTime v 1) = 0
  secant : ∀ rise fall, Speed a r s b rise fall → ∀ t ∈ g.times,
    g.atTime v t ∈ travel rise fall t (g.atTime v 1)
  panel : ∀ i ∈ g.panels,
    |residual a r s (g.atTime v) (g.panel i)| ≤ cost D (g.panel i)
  obs : ∀ i ∈ g.observations,
    |g.atTime v (g.target i) -
      (Lagrange.interpolate (g.stencil i) id (g.atTime v)).eval (g.target i)| ≤
      obsCost D (g.stencil i) (g.target i)

theorem Grid.restrict {g : Grid} {a r s b : ℝ} {N : ℕ} {D : ℕ → ℝ} {y : ℝ → ℝ}
    (V : g.Valid N) (H : Admissible a r s b N D y) :
    g.Feasible a r s b D (fun t => y t) := by
  let v : ↥g.times → ℝ := fun t => y t
  have hv : ∀ t ∈ g.times, g.atTime v t = y t := by
    intro t ht
    simp [Grid.atTime, ht, v]
  change g.Feasible a r s b D v
  refine ⟨fun j => H.box j, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv _ V.origin]
    exact H.face
  · rw [hv _ V.origin, hv _ V.delayed]
    exact H.stationary
  · intro rise fall hh t ht
    rw [hv t ht, hv _ V.delayed]
    exact H.secant rise fall hh t
  · intro i hi
    have eq : residual a r s (g.atTime v) (g.panel i) = residual a r s y (g.panel i) := by
      unfold residual quadrature
      rw [hv _ (V.ends i hi).1, hv _ (V.ends i hi).2]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only
      rw [hv j (V.samples i hi j hj).1, hv (j+1) (V.samples i hi j hj).2]
    rw [eq]
    exact H.panel _ (V.panel_order i hi)
  · intro i hi
    have e : Lagrange.interpolate (g.stencil i) id (g.atTime v) =
        Lagrange.interpolate (g.stencil i) id y := by
      simp only [Lagrange.interpolate_apply]
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [hv j (V.points i hi hj)]
    rw [e, hv _ (V.query i hi)]
    exact H.obs _ (V.obs_order i hi).1 (V.obs_order i hi).2 _

/-- Data required for the finite contradiction at one amplitude.
The last condition is the inequality that the profile propagation or
the signed LP dual needs to establish. -/
def Eliminated (a r s b : ℝ) : Prop :=
  ∃ (N : ℕ) (F D : ℕ → ℝ) (g : Grid), Bounds a r s b N F D ∧
    g.Valid N ∧ ∀ v, ¬ g.Feasible a r s b D v

theorem eliminate_face {c τ a b : ℝ} {x : ℝ → ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (ha : 0 < a) (hd : Entire (1+c) τ x) (hx : ∀ t, 1+c-x t ∈ Icc (-b*a) a)
    (he : 1+c-x 0 = a ∨ 1+c-x 0 = -b*a) (H : Eliminated a c⁻¹ (c*τ) b) : False := by
  obtain ⟨N,F,D,g,B,V,h⟩ := H
  obtain ⟨y,hb,hf,hs,hy,hc'⟩ := profile_faces hc hτ ha hd hx he
  exact h _ (Grid.restrict V (admissible_samples ha hb hf hs hy hc' B))

/-- Reduction to a continuous amplitude shape and its pointwise numerical
certificates for one actual limiting interval. -/
theorem eliminate_extremes {c τ m M A : ℝ} {l u b : ℝ → ℝ}
    (hc : 0 < c) (hτ : 0 < τ) (H : Extremes (1+c) τ m M l u)
    (hb : ContinuousOn b (Icc 0 A)) (hmA : 1+c-m ≤ A) (hMA : M-(1+c) ≤ b A * A)
    (he : ∀ a ∈ Ioc 0 A, Eliminated a c⁻¹ (c*τ) (b a)) : False := by
  obtain ⟨a,ha,hl,hu,hes⟩ := touching hb H.lo hmA hMA
  have hh : ∀ z ∈ Icc m M, 1+c-z ∈ Icc (-b a*a) a := by
    rintro z ⟨hlz,huz⟩
    constructor <;> linarith
  rcases hes with heq | heq
  · exact eliminate_face hc hτ ha.1 H.ld (fun t => hh _ (H.lb t))
      (Or.inl (by rw [H.lm, heq])) (he a ha)
  · exact eliminate_face hc hτ ha.1 H.ud (fun t => hh _ (H.ub t))
      (Or.inr (by rw [H.uM]; linarith)) (he a ha)

/-- Convergence from upper caps and a covering family of finite tests. -/
theorem converges {c τ A : ℝ} {b x : ℝ → ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hx : Positive x) (hd : Equation (1+c) τ x)
    (hb : ContinuousOn b (Icc 0 A))
    (hcap : ∀ m M l u, Extremes (1+c) τ m M l u →
      1+c-m ≤ A ∧ M-(1+c) ≤ b A * A)
    (he : ∀ a ∈ Ioc 0 A, Eliminated a c⁻¹ (c*τ) (b a)) :
    Tendsto x atTop (𝓝 (1+c)) := by
  by_contra hn
  obtain ⟨m,M,l,u,H⟩ := extremes_of_not_convergent (by linarith : 0 < 1+c) hτ hx hd hn
  obtain ⟨h1,h2⟩ := hcap _ _ _ _ H
  exact eliminate_extremes hc hτ H hb h1 h2 he


/-- Elementary initial one-delay caps from nonnegative forcing and the
absolute maximum of the birth term. Tighter caps may be substituted. -/
theorem initial_caps {K τ m M : ℝ} {l u : ℝ → ℝ} (hτ : 0 < τ)
    (H : Extremes K τ m M l u) :
    K-m ≤ (1-exp (-τ))*K ∧ M-K ≤ (1-exp (-τ))*(exp (K-1)-K) := by
  have h1 := force_lower (x := l) (f := fun t => birth K (l (t-τ)))
    (B := 0) (show -τ ≤ 0 by linarith) (fun t _ => H.ld t)
    (fun t _ => mul_nonneg (H.pos.trans_le (H.lb _).1).le (exp_pos _).le)
  have h2 := force_upper (x := u) (f := fun t => birth K (u (t-τ)))
    (B := exp (K-1)) (show -τ ≤ 0 by linarith) (fun t _ => H.ud t)
    (fun t _ => birth_cap K _)
  rw [H.lm, sub_zero] at h1
  rw [H.uM, sub_zero] at h2
  constructor
  · linarith [mul_le_mul_of_nonneg_left H.lprev.le (exp_pos (-τ)).le]
  · linarith [mul_le_mul_of_nonneg_left H.uprev.le (exp_pos (-τ)).le]

/-- Split off the small complete trajectories. The threshold R is an
amplitude, and X is the resulting absolute bound in the unscaled state.
The shape b is required to be nondecreasing only below the split. -/
theorem eliminate_split {c τ m M A R X : ℝ} {l u b : ℝ → ℝ}
    (hc : 0 < c) (hτ : 0 < τ) (H : Extremes (1+c) τ m M l u)
    (hb : ContinuousOn b (Icc 0 A)) (hmA : 1+c-m ≤ A) (hMA : M-(1+c) ≤ b A * A)
    (hbR : MonotoneOn b (Icc 0 R)) (hR : 1 ≤ b R) (hX : b R * R ≤ X)
    (hsmall : ∀ y : ℝ → ℝ, Entire (1+c) τ y → (∀ t, |1+c-y t| ≤ X) →
      ∀ t, y t = 1+c)
    (he : ∀ a ∈ Ioc 0 A, R < a → Eliminated a c⁻¹ (c*τ) (b a)) : False := by
  obtain ⟨a,ha,hl,hu,hes⟩ := touching hb H.lo hmA hMA
  have hh : ∀ z ∈ Icc m M, 1+c-z ∈ Icc (-b a*a) a := by
    rintro z ⟨hlz,huz⟩
    constructor <;> linarith
  by_cases h : a ≤ R
  · have hr := ha.1.le.trans h
    have haX : a ≤ X := h.trans ((le_mul_of_one_le_left hr hR).trans hX)
    have hab : b a*a ≤ X := calc
      _ ≤ b R*a := mul_le_mul_of_nonneg_right
        (hbR ⟨ha.1.le,h⟩ ⟨hr,le_rfl⟩ h) ha.1.le
      _ ≤ b R*R := mul_le_mul_of_nonneg_left h (by linarith)
      _ ≤ X := hX
    have hlt : ∀ t, |1+c-l t| ≤ X := by
      intro t
      obtain ⟨h1,h2⟩ := hh _ (H.lb t)
      exact abs_le.mpr ⟨by linarith, h2.trans haX⟩
    exact H.lo.ne (H.lm.symm.trans (hsmall l H.ld hlt 0))
  have hel := he a ha (lt_of_not_ge h)
  rcases hes with heq | heq
  · exact eliminate_face hc hτ ha.1 H.ld (fun t => hh _ (H.lb t))
      (Or.inl (by rw [H.lm, heq])) hel
  · exact eliminate_face hc hτ ha.1 H.ud (fun t => hh _ (H.ub t))
      (Or.inr (by rw [H.uM]; linarith)) hel

theorem converges_split {c τ A R X : ℝ} {b x : ℝ → ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hx : Positive x) (hd : Equation (1+c) τ x)
    (hb : ContinuousOn b (Icc 0 A))
    (hcap : ∀ m M l u, Extremes (1+c) τ m M l u →
      1+c-m ≤ A ∧ M-(1+c) ≤ b A * A)
    (hbR : MonotoneOn b (Icc 0 R)) (hR : 1 ≤ b R) (hX : b R * R ≤ X)
    (hsmall : ∀ y : ℝ → ℝ, Entire (1+c) τ y → (∀ t, |1+c-y t| ≤ X) →
      ∀ t, y t = 1+c)
    (he : ∀ a ∈ Ioc 0 A, R < a → Eliminated a c⁻¹ (c*τ) (b a)) :
    Tendsto x atTop (𝓝 (1+c)) := by
  by_contra hn
  obtain ⟨m,M,l,u,H⟩ := extremes_of_not_convergent (by linarith : 0 < 1+c) hτ hx hd hn
  obtain ⟨h1,h2⟩ := hcap _ _ _ _ H
  exact eliminate_split hc hτ H hb h1 h2 hbR hR hX hsmall he

end Nicholson.Profile
end

end

/- LargeCaps.lean -/
section
/-!
Initial enclosures and the two signed backward-time signals in
mrcoven94's PR 666, finite initial bounds. The two signs can refer
to different entire limiting trajectories.
-/

noncomputable section
open Real Set
namespace Nicholson.Caps

variable {c τ m M : ℝ} {l u : ℝ → ℝ}

/-- The second iterate of the limiting-interval bound. It remains valid
even before the lower endpoint is known to be on the decreasing branch. -/
theorem second_lower (hc : 0 < c) (ht : 0 < τ)
    (H : Extremes (1+c) τ m M l u) {d : ℝ} (hu : M-(1+c) ≤ d) :
    1+c-m ≤ (1-exp (-τ))*(1+c - birth (1+c) (1+c+d)) := by
  have h1 : 1 ≤ l (-τ) := by linarith only [H.lprev,hc]
  have h2 : 1 ≤ M := h1.trans (H.lb _).2
  have h3 := birth_anti (1+c) h1 h2 (H.lb (-τ)).2
  rw [H.lstat] at h3
  have h4 : birth (1+c) (1+c+d) ≤ birth (1+c) M :=
    birth_anti _ h2 (by show 1 ≤ 1+c+d; linarith only [h2,hu]) (by linarith only [hu])
  have h5 : ∀ z ∈ Icc m M, birth (1+c) (1+c+d) ≤ birth (1+c) z := by
    intro z hz
    rcases lt_or_ge z (1+c) with h|h
    · exact h4.trans (h3.trans (hz.1.trans
        (birth_grow (H.pos.trans_le hz.1) h).le))
    · have hz' : 1 ≤ z := by linarith only [hc,h]
      exact h4.trans (birth_anti _ hz' h2 hz.2)
  have hv := force_lower (x := l) (f := fun t => birth (1+c) (l (t-τ)))
    (B := birth (1+c) (1+c+d)) (show -τ ≤ 0 by linarith) (fun t _ => H.ld t)
    (fun t _ => h5 _ (H.lb (t-τ)))
  rw [H.lm,sub_zero] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left H.lprev.le (exp_pos (-τ)).le]

theorem second_upper (ht : 0 < τ)
    (H : Extremes (1+c) τ m M l u) {a : ℝ} (ha : a ≤ c) (hl : 1+c-m ≤ a) :
    M-(1+c) ≤ (1-exp (-τ))*(birth (1+c) (1+c-a) - (1+c)) := by
  have h1 : 1 ≤ 1+c-a := by linarith
  have h2 : ∀ z ∈ Icc m M, birth (1+c) z ≤ birth (1+c) (1+c-a) := by
    intro z hz
    have h3 : 1+c-a ≤ z := by linarith only [hl,hz.1]
    exact birth_anti _ h1 (h1.trans h3) h3
  have hv := force_upper (x := u) (f := fun t => birth (1+c) (u (t-τ)))
    (B := birth (1+c) (1+c-a)) (show -τ ≤ 0 by linarith) (fun t _ => H.ud t)
    (fun t _ => h2 _ (H.ub (t-τ)))
  rw [H.uM,sub_zero] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left H.uprev.le (exp_pos (-τ)).le]

/-- One use of the crude cap and one use of the sharper iterated cap suffice
to enter the decreasing range if either of the two displayed tests passes. -/
theorem init (hc : 0 < c) (ht : 0 < τ) (H : Extremes (1+c) τ m M l u)
    {a d : ℝ} (ha : a ≤ c)
    (hl : (1-exp (-τ))*(1+c) ≤ a ∨
      (1-exp (-τ))*(1+c - birth (1+c) (1+c+(1-exp (-τ))*(exp c-(1+c)))) ≤ a)
    (hu : (1-exp (-τ))*(birth (1+c) (1+c-a)-(1+c)) ≤ d) :
    1+c-m ≤ a ∧ M-(1+c) ≤ d := by
  obtain ⟨h₁,h₂⟩ := Profile.initial_caps ht H
  rw [show 1+c-1 = c by ring] at h₂
  have hm : 1+c-m ≤ a := hl.elim (fun h => h₁.trans h)
    (fun h => (second_lower hc ht H h₂).trans h)
  exact ⟨hm,(second_upper ht H ha hm).trans hu⟩

def signedG (σ r z : ℝ) := σ * profileG 1 r (σ*z)

theorem signedG_birth (hc : 0 < c) (σ z : ℝ) :
    signedG σ c⁻¹ z = σ*c⁻¹*(birth (1+c) (1+c-σ*z)-(1+c)) := by
  unfold signedG profileG birth
  rw [show 1+c-(1+c-σ*z) = σ*z by ring]
  simp only [one_mul,mul_one,div_one]
  field_simp
  ring

theorem gain_decreases {r R : ℝ} (h : r ≤ R) (z : ℝ) :
    profileG 1 R z ≤ profileG 1 r z := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (exp_pos z).le
  rw [← Real.exp_add,neg_add_cancel,exp_zero] at hh
  have h' := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-exp z+z*exp z by linarith)
  unfold profileG
  simp only [one_mul,mul_one,div_one]
  linarith only [h']

theorem signedG_order {r₀ r R : ℝ} (hl : r₀ ≤ r) (hu : r ≤ R) (z : ℝ) :
    signedG 1 R z ≤ signedG 1 r z ∧ signedG 1 r z ≤ signedG 1 r₀ z ∧
    signedG (-1) r₀ z ≤ signedG (-1) r z ∧ signedG (-1) r z ≤ signedG (-1) R z := by
  simp only [signedG,one_mul,neg_mul]
  exact ⟨gain_decreases hu z, gain_decreases hl z, neg_le_neg (gain_decreases hl (-z)),
    neg_le_neg (gain_decreases hu (-z))⟩

structure Signal (r s A B D : ℝ) (y J : ℝ → ℝ) : Prop where
  hr : 0 < r
  hs : 0 < s
  hA : 0 ≤ A
  hB : 0 ≤ B
  hD : 0 ≤ D
  h0 : y 0 = -D
  hP : 0 ≤ y s
  hstat : J (y s) = r*D
  hbound : ∀ t, y t ∈ Icc (-B) A
  hderiv : ∀ t, HasDerivAt y (r*y t + J (y (t+s))) t
  hJ : MonotoneOn J (Icc (-B) A)
  hJ0 : J 0 = 0

def backwards (c σ : ℝ) (x : ℝ → ℝ) (t : ℝ) := σ*(1+c - x (-c⁻¹*t))

theorem backwards_deriv {σ : ℝ} (hc : 0 < c) (hσ : σ = 1 ∨ σ = -1)
    {x : ℝ → ℝ} (hd : Entire (1+c) τ x) (t : ℝ) :
    HasDerivAt (backwards c σ x)
      (c⁻¹*backwards c σ x t + signedG σ c⁻¹ (backwards c σ x (t+c*τ))) t := by
  have ht : HasDerivAt (fun z => -c⁻¹*z) (-c⁻¹) t :=
    ((hasDerivAt_id' t).const_mul _).congr_deriv (mul_one _)
  have hy := (((hd (-c⁻¹*t)).comp t ht).const_sub (1+c)).const_mul σ
  have he : 1+c-σ*backwards c σ x (t+c*τ) = x (-c⁻¹*t-τ) := by
    unfold backwards
    rw [show -c⁻¹*(t+c*τ) = -c⁻¹*t-τ by field_simp; ring]
    rcases hσ with rfl|rfl <;> ring
  rw [signedG_birth hc,he]
  apply hy.congr_deriv
  unfold backwards
  ring

/-- Signed backwards orbit at the larger population face. -/
theorem upper_signal (hc : 0 < c) (ht : 0 < τ) (H : Extremes (1+c) τ m M l u)
    {a d : ℝ} (ha : a ≤ c) (hl : 1+c-m ≤ a) (hu : M-(1+c) ≤ d) :
    Signal c⁻¹ (c*τ) a d (M-(1+c)) (backwards c 1 u) (signedG 1 c⁻¹) := by
  have hs : backwards c 1 u (c*τ) = 1+c-u (-τ) := by
    unfold backwards
    rw [one_mul,show -c⁻¹ * (c*τ) = -τ by field_simp]
  refine ⟨inv_pos.mpr hc,mul_pos hc ht,by linarith only [hl,H.lo],
    by linarith only [hu,H.hi],(sub_pos.mpr H.hi).le,?_,?_,?_,?_,
    backwards_deriv hc (Or.inl rfl) H.ud,?_,?_⟩
  · simp [backwards,H.uM]
  · rw [hs]; exact (sub_pos.mpr H.uprev).le
  · rw [hs,signedG_birth hc,one_mul,one_mul,sub_sub_cancel,H.ustat]
  · intro t
    have h := H.ub (-c⁻¹*t)
    simp only [backwards,one_mul,mem_Icc]
    constructor <;> linarith only [h.1,h.2,hl,hu]
  · intro x hx y hy hxy
    simp only [signedG_birth hc,one_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hc).le
    have h1 : 1 ≤ 1+c-y := by linarith only [hy.2,ha]
    exact sub_le_sub (birth_anti _ h1 (by show 1 ≤ 1+c-x; linarith only [h1,hxy])
      (by linarith only [hxy])) le_rfl
  · simp [signedG,profileG]

theorem lower_signal (hc : 0 < c) (ht : 0 < τ) (H : Extremes (1+c) τ m M l u)
    {a d : ℝ} (ha : a ≤ c) (hl : 1+c-m ≤ a) (hu : M-(1+c) ≤ d) :
    Signal c⁻¹ (c*τ) d a (1+c-m) (backwards c (-1) l) (signedG (-1) c⁻¹) := by
  have hs : backwards c (-1) l (c*τ) = -(1+c-l (-τ)) := by
    unfold backwards
    rw [neg_one_mul,show -c⁻¹ * (c*τ) = -τ by field_simp]
  refine ⟨inv_pos.mpr hc,mul_pos hc ht,by linarith only [hu,H.hi],
    by linarith only [hl,H.lo],(sub_pos.mpr H.lo).le,?_,?_,?_,?_,
    backwards_deriv hc (Or.inr rfl) H.ld,?_,?_⟩
  · simp [backwards,H.lm]
  · rw [hs]; linarith only [H.lprev]
  · rw [hs,signedG_birth hc,neg_one_mul,neg_one_mul,neg_neg,sub_sub_cancel,H.lstat]
    ring
  · intro t
    have h := H.lb (-c⁻¹*t)
    simp only [backwards,neg_one_mul,mem_Icc]
    constructor <;> linarith only [h.1,h.2,hl,hu]
  · intro x hx y hy hxy
    simp only [signedG_birth hc,neg_one_mul,sub_neg_eq_add]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (inv_pos.mpr hc).le)
    have h1 : 1 ≤ 1+c+x := by linarith only [hx.1,ha]
    exact sub_le_sub (birth_anti _ h1 (by show 1 ≤ 1+c+y; linarith only [h1,hxy])
      (by linarith only [hxy])) le_rfl
  · simp [signedG,profileG]

end Nicholson.Caps

end
end

/- LargeUpdates.lean -/
section
/-!
Finite cap improvements, including a clipped right-endpoint sum in exponential
time and both stationarity cuts. No contraction or limit of the updates enters
the argument. All sampling inequalities in `Signal.update` are scalar.
-/

noncomputable section
open Real Set
namespace Nicholson.Caps

variable {r s A B D : ℝ} {y J : ℝ → ℝ}

theorem Signal.D_le (H : Signal r s A B D y J) : D ≤ B := by
  have h := (H.hbound 0).1
  rw [H.h0] at h
  exact neg_le_neg_iff.mp h

/-- A first monotone cut, for the argument one delay away. -/
theorem Signal.first_cut (H : Signal r s A B D y J)
    {P R : ℝ} (hp : 0 ≤ P) (hr : r ≤ R) (hcut : A ≤ P ∨ R*B < J P) :
    y s ≤ P := by
  rcases hcut with h|h
  · exact (H.hbound _).2.trans h
  by_contra! hn
  have hm := H.hJ (show P ∈ Icc (-B) A from
    ⟨(neg_nonpos.mpr H.hB).trans hp,hn.le.trans (H.hbound _).2⟩) (H.hbound s) hn.le
  rw [H.hstat] at hm
  have hh := mul_le_mul hr H.D_le H.hD (H.hr.le.trans hr)
  exact (h.trans_le (hm.trans hh)).false

/-- The improved (opposite) cap, using an increasing majorant for the delayed
sample and the equality at a stationary extremum. -/
theorem Signal.last_cut (H : Signal r s A B D y J)
    {θ I z r₀ : ℝ} (hθ : 0 ≤ θ) (hz : z ∈ Icc 0 A) (hr : r₀ ≤ r)
    (hI : D ≤ I - θ*y s) (hn : 0 ≤ I - θ*z) (hc : J z ≤ r₀*(I-θ*z)) :
    D ≤ min B (I-θ*z) := by
  refine le_min H.D_le ?_
  rcases le_total z (y s) with h|h
  · exact hI.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h hθ))
  have hm := H.hJ (H.hbound s)
    (show z ∈ Icc (-B) A from ⟨(neg_nonpos.mpr H.hB).trans hz.1,hz.2⟩) h
  rw [H.hstat] at hm
  exact le_of_mul_le_mul_left (hm.trans (hc.trans (mul_le_mul_of_nonneg_right hr hn))) H.hr

/-- The exponential majorant at a right endpoint q of a transformed time panel. -/
def rise (A P R H q : ℝ) := min A ((P + q*H) / (1-R*q))

theorem Signal.rising (H : Signal r s A B D y J)
    {t P R G q : ℝ} (ht : 0 ≤ t) (hP : y s ≤ P) (hr : r ≤ R) (hG : J A ≤ G)
    (hv : vtime r t ≤ q) (hR : R*q < 1) :
    y (t+s) ≤ rise A P R G q := by
  refine le_min (H.hbound _).2 ?_
  have h0 : 0 ∈ Icc (-B) A := ⟨neg_nonpos.mpr H.hB,H.hA⟩
  have ha : A ∈ Icc (-B) A := right_mem_Icc.mpr (h0.1.trans h0.2)
  have hg : 0 ≤ G := H.hJ0.symm.trans_le ((H.hJ h0 ha H.hA).trans hG)
  have h := variation_upper (a := s) (b := t+s) (C := G)
    H.hr (by linarith) H.hderiv (fun u _ => add_le_add le_rfl
      ((H.hJ (H.hbound _) ha (H.hbound _).2).trans hG))
  rw [add_sub_cancel_right,← one_sub_vtime H.hr] at h
  apply (le_div_iff₀ (sub_pos.mpr hR)).mpr
  rcases le_total (y (t+s)) 0 with hs|hs
  · exact (mul_nonpos_of_nonpos_of_nonneg hs (sub_pos.mpr hR).le).trans
      (add_nonneg (H.hP.trans hP) (mul_nonneg ((vtime_nonneg H.hr ht).trans hv) hg))
  have hden := mul_le_mul hr hv (vtime_nonneg H.hr ht) (H.hr.le.trans hr)
  linarith only [h,hP,mul_le_mul_of_nonneg_right hden hs,mul_le_mul_of_nonneg_right hv hg]

/-- One panel of the transformed integral. -/
theorem Signal.panel (H : Signal r s A B D y J)
    {t u C : ℝ} (hu : u ≤ t) (hC : ∀ a ∈ Icc u t, J (y (a+s)) ≤ C) :
    exp (-r*t)*y t ≤ exp (-r*u)*y u + (vtime r t - vtime r u)*C := by
  have h := variation_upper (C := C) H.hr hu H.hderiv
    (fun a ha => add_le_add le_rfl (hC a ha))
  have he : exp (-r*u)*exp (-r*(t-u)) = exp (-r*t) := by
    rw [← exp_add]; congr 1; ring
  have hc := vtime_comp H.hr u (t-u)
  rw [add_sub_cancel,one_sub_vtime H.hr] at hc
  have hh := mul_le_mul_of_nonneg_left h (exp_pos (-r*u)).le
  rw [← mul_assoc,he] at hh
  rw [hc]
  linarith only [hh]

/-- Right sum, allowing the last panel to extend beyond the target time. -/
theorem Signal.panels (H : Signal r s A B D y J)
    {q U : ℕ → ℝ} (h0 : q 0 = 0) (hq : Monotone q)
    (n : ℕ) (hn : ∀ i < n, 0 ≤ U i)
    (hu : ∀ i < n, ∀ t ∈ Icc 0 s, q i ≤ vtime r t → vtime r t ≤ q (i+1) →
      J (y (t+s)) ≤ U i)
    {t : ℝ} (ht : t ∈ Icc 0 s) (hv : vtime r t ≤ q n) :
    exp (-r*t)*y t ≤ -D + ∑ i ∈ Finset.range n, (q (i+1)-q i)*U i := by
  induction n generalizing t with
  | zero =>
    rw [h0,vtime] at hv
    have hh : 1 ≤ exp (-r*t) := by
      have he := (div_le_iff₀ H.hr).mp hv
      linarith only [he]
    have ht' : t = 0 := by
      have he := Real.one_le_exp_iff.mp hh
      by_contra! h
      have hbad := mul_pos H.hr (lt_of_le_of_ne ht.1 (Ne.symm h))
      linarith
    simp [ht',H.h0]
  | succ n ih =>
    rw [Finset.sum_range_succ,← add_assoc]
    have hn' : 0 ≤ U n := hn n n.lt_succ_self
    have hq' := hq n.le_succ
    have ih' := @ih (fun i hi => hn i (hi.trans n.lt_succ_self))
      (fun i hi => hu i (hi.trans n.lt_succ_self))
    rcases le_total (vtime r t) (q n) with h|h
    · exact (ih' ht h).trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq') hn'))
    have hq0 : 0 ≤ q n := h0.symm.trans_le (hq (Nat.zero_le n))
    have hc : Continuous (vtime r) := continuous_iff_continuousAt.mpr fun t =>
      (vtime_deriv H.hr t).continuousAt
    obtain ⟨u, uh, uv⟩ := intermediate_value_Icc ht.1 hc.continuousOn
      (show q n ∈ Icc (vtime r 0) (vtime r t) by rw [vtime_zero]; exact ⟨hq0,h⟩)
    have up := H.panel (C := U n) uh.2 (fun a ha =>
      hu n n.lt_succ_self a ⟨uh.1.trans ha.1,ha.2.trans ht.2⟩
        (uv.symm.trans_le (vtime_mono H.hr ha.1)) ((vtime_mono H.hr ha.2).trans hv))
    rw [uv] at up
    exact up.trans (add_le_add (ih' ⟨uh.1,uh.2.trans ht.2⟩ uv.le)
      (mul_le_mul_of_nonneg_right (sub_le_sub hv le_rfl) hn'))

/-- Bind the finite right sum to the signed magnitude. -/
theorem Signal.bound (H : Signal r s A B D y J)
    {q U : ℕ → ℝ} {n : ℕ} (h0 : q 0 = 0) (hq : Monotone q)
    (hl : vtime r s ≤ q n) (hn : ∀ i < n, 0 ≤ U i)
    (hu : ∀ i < n, ∀ t ∈ Icc 0 s, q i ≤ vtime r t → vtime r t ≤ q (i+1) →
      J (y (t+s)) ≤ U i)
    {θ I : ℝ} (he : θ ≤ exp (-r*s))
    (hI : (∑ i ∈ Finset.range n, (q (i+1)-q i)*U i) ≤ I) : D ≤ I-θ*y s := by
  have h := H.panels h0 hq n hn hu (right_mem_Icc.mpr H.hs.le) hl
  linarith only [h,hI,mul_le_mul_of_nonneg_right he H.hP]

/-- Finite cap update, independent of the locations of other extrema. -/
theorem Signal.update (H : Signal r s A B D y J)
    {q U : ℕ → ℝ} {n : ℕ} (h0 : q 0 = 0) (hq : Monotone q)
    (hl : vtime r s ≤ q n) (hn : ∀ i < n, 0 ≤ U i)
    {P R G θ I z r₀ : ℝ} (hp : 0 ≤ P) (hr : r ≤ R)
    (hcut : A ≤ P ∨ R*B < J P) (hG : J A ≤ G)
    (hR : ∀ i < n, R*q (i+1) < 1)
    (hu : ∀ i < n, J (rise A P R G (q (i+1))) ≤ U i)
    (he : θ ≤ exp (-r*s)) (hθ : 0 ≤ θ)
    (hI : (∑ i ∈ Finset.range n, (q (i+1)-q i)*U i) ≤ I)
    (hz : z ∈ Icc 0 A) (hr₀ : r₀ ≤ r)
    (hnn : 0 ≤ I - θ*z) (hc : J z ≤ r₀*(I-θ*z)) :
    D ≤ min B (I-θ*z) := by
  have hP := H.first_cut hp hr hcut
  refine H.last_cut hθ hz hr₀ (H.bound h0 hq hl hn ?_ he hI) hnn hc
  intro i hi t ht _ hv
  have hh := H.rising ht.1 hP hr hG hv (hR i hi)
  exact (H.hJ (H.hbound _) ⟨(H.hbound _).1.trans hh,min_le_left _ _⟩ hh).trans (hu i hi)

end Nicholson.Caps

end
end

/- ProfilePhase.lean -/
section
/-!
Finite phase certificates. Each phase has two loops, first for conditional
losses and then for a staircase integral. Every indexed hypothesis uses
only the stated finite range. Ordered real tests permit one-sided rounding.
-/

open Real Set
noncomputable section
namespace Nicholson.Caps

/-- A certificate may use any number of loss levels and height panels.
At a clipped time w = h one can append a final panel ending at A at no cost. -/
structure Phase where
  m : ℕ
  n : ℕ
  p : ℕ → ℝ
  loss : ℕ → ℝ
  z : ℕ → ℝ
  w : ℕ → ℝ
  C : ℕ → ℝ
  V : ℕ → ℝ
  r₀ : ℝ
  R : ℝ
  K : ℝ
  h : ℝ
  θ : ℝ
  ε : ℝ
  I : ℝ
  cut : ℝ

namespace Phase

def area (P : Phase) (i : ℕ) :=
  P.h * P.C 0 + ∑ j ∈ Finset.range i, (P.h-P.w j)*(P.C (j+1)-P.C j)

/-- The first loop may use lower bounds on J(p) in the increment test,
and the speed, endpoint and final cut tests allow upper bounds on J. -/
structure Valid (P : Phase) (r s A B : ℝ) (J : ℝ → ℝ) : Prop where
  rlo : P.r₀ ≤ r
  rhi : r ≤ P.R
  force : -P.K ≤ J (-B)
  fast : P.R*A < P.K
  horizon : vtime r s ≤ P.h
  start : P.loss 0 = 0
  level : ∀ i ≤ P.m, P.p i ∈ Icc (-B) A ∧ 0 ≤ P.loss i
  inc : ∀ i < P.m, P.p i ≤ P.p (i+1) ∧
    (P.loss (i+1)-P.loss i) * (P.K-min (P.r₀*P.p i) (P.R*P.p i)) ≤
      (P.p (i+1)-P.p i) * max 0 (P.r₀*A + J (P.p i) - P.R*P.loss i)
  first : A ≤ P.z 0 ∨ P.R*B < J (P.z 0)
  time : P.w 0 = 0
  endpoint : ∀ i ≤ P.n, P.z i ∈ Icc 0 A ∧ P.w i ∈ Icc 0 P.h ∧ J (P.z i) ≤ P.C i
  last : P.z P.n = A
  speed : ∀ i < P.n, J A ≤ P.V i ∨
    ∃ j ≤ P.m, A-P.loss j < P.z i ∧ J (P.p j) ≤ P.V i
  εpos : 0 < P.ε
  height : ∀ i < P.n, P.z i ≤ P.z (i+1) ∧ P.C i ≤ P.C (i+1) ∧
    (P.w (i+1)-P.w i)*max P.ε (P.R*P.z (i+1)+P.V i) ≤
      (1-P.R*P.w i)*(P.z (i+1)-P.z i)
  mass : P.area P.n ≤ P.I
  theta : P.θ ∈ Icc 0 (exp (-r*s))
  stop : P.cut ∈ Icc 0 A
  pos : 0 ≤ P.I-P.θ*P.cut
  station : J P.cut ≤ P.r₀*(P.I-P.θ*P.cut)

variable {P : Phase} {r s A B D : ℝ} {y J : ℝ → ℝ}

lemma shift_deriv (H : Signal r s A B D y J) (t : ℝ) :
    HasDerivAt (fun a => y (a+s)) (r*y (t+s) + J (y (t+s+s))) t := by
  simpa only [Function.comp_def,mul_one] using
    (H.hderiv (t+s)).comp t ((hasDerivAt_id' t).add_const s)

lemma shift_deriv₂ (H : Signal r s A B D y J) (t : ℝ) :
    HasDerivAt (fun a => y (a+s+s)) (r*y (t+s+s) + J (y (t+s+s+s))) t := by
  simpa only [Function.comp_def,mul_one] using
    (shift_deriv H (t+s)).comp t ((hasDerivAt_id' t).add_const s)

/-- Every entry in the first loop is a valid conditional loss. -/
theorem Valid.losses (h : P.Valid r s A B J) (H : Signal r s A B D y J) :
    ∀ i ≤ P.m, Loss (fun a => y (a+s)) (fun a => y (a+s+s)) A (P.p i) (P.loss i) := by
  intro i hi
  induction i with
  | zero =>
    rw [h.start]
    exact Loss.initial (fun t => (H.hbound (t+s)).2) _ _
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    have hnext := (h.inc i hi)
    have hmin : -B ∈ Icc (-B) A := ⟨le_rfl,(neg_nonpos.mpr H.hB).trans H.hA⟩
    have hstep := (ih hi').step (i := P.loss (i+1)-P.loss i)
      H.hr h.rlo h.rhi H.hA (h.level i hi').2
      (sub_nonneg.mpr hnext.1) (h.level i hi').1.1
      (by rw [add_sub_cancel]; exact (h.level (i+1) hi).1.2) h.fast
      (shift_deriv H) (shift_deriv₂ H) (fun t => by
        have hh := h.force.trans (H.hJ hmin (H.hbound (t+s+s+s)) (H.hbound _).1)
        linarith only [hh])
      (fun t => H.hbound _) H.hJ le_rfl hnext.2
    simpa only [add_sub_cancel] using hstep

lemma Valid.velocities (h : P.Valid r s A B J) (H : Signal r s A B D y J)
    (i : ℕ) (hi : i < P.n) :
    ∀ t, P.z i ≤ y (t+s) → J (y (t+s+s)) ≤ P.V i := by
  rcases h.speed i hi with hA | ⟨j,hj,hcut,hJ⟩
  · intro t _
    have ha : A ∈ Icc (-B) A := ⟨(neg_nonpos.mpr H.hB).trans H.hA,le_rfl⟩
    exact (H.hJ (H.hbound _) ha (H.hbound _).2).trans hA
  exact (h.losses H j hj).speed (h.level j hj).1 (fun t => H.hbound _) H.hJ hJ hcut

/-- The passage and integral invariants hold simultaneously at every
entry of the second loop. -/
theorem Valid.stairs (h : P.Valid r s A B J) (H : Signal r s A B D y J) :
    ∀ i ≤ P.n, y s ≤ P.z i ∧ Passage r (fun t => y (t+s)) (P.z i) (P.w i) ∧
      Stair r s (fun t => y (t+s)) J (P.z i) (P.C i) (P.area i) := by
  have hbox (i : ℕ) (hi : i ≤ P.n) : P.z i ∈ Icc (-B) A :=
    ⟨(neg_nonpos.mpr H.hB).trans (h.endpoint i hi).1.1,(h.endpoint i hi).1.2⟩
  intro i hi
  induction i with
  | zero =>
    have h₀ := h.endpoint 0 hi
    have hC : 0 ≤ P.C 0 := H.hJ0.symm.trans_le
      ((H.hJ ⟨neg_nonpos.mpr H.hB,H.hA⟩ (hbox 0 hi) h₀.1.1).trans h₀.2.2)
    refine ⟨H.first_cut h₀.1.1 h.rhi h.first,?_,?_⟩
    · rw [h.time]; exact Passage.initial H.hr _ _
    · simp only [area,Finset.range_zero,Finset.sum_empty,add_zero]
      exact Stair.initial H.hr H.hs.le h.horizon hC (hbox 0 hi)
        (fun t => H.hbound _) H.hJ h₀.2.2
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    obtain ⟨hy,hp,hS⟩ := ih hi'
    obtain ⟨hz,hC,hw⟩ := h.height i hi
    have hl := h.endpoint i hi'
    have hu := h.endpoint (i+1) hi
    refine ⟨hy.trans hz,?_,?_⟩
    · exact hp.step H.hr h.rhi hl.2.1.1 hu.1.1 hz h.εpos
        (by simpa using hy) (shift_deriv H) (h.velocities H i hi) hw
    · rw [area,Finset.sum_range_succ,← add_assoc]
      exact hS.step H.hr H.hs.le h.horizon hl.2.1 hp hz (hbox (i+1) hi)
        (fun t => H.hbound _) H.hJ hu.2.2 hC

/-- Checked finite cap update. No specific ordering of stationary
points or convergence of successive bounds is assumed. -/
theorem Valid.update (h : P.Valid r s A B J) (H : Signal r s A B D y J)
    (hc : Continuous J) : D ≤ min B (P.I-P.θ*P.cut) := by
  have hS := (h.stairs H P.n le_rfl).2.2
  rw [h.last] at hS
  have hy : Continuous y := continuous_iff_continuousAt.mpr (fun t => (H.hderiv t).continuousAt)
  have hg : Continuous (fun t => J (y (t+s))) := by fun_prop
  have hmass := (hS.finish H.hs.le (fun t => (H.hbound _).2) hg).trans h.mass
  have hder (t : ℝ) :
      HasDerivAt (fun t => exp (-r*t)*y t) (exp (-r*t)*J (y (t+s))) t := by
    convert (((hasDerivAt_id' t).const_mul (-r)).exp).mul (H.hderiv t) using 1 <;> try rfl
    ring
  have hcw : Continuous (fun t => exp (-r*t)*J (y (t+s))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hder t) (hcw.intervalIntegrable _ _),H.h0,mul_zero,exp_zero,one_mul] at hmass
  exact H.last_cut h.theta.1 h.stop h.rlo
    (by linarith only [hmass,mul_le_mul_of_nonneg_right h.theta.2 H.hP]) h.pos h.station

end Phase
end Nicholson.Caps

end
end

/- LargeLook.lean -/
section
/-! The optional second-delay height cuts in the finite upper sum.
An envelope is allowed to start strictly above the current trajectory.
The last-crossing argument treats that case and clipped final panels. -/
noncomputable section
open Real Set
namespace Nicholson.Caps

variable {r s A B D : ℝ} {y J : ℝ → ℝ}

lemma vtime_le (hr : 0 < r) (t : ℝ) : vtime r t ≤ t := by
  rw [vtime, div_le_iff₀ hr]
  linarith only [Real.add_one_le_exp (-r*t)]

private theorem level_mvt {x d : ℝ → ℝ} {a b V : ℝ}
    (hd : ∀ t, HasDerivAt x (d t) t) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, V ≤ d t) : V*(b-a) ≤ x b - x a := by
  rcases hab.eq_or_lt with he|he
  · simp [he]
  have hc : ContinuousOn x (Icc a b) := (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
  obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope x d he hc (fun t _ => hd t)
  exact (mul_le_mul_of_nonneg_right (h t (Ioo_subset_Icc_self ht)) (sub_pos.mpr he).le).trans_eq
    ((eq_div_iff (sub_pos.mpr he).ne').mp ht')

/-- A lower envelope for the second delayed sample. -/
theorem Signal.lookahead (H : Signal r s A B D y J) {p K t u : ℝ}
    (hk : 0 < K) (hK : -K ≤ J (-B)) (hp : p ≤ y (t+s))
    (ht : t ≤ u) (hx : K*(u-t) ≤ p) : p-K*(u-t) ≤ y (u+s) := by
  have h := variation_lower (a := t+s) (b := u+s) (C := -K)
    H.hr (by linarith) H.hderiv (fun a _ => add_le_add le_rfl
      (hK.trans (H.hJ (left_mem_Icc.mpr ((H.hbound 0).1.trans (H.hbound 0).2))
        (H.hbound _) (H.hbound _).1)))
  rw [add_sub_add_right_eq_sub] at h
  have h1 : p-K*(u-t) ≤ exp (-r*(u-t))*y (u+s) := by
    linarith only [h,hp,mul_le_mul_of_nonneg_left (vtime_le H.hr (u-t)) hk.le]
  have h2 : exp (-r*(u-t)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr H.hr.le) (sub_nonneg.mpr ht))
  have hz := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr hx).trans h1) (exp_pos _)
  exact h1.trans (mul_le_of_le_one_left hz h2)

private lemma Signal.look_rise (H : Signal r s A B D y J) {p K t u : ℝ}
    (hk : 0 < K) (hK : -K ≤ J (-B)) (hp : p ≤ y (t+s)) (hy : 0 ≤ y t)
    (ht : t ≤ u) (hx : K*(u-t) ≤ p) : y t ≤ y u := by
  have h := variation_lower (C := 0) H.hr ht H.hderiv (fun a ha => by
    have ha' : K*(a-t) ≤ p :=
      (mul_le_mul_of_nonneg_left (by linarith only [ha.2]) hk.le).trans hx
    have hn := (sub_nonneg.mpr ha').trans (H.lookahead hk hK hp ha.1 ha')
    have hz := H.hJ (show 0 ∈ Icc (-B) A from ⟨neg_nonpos.mpr H.hB,H.hA⟩) (H.hbound _) hn
    rw [H.hJ0] at hz
    exact add_le_add le_rfl hz)
  rw [mul_zero, add_zero] at h
  have h2 : exp (-r*(u-t)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr H.hr.le) (sub_nonneg.mpr ht))
  have hz := nonneg_of_mul_nonneg_right (hy.trans h) (exp_pos _)
  exact h.trans (mul_le_of_le_one_left hz h2)

/-- Lower sum over the levels in descending order. Δ is the elapsed
physical-time increment, i.e. level spacing divided by K. -/
theorem Signal.look_cut (H : Signal r s A B D y J) {p K t r₀ Δ : ℝ} {V : ℕ → ℝ}
    (hk : 0 < K) (hK : -K ≤ J (-B)) (hp : p ≤ y (t+s)) (hy : 0 ≤ y t)
    (hr : r₀ ≤ r) (hΔ : 0 ≤ Δ) (n : ℕ) (hn : K*(n*Δ) ≤ p)
    (hV : ∀ i < n, V i ≤ J (p - K*((i+1 : ℕ)*Δ))) :
    (1+r₀*(n*Δ))*y t + (∑ i ∈ Finset.range n, V i)*Δ ≤ A := by
  suffices h : (1+r₀*(n*Δ))*y t + (∑ i ∈ Finset.range n, V i)*Δ ≤ y (t+n*Δ) from
    h.trans (H.hbound _).2
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : t + n*Δ ≤ t + (n+1 : ℕ)*Δ := by push_cast; linarith
    have h1 : K*(n*Δ) ≤ p := (mul_le_mul_of_nonneg_left (by linarith only [ha]) hk.le).trans hn
    have h2 := ih h1 (fun i hi => hV i (hi.trans n.lt_succ_self))
    have h3 : (r₀*y t + V n) * ((t+(n+1 : ℕ)*Δ)-(t+n*Δ)) ≤
        y (t+(n+1 : ℕ)*Δ)-y (t+n*Δ) := by
      apply level_mvt H.hderiv ha
      intro u hu
      have h4 : t ≤ u := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hΔ)).trans hu.1
      have h5 := mul_le_mul_of_nonneg_left (show u-t ≤ (n+1 : ℕ)*Δ by
        linarith only [hu.2]) hk.le
      have h6 := H.look_rise hk hK hp hy h4 (h5.trans hn)
      have h7 : p - K*((n+1 : ℕ)*Δ) ≤ y (u+s) :=
        (sub_le_sub_left h5 p).trans (H.lookahead hk hK hp h4 (h5.trans hn))
      exact add_le_add (mul_le_mul hr h6 hy H.hr.le) ((hV n n.lt_succ_self).trans
        (H.hJ ⟨(neg_nonpos.mpr H.hB).trans (sub_nonneg.mpr hn),h7.trans (H.hbound _).2⟩
          (H.hbound _) h7))
    rw [Finset.sum_range_succ]
    push_cast at h3 ⊢
    linarith only [h2,h3]

/-- Crossing a certified cut gives a local speed limit. -/
theorem Signal.look_speed (H : Signal r s A B D y J) {p K r₀ Δ Y R U : ℝ} {V : ℕ → ℝ}
    (hk : 0 < K) (hK : -K ≤ J (-B)) (hp : p ∈ Icc 0 A)
    (hr : r₀ ≤ r) (hr₀ : 0 ≤ r₀) (hΔ : 0 ≤ Δ) (n : ℕ) (hn : K*(n*Δ) ≤ p)
    (hV : ∀ i < n, V i ≤ J (p - K*((i+1 : ℕ)*Δ))) (hY : 0 ≤ Y)
    (hcut : A < (1+r₀*(n*Δ))*Y + (∑ i ∈ Finset.range n, V i)*Δ)
    (hR : r ≤ R) (hU : J p ≤ U) :
    ∀ t, Y ≤ y t → r*y t + J (y (t+s)) ≤ R*A + U := by
  intro t ht
  have h : y (t+s) < p := by
    by_contra! h
    have h1 := H.look_cut hk hK h (hY.trans ht) hr hΔ n hn hV
    have h2 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+r₀*(n*Δ) by positivity)
    linarith only [hcut,h1,h2]
  have hh := H.hJ (H.hbound (t+s))
    (show p ∈ Icc (-B) A from ⟨(neg_nonpos.mpr H.hB).trans hp.1,hp.2⟩) h.le
  exact add_le_add ((mul_le_mul_of_nonneg_left (H.hbound t).2 H.hr.le).trans
    (mul_le_mul_of_nonneg_right hR H.hA)) (hh.trans hU)

/-- A bound at a transformed time supplies an upper bound at all earlier times. -/
def Envelope (r s : ℝ) (y : ℝ → ℝ) (q Y : ℝ) : Prop :=
  ∀ t, 0 ≤ t → vtime r t ≤ q → y (t+s) ≤ Y

theorem Signal.envelope_start (H : Signal r s A B D y J)
    {P : ℝ} (hp : y s ≤ P) : Envelope r s y 0 P := by
  intro t ht hv
  rw [vtime,div_le_iff₀ H.hr] at hv
  have hm : 1 ≤ exp (-r*t) := by linarith
  have hh := one_le_exp_iff.mp hm
  have hz : t = 0 := by
    by_contra! h
    linarith only [hh,mul_pos H.hr (lt_of_le_of_ne ht (Ne.symm h))]
  simpa only [hz, zero_add] using hp

/-- One outward-rounded envelope step. A speed bound above the old cut
suffices because one can start at the last crossing of that cut. -/
theorem Signal.envelope_step (H : Signal r s A B D y J)
    {q Q Y V R Δ : ℝ} (he : Envelope r s y q Y)
    (hq : 0 ≤ q) (hR : r ≤ R) (hv : R*Q < 1)
    (hV : 0 ≤ V) (hΔ : 0 ≤ Δ) (hstep : Q-q ≤ (1-R*Q)*Δ)
    (hspeed : ∀ t, Y ≤ y t → r*y t + J (y (t+s)) ≤ V) :
    Envelope r s y Q (min A (Y+V*Δ)) := by
  intro t ht hQ
  refine le_min (H.hbound _).2 ?_
  have hY := le_add_of_nonneg_right (a := Y) (mul_nonneg hV hΔ)
  rcases le_total (vtime r t) q with h|h
  · exact (he t ht h).trans hY
  rcases le_total (y (t+s)) Y with h'|h'
  · exact h'.trans hY
  have hc : Continuous (vtime r) := continuous_iff_continuousAt.mpr fun t =>
    (vtime_deriv H.hr t).continuousAt
  obtain ⟨u, uh, uv⟩ := intermediate_value_Icc ht hc.continuousOn
    (show q ∈ Icc (vtime r 0) (vtime r t) by rw [vtime_zero]; exact ⟨hq,h⟩)
  have hlo : (1-R*Q)*(t-u) ≤ vtime r t - vtime r u := by
    apply level_mvt (vtime_deriv H.hr) uh.2
    intro a ha
    rw [← one_sub_vtime H.hr]
    have hma := (vtime_mono H.hr ha.2).trans hQ
    exact sub_le_sub_left (mul_le_mul hR hma
      (vtime_nonneg H.hr (uh.1.trans ha.1)) (H.hr.le.trans hR)) _
  rw [uv] at hlo
  have hdu : t-u ≤ Δ := le_of_mul_le_mul_left
    (hlo.trans ((sub_le_sub hQ le_rfl).trans hstep)) (sub_pos.mpr hv)
  have hcy : Continuous y := continuous_iff_continuousAt.mpr fun a =>
    (H.hderiv a).continuousAt
  obtain ⟨a,ha,heq,hcross⟩ := last_crossing
    (y := fun z => y (u+s+z))
    (hcy.comp (continuous_const.add continuous_id)) (sub_nonneg.mpr uh.2)
    (show y (u+s+0) ≤ Y by rw [add_zero];exact he u uh.1 uv.le)
    (show Y ≤ y (u+s+(t-u)) by rw [show u+s+(t-u) = t+s by ring]; exact h')
  change y (u+s+a) = Y at heq
  have hi : (-V)*((t+s)-(u+s+a)) ≤ -y (t+s) - -y (u+s+a) := by
    apply level_mvt (x := fun b => -y b)
      (d := fun b => -(r*y b + J (y (b+s)))) (fun b => (H.hderiv b).neg)
      (by linarith only [ha.2])
    intro b hb
    apply neg_le_neg
    apply hspeed
    have hh := hcross (b-(u+s)) ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
    simpa only [add_sub_cancel] using hh
  rw [heq] at hi
  linarith only [hi,mul_le_mul_of_nonneg_left hdu hV,mul_nonneg hV ha.1]

/-- Combine the static majorant and the second-delay envelope before summing. -/
theorem Signal.look_bound (H : Signal r s A B D y J)
    {q U Y : ℕ → ℝ} {n : ℕ} (h0 : q 0 = 0) (hq : Monotone q)
    (hl : vtime r s ≤ q n) (hn : ∀ i < n, 0 ≤ U i)
    {P R G θ I : ℝ} (hp : y s ≤ P) (hr : r ≤ R) (hG : J A ≤ G)
    (hR : ∀ i < n, R*q (i+1) < 1)
    (hY : ∀ i < n, Envelope r s y (q (i+1)) (Y i))
    (hu : ∀ i < n, J (min (Y i) (rise A P R G (q (i+1)))) ≤ U i)
    (he : θ ≤ exp (-r*s))
    (hI : (∑ i ∈ Finset.range n, (q (i+1)-q i)*U i) ≤ I) :
    D ≤ I-θ*y s := by
  refine H.bound h0 hq hl hn ?_ he hI
  intro i hi t ht _ hv
  have hh := le_min (hY i hi t ht.1 hv) (H.rising ht.1 hp hr hG hv (hR i hi))
  have ha := (min_le_right (Y i) (rise A P R G (q (i+1)))).trans (min_le_left _ _)
  exact (H.hJ (H.hbound _) ⟨(H.hbound _).1.trans hh,ha⟩ hh).trans (hu i hi)

end Nicholson.Caps

end
end

/- CompactCaps.lean -/
section
/-!
A certificate for a finite sequence of extremum cuts in the original
unscaled state. Each cut may overestimate its right hand side S, so a
directed-rounding verifier can supply the bounds. Only the final proposed
cut point must pass, and no convergence of iterates is required.
-/
open Set Real Filter Topology
noncomputable section
namespace Nicholson

def capLo (b z : ℝ) := 1 + b - (1+b+z) * exp (-z)
def capHi (b z : ℝ) := (1+b-z) * exp z - (1+b)

/-- D bounds the excess above K and P the deficit below K.
The bounds b and v may be chosen anew each time. -/
inductive Caps (c τ : ℝ) : ℝ → ℝ → Prop
  | start : Caps c τ (exp c) (1+c)
  | weaken {D P D' P' : ℝ} (h : Caps c τ D P)
      (hD : D ≤ D') (hP : P ≤ P') : Caps c τ D' P'
  | lo {D P b v w S : ℝ} (h : Caps c τ D P)
      (hb : c ≤ b) (hv : 0 ≤ v) (he : v ≤ exp (-τ))
      (hw : 0 ≤ w) (hz : w ≤ D)
      (hS : (1-v)*capLo b D ≤ S) (hcheck : capLo b w + v*w ≤ S) :
      Caps c τ D (min P (S-v*w))
  | hi {D P b v w S : ℝ} (h : Caps c τ D P)
      (hb : c ≤ b) (hv : 0 ≤ v) (he : v ≤ exp (-τ))
      (hw : 0 ≤ w) (hz : w ≤ min b P)
      (hS : (1-v)*capHi b (min b P) ≤ S) (hcheck : capHi b w + v*w ≤ S) :
      Caps c τ (min D (S-v*w)) P

namespace Caps
variable {b c z t τ m M D P w v S : ℝ} {l u : ℝ → ℝ}

theorem lo_eq (b z : ℝ) : capLo b z = 1+b - birth (1+b) (1+b+z) := by
  simp only [capLo, birth, show 1 + b - (1+b+z) = -z by ring]

theorem hi_eq (b z : ℝ) : capHi b z = birth (1+b) (1+b-z) - (1+b) := by
  simp only [capHi, birth, sub_sub_cancel]

theorem lo_mono_param (h : c ≤ b) (hz : 0 ≤ z) : capLo c z ≤ capLo b z := by
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  unfold capLo
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he)]

theorem hi_mono_param (h : c ≤ b) (hz : 0 ≤ z) : capHi c z ≤ capHi b z := by
  have he := one_le_exp hz
  unfold capHi
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he)]

theorem lo_mono (hb : 0 ≤ b) (hz : 0 ≤ z) (h : z ≤ t) : capLo b z ≤ capLo b t := by
  rw [lo_eq, lo_eq]
  apply sub_le_sub_left
  exact birth_anti _ (show 1 ≤ 1+b+z by linarith) (show 1 ≤ 1+b+t by linarith)
    (by linarith)

theorem hi_mono (ht : t ≤ b) (h : z ≤ t) : capHi b z ≤ capHi b t := by
  rw [hi_eq, hi_eq]
  apply sub_le_sub_right
  exact birth_anti _ (show 1 ≤ 1+b-t by linarith) (show 1 ≤ 1+b-z by linarith)
    (by linarith)

theorem hi_top (b z : ℝ) : capHi b z ≤ capHi b b := by
  rw [hi_eq]
  have h := birth_cap (1+b) (1+b-z)
  rw [show (1:ℝ)+b-1 = b by ring] at h
  simp only [capHi, add_sub_cancel_right, one_mul]
  exact sub_le_sub_right h _

theorem lo_of_ge (hb : c ≤ b) (hc : 1 < c) (hl : 1+c ≤ z) (hu : z - (1+c) ≤ D) :
    1+c - birth (1+c) z ≤ capLo b D := by
  have h0 := sub_nonneg.mpr hl
  have he := lo_mono_param hb h0
  rw [lo_eq c, add_sub_cancel] at he
  exact he.trans (lo_mono (by linarith) h0 hu)

theorem hi_of_le (hb : c ≤ b) (hl : z ≤ 1+c) (hu : 1+c - z ≤ w) (hw : w ≤ b) :
    birth (1+c) z - (1+c) ≤ capHi b w := by
  have he := hi_mono_param hb (sub_nonneg.mpr hl)
  rw [hi_eq c, sub_sub_cancel] at he
  exact he.trans (hi_mono hw hu)

/-- A lower estimate on the entire forcing interval. For values less than
    the equilibrium, compare first to the realized stationary minimum. -/
theorem lo_range (h : Extremes (1+c) τ m M l u) (hb : c ≤ b) (hc : 1 < c)
    (hbD : M - (1+c) ≤ D) (hz : z ∈ Icc m M) :
    1+c - capLo b D ≤ birth (1+c) z := by
  rcases lt_or_ge z (1+c) with hlt|hge
  · have h₁ := lo_of_ge hb hc h.lprev.le
      (show l (-τ) - (1+c) ≤ D by linarith only [hbD,(h.lb (-τ)).2])
    rw [h.lstat] at h₁
    linarith only [h₁,hz.1,birth_grow (h.pos.trans_le hz.1) hlt]
  · have h₁ := lo_of_ge hb hc hge (show z - (1+c) ≤ D by linarith only [hbD,hz.2])
    linarith only [h₁]

theorem hi_range (h : Extremes (1+c) τ m M l u) (hb : c ≤ b) (hc : 1 < c)
    (hbP : 1+c-m ≤ P) (hz : z ∈ Icc m M) :
    birth (1+c) z ≤ 1+c + capHi b (min b P) := by
  have hP : 0 ≤ P := (sub_nonneg.mpr h.lo.le).trans hbP
  have h0 : 0 ≤ capHi b (min b P) := by
    have h₁ := hi_mono (min_le_left b P) (le_min (by linarith) hP)
    simpa only [capHi, sub_zero, exp_zero, mul_one, sub_self] using h₁
  rcases le_total (1+c) z with hge|hle
  · have h₁ := birth_anti (1+c) (show 1 ≤ 1+c by linarith) (show 1 ≤ z by linarith) hge
    rw [birth_fixed] at h₁
    linarith
  rcases le_total b P with hl|hr
  · rw [min_eq_left hl]
    have h₁ := hi_mono_param hb (sub_nonneg.mpr hle)
    rw [hi_eq c, sub_sub_cancel] at h₁
    linarith only [h₁.trans (hi_top b _)]
  · rw [min_eq_right hr]
    have h₁ := hi_of_le hb hle (show 1+c - z ≤ P by linarith only [hz.1,hbP]) hr
    linarith only [h₁]

/-- If the previous state reaches the trial cut, use the delay inequality.
    Otherwise the stationary identity and monotonicity are sufficient. -/
theorem split_cut {Y p J E : ℝ} (hY : 0 < Y) (hτ : E ≤ 1)
    (hv : 0 ≤ v) (he : v ≤ E) (hw : 0 ≤ w)
    (hS : (1-v)*J ≤ S) (hi : Y ≤ (1-E)*J-E*p)
    (ha : p ≤ w → Y ≤ S-v*w) : Y ≤ S-v*w := by
  rcases le_total p w with h|h
  · exact ha h
  have hp : 0 ≤ p := hw.trans h
  have hj : 0 ≤ J := by
    by_contra! hneg
    linarith only [hi,hY,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hτ) hneg.le,
      mul_nonneg (hv.trans he) hp]
  linarith only [hS, hi, mul_le_mul_of_nonneg_right he hj, mul_le_mul_of_nonneg_right he hp,
    mul_le_mul_of_nonneg_left h hv]

theorem cut_lo (h : Extremes (1+c) τ m M l u) (hc : 1 < c) (ht : 0 < τ)
    (hbD : M-(1+c) ≤ D) (hb : c ≤ b) (hv : 0 ≤ v) (he : v ≤ exp (-τ))
    (hw : 0 ≤ w) (hS : (1-v)*capLo b D ≤ S) (hcheck : capLo b w + v*w ≤ S) :
    1+c - m ≤ S-v*w := by
  have hforce := force_lower (x := l) (f := fun z => birth (1+c) (l (z-τ)))
    (B := 1+c - capLo b D) (show -τ ≤ 0 by linarith)
    (fun t _ => h.ld t) (fun t _ => lo_range h hb hc hbD (h.lb _))
  rw [sub_zero, h.lm] at hforce
  refine split_cut (p := l (-τ)-(1+c)) (sub_pos.mpr h.lo)
    (exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)) hv he hw hS ?_ ?_
  · linarith only [hforce]
  · intro hsmall
    have hstat := lo_of_ge hb hc h.lprev.le hsmall
    rw [h.lstat] at hstat
    linarith only [hstat,hcheck]

theorem cut_hi (h : Extremes (1+c) τ m M l u) (hc : 1 < c) (ht : 0 < τ)
    (hbP : 1+c-m ≤ P) (hb : c ≤ b) (hv : 0 ≤ v) (he : v ≤ exp (-τ))
    (hw : 0 ≤ w) (hz : w ≤ min b P)
    (hS : (1-v)*capHi b (min b P) ≤ S) (hcheck : capHi b w + v*w ≤ S) :
    M-(1+c) ≤ S-v*w := by
  have hforce := force_upper (x := u) (f := fun z => birth (1+c) (u (z-τ)))
    (B := 1+c + capHi b (min b P)) (show -τ ≤ 0 by linarith)
    (fun t _ => h.ud t) (fun t _ => hi_range h hb hc hbP (h.ub _))
  rw [sub_zero, h.uM] at hforce
  refine split_cut (p := 1+c-u (-τ)) (sub_pos.mpr h.hi)
    (exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)) hv he hw hS ?_ ?_
  · linarith only [hforce]
  · intro hsmall
    have hstat := hi_of_le hb h.uprev.le hsmall (hz.trans (min_le_left _ _))
    rw [h.ustat] at hstat
    linarith only [hstat,hcheck]

theorem sound (H : Caps c τ D P) (hc : 1 < c) (ht : 0 < τ)
    (h : Extremes (1+c) τ m M l u) : M-(1+c) ≤ D ∧ 1+c-m ≤ P := by
  induction H with
  | start =>
    have hcap := h.cap
    rw [show 1+c-1 = c by ring] at hcap
    exact ⟨by linarith, by linarith [h.pos]⟩
  | weaken _ hD hP ih => exact ⟨ih.1.trans hD, ih.2.trans hP⟩
  | lo _ hb hv he hw _ hS hcheck ih =>
    exact ⟨ih.1, le_min ih.2 (cut_lo h hc ht ih.1 hb hv he hw hS hcheck)⟩
  | hi _ hb hv he hw hz hS hcheck ih =>
    exact ⟨le_min ih.1 (cut_hi h hc ht ih.2 hb hv he hw hz hS hcheck), ih.2⟩

/-- The uncut first iteration, allowing both estimates to be rounded up. -/
theorem initial (hc : 1 < c) (ht : 0 < τ) (hb : c ≤ b) (hv : 0 ≤ v)
    (he : v ≤ exp (-τ)) (hD : (1-v) * capHi b b ≤ D) (hP : (1-v) * capLo b D ≤ P) :
    Caps c τ D P := by
  have hv' := sub_nonneg.mpr (he.trans (exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)))
  have hD' : 0 ≤ D := by
    have hhi : 0 ≤ capHi b b := by simpa [capHi] using hi_top b 0
    exact (mul_nonneg hv' hhi).trans hD
  have hP' : 0 ≤ P := by
    have hlo : 0 ≤ capLo b D := by
      simpa [capLo] using lo_mono (show 0 ≤ b by linarith) le_rfl hD'
    exact (mul_nonneg hv' hlo).trans hP
  have h₁ : Caps c τ D (1+c) := by
    have hcut := (start (c := c) (τ := τ)).hi hb hv he (le_refl 0)
      (le_min (by linarith) (by linarith))
      ((mul_le_mul_of_nonneg_left (hi_top b _) hv').trans hD)
      (by simpa [capHi] using hD')
    simpa using hcut.weaken (min_le_right _ _) le_rfl
  have h₂ := h₁.lo hb hv he (le_refl 0) hD' hP (by simpa [capLo] using hP')
  simpa using h₂.weaken le_rfl (min_le_right _ _)

theorem u_range (H : Caps c τ D P) (hc : 1 < c) (ht : 0 < τ)
    (h : Extremes (1+c) τ m M l u) {y : ℝ → ℝ} (hy : ∀ t, y t ∈ Icc m M) :
    ∀ t, 1+c-y t ∈ Icc (-D) P := by
  obtain ⟨hD,hP⟩ := H.sound hc ht h
  intro t
  obtain ⟨hl,hu⟩ := hy t
  exact ⟨by linarith, by linarith⟩

end Caps
end Nicholson
end

end

/- Spectral.lean -/
section
/-!
Spectral lower bound for the paired integral in Nicholson PR 666.

Use angular frequency Ω = 2πξ. We solve the linear relation backwards
for n̂ in terms of û. This needs no division by a Fourier coefficient.
The denominator of the original transfer function disappears, and the
quadratic density becomes Φ(Ω) |û(ξ)|².
-/

noncomputable section
namespace Nicholson

open MeasureTheory FourierTransform
open scoped ContDiff SchwartzMap ComplexConjugate ComplexInnerProductSpace

def specGamma (c τ Ω : ℝ) : ℝ :=
  1 + (Real.cos (τ*Ω) - Ω * Real.sin (τ*Ω)) / c

def specSigma (c τ Ω : ℝ) : ℝ :=
  (Real.sin (τ*Ω) + Ω * Real.cos (τ*Ω)) / c

def specPhi (c τ ℓ w A B k D q e Ω : ℝ) : ℝ :=
  let γ := specGamma c τ Ω
  let σ := specSigma c τ Ω
  let S := 1 + Real.cos (ℓ*Ω)
  (A + B * Real.cos (ℓ*Ω) + e / w^2 * Ω^2) * (γ^2 + σ^2) +
    (k * S - 1) * γ - D * S + q * Ω * σ

namespace Spectral

def castSig (f : ℝ → ℝ) (t : ℝ) : ℂ := f t
def hat (f : ℝ → ℝ) : ℝ → ℂ := 𝓕 (castSig f)
def dot (u v : ℂ) : ℝ := (inner ℂ u v).re

structure Nice (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  supp : HasCompactSupport f

variable {f g : ℝ → ℝ}

lemma Nice.shift (hf : Nice f) (a : ℝ) : Nice (fun t => f (t+a)) := by
  exact ⟨hf.smooth.comp (contDiff_id.add contDiff_const),
    hf.supp.comp_homeomorph (Homeomorph.addRight a)⟩

lemma Nice.shiftSub (hf : Nice f) (a : ℝ) : Nice (fun t => f (t-a)) := by
  simpa only [sub_eq_add_neg] using hf.shift (-a)

lemma Nice.diff (hf : Nice f) : Nice (deriv f) :=
  ⟨(contDiff_infty_iff_deriv.mp hf.smooth).2, hf.supp.deriv⟩

lemma Nice.cast_cont (hf : Nice f) : ContDiff ℝ ∞ (castSig f) :=
  Complex.ofRealCLM.contDiff.comp hf.smooth

lemma Nice.cast_supp (hf : Nice f) : HasCompactSupport (castSig f) :=
  hf.supp.comp_left (g := Complex.ofReal) Complex.ofReal_zero

lemma Nice.cast_int (hf : Nice f) : Integrable (castSig f) :=
  hf.cast_cont.continuous.integrable_of_hasCompactSupport hf.cast_supp

def Nice.asSchwartz (hf : Nice f) : 𝓢(ℝ,ℂ) :=
  hf.cast_supp.toSchwartzMap hf.cast_cont

/-- Both integrands are integrable so the identity is closed under linear combinations. -/
structure Matches (f g : ℝ → ℝ) : Prop where
  time : Integrable f
  freq : Integrable g
  eq : (∫ t, f t) = ∫ ξ, g ξ

lemma Matches.add {f' g' : ℝ → ℝ} (h : Matches f g) (h' : Matches f' g') :
    Matches (fun t => f t + f' t) (fun ξ => g ξ + g' ξ) := by
  refine ⟨h.time.add h'.time, h.freq.add h'.freq, ?_⟩
  rw [integral_add h.time h'.time, integral_add h.freq h'.freq, h.eq, h'.eq]

lemma Matches.sub {f' g' : ℝ → ℝ} (h : Matches f g) (h' : Matches f' g') :
    Matches (fun t => f t - f' t) (fun ξ => g ξ - g' ξ) := by
  refine ⟨h.time.sub h'.time, h.freq.sub h'.freq, ?_⟩
  rw [integral_sub h.time h'.time, integral_sub h.freq h'.freq, h.eq, h'.eq]

lemma Matches.scale (h : Matches f g) (a : ℝ) :
    Matches (fun t => a * f t) (fun ξ => a * g ξ) := by
  refine ⟨h.time.const_mul a, h.freq.const_mul a, ?_⟩
  rw [integral_const_mul, integral_const_mul, h.eq]

lemma schwartzInner (f g : 𝓢(ℝ,ℂ)) : Integrable (fun t => inner ℂ (f t) (g t)) := by
  refine (g.integrable.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 f)).mono'
    (f.continuous.inner (𝕜 := ℂ) g.continuous).aestronglyMeasurable ?_
  exact ae_of_all _ fun t => (norm_inner_le_norm (𝕜 := ℂ) (f t) (g t)).trans
    (mul_le_mul_of_nonneg_right (f.norm_le_seminorm ℝ t) (norm_nonneg _))

lemma Nice.pair (hf : Nice f) (hg : Nice g) :
    Matches (fun t => f t * g t) (fun ξ => dot (hat f ξ) (hat g ξ)) := by
  have hreal : (fun t => f t * g t) = (fun t => (inner ℂ (hf.asSchwartz t) (hg.asSchwartz t)).re) := by
    funext t
    change _ = (inner ℂ (f t : ℂ) (g t : ℂ)).re
    simp [RCLike.inner_apply, mul_comm]
  rw [hreal]
  have HT := schwartzInner hf.asSchwartz hg.asSchwartz
  have HS := schwartzInner (𝓕 hf.asSchwartz) (𝓕 hg.asSchwartz)
  refine ⟨HT.re, HS.re, ?_⟩
  exact (integral_re HT).trans ((congrArg Complex.re
    (SchwartzMap.integral_inner_fourier_fourier hf.asSchwartz hg.asSchwartz)).symm.trans
      (integral_re HS).symm)


def angular (ξ : ℝ) : ℝ := 2 * Real.pi * ξ
def phase (z : ℝ) : ℂ := (Real.cos z : ℂ) + (Real.sin z : ℂ) * Complex.I

lemma Nice.add (hf : Nice f) (hg : Nice g) : Nice (fun t => f t + g t) :=
  ⟨hf.smooth.add hg.smooth,hf.supp.add hg.supp⟩

lemma Nice.scale (hf : Nice f) (a : ℝ) : Nice (fun t => a * f t) :=
  ⟨contDiff_const.mul hf.smooth,hf.supp.mul_left (f := fun _ => a)⟩

lemma hat_shift (f : ℝ → ℝ) (a ξ : ℝ) :
    hat (fun t => f (t+a)) ξ = phase (a * angular ξ) * hat f ξ := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ ℝ) (castSig f) a) ξ
  change hat (fun t => f (t+a)) ξ = Real.fourierChar (inner ℝ a ξ) • hat f ξ at h
  rw [h, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Complex.exp_ofReal_mul_I]
  rw [show 2 * Real.pi * inner ℝ a ξ = a * angular ξ by rw [Real.inner_apply]; unfold angular; ring]
  rfl

lemma hat_shiftSub (f : ℝ → ℝ) (a ξ : ℝ) :
    hat (fun t => f (t-a)) ξ = phase (-(a * angular ξ)) * hat f ξ := by
  simpa only [neg_mul, sub_eq_add_neg] using hat_shift f (-a) ξ

lemma Nice.hat_deriv (hf : Nice f) (ξ : ℝ) :
    hat (deriv f) ξ = ((angular ξ : ℂ) * Complex.I) * hat f ξ := by
  have hD : Differentiable ℝ f := hf.smooth.differentiable (by simp)
  have hh : castSig (deriv f) = deriv (castSig f) := by
    funext t
    exact (hD t).hasDerivAt.ofReal_comp.deriv.symm
  have hd : Integrable (deriv (castSig f)) := hh ▸ hf.diff.cast_int
  unfold hat
  rw [hh, Real.fourier_deriv hf.cast_int (hf.cast_cont.differentiable (by simp)) hd]
  simp only [smul_eq_mul, angular, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

lemma Nice.hat_add (hf : Nice f) (hg : Nice g) (ξ : ℝ) :
    hat (fun t => f t + g t) ξ = hat f ξ + hat g ξ := by
  unfold hat
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_add
    ((Real.fourierIntegral_convergent_iff ξ).2 hf.cast_int)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg.cast_int)]
  simp only [castSig, Complex.ofReal_add, smul_add]

lemma hat_scale (f : ℝ → ℝ) (a ξ : ℝ) :
    hat (fun t => a * f t) ξ = (a : ℂ) * hat f ξ := by
  have h := congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
    (innerₗ ℝ) (castSig f) (a : ℂ)) ξ
  have h1 : castSig (fun t => a * f t) = (a:ℂ) • castSig f := by
    funext t
    simp only [castSig, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  unfold hat
  rw [h1]
  exact h

def transfer (γ σ : ℝ) (z : ℂ) := -((γ:ℂ) + (σ:ℂ) * Complex.I) * z

lemma transferAlgebra (c τ Ω : ℝ) (z : ℂ) :
    (((-1/c:ℝ) : ℂ) * (phase (τ*Ω) * ((Ω : ℂ)*Complex.I*z) + phase (τ*Ω) * z) +
      ((-1:ℝ):ℂ) * z) = transfer (specGamma c τ Ω) (specSigma c τ Ω) z := by
  simp only [transfer, phase, specGamma, specSigma, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    div_eq_mul_inv]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma Nice.dde_hat {u n : ℝ → ℝ} (hu : Nice u) {c τ : ℝ} (hc : c ≠ 0)
    (heq : ∀ t, deriv u t = -u t - c * (u (t-τ) + n (t-τ))) (ξ : ℝ) :
    hat n ξ = transfer (specGamma c τ (angular ξ)) (specSigma c τ (angular ξ)) (hat u ξ) := by
  have hh : n = fun t => (-1/c) * (deriv u (t+τ) + u (t+τ)) + -1 * u t := by
    funext t
    rw [heq, add_sub_cancel_right]
    field_simp
    ring
  rw [hh, (((hu.diff.shift τ).add (hu.shift τ)).scale (-1/c)).hat_add (hu.scale (-1)),
    hat_scale, hat_scale, (hu.diff.shift τ).hat_add (hu.shift τ), hat_shift, hat_shift,
    hu.hat_deriv]
  exact transferAlgebra _ _ _ _


def energy (w A B k D q e : ℝ) (U N Ul Ur Nl Ud Nd : ℂ) : ℝ :=
  dot U N + A * dot N N + B * dot N Nl -
    k * (dot N U + (1/2) * (dot N Ul + dot N Ur)) -
    D/2 * (dot U U + 2 * dot U Ul + dot Ul Ul) -
    q * dot N Ud + e/w^2 * dot Nd Nd

lemma dot_expand (x y : ℂ) : dot x y = x.re*y.re + x.im*y.im := by
  simp [dot, RCLike.inner_apply]
  ring

lemma dot_phase (z : ℂ) (x : ℝ) :
    dot z (phase (-x) * z) = Real.cos x * dot z z := by
  simp only [dot_expand, phase, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
  ring

lemma dot_phase_both (z : ℂ) (x : ℝ) :
    dot (phase (-x)*z) (phase (-x)*z) = dot z z := by
  calc
    _ = (Real.sin x ^ 2 + Real.cos x ^ 2) * dot z z := by
      simp only [dot_expand, phase, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

lemma dot_phase_pair (z y : ℂ) (x : ℝ) :
    dot y (phase (-x) * z) + dot y (phase x * z) =
      2 * Real.cos x * dot y z := by
  simp only [dot_expand, phase, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
  ring

lemma dot_deriv (z : ℂ) (Ω : ℝ) :
    dot ((Ω:ℂ)*Complex.I * z) ((Ω:ℂ)*Complex.I * z) = Ω^2 * dot z z := by
  simp [dot_expand]
  ring

lemma dot_transfer_left (z : ℂ) (γ σ : ℝ) :
    dot (transfer γ σ z) z = - γ * dot z z := by
  simp [dot_expand, transfer]
  ring

lemma dot_transfer_right (z : ℂ) (γ σ : ℝ) :
    dot z (transfer γ σ z) = - γ * dot z z := by
  simp [dot_expand, transfer]
  ring

lemma dot_transfer_both (z : ℂ) (γ σ : ℝ) :
    dot (transfer γ σ z) (transfer γ σ z) = (γ^2 + σ^2) * dot z z := by
  simp [dot_expand, transfer]
  ring

lemma dot_transfer_deriv (z : ℂ) (γ σ Ω : ℝ) :
    dot (transfer γ σ z) ((Ω:ℂ)*Complex.I * z) = - Ω * σ * dot z z := by
  simp [dot_expand, transfer]
  ring

theorem energy_formula {c τ ℓ w A B k D q e Ω : ℝ} {U N : ℂ}
    (h : N = transfer (specGamma c τ Ω) (specSigma c τ Ω) U) :
    energy w A B k D q e U N (phase (-(ℓ*Ω))*U) (phase (ℓ*Ω)*U)
      (phase (-(ℓ*Ω))*N) ((Ω:ℂ)*Complex.I * U) ((Ω:ℂ)*Complex.I * N) =
      specPhi c τ ℓ w A B k D q e Ω * dot U U := by
  unfold energy
  rw [dot_phase, dot_phase_pair, dot_phase, dot_phase_both, dot_deriv, h,
    dot_transfer_left, dot_transfer_right, dot_transfer_both, dot_transfer_deriv]
  unfold specPhi
  ring

lemma phi_even (c τ ℓ w A B k D q e Ω : ℝ) :
    specPhi c τ ℓ w A B k D q e (-Ω) = specPhi c τ ℓ w A B k D q e Ω := by
  have hg : specGamma c τ (-Ω) = specGamma c τ Ω := by
    simp [specGamma]
  have hs : specSigma c τ (-Ω) = -specSigma c τ Ω := by
    simp only [specSigma, mul_neg, Real.sin_neg, Real.cos_neg, neg_mul]
    ring
  simp only [specPhi, hg, hs, mul_neg, Real.cos_neg, neg_sq, neg_mul, neg_neg]

lemma match_energy {u n : ℝ → ℝ} (hu : Nice u) (hn : Nice n) (ℓ w A B k D q e : ℝ) :
    Matches (fun t => u t * n t + A * (n t)^2 + B * n t * n (t-ℓ) -
      k * n t * (u t + (u (t-ℓ) + u (t+ℓ))/2) - D/2 * (u t + u (t-ℓ))^2 -
      q * n t * deriv u t + e/w^2 * (deriv n t)^2)
      (fun ξ => energy w A B k D q e (hat u ξ) (hat n ξ)
        (hat (fun t => u (t-ℓ)) ξ) (hat (fun t => u (t+ℓ)) ξ)
        (hat (fun t => n (t-ℓ)) ξ) (hat (deriv u) ξ) (hat (deriv n) ξ)) := by
  have h1 := ((hu.pair hn).add ((hn.pair hn).scale A)).add ((hn.pair (hn.shiftSub ℓ)).scale B)
  have h2 := (hn.pair hu).add (((hn.pair (hu.shiftSub ℓ)).add
    (hn.pair (hu.shift ℓ))).scale (1/2))
  have h3 := ((hu.pair hu).add ((hu.pair (hu.shiftSub ℓ)).scale 2)).add
    ((hu.shiftSub ℓ).pair (hu.shiftSub ℓ))
  have h := (((h1.sub (h2.scale k)).sub (h3.scale (D/2))).sub
    ((hn.pair hu.diff).scale q)).add ((hn.diff.pair hn.diff).scale (e/w^2))
  unfold energy
  convert h using 1
  funext t
  ring

end Spectral

open Spectral

/-- A paired-integral lower bound on the whole line, for smooth compact signals
satisfying the linear delayed identity. -/
theorem whole_line_nonneg {u n : ℝ → ℝ} {c τ ℓ w A B k D q e : ℝ}
    (hu : ContDiff ℝ ∞ u) (hu' : HasCompactSupport u)
    (hn : ContDiff ℝ ∞ n) (hn' : HasCompactSupport n) (hc : c ≠ 0)
    (heq : ∀ t, deriv u t = -u t - c * (u (t-τ) + n (t-τ)))
    (hΦ : ∀ Ω, 0 ≤ Ω → 0 ≤ specPhi c τ ℓ w A B k D q e Ω) :
    0 ≤ ∫ t, (u t * n t + A * (n t)^2 + B * n t * n (t-ℓ) -
      k * n t * (u t + (u (t-ℓ) + u (t+ℓ))/2) - D/2 * (u t + u (t-ℓ))^2 -
      q * n t * deriv u t + e/w^2 * (deriv n t)^2) := by
  have hu0 : Nice u := ⟨hu, hu'⟩
  have hn0 : Nice n := ⟨hn, hn'⟩
  rw [(match_energy hu0 hn0 ℓ w A B k D q e).eq]
  apply integral_nonneg
  intro ξ
  dsimp only [Pi.zero_apply]
  rw [hat_shiftSub u ℓ ξ, hat_shift u ℓ ξ, hat_shiftSub n ℓ ξ, hu0.hat_deriv, hn0.hat_deriv,
    energy_formula (hu0.dde_hat hc heq ξ)]
  apply mul_nonneg
  · rcases le_total 0 (angular ξ) with h | h
    · exact hΦ _ h
    · rw [← phi_even]
      exact hΦ _ (neg_nonneg.mpr h)
  · rw [dot_expand]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)


/-- Given a compactly supported state, reconstruct the nonlinear signal
needed to solve the delay identity exactly on the entire line. -/
def spectralResidual (u : ℝ → ℝ) (c τ t : ℝ) : ℝ :=
  -(deriv u (t+τ) + u (t+τ))/c - u t

theorem nice_residual {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hu' : HasCompactSupport u)
    (c τ : ℝ) : Spectral.Nice (spectralResidual u c τ) := by
  have h : Spectral.Nice u := ⟨hu,hu'⟩
  have heq : spectralResidual u c τ =
      fun t => (-1/c) * (deriv u (t+τ) + u (t+τ)) + -1 * u t := by
    funext t
    unfold spectralResidual
    ring
  rw [heq]
  exact (((h.diff.shift τ).add (h.shift τ)).scale (-1/c)).add (h.scale (-1))

theorem residual_eqn (u : ℝ → ℝ) {c : ℝ} (τ : ℝ) (hc : c ≠ 0) (t : ℝ) :
    deriv u t = -u t - c * (u (t-τ) + spectralResidual u c τ (t-τ)) := by
  unfold spectralResidual
  rw [sub_add_cancel]
  field_simp
  ring

theorem whole_line_residual_nonneg {u : ℝ → ℝ} {c τ ℓ w A B k D q e : ℝ}
    (hu : ContDiff ℝ ∞ u) (hu' : HasCompactSupport u) (hc : c ≠ 0)
    (hΦ : ∀ Ω, 0 ≤ Ω → 0 ≤ specPhi c τ ℓ w A B k D q e Ω) :
    let n := spectralResidual u c τ
    0 ≤ ∫ t, (u t * n t + A * (n t)^2 + B * n t * n (t-ℓ) -
      k * n t * (u t + (u (t-ℓ) + u (t+ℓ))/2) - D/2 * (u t + u (t-ℓ))^2 -
      q * n t * deriv u t + e/w^2 * (deriv n t)^2) :=
  whole_line_nonneg hu hu' (nice_residual hu hu' c τ).smooth (nice_residual hu hu' c τ).supp
    hc (residual_eqn u τ hc) hΦ

end Nicholson

end
end

/- SpectralPanels.lean -/
section
/-! Compact frequency panels for the paired energy. The assumptions on a panel
are the three Bernstein inequalities from the computation. The tails use no
panel data. In the small-angle tail we work directly with the real sine and
cosine errors. -/

noncomputable section
open Real
namespace Nicholson.Freq

def L (β x : ℝ) := cos β * cos ((π-β)*x) - sin β * x * sin ((π-β)*x)
def M (β x : ℝ) := cos β * sin ((π-β)*x) + sin β * x * cos ((π-β)*x)
def S (x : ℝ) := 1 + cos (π*x)
def H (β x : ℝ) := cos β ^ 2 + (sin β * x)^2
def Q (β : ℝ) := sin β ^ 2 / ((π-β) + cos β * sin β)
def aVal (A B e x : ℝ) := A + B * cos (π*x) + e * x^2
def N (β x l : ℝ) := (1 + l * L β x)^2 + (l * M β x)^2
def Phi (A B k D e β x l : ℝ) :=
  aVal A B e x * N β x l + (k * S x - 1) * (1 + l * L β x) -
    D * S x + Q β * x * (l * M β x)

lemma LM (β x : ℝ) : L β x ^ 2 + M β x ^ 2 = H β x := by
  calc
    _ = H β x * (sin ((π-β)*x)^2 + cos ((π-β)*x)^2) := by unfold L M H; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

lemma N_expand (β x l : ℝ) :
    N β x l = 1 + 2 * l * L β x + l^2 * H β x := by
  unfold N
  rw [← LM]
  ring

lemma normalize {c τ ℓ w q β l : ℝ}
    (hw : 0 < w) (hθ : τ*w = π-β) (hℓ : ℓ*w = π)
    (hR : l * cos β = 1/c) (hp : l * sin β = w/c) (hq : q*w = Q β)
    (A B k D e x : ℝ) :
    specPhi c τ ℓ w A B k D q e (w*x) = Phi A B k D e β x l := by
  have hg : specGamma c τ (w*x) = 1 + l * L β x := by
    unfold specGamma L
    rw [← mul_assoc τ, hθ, mul_sub l, ← mul_assoc l, ← mul_assoc l,
      ← mul_assoc l, hR, hp]
    ring
  have hm : specSigma c τ (w*x) = l * M β x := by
    unfold specSigma M
    rw [← mul_assoc τ, hθ, mul_add l, ← mul_assoc l, ← mul_assoc l,
      ← mul_assoc l, hR, hp]
    ring
  have he : e / w^2 * (w*x)^2 = e * x^2 := by field_simp
  simp only [specPhi, Phi, S, N, aVal, hg, hm, he, ← mul_assoc ℓ, hℓ,
    ← mul_assoc q, hq]

def c0 (A B k D e β x : ℝ) :=
  aVal A B e x * ((1+L β x)^2 + M β x ^ 2) +
    (k*S x - 1)*(1+L β x) - D*S x + Q β*x*M β x

def c1 (A B k e β x : ℝ) :=
  2*aVal A B e x * (H β x + L β x) + (k*S x-1)*L β x + Q β*x*M β x

def c2 (A B e β x : ℝ) := aVal A B e x * H β x

def Bernstein (A B k D e β x : ℝ) : Prop :=
  0 ≤ c0 A B k D e β x ∧
  0 ≤ 10*c0 A B k D e β x + c1 A B k e β x ∧
  0 ≤ 25*c0 A B k D e β x + 5*c1 A B k e β x + c2 A B e β x

lemma bernstein_nonneg {A B k D e β x l : ℝ} (hl : 1 ≤ l) (hl' : l ≤ 6/5)
    (h : Bernstein A B k D e β x) : 0 ≤ Phi A B k D e β x l := by
  let y := l-1
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have hy' : 0 ≤ 1-5*y := by dsimp [y]; linarith
  have he :
      Phi A B k D e β x l = (1 - 5*y)^2 * c0 A B k D e β x +
        y * (1-5*y) * (10*c0 A B k D e β x + c1 A B k e β x) +
        y^2 * (25*c0 A B k D e β x + 5*c1 A B k e β x + c2 A B e β x) := by
    unfold Phi N c0 c1 c2
    rw [← LM]
    dsimp [y]
    ring
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h.1)
    (mul_nonneg (mul_nonneg hy hy') h.2.1)) (mul_nonneg (sq_nonneg _) h.2.2)

lemma s_bounds (x : ℝ) : 0 ≤ S x ∧ S x ≤ 2 := by
  unfold S
  constructor <;> linarith [neg_one_le_cos (π*x), cos_le_one (π*x)]

lemma h_expand (β x : ℝ) : H β x = 1 + sin β ^ 2 * (x^2 - 1) := by
  unfold H
  linarith [Real.sin_sq_add_cos_sq β]

lemma n_mono {β x l : ℝ} (hl : 1 ≤ l) (hh : 1 ≤ H β x) :
    N β x 1 ≤ N β x l := by
  have h0 : 0 ≤ H β x + L β x := by
    have h := N_expand β x 1
    have hp : 0 ≤ N β x 1 := by unfold N; positivity
    nlinarith only [hh, h, hp]
  rw [N_expand, N_expand]
  have h1 := mul_nonneg (sub_nonneg.mpr hl) h0
  have h2 := mul_nonneg (sq_nonneg (l-1)) (zero_le_one.trans hh)
  linarith only [h1,h2]

lemma cos_error (t : ℝ) : |cos t - 1| ≤ t^2/2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one t))]
  linarith [Real.one_sub_sq_div_two_le_cos (x := t)]

lemma sin_error {t : ℝ} (ht : 0 ≤ t) : |sin t - t| ≤ t^2/2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (sin_le ht))]
  rcases le_total t 3 with h | h
  · linarith only [Real.sin_ge_sub_cube ht, mul_le_mul_of_nonneg_right h (sq_nonneg t)]
  · nlinarith [neg_one_le_sin t]

lemma sin_lower {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 3/4) : 9/10 * β ≤ sin β := by
  have h := pow_le_pow_left₀ hb hb' 2
  linarith [mul_le_mul_of_nonneg_right h hb, Real.sin_ge_sub_cube hb]

lemma high_errors {β x : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 3/4) (hx : 11/4 ≤ x) :
    |cos (β*x) - cos β| ≤ H β x - 1 ∧ |sin (β*x) - x*sin β| ≤ H β x - 1 := by
  have hx' : 1 ≤ x := by linarith
  have hxp : 0 ≤ x := by linarith
  have hh : (β*x)^2/2 + x * (β^2/2) ≤ H β x - 1 := by
    rw [h_expand]
    have h1 : (x^2+x)/2 ≤ (9/10)^2 * (x^2-1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg β)
    have h3 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (sin_lower hb hb') 2)
      (by nlinarith : 0 ≤ x^2-1)
    linarith only [h2,h3]
  constructor
  · rw [show cos (β*x) - cos β = (cos (β*x) - 1) - (cos β - 1) by ring]
    refine (abs_sub _ _).trans ((add_le_add (cos_error _) (cos_error _)).trans ?_)
    exact le_trans (add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hx')) hh
  · rw [show sin (β*x) - x*sin β = (sin (β*x) - β*x) - x*(sin β-β) by ring]
    refine (abs_sub _ _).trans (le_trans ?_ hh)
    rw [abs_mul, abs_of_nonneg hxp]
    exact add_le_add (sin_error (mul_nonneg hb hxp))
      (mul_le_mul_of_nonneg_left (sin_error hb) hxp)

lemma distance_id (β x : ℝ) :
    2*S x = (cos ((π-β)*x) + cos (β*x))^2 + (sin ((π-β)*x) - sin (β*x))^2 := by
  have hc : cos (π*x) = cos ((π-β)*x)*cos (β*x) - sin ((π-β)*x)*sin (β*x) := by
    rw [← Real.cos_add, show (π-β)*x + β*x = π*x by ring]
  unfold S
  rw [hc]
  linarith only [sin_sq_add_cos_sq ((π-β)*x),sin_sq_add_cos_sq (β*x)]

lemma dist_N1 (β x : ℝ) :
    N β x 1 = (cos ((π-β)*x) + cos β)^2 + (sin ((π-β)*x) - x*sin β)^2 := by
  rw [N_expand]
  unfold L H
  linarith only [sin_sq_add_cos_sq ((π-β)*x)]

lemma perturb_sq {u v w T : ℝ} (h : |v-w| ≤ T) :
    (u+v)^2 ≤ 2*(u+w)^2 + 2*T^2 := by
  have he : (v-w)^2 ≤ T^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith only [sq_nonneg ((u+w)-(v-w)),he]

lemma first_S {β x l : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 3/4)
    (hx : 11/4 ≤ x) (hl : 1 ≤ l) : S x ≤ 25 * N β x l := by
  by_cases hn : 1/10 ≤ N β x l
  · linarith only [hn,(s_bounds x).2]
  have h0 : 1 ≤ H β x := by
    rw [h_expand]; exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (by nlinarith))
  obtain ⟨h1,h2⟩ := high_errors hb hb' hx
  have he : 2*S x ≤ 2*N β x 1 + 4*(H β x - 1)^2 := by
    rw [distance_id, dist_N1]
    have h2' : |-(sin (β*x)) - -(x*sin β)| ≤ H β x - 1 := by
      rw [neg_sub_neg,abs_sub_comm]; exact h2
    linarith only [perturb_sq (u := cos ((π-β)*x)) h1, perturb_sq (u := sin ((π-β)*x)) h2']
  have hN := n_mono hl h0
  have ht : (H β x - 1)^2 ≤ 10 * N β x 1 := by
    have haa : 0 ≤ N β x 1 := by unfold N; positivity
    have hbb : (N β x 1)^2 ≤ N β x 1 := by nlinarith only [hN, hn, haa]
    have hcc : (1 + L β x)^2 ≤ N β x 1 := by
      simp only [N,one_mul]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hd : H β x - 1 = N β x 1 - 2*(1 + L β x) := by rw [N_expand]; ring
    rw [hd]
    linarith only [hbb,hcc,sq_nonneg (N β x 1 + 2*(1 + L β x))]
  linarith only [he, ht, hN, sq_nonneg (H β x - 1)]

lemma cos_pos_small {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1.15) : 0 < cos β :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_d2], by linarith [pi_gt_d2]⟩

lemma first_Q {β x : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 3/4)
    (hx : 11/4 ≤ x) : |2 * Q β * x * M β x| ≤ H β x - 1 := by
  have hxp : 0 ≤ x := by linarith
  have hp : 0 ≤ sin β := le_trans (by positivity) (sin_lower hb hb')
  have hr := cos_pos_small hb (by linarith)
  have ht : 2.39 ≤ π - β + cos β*sin β := by linarith [pi_gt_d2, mul_nonneg hr.le hp]
  have hd : 0 < π - β + cos β*sin β := by linarith
  have hq : 0 ≤ Q β := div_nonneg (sq_nonneg _) hd.le
  have h2 : H β x ≤ x^2 := by
    have h1 : sin β^2 ≤ 1 := by linarith [sin_sq_add_cos_sq β, sq_nonneg (cos β)]
    rw [h_expand]
    linarith only [mul_le_mul_of_nonneg_right h1 (by nlinarith : 0 ≤ x^2 - 1)]
  have h3 : |M β x| ≤ x := by
    rw [← LM] at h2
    exact abs_le_of_sq_le_sq (by linarith [sq_nonneg (L β x)]) hxp
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Q β*x)]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  rw [h_expand,add_sub_cancel_left,Q]
  have h4 : 2*x^2 ≤ (x^2-1)*(π-β+cos β*sin β) := by
    have h5 := mul_le_mul_of_nonneg_left ht (by nlinarith : 0 ≤ x^2-1)
    nlinarith only [h5,hx]
  rw [show 2 * (sin β^2 / (π-β+cos β*sin β))*x*x = (2*x^2 * sin β^2) / (π-β+cos β*sin β) by ring, div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg (sin β))]

lemma first_tail {β x l : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 3/4)
    (hx : 11/4 ≤ x) (hl : 1 ≤ l) : 0 ≤ Phi 1.5 0 0 0.04 0 β x l := by
  have hs := first_S hb hb' hx hl
  have hq := (abs_le.mp (first_Q hb hb' hx)).1
  have hl0 := zero_le_one.trans hl
  have hh : 0 ≤ H β x := by unfold H; positivity
  have ha := mul_le_mul_of_nonneg_left hq hl0
  have h₂ := mul_nonneg (sub_nonneg.mpr hl) (by positivity : 0 ≤ l*H β x + 1)
  unfold Phi aVal
  linarith only [hs,ha,h₂,N_expand β x l]

lemma later_Q {β : ℝ} (hb : 0.42 ≤ β) (hb' : β ≤ 1.15) :
    0.4 ≤ sin β ∧ 0 ≤ Q β ∧ Q β ≤ 0.51 * sin β := by
  have hp : 0.4 ≤ sin β := by
    have h0 : 0.4 ≤ sin 0.42 := by
      linarith only [sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.42)]
    exact h0.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_gt_d2]) (by linarith [pi_gt_d2]) hb)
  have hp0 : 0 ≤ sin β := by linarith
  have hr := cos_pos_small (by linarith) hb'
  have ht : 1.99 ≤ π - β + cos β * sin β := by linarith [pi_gt_d2,mul_nonneg hr.le hp0]
  have hd : 0 < π - β + cos β * sin β := by linarith
  refine ⟨hp, div_nonneg (sq_nonneg _) hd.le, ?_⟩
  rw [Q,div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left ht hp0,
    mul_le_mul_of_nonneg_left (Real.sin_le_one β) hp0, hp0]

lemma later_bound {β x l : ℝ} (hx : 9 ≤ x) (hl : 1 ≤ l)
    (hp : 0.4 ≤ sin β) :
    let z := √(N β x l)
    2.6 ≤ z ∧ sin β * x ≤ z+1 ∧ |1 + l*L β x| ≤ z ∧ |l*M β x| ≤ z := by
  let z := √(N β x l)
  have hz : 0 ≤ z := sqrt_nonneg _
  have hzs : z^2 = N β x l := Real.sq_sqrt (by unfold N; positivity)
  have hγ : |1+l*L β x| ≤ z := by
    apply abs_le_of_sq_le_sq _ hz
    rw [hzs,N]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hσ : |l*M β x| ≤ z := by
    apply abs_le_of_sq_le_sq _ hz
    rw [hzs,N]; exact le_add_of_nonneg_left (sq_nonneg _)
  have h2 : (sin β * x)^2 ≤ l^2 * H β x := by
    have h₁ : 1 ≤ l^2 := by nlinarith
    exact (le_add_of_nonneg_left (sq_nonneg (cos β))).trans
      (le_mul_of_one_le_left (by positivity) h₁)
  have h3 : sin β * x ≤ z + 1 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h2, hzs, N_expand β x l, (abs_le.mp hγ).1]
  have h4 := mul_le_mul hp hx (by norm_num) (by linarith)
  exact ⟨by change 2.6 ≤ z; linarith only [h3,h4], h3,hγ,hσ⟩

lemma later_lower {β x l k D a d m : ℝ} (hx : 9 ≤ x) (hl : 1 ≤ l)
    (hb : 0.42 ≤ β) (hb' : β ≤ 1.15)
    (ha : d ≤ a) (hD : 0 ≤ D) (hm : |k*S x-1| ≤ m) :
    let z := √(N β x l)
    d*z^2 - (m+0.51*(z+1))*z - 2*D ≤
      a*N β x l + (k*S x-1)*(1+l*L β x) - D*S x + Q β*x*(l*M β x) := by
  obtain ⟨hp,hq,hq'⟩ := later_Q hb hb'
  obtain ⟨hz,hv,hγ,hσ⟩ := later_bound hx hl hp
  let z := √(N β x l)
  have hz0 : 0 ≤ z := sqrt_nonneg _
  have hN : 0 ≤ N β x l := by unfold N; positivity
  have h1 : |(k*S x-1)*(1+l*L β x)| ≤ m*z := by
    rw [abs_mul]
    exact mul_le_mul hm hγ (abs_nonneg _) ((abs_nonneg _).trans hm)
  have h2 : |Q β*x*(l*M β x)| ≤ 0.51*(z+1)*z := by
    have hx' : 0 ≤ x := by linarith
    have hQ : Q β*x ≤ 0.51*(z+1) := by
      linarith only [hv,mul_le_mul_of_nonneg_right hq' hx']
    rw [abs_mul, abs_of_nonneg (mul_nonneg hq hx')]
    exact mul_le_mul hQ hσ (abs_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (s_bounds x).2 hD
  dsimp only
  rw [Real.sq_sqrt hN]
  dsimp [z] at h1 h2
  linarith only [(abs_le.mp h1).1,(abs_le.mp h2).1,h3,mul_le_mul_of_nonneg_right ha hN]

lemma second_tail {β x l : ℝ} (hb : 0.42 ≤ β) (hb' : β ≤ 1.15)
    (hx : 9 ≤ x) (hl : 1 ≤ l) : 0 ≤ Phi 1.3 0 1 0.26 0 β x l := by
  have hz := (later_bound hx hl (later_Q hb hb').1).1
  have h1 : |1*S x-1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(s_bounds x).1,(s_bounds x).2]
  apply le_trans _ (later_lower hx hl hb hb'
    (by unfold aVal; norm_num : 1.3 ≤ aVal 1.3 0 0 x) (by norm_num : (0:ℝ) ≤ 0.26) h1)
  nlinarith only [hz]

lemma third_tail {β x l : ℝ} (hb : 0.42 ≤ β) (hb' : β ≤ 1.15)
    (hx : 9 ≤ x) (hl : 1 ≤ l) : 0 ≤ Phi 0.5 (-1.15) 1.55 0.45 0.13 β x l := by
  have hz := (later_bound hx hl (later_Q hb hb').1).1
  have h1 : |1.55*S x-1| ≤ 2.1 := by
    rw [abs_le]
    constructor <;> linarith [(s_bounds x).1,(s_bounds x).2]
  have ha : 3 ≤ aVal 0.5 (-1.15) 0.13 x := by
    unfold aVal
    nlinarith [cos_le_one (π*x)]
  apply le_trans _ (later_lower hx hl hb hb' ha (by norm_num : (0:ℝ) ≤ 0.45) h1)
  nlinarith only [hz]


/-- Each of the three coefficient choices used in the published submission. -/
def Row (A B k D e β X : ℝ) : Prop :=
  (0 ≤ β ∧ β ≤ 0.75 ∧ A = 1.5 ∧ B = 0 ∧ k = 0 ∧ D = 0.04 ∧ e = 0 ∧ X = 11/4) ∨
  (0.42 ≤ β ∧ β ≤ 0.98 ∧ A = 1.3 ∧ B = 0 ∧ k = 1 ∧ D = 0.26 ∧ e = 0 ∧ X = 9) ∨
  (0.81 ≤ β ∧ β ≤ 1.15 ∧ A = 0.5 ∧ B = -1.15 ∧ k = 1.55 ∧ D = 0.45 ∧ e = 0.13 ∧ X = 9)

/-- Only a compact range of angles and frequencies must be checked numerically. -/
def PanelCheck : Prop :=
  ∀ A B k D e β X x, Row A B k D e β X → 0 ≤ x → x ≤ X → Bernstein A B k D e β x

lemma tail {A B k D e β X x l : ℝ} (hr : Row A B k D e β X) (hl : 1 ≤ l) (hx : X ≤ x) :
    0 ≤ Phi A B k D e β x l := by
  rcases hr with ⟨hb,hb',rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨hb,hb',rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨hb,hb',rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact first_tail hb (by linarith) hx hl
  · exact second_tail hb (by linarith) hx hl
  · exact third_tail (by linarith) hb' hx hl

lemma specPhi_from_panels {c τ ℓ w q β l A B k D e X : ℝ}
    (hr : Row A B k D e β X)
    (hc : ∀ x, 0 ≤ x → x ≤ X → Bernstein A B k D e β x)
    (hw : 0 < w) (hθ : τ*w = π-β) (hℓ : ℓ*w = π)
    (hR : l * cos β = 1/c) (hp : l * sin β = w/c) (hq : q*w = Q β)
    (hl : 1 ≤ l) (hl' : l ≤ 6/5) :
    ∀ Ω, 0 ≤ Ω → 0 ≤ specPhi c τ ℓ w A B k D q e Ω := by
  intro Ω hΩ
  let x := Ω/w
  have hx : 0 ≤ x := div_nonneg hΩ hw.le
  rw [show Ω = w*x from (mul_div_cancel₀ Ω hw.ne').symm,
    normalize hw hθ hℓ hR hp hq]
  rcases le_total x X with h | h
  · exact bernstein_nonneg hl hl' (hc x hx h)
  · exact tail hr hl h

/-- Recover the angular variables in the check from the characteristic
frequency, with C the critical gain and c the actual gain. -/
theorem critical_specPhi {c τ C β w A B k D e X : ℝ}
    (hr : Row A B k D e β X)
    (hpan : PanelCheck) (hc : 0 < c) (hcC : c ≤ C) (hC : C ≤ 6*c/5)
    (hw : 0 < w) (hθ : τ*w = π-β) (hrc : C * cos β = 1) (hpc : C * sin β = w) :
    ∀ Ω, 0 ≤ Ω → 0 ≤ specPhi c τ (π/w) w A B k D (1/(1+τ*C^2)) e Ω := by
  have hCp := hc.trans_le hcC
  have he : C^2 = 1 + w^2 := by
    calc
      C^2 = (C * cos β)^2 + (C * sin β)^2 := by
        rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]
      _ = _ := by rw [hrc,hpc,one_pow]
  refine specPhi_from_panels (l := C/c) hr (fun x => hpan _ _ _ _ _ _ _ x hr) hw hθ
    (div_mul_cancel₀ π hw.ne') ?_ ?_ ?_ ?_ ?_
  · rw [div_mul_eq_mul_div, hrc]
  · rw [div_mul_eq_mul_div, hpc]
  · have hr' : cos β = 1/C := (eq_div_iff hCp.ne').mpr (by rw [mul_comm,hrc])
    have hp' : sin β = w/C := (eq_div_iff hCp.ne').mpr (by rw [mul_comm,hpc])
    unfold Q
    rw [← hθ, hr', hp']
    have hh : τ*w + (1/C)*(w/C) = w / C^2 * (1 + τ*C^2) := by field_simp; ring
    rw [hh, div_mul_eq_mul_div, div_mul_eq_div_div, div_div_eq_mul_div,
      show (w/C)^2 * C^2 / w = 1 * w by field_simp]
  · exact (one_le_div hc).mpr hcC
  · exact (div_le_iff₀ hc).mpr (by linarith)

end Nicholson.Freq

end
end

/- Critical.lean -/
section
open Real Set Filter Topology
noncomputable section
namespace Nicholson

theorem hopf_cont {a b : ℝ} (ha : 1 < a) : ContinuousOn hopf (Icc a b) := by
  have h1 : ∀ x ∈ Icc a b, 1 < x := fun _ hx => ha.trans_le hx.1
  unfold hopf
  refine ContinuousOn.div (Real.continuous_arccos.comp_continuousOn
    (continuousOn_const.div continuousOn_id ?_)) ?_ ?_
  · intro x hx; exact (lt_trans zero_lt_one (h1 x hx)).ne'
  · exact (continuous_id.pow 2 |>.sub continuous_const).sqrt.continuousOn
  · intro x hx
    exact (Real.sqrt_pos.mpr (by nlinarith [h1 x hx])).ne'

/-- Remaining closed region after the strict LTT test, also including first Hopf. -/
def HardCase (c τ : ℝ) : Prop :=
  1 < c ∧ 0 < τ ∧ exp (-τ) ≤ LTT c ∧ τ ≤ hopf c

theorem InGap.hard {c τ : ℝ} (h : InGap c τ) : HardCase c τ :=
  ⟨h.1, h.2.1, h.2.2.1.le, h.2.2.2.le⟩

/-- The critical parameter exists by the intermediate value theorem.
    Its uniqueness is not used. -/
theorem critical_exists {c τ : ℝ} (hg : HardCase c τ)
    (hc : LTT c ≤ exp (-(hopf (6*c/5)))) :
    ∃ C ∈ Icc c (6*c/5), hopf C = τ := by
  have hl := exp_le_exp.mp (hg.2.2.1.trans hc)
  have hl' : hopf (6*c/5) ≤ τ := by linarith
  have hu := hg.2.2.2
  exact intermediate_value_Icc' (by linarith [hg.1] : c ≤ 6*c/5)
    (hopf_cont hg.1) (show τ ∈ Icc (hopf (6*c/5)) (hopf c) from ⟨hl',hu⟩)

def criticalAngle (C : ℝ) := arccos (1/C)
def criticalRate (C : ℝ) := √(C^2-1)

theorem critical_geometry {c C τ : ℝ} (hc : 1 < c)
    (hC : C ∈ Icc c (6*c/5)) (hτ : hopf C = τ) :
    let β := criticalAngle C
    let w := criticalRate C
    0 < w ∧ 0 < β ∧ β < π/2 ∧ C/c ∈ Icc (1:ℝ) (6/5) ∧
    τ*w = π - β ∧ C/c * cos β = 1/c ∧ C/c * sin β = w/c ∧
    1-(c⁻¹)^2 ≤ (c⁻¹*w)^2 := by
  have hc0 : 0 < c := by linarith
  have hC1 := hc.trans_le hC.1
  have hC0 := hc0.trans_le hC.1
  have hw : 0 < C^2-1 := by nlinarith
  have hwp := Real.sqrt_pos.mpr hw
  have hi : 0 < 1/C := by positivity
  have hlt : 1/C < 1 := (div_lt_iff₀ hC0).mpr (by linarith)
  have he : sin (arccos (1/C)) = √(C^2-1) / C := by
    rw [sin_arccos, show 1-(1/C)^2 = (C^2-1)/C^2 by field_simp]
    rw [Real.sqrt_div hw.le, Real.sqrt_sq hC0.le]
  refine ⟨hwp,arccos_pos.mpr hlt,arccos_lt_pi_div_two.mpr hi,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · exact (one_le_div hc0).mpr hC.1
  · exact (div_le_iff₀ hc0).mpr (by linarith [hC.2])
  · rw [← hτ]
    unfold hopf criticalRate criticalAngle
    rw [div_mul_cancel₀ _ hwp.ne', neg_div,arccos_neg]
  · unfold criticalAngle
    rw [cos_arccos (by linarith) hlt.le]
    field_simp
  · unfold criticalAngle criticalRate
    rw [he]
    field_simp
  · unfold criticalRate
    rw [mul_pow,sq_sqrt hw.le]
    field_simp
    nlinarith [hC.1]

theorem spectral_of_normalized {c C τ A B k D e : ℝ} (hc : 1 < c)
    (hC : C ∈ Icc c (6*c/5)) (hτ : hopf C = τ)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 ≤ Freq.Phi A B k D e (criticalAngle C) x (C/c)) :
    ∀ Ω : ℝ, 0 ≤ Ω →
      0 ≤ specPhi c τ (π / criticalRate C) (criticalRate C) A B k D
        (Freq.Q (criticalAngle C) / criticalRate C) e Ω := by
  obtain ⟨hw,_,_,_,hθ,hR,hs,_⟩ := critical_geometry hc hC hτ
  intro Ω hΩ
  have h := Freq.normalize hw hθ (div_mul_cancel₀ π hw.ne') hR hs
    (div_mul_cancel₀ _ hw.ne') A B k D e (Ω/criticalRate C)
  rw [mul_div_cancel₀ _ hw.ne'] at h
  rw [h]
  exact hp _ (div_nonneg hΩ hw.le)
end Nicholson
end

end

/- BridgeCaps.lean -/
section
/-! The first two bands admit the initial estimates alone. No strictly
positive lower bound for the delay exponential is required. -/
noncomputable section
open Set Real
namespace Nicholson

def capExp (x : ℝ) :=
  let z := x/2
  (1+z+z^2/2+z^3/6+z^4/24+z^5/100)^2

theorem capExp_upper {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2) : exp x ≤ capExp x := by
  have h := Real.exp_bound' (show 0 ≤ x/2 by positivity)
    (show x/2 ≤ 1 by linarith) (show 0 < 5 by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have he : exp x = (exp (x/2))^2 := by
    rw [pow_two, ← exp_add, add_halves]
  rw [he]
  apply pow_le_pow_left₀ (exp_pos _).le
  linarith only [h]

theorem Caps.without_delay_bound {b c τ D P : ℝ} (hc : 1 < c) (ht : 0 < τ)
    (hb : c ≤ b) (hb2 : b ≤ 2) (hd : 0 ≤ D) (hd2 : D ≤ 2)
    (hp : 0 ≤ 1+b-P)
    (hh : capExp b ≤ 1+b+D) (hl : (1+b-P)*capExp D ≤ 1+b+D) : Caps c τ D P := by
  apply Caps.initial hc ht hb (le_refl 0) (exp_pos _).le
  · unfold capHi
    rw [sub_zero, one_mul, add_sub_cancel_right, one_mul]
    linarith only [(capExp_upper (by linarith) hb2).trans hh]
  · unfold capLo
    rw [sub_zero, one_mul, exp_neg, ← div_eq_mul_inv, sub_le_comm, le_div_iff₀ (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (capExp_upper hd hd2) hp).trans hl

theorem caps_first {c τ : ℝ} (hg : HardCase c τ) (hu : c ≤ 1.1) : Caps c τ 1 1 := by
  have hh : Caps c τ 0.91 1 := by
    apply Caps.without_delay_bound hg.1 hg.2.1 hu <;> norm_num [capExp]
  exact hh.weaken (by norm_num) le_rfl

theorem caps_second {c τ : ℝ} (hg : HardCase c τ) (hu : c ≤ 1.2) : Caps c τ 1.56 1.15 := by
  have hh : Caps c τ 1.13 1.15 := by
    apply Caps.without_delay_bound hg.1 hg.2.1 hu <;> norm_num [capExp]
  exact hh.weaken (by norm_num) le_rfl

end Nicholson
end

end

/- BridgeCuts.lean -/
section
/-! Outward bounds for use in scalar extremum cuts.
All integer inputs stand for their value divided by one million, except
the exponential seed, whose denominator includes a factor of 256. -/

open Real
noncomputable section
namespace Nicholson.Cut

def Q : ℕ := 1000000
def r (n : ℕ) : ℝ := (n:ℝ)/Q

theorem Q_pos : 0 < (Q:ℝ) := by norm_num [Q]
theorem r_nonneg (n : ℕ) : 0 ≤ r n := div_nonneg (by positivity) Q_pos.le
theorem r_mono {n m : ℕ} (h : n ≤ m) : r n ≤ r m :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) Q_pos.le

/-- A lower bound on the critical angle, using the quadratic estimate
at one quarter of the angle and applying the double-angle identity twice. -/
theorem quarter {a c x y z : ℝ} (ha : 0 < a) (hc : a ≤ c)
    (hx : 0 ≤ x) (hπ : x ≤ 3) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h₁ : y ≤ 1-(x/4)^2/2) (h₂ : z ≤ 2*y^2-1)
    (h₃ : 1 ≤ (2*z^2-1)*a) : x ≤ arccos (1/c) := by
  have hh : z ≤ cos (x/2) := by
    have h := pow_le_pow_left₀ hy (h₁.trans Real.one_sub_sq_div_two_le_cos) 2
    rw [show x/2 = 2*(x/4) by ring, cos_two_mul]
    linarith only [h₂,h]
  have ht : 2*z^2-1 ≤ cos x := by
    have h := pow_le_pow_left₀ hz hh 2
    nth_rw 1 [show x = 2*(x/2) by ring]
    rw [cos_two_mul]
    linarith only [h]
  have hcos := (one_div_le_one_div_of_le ha hc).trans (((div_le_iff₀ ha).mpr h₃).trans ht)
  have ht' := arccos_le_arccos hcos
  rwa [arccos_cos hx (hπ.trans pi_gt_three.le)] at ht'

theorem delay {c τ a x y z B f : ℝ} (hg : HardCase c τ)
    (ha : 0 < a) (hc : a ≤ c) (hx : 0 ≤ x) (hπ : x ≤ 3)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hf : 0 ≤ f) (hf' : f ≤ 1)
    (h₁ : y ≤ 1-(x/4)^2/2) (h₂ : z ≤ 2*y^2-1) (h₃ : 1 ≤ (2*z^2-1)*a)
    (hB : B^2+1 ≤ a^2) (h : 3.14160 + 256*f*B ≤ x + 256*B) :
    f^256 ≤ exp (-τ) := by
  have hθ := quarter ha hc hx hπ hy hz h₁ h₂ h₃
  have hpos : 0 < c^2-1 := by nlinarith only [hg.1]
  have hs : B ≤ √(c^2-1) := by
    nlinarith only [hB,pow_le_pow_left₀ ha.le hc 2,Real.sq_sqrt hpos.le,Real.sqrt_nonneg (c^2-1)]
  have hh : hopf c ≤ 256*(1-f) := by
    unfold hopf
    rw [neg_div, arccos_neg, div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 256*(1-f)))
    linarith only [hθ,h,Real.pi_lt_d6]
  have he : f ≤ exp (f-1) := by simpa only [sub_add_cancel] using add_one_le_exp (f-1)
  refine (pow_le_pow_left₀ hf he 256).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  norm_num
  linarith only [hg.2.2.2,hh]

def delayCheck (a x y z B w v : ℕ) : Bool :=
  decide (0 < a ∧ x ≤ 3*Q ∧ w ≤ 256*Q ∧
    32*y*Q+x^2 ≤ 32*Q^2 ∧ z*Q+Q^2 ≤ 2*y^2 ∧ Q^3+a*Q^2 ≤ 2*z^2*a ∧
    B^2+Q^2 ≤ a^2 ∧ 3141600*Q+w*B ≤ x*Q+256*Q*B ∧
    v*(256*Q)^256 ≤ Q*w^256)

theorem delay_sound {a x y z B w v : ℕ} {c τ : ℝ}
    (h : delayCheck a x y z B w v = true) (hg : HardCase c τ) (hc : r a ≤ c) :
    r v ≤ exp (-τ) := by
  unfold delayCheck at h
  obtain ⟨ha,hx,hw,h₁,h₂,h₃,hB,hk,hv⟩ := of_decide_eq_true h
  have hQ := Q_pos
  refine le_trans ?_ (delay (x := r x) (y := r y) (z := r z) (B := r B)
    (f := (w:ℝ)/(256*Q)) hg ?_ hc (r_nonneg _) ?_ (r_nonneg _) (r_nonneg _)
    (by positivity) ?_ ?_ ?_ ?_ ?_ ?_)
  · unfold r
    rw [div_pow,div_le_div_iff₀ hQ (by positivity),mul_comm ((w:ℝ)^256)]
    exact_mod_cast hv
  · unfold r; positivity
  · unfold r
    rw [div_le_iff₀ hQ]
    exact_mod_cast hx
  · rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hw
  · have hh : 32*y*(Q:ℝ)+(x:ℝ)^2 ≤ 32*(Q:ℝ)^2 := by exact_mod_cast h₁
    unfold r; field_simp; linarith only [hh]
  · have hh : z*(Q:ℝ)+(Q:ℝ)^2 ≤ 2*(y:ℝ)^2 := by exact_mod_cast h₂
    unfold r; field_simp; linarith only [hh]
  · have hh : (Q:ℝ)^3+a*(Q:ℝ)^2 ≤ 2*(z:ℝ)^2*a := by exact_mod_cast h₃
    unfold r; field_simp; linarith only [hh]
  · have hh : (B:ℝ)^2+(Q:ℝ)^2 ≤ (a:ℝ)^2 := by exact_mod_cast hB
    unfold r; field_simp; linarith only [hh]
  · have hh : 3141600*(Q:ℝ)+w*(B:ℝ) ≤ x*(Q:ℝ)+256*Q*(B:ℝ) := by exact_mod_cast hk
    unfold r; field_simp
    unfold Q at hh ⊢
    norm_num at hh ⊢
    linarith only [hh]

def R : ℕ := 16 * Q
def S : ℕ := 600 * R^5
def N (z : ℕ) : ℕ :=
  S + 600*z*R^4 + 300*z^2*R^3 + 100*z^3*R^2 + 25*z^4*R + 6*z^5

theorem S_pos : 0 < (S:ℝ) := by norm_num [S,R,Q]
theorem N_pos (z : ℕ) : 0 < (N z:ℝ) := by
  have := S_pos
  unfold N; push_cast; positivity

theorem poly_upper {z : ℕ} (hz : z ≤ 16*Q) :
    exp (r z) ≤ (N z:ℝ)^16/(S:ℝ)^16 := by
  have hQ := Q_pos
  have hr : r z ≤ 16 := by
    unfold r; rw [div_le_iff₀ hQ]; exact_mod_cast hz
  have he := capExp_upper (x := r z / 8) (div_nonneg (r_nonneg z) (by norm_num)) (by linarith)
  have hh : capExp (r z / 8) = ((N z:ℝ)/S)^2 := by
    unfold capExp N S R r
    push_cast
    congr 1
    field_simp
    ring
  rw [hh] at he
  have hp := pow_le_pow_left₀ (exp_pos _).le he 8
  rw [← exp_nat_mul, ← pow_mul, div_pow] at hp
  norm_num at hp
  simpa only [mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)] using hp

def loCheck (b z u : ℕ) : Bool :=
  decide (z ≤ 16*Q ∧ (Q+b)*N z^16 ≤ u*N z^16 + (Q+b+z)*S^16)

def hiCheck (b z u : ℕ) : Bool :=
  decide (z ≤ 16*Q ∧ z ≤ b ∧ (Q+b)*N z^16 ≤ (u+Q+b)*S^16 + z*N z^16)

theorem lo_sound {b z u : ℕ} (h : loCheck b z u = true) :
    capLo (r b) (r z) ≤ r u := by
  unfold loCheck at h
  obtain ⟨hz,h₁⟩ := of_decide_eq_true h
  have hQ := Q_pos
  have hn := N_pos z
  have hs := S_pos
  rw [capLo,exp_neg,← div_eq_mul_inv]
  refine le_trans (sub_le_sub_left (div_le_div_of_nonneg_left
    (by linarith [r_nonneg b,r_nonneg z] : 0 ≤ 1+r b+r z) (exp_pos _) (poly_upper hz)) _) ?_
  have hh : ((Q:ℝ)+b)*(N z:ℝ)^16 ≤ u*(N z:ℝ)^16 + ((Q:ℝ)+b+z)*(S:ℝ)^16 :=
    by exact_mod_cast h₁
  unfold r; field_simp; linarith only [hh]

theorem hi_sound {b z u : ℕ} (h : hiCheck b z u = true) :
    capHi (r b) (r z) ≤ r u := by
  unfold hiCheck at h
  obtain ⟨hz,hb,h₁⟩ := of_decide_eq_true h
  have hQ := Q_pos
  have hs := S_pos
  unfold capHi
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (poly_upper hz) (by linarith [r_mono hb] : 0 ≤ 1+r b-r z)) (le_refl (1+r b))) ?_
  have hh : ((Q:ℝ)+b)*(N z:ℝ)^16 ≤ ((u:ℝ)+Q+b)*(S:ℝ)^16 + z*(N z:ℝ)^16 :=
    by exact_mod_cast h₁
  unfold r; field_simp; linarith only [hh]

end Nicholson.Cut
end

end

/- TailPhase.lean -/
section
/-! Reduced phase certificate in scaled coordinates. The two lists and every
    arithmetic operation in the checker range over natural numbers. -/
noncomputable section
open Real Set
namespace Nicholson.Tail
open Caps Cut

def ratio (w : ℕ) : ℝ := (w:ℝ) / (Q:ℝ)^2
theorem units : r Q = 1 := div_self Q_pos.ne'

theorem r_prod {i j k : ℕ} (h : i*j ≤ Q*k) : r i * r j ≤ r k := by
  have hp := Q_pos
  have hh : (i:ℝ)*j ≤ Q*(k:ℝ) := by exact_mod_cast h
  unfold r
  field_simp
  linarith only [hh]

theorem r_lt {i j k : ℕ} (h : i*j < Q*k) : r i * r j < r k := by
  have hp := Q_pos
  have hh : (i:ℝ)*j < Q*(k:ℝ) := by exact_mod_cast h
  unfold r
  field_simp
  linarith only [hh]

theorem loss_check {p q L M K j R : ℕ}
    (h : M*K*Q + q*R*L + p*j*Q ≤ L*K*Q + q*j*Q + p*R*L)
    (hpq : p ≤ q) :
    (r M-r L)*(r K-min (0*r p) (r R*r p)) ≤
      (r q-r p)*max 0 (0*r Q + r j-r R*r L) := by
  rw [zero_mul, min_eq_left (mul_nonneg (r_nonneg _) (r_nonneg _)),sub_zero,zero_mul,zero_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr (r_mono hpq)))
  have hp := Q_pos
  have hh : (M:ℝ)*K*Q + q*(R:ℝ)*L + p*(j:ℝ)*Q ≤ L*(K:ℝ)*Q + q*(j:ℝ)*Q + p*(R:ℝ)*L :=
    by exact_mod_cast h
  unfold r
  field_simp
  linarith only [hh]

theorem height_check {w u z t v R : ℕ}
    (h : u*(R*t+v*Q) + z*Q^2 + R*w*t ≤ w*(R*t+v*Q) + t*Q^2 + R*w*z) :
    (r u-r w)*max (r v) (r R*r t+r v) ≤ (1-r R*r w)*(r t-r z) := by
  rw [max_eq_right (le_add_of_nonneg_left (mul_nonneg (r_nonneg _) (r_nonneg _)))]
  have hp := Q_pos
  have hh : (u:ℝ)*(R*(t:ℝ)+v*(Q:ℝ)) + z*(Q:ℝ)^2 + R*(w:ℝ)*t ≤
            w*(R*(t:ℝ)+v*(Q:ℝ)) + t*(Q:ℝ)^2 + R*(w:ℝ)*z := by exact_mod_cast h
  unfold r
  field_simp
  linarith only [hh]

structure Level where
  p : ℕ
  loss : ℕ
  j : ℕ

structure Step where
  z : ℕ
  w : ℕ
  C : ℕ
  index : ℕ
  v : ℕ

def levels (lo : ℕ → ℕ → Bool) (A R K : ℕ) (f : Level) : List Level → Bool
  | [] => true
  | g :: gs =>
    decide (f.p ≤ g.p ∧ g.p ≤ A ∧
      g.loss*K*Q + g.p*R*f.loss + f.p*f.j*Q ≤
      f.loss*K*Q + g.p*f.j*Q + f.p*R*f.loss) &&
    lo g.p g.j && levels lo A R K g gs

def velocity (hi : ℕ → ℕ → Bool) (A z : ℕ) (gs : List Level) (b : Step) : Bool :=
  match gs[b.index]? with
  | some g => decide (A < g.loss + z) && hi g.p b.v
  | none => hi A b.v

def walk (hi : ℕ → ℕ → Bool) (gs : List Level) (A R S D : ℕ)
    (z w C mass : ℕ) : List Step → Bool
  | [] => decide (z = A ∧ mass ≤ Q*D)
  | t :: ts =>
    decide (z ≤ t.z ∧ t.z ≤ A ∧ C ≤ t.C ∧ t.w ≤ S ∧ 0 < t.v ∧
      t.w*(R*t.z+t.v*Q) + z*Q^2 + R*w*t.z ≤
      w*(R*t.z+t.v*Q) + t.z*Q^2 + R*w*z) &&
    hi t.z t.C && velocity hi A z gs t &&
    walk hi gs A R S D t.z t.w t.C (mass + (S-w)*(t.C-C)) ts

structure Chart where
  K : ℕ
  start : ℕ
  lower : ℕ
  upper : ℕ
  cuts : List Level
  path : List Step

def valid (lo hi rev : ℕ → ℕ → Bool) (A B R S D : ℕ) (t : Chart) : Bool :=
  decide (R*A < Q*t.K ∧ t.start ≤ A ∧ R*B < Q*t.lower) &&
  rev B t.K && lo t.start t.lower && hi t.start t.upper &&
  levels lo A R t.K ⟨0,0,0⟩ t.cuts &&
  walk hi t.cuts A R S D t.start 0 t.upper (S*t.upper) t.path

section
variable {A B R S D : ℕ} {lo hi : ℕ → ℕ → Bool} {y J : ℝ → ℝ} {ρ s d : ℝ}

def Sound (_ρ s : ℝ) (A : ℕ) (y : ℝ → ℝ) (f : Level) : Prop :=
  f.p ≤ A ∧ Loss (fun t => y (t+s)) (fun t => y (t+s+s)) (r A) (r f.p) (r f.loss)

theorem levels_sound {gs : List Level} {K : ℕ} {f : Level}
    (H : Signal ρ s (r A) (r B) d y J)
    (hR : ρ ≤ r R) (hK : r R*r A < r K) (hf : -r K ≤ J (-r B))
    (hlo : ∀ p j, lo p j = true → r j ≤ J (r p))
    (h : levels lo A R K f gs = true) (hs : Sound ρ s A y f) (hj : r f.j ≤ J (r f.p)) :
    ∀ g ∈ gs, Sound ρ s A y g := by
  induction gs generalizing f with
  | nil => simp
  | cons g gs ih =>
    rw [levels,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hpq,ha,hm⟩,hl⟩,ht⟩ := h
    have he : -r B ∈ Icc (-r B) (r A) :=
      ⟨le_rfl,(neg_nonpos.mpr H.hB).trans H.hA⟩
    have hi := loss_check hm hpq
    have hp := hs.2.step (i := r g.loss-r f.loss) (r₀ := 0) (K := r K)
      H.hr H.hr.le hR H.hA (r_nonneg _)
      (sub_nonneg.mpr (r_mono hpq)) ((neg_nonpos.mpr H.hB).trans (r_nonneg _))
      (by rw [add_sub_cancel]; exact r_mono ha) hK
      (Phase.shift_deriv H) (Phase.shift_deriv₂ H) (fun t => by
        have hh := hf.trans (H.hJ he (H.hbound (t+s+s+s)) (H.hbound _).1)
        linarith only [hh])
      (fun _ => H.hbound _) H.hJ hj (by simpa only [zero_mul,zero_add] using hi)
    have hg : Sound ρ s A y g := ⟨ha,by simpa only [add_sub_cancel] using hp⟩
    intro e he'
    rcases List.mem_cons.mp he' with rfl|he'
    · exact hg
    · exact ih ht hg (hlo _ _ hl) e he'

theorem velocity_sound {z : ℕ} {b : Step} {gs : List Level}
    (H : Signal ρ s (r A) (r B) d y J)
    (hhi : ∀ p j, hi p j = true → J (r p) ≤ r j)
    (hs : ∀ g ∈ gs, Sound ρ s A y g) (h : velocity hi A z gs b = true) :
    ∀ t, r z ≤ y (t+s) → J (y (t+s+s)) ≤ r b.v := by
  unfold velocity at h
  split at h
  next g hg =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    have hg' := hs g (List.mem_of_getElem? hg)
    have hc : (A:ℝ) < g.loss + (z:ℝ) := by exact_mod_cast h.1
    apply hg'.2.speed ⟨(neg_nonpos.mpr H.hB).trans (r_nonneg _),r_mono hg'.1⟩
      (fun _ => H.hbound _) H.hJ (hhi _ _ h.2)
    have hq := Q_pos
    unfold r
    field_simp
    linarith only [hc]
  next =>
    intro t _
    exact (H.hJ (H.hbound _) ⟨(neg_nonpos.mpr H.hB).trans H.hA,le_rfl⟩
      (H.hbound _).2).trans (hhi _ _ h)


theorem walk_sound {gs : List Level} {ts : List Step} {z w C mass : ℕ}
    (H : Signal ρ s (r A) (r B) d y J)
    (hc : Continuous J) (hR : ρ ≤ r R) (hS : s ≤ r S)
    (hh : ∀ p j, hi p j = true → J (r p) ≤ r j)
    (hg : ∀ g ∈ gs, Sound ρ s A y g)
    (hv : walk hi gs A R S D z w C mass ts = true)
    (hy : y s ≤ r z) (hw : w ≤ S)
    (hp : Passage ρ (fun t => y (t+s)) (r z) (r w))
    (hs : Stair ρ s (fun t => y (t+s)) J (r z) (r C) (ratio mass)) :
    d ≤ r D := by
  have htime := (vtime_le H.hr s).trans hS
  have hq := Q_pos
  induction ts generalizing z w C mass with
  | nil =>
    rw [walk,decide_eq_true_eq] at hv
    rw [hv.1] at hs
    have hy' : Continuous y := continuous_iff_continuousAt.mpr (fun t => (H.hderiv t).continuousAt)
    have hj : Continuous (fun t => J (y (t+s))) := by fun_prop
    have hmass := hs.finish H.hs.le (fun t => (H.hbound _).2) hj
    have hder (t : ℝ) :
        HasDerivAt (fun t => exp (-ρ*t)*y t) (exp (-ρ*t)*J (y (t+s))) t := by
      convert (((hasDerivAt_id' t).const_mul (-ρ)).exp).mul (H.hderiv t) using 1 <;> try rfl
      ring
    have hcw : Continuous (fun t => exp (-ρ*t)*J (y (t+s))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hder t) (hcw.intervalIntegrable _ _), H.h0, mul_zero,exp_zero,one_mul] at hmass
    apply le_trans (b := ratio mass)
    · linarith only [hmass,mul_nonneg (exp_pos (-ρ*s)).le H.hP]
    unfold ratio r
    have hl : (mass:ℝ) ≤ Q*(D:ℝ) := by exact_mod_cast hv.2
    field_simp
    linarith only [hl]
  | cons t ts ih =>
    simp only [walk, Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hz,ha,hC,hw',hv',hpass⟩,hj⟩,hvel⟩,ht⟩ := hv
    have hpos : 0 < r t.v := div_pos (by positivity) hq
    have hp' := hp.step H.hr hR (r_nonneg _) (r_nonneg _) (r_mono hz)
      hpos (by simpa using hy) (Phase.shift_deriv H) (velocity_sound H hh hg hvel)
      (height_check hpass)
    have hs' := hs.step H.hr H.hs.le htime ⟨r_nonneg _,r_mono hw⟩ hp (r_mono hz)
      ⟨(neg_nonpos.mpr H.hB).trans (r_nonneg _),r_mono ha⟩
      (fun _ => H.hbound _) H.hJ (hh _ _ hj) (r_mono hC)
    refine ih ht (hy.trans (r_mono hz)) hw' hp' ?_
    have he : ratio (mass+(S-w)*(t.C-C)) = ratio mass+(r S-r w)*(r t.C-r C) := by
      unfold ratio r
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hw,Nat.cast_sub hC]
      ring
    rwa [he]

theorem chart_sound {t : Chart} {rev : ℕ → ℕ → Bool}
    (H : Signal ρ s (r A) (r B) d y J)
    (hc : Continuous J) (hR : ρ ≤ r R) (hS : s ≤ r S)
    (hl : ∀ p j, lo p j = true → r j ≤ J (r p))
    (hh : ∀ p j, hi p j = true → J (r p) ≤ r j)
    (hr : ∀ j, rev B j = true → -J (-r B) ≤ r j)
    (hv : valid lo hi rev A B R S D t = true) : d ≤ r D := by
  simp only [valid, Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨hK,ha,hstart⟩,hk⟩,hlo⟩,hhi⟩,hlev⟩,hwalk⟩ := hv
  have hforce : -r t.K ≤ J (-r B) := by linarith only [hr _ hk]
  have hzero : r 0 = 0 := by simp [r]
  have hlevels := levels_sound H hR (r_lt hK) hforce hl hlev
    ⟨Nat.zero_le _,by
      change Loss _ _ _ (r 0) (r 0)
      rw [hzero]
      exact Loss.initial (fun _ => (H.hbound _).2) _ _⟩
    (by change r 0 ≤ J (r 0); rw [hzero,H.hJ0])
  have hy := H.first_cut (r_nonneg t.start) hR (Or.inr ((r_lt hstart).trans_le (hl _ _ hlo)))
  refine walk_sound H hc hR hS hh hlevels hwalk hy (Nat.zero_le _) ?_ ?_
  · rw [hzero]
    exact Passage.initial H.hr _ _
  · have hmass : ratio (S*t.upper) = r S*r t.upper := by unfold ratio r; push_cast; ring
    rw [hmass]
    exact Stair.initial H.hr H.hs.le ((vtime_le H.hr s).trans hS) (r_nonneg _)
      ⟨(neg_nonpos.mpr H.hB).trans (r_nonneg _),r_mono ha⟩
      (fun _ => H.hbound _) H.hJ (hh _ _ hhi)

end
end Nicholson.Tail
end

end

/- ScaleSignal.lean -/
section
/-! Amplitude rescaling of both extremal signals. Secant bounds remain
    uniform as the amplitude tends to zero. -/
noncomputable section
open Real Set
namespace Nicholson.Caps

def SG (σ a r z : ℝ) := σ * profileG a r (σ*z)

theorem sg_cont (σ a r : ℝ) : Continuous (SG σ a r) := by
  unfold SG profileG
  fun_prop

theorem sg_scale (σ a r z : ℝ) :
    SG σ a r z = signedG σ r (z*a)/a := by
  unfold SG signedG profileG
  simp only [one_mul, mul_one, div_one, show σ*(z*a) = a*(σ*z) by ring]
  ring

theorem Signal.scale {r s A B D : ℝ} {y : ℝ → ℝ} {σ a : ℝ}
    (h : Signal r s (A*a) (B*a) (D*a) y (signedG σ r)) (ha : 0 < a) :
    Signal r s A B D (fun t => y t/a) (SG σ a r) := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left h.hA ha
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left h.hB ha
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left h.hD ha
  refine ⟨h.hr,h.hs,hA,hB,hD,?_,div_nonneg h.hP ha.le,?_,?_,?_,?_,?_⟩
  · rw [h.h0, neg_div, mul_div_cancel_right₀ _ ha.ne']
  · rw [sg_scale, div_mul_cancel₀ _ ha.ne', h.hstat, ← mul_assoc,
        mul_div_cancel_right₀ _ ha.ne']
  · intro t
    refine ⟨(le_div_iff₀ ha).mpr ?_,(div_le_iff₀ ha).mpr (h.hbound _).2⟩
    rw [neg_mul]
    exact (h.hbound _).1
  · intro t
    apply ((h.hderiv t).div_const a).congr_deriv
    rw [sg_scale, div_mul_cancel₀ _ ha.ne', add_div, mul_div_assoc]
  · intro x hx z hz hxz
    have scale_box : ∀ w ∈ Icc (-B) A, w*a ∈ Icc (-(B*a)) (A*a) := by
      intro w hw
      rw [← neg_mul]
      exact ⟨mul_le_mul_of_nonneg_right hw.1 ha.le,mul_le_mul_of_nonneg_right hw.2 ha.le⟩
    rw [sg_scale,sg_scale]
    exact div_le_div_of_nonneg_right
      (h.hJ (scale_box _ hx) (scale_box _ hz) (mul_le_mul_of_nonneg_right hxz ha.le)) ha.le
  · rw [sg_scale, zero_mul, h.hJ0, zero_div]

def upSec (a z : ℝ) : ℝ := if a = 0 then z else (exp (a*z)-1)/a
def dnSec (a z : ℝ) : ℝ := if a = 0 then z else (1-exp (-(a*z)))/a

theorem upSec_mono {l u : ℝ} (hl : 0 ≤ l) (hu : l ≤ u) (z : ℝ) :
    upSec l z ≤ upSec u z := by
  rcases lt_or_eq_of_le hu with h|h
  · have up := hl.trans_lt h
    rw [upSec,upSec,if_neg up.ne']
    split
    · rw [le_div_iff₀ up]
      linarith only [Real.add_one_le_exp (u*z)]
    · have lp := lt_of_le_of_ne hl (Ne.symm ‹l ≠ 0›)
      have hat : l/u ≤ 1 := (div_le_iff₀ up).mpr (by linarith)
      have hc := convexOn_exp.2 (mem_univ (u*z)) (mem_univ 0) (div_nonneg hl up.le)
        (sub_nonneg.mpr hat) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one,
        show l/u * (u*z) = l*z by field_simp] at hc
      rw [div_le_div_iff₀ lp up]
      have he := mul_le_mul_of_nonneg_right hc up.le
      rw [add_mul, sub_mul, mul_assoc, mul_comm (exp (u*z)), ← mul_assoc (l/u),
        div_mul_cancel₀ _ up.ne', one_mul] at he
      linarith only [he]
  · rw [h]

theorem dnSec_neg (a z : ℝ) : dnSec a z = -upSec a (-z) := by
  unfold upSec dnSec
  split
  · simp
  · rw [mul_neg, ← neg_div, neg_sub]

theorem dnSec_anti {l u : ℝ} (hl : 0 ≤ l) (hu : l ≤ u) (z : ℝ) :
    dnSec u z ≤ dnSec l z := by
  rw [dnSec_neg,dnSec_neg]
  exact neg_le_neg (upSec_mono hl hu _)

theorem sg_plus {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (z : ℝ) :
    (1-r*a*z) * upSec a z ≤ SG 1 a r z ∧ SG 1 a r z ≤ upSec a z := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(a*z))) (exp_pos (a*z)).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  simp only [SG, profileG, one_mul,upSec,if_neg ha.ne']
  rw [← mul_div_assoc]
  constructor
  · apply div_le_div_of_nonneg_right _ ha.le
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (a*z)) hr]
  · apply div_le_div_of_nonneg_right _ ha.le
    linarith only [mul_le_mul_of_nonneg_left h hr]

theorem sg_neg (σ a r z : ℝ) : SG σ a r (-z) = -SG (-σ) a r z := by
  simp only [SG,neg_mul,mul_neg,neg_neg]

theorem sg_minus {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (z : ℝ) :
    dnSec a z ≤ SG (-1) a r z ∧ SG (-1) a r z ≤ (1+r*a*z) * dnSec a z := by
  obtain ⟨hl,hu⟩ := sg_plus ha hr (-z)
  rw [sg_neg] at hl hu
  rw [dnSec_neg]
  constructor <;> linarith only [hl,hu]

end Nicholson.Caps
end

noncomputable section
open Real Set
namespace Nicholson.Caps

theorem sg_opp (σ a r z : ℝ) : -SG σ a r (-z) = SG (-σ) a r z := by
  rw [sg_neg,neg_neg]

theorem upSec_nonneg {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) : 0 ≤ upSec a z := by
  have hh := upSec_mono le_rfl ha z
  simpa [upSec] using (show 0 ≤ upSec 0 z from by simpa [upSec] using hz).trans hh

theorem dnSec_nonneg {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) : 0 ≤ dnSec a z := by
  unfold dnSec
  split
  · exact hz
  · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg ha hz)))) ha

variable {c τ m M a d : ℝ} {l u : ℝ → ℝ}

theorem scaled_faces (hc : 0 < c) (ht : 0 < τ) (H : Extremes (1+c) τ m M l u)
    (ha : a = 1+c-m) (hd : d = (M-(1+c))/a) (hsmall : a ≤ c) :
    Signal c⁻¹ (c*τ) 1 d d (fun t => backwards c 1 u t/a) (SG 1 a c⁻¹) ∧
    Signal c⁻¹ (c*τ) d 1 1 (fun t => backwards c (-1) l t/a) (SG (-1) a c⁻¹) := by
  have ha' : 0 < a := by rw [ha]; exact sub_pos.mpr H.lo
  have hd' : d*a = M-(1+c) := by rw [hd,div_mul_cancel₀ _ ha'.ne']
  constructor
  · apply Signal.scale _ ha'
    rw [one_mul,hd']
    exact upper_signal hc ht H hsmall ha.ge le_rfl
  · apply Signal.scale _ ha'
    rw [one_mul,hd',ha]
    exact lower_signal hc ht H (ha ▸ hsmall) le_rfl le_rfl

theorem coarse_a (hc : 0 < c) (ht : 0 < τ) (H : Extremes (1+c) τ m M l u) :
    1+c-m ≤ c*τ*(1+c⁻¹) := by
  calc
    _ ≤ (1-exp (-τ))*(1+c) := (Profile.initial_caps ht H).1
    _ ≤ τ*(1+c) := mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (-τ)])
      (by positivity)
    _ = _ := by field_simp; ring

theorem coarse_d (hc : 0 < c) (ht : 0 < τ) (H : Extremes (1+c) τ m M l u)
    (ha : a = 1+c-m) (hd : d = (M-(1+c))/a) (hsmall : a ≤ c) :
    d ≤ c*τ*upSec a 1 := by
  have ha' : 0 < a := by rw [ha]; exact sub_pos.mpr H.lo
  have hs := (sg_plus ha' (inv_pos.mpr hc).le 1).2
  rw [sg_scale, signedG_birth hc, one_mul, one_mul, one_mul] at hs
  have hcap : birth (1+c) (1+c-a)-(1+c) ≤ c*(upSec a 1 * a) := by
    rw [div_le_iff₀ ha', inv_mul_le_iff₀ hc] at hs
    exact hs
  have hD := second_upper ht H hsmall ha.ge
  have hE : 0 ≤ 1-exp (-τ) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
  have hU := upSec_nonneg ha'.le (show (0:ℝ) ≤ 1 from zero_le_one)
  rw [hd,div_le_iff₀ ha']
  calc
    _ ≤ (1-exp (-τ))*(birth (1+c) (1+c-a)-(1+c)) := hD
    _ ≤ (1-exp (-τ))*(c*(upSec a 1 * a)) := mul_le_mul_of_nonneg_left hcap hE
    _ ≤ τ*(c*(upSec a 1 * a)) :=
      mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (-τ)]) (by positivity)
    _ = _ := by ring

end Nicholson.Caps
end

end

/- ScaleBounds.lean -/
section
/-!
Uniform feedback tests for variable amplitudes, including intervals
whose left endpoint is zero. All certificate data are natural numbers
with the same denominator as Cut.r. Auxiliary products are exact.
-/
noncomputable section
open Real Set Nicholson.Caps
open Nicholson.Cut (Q r Q_pos r_mono r_nonneg)
namespace Nicholson.Tail

def base : ℕ := 16*Q^2
def norm : ℕ := 600*base^5
def den : ℕ := norm^16
def lowPoly (x : ℕ) : ℕ :=
  norm + 600*x*base^4 + 300*x^2*base^3 + 100*x^3*base^2 + 25*x^4*base
def highPoly (x : ℕ) : ℕ := lowPoly x + 6*x^5
def lowNum (x : ℕ) : ℕ := lowPoly x ^ 16
def highNum (x : ℕ) : ℕ := highPoly x ^ 16

private theorem norm_pos : 0 < (norm:ℝ) := by
  have := Q_pos
  unfold norm base
  push_cast
  positivity

private theorem den_pos : 0 < (den:ℝ) := by
  have := norm_pos
  unfold den
  push_cast
  positivity

private theorem low_pos (x : ℕ) : 0 < (lowNum x:ℝ) := by
  have := norm_pos
  unfold lowNum lowPoly
  push_cast
  positivity

private theorem high_pos (x : ℕ) : 0 < (highNum x:ℝ) := by
  have := norm_pos
  unfold highNum highPoly lowPoly
  push_cast
  positivity

theorem high_exp {a z : ℕ} (h : a*z ≤ base) :
    exp (r a*r z) ≤ (highNum (a*z):ℝ)/den := by
  have hQ := Q_pos
  have hR : 0 ≤ r a*r z := mul_nonneg (r_nonneg _) (r_nonneg _)
  have ha : (a:ℝ)*z ≤ 16*(Q:ℝ)^2 := by unfold base at h; exact_mod_cast h
  have hu : r a*r z ≤ 16 := by
    unfold r
    field_simp
    linarith only [ha]
  have he := capExp_upper (x := r a*r z / 8) (div_nonneg hR (by norm_num)) (by linarith)
  have hh : capExp (r a*r z / 8) = ((highPoly (a*z):ℝ)/norm)^2 := by
    unfold capExp highPoly lowPoly norm base r
    push_cast
    congr 1
    field_simp
    ring
  rw [hh] at he
  have hp := pow_le_pow_left₀ (exp_pos _).le he 8
  rw [← exp_nat_mul, ← pow_mul, div_pow] at hp
  norm_num at hp
  unfold highNum den
  push_cast
  simpa only [mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)] using hp

theorem low_exp (a z : ℕ) :
    (lowNum (a*z):ℝ)/den ≤ exp (r a*r z) := by
  have hQ := Q_pos
  have hR : 0 ≤ r a*r z := mul_nonneg (r_nonneg _) (r_nonneg _)
  have he := Real.sum_le_exp_of_nonneg (show 0 ≤ r a*r z/16 by positivity) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hh : (lowPoly (a*z):ℝ)/norm ≤ exp (r a*r z/16) := by
    apply le_trans (le_of_eq _) he
    unfold lowPoly norm base r
    push_cast
    field_simp
    ring
  have := norm_pos
  have hp := pow_le_pow_left₀ (by positivity) hh 16
  unfold lowNum den
  push_cast
  rw [← exp_nat_mul, div_pow] at hp
  norm_num at hp
  simpa only [mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0)] using hp

def F : ℕ := Q^3
def C (u z : ℕ) : ℕ := 1000*u*z

def hiCheck (pos : Bool) (l u z v : ℕ) : Bool :=
  if pos then
    if u = 0 then decide (z ≤ v)
    else decide (u*z ≤ base ∧ Q^2*highNum (u*z) ≤ (Q^2+v*u)*den)
  else
    if l = 0 then decide ((F+C u z)*z ≤ F*v)
    else decide (l*z ≤ base ∧
      (F+C u z)*Q^2*highNum (l*z) ≤ F*l*v*highNum (l*z)+(F+C u z)*Q^2*den)

def loCheck (pos : Bool) (l u z v : ℕ) : Bool :=
  if pos then
    decide (C u z ≤ F) &&
    (if l = 0 then decide (F*v+C u z*z ≤ F*z)
     else decide (F*l*v*den + F*Q^2*den + C u z*Q^2*lowNum (l*z) ≤
       F*Q^2*lowNum (l*z) + C u z*Q^2*den))
  else
    if u = 0 then decide (v ≤ z)
    else decide (Q^2*den + v*u*lowNum (u*z) ≤ Q^2*lowNum (u*z))

private theorem r_pos {z : ℕ} (h : z ≠ 0) : 0 < r z :=
  div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) Q_pos

theorem hi_upSec {l u z v : ℕ} (hh : hiCheck true l u z v = true) :
    upSec (r u) (r z) ≤ r v := by
  simp only [hiCheck, if_true] at hh
  split at hh
  next h =>
    rw [h,show r 0 = 0 by simp [r],upSec,if_pos rfl]
    exact r_mono (of_decide_eq_true hh)
  next h =>
    obtain ⟨hx,hk⟩ := of_decide_eq_true hh
    have hu := r_pos h
    rw [upSec,if_neg hu.ne']
    refine (div_le_div_of_nonneg_right (sub_le_sub (high_exp hx) le_rfl) hu.le).trans ?_
    have hQ := Q_pos
    have hD := den_pos
    have hk' : (Q:ℝ)^2 * highNum (u*z) ≤ ((Q:ℝ)^2+(v:ℝ)*u)*den := by exact_mod_cast hk
    unfold r
    have hp : 0 < (u:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    field_simp
    linarith only [hk']

theorem hi_dnSec {l u z v : ℕ} (hh : hiCheck false l u z v = true) :
    (1+r 1000*r u*r z)*dnSec (r l) (r z) ≤ r v := by
  simp only [hiCheck, Bool.false_eq_true, if_false] at hh
  have hQ := Q_pos
  have hp : 0 ≤ 1+r 1000*r u*r z := by unfold r; positivity
  split at hh
  next h =>
    rw [h,show r 0 = 0 by simp [r],dnSec,if_pos rfl]
    have hk := of_decide_eq_true hh
    unfold F C at hk
    have hk' : ((Q:ℝ)^3+1000*(u:ℝ)*z)*z ≤ (Q:ℝ)^3*v := by exact_mod_cast hk
    unfold r
    push_cast
    field_simp
    linarith only [hk']
  next h =>
    obtain ⟨hx,hk⟩ := of_decide_eq_true hh
    have hl := r_pos h
    rw [dnSec,if_neg hl.ne',exp_neg]
    have hh' := inv_anti₀ (exp_pos _) (high_exp hx)
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sub_le_sub (le_refl 1) hh') hl.le) hp).trans ?_
    have hD := den_pos
    have hN := high_pos (l*z)
    have hp' : 0 < (l:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    unfold F C at hk
    have hk' : ((Q:ℝ)^3+1000*(u:ℝ)*z)*Q^2*highNum (l*z) ≤
        (Q:ℝ)^3*l*v*highNum (l*z)+((Q:ℝ)^3+1000*(u:ℝ)*z)*Q^2*den := by exact_mod_cast hk
    rw [inv_div]
    unfold r
    simp only [Nat.cast_ofNat]
    field_simp
    apply le_of_mul_le_mul_left _ (pow_pos hQ 2)
    linarith only [hk']

theorem lo_upSec {l u z v : ℕ} (hh : loCheck true l u z v = true) :
    0 ≤ 1-r 1000*r u*r z ∧ r v ≤ (1-r 1000*r u*r z)*upSec (r l) (r z) := by
  simp only [loCheck,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hQ := Q_pos
  have hp : 0 ≤ 1-r 1000*r u*r z := by
    have hc := hh.1
    unfold F C at hc
    have hc' : 1000*(u:ℝ)*z ≤ (Q:ℝ)^3 := by exact_mod_cast hc
    unfold r
    simp only [Nat.cast_ofNat]
    field_simp
    linarith only [hc']
  refine ⟨hp,?_⟩
  have hk := hh.2
  split at hk
  next h =>
    rw [h,show r 0 = 0 by simp [r],upSec,if_pos rfl]
    have h₁ := of_decide_eq_true hk
    unfold F C at h₁
    have hk' : (Q:ℝ)^3*v+1000*(u:ℝ)*z*z ≤ (Q:ℝ)^3*z := by exact_mod_cast h₁
    unfold r
    simp only [Nat.cast_ofNat]
    field_simp
    linarith only [hk']
  next h =>
    have hl := r_pos h
    rw [upSec,if_neg hl.ne']
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_sub (low_exp l z) (le_refl 1)) hl.le) hp)
    have hD := den_pos
    have hp' : 0 < (l:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have h₁ := of_decide_eq_true hk
    unfold F C at h₁
    have hk' : (Q:ℝ)^3*l*v*den + (Q:ℝ)^3*Q^2*den + 1000*(u:ℝ)*z*Q^2*lowNum (l*z) ≤
        (Q:ℝ)^3*Q^2*lowNum (l*z)+1000*(u:ℝ)*z*Q^2*den := by exact_mod_cast h₁
    unfold r
    simp only [Nat.cast_ofNat]
    field_simp
    apply le_of_mul_le_mul_left _ (pow_pos hQ 2)
    linarith only [hk']

theorem lo_dnSec {l u z v : ℕ} (hh : loCheck false l u z v = true) :
    r v ≤ dnSec (r u) (r z) := by
  simp only [loCheck,Bool.false_eq_true,if_false] at hh
  split at hh
  next h =>
    rw [h,show r 0 = 0 by simp [r],dnSec,if_pos rfl]
    exact r_mono (of_decide_eq_true hh)
  next h =>
    have hu := r_pos h
    rw [dnSec,if_neg hu.ne',exp_neg]
    have hD := den_pos
    have hN := low_pos (u*z)
    have hh' := inv_anti₀ (div_pos hN hD) (low_exp u z)
    apply le_trans _ (div_le_div_of_nonneg_right (sub_le_sub (le_refl 1) hh') hu.le)
    have hQ := Q_pos
    have hp : 0 < (u:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have h₁ := of_decide_eq_true hh
    have hk' : (Q:ℝ)^2*den+(v:ℝ)*u*lowNum (u*z) ≤ (Q:ℝ)^2*lowNum (u*z) := by
      exact_mod_cast h₁
    rw [inv_div]
    unfold r
    field_simp
    linarith only [hk']


private theorem signal_factor {a ρ : ℝ} {u z : ℕ}
    (ha : 0 < a) (hu : a ≤ r u) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ r 1000) :
    ρ*a*r z ≤ r 1000*r u*r z :=
  mul_le_mul_of_nonneg_right (mul_le_mul hρ' hu ha.le (hρ.trans hρ')) (r_nonneg z)

theorem hi_sound {pos : Bool} {l u z v : ℕ} {a ρ : ℝ}
    (ha : 0 < a) (ha' : a ∈ Icc (r l) (r u)) (hρ : 0 ≤ ρ)
    (hρ' : ρ ≤ r 1000) (hh : hiCheck pos l u z v = true) :
    SG (if pos then 1 else -1) a ρ (r z) ≤ r v := by
  cases pos
  · refine (sg_minus ha hρ _).2.trans (le_trans ?_ (hi_dnSec hh))
    exact mul_le_mul (add_le_add le_rfl (signal_factor ha ha'.2 hρ hρ'))
      (dnSec_anti (r_nonneg l) ha'.1 _) (dnSec_nonneg ha.le (r_nonneg z))
      (by unfold r; positivity)
  · exact (sg_plus ha hρ _).2.trans ((upSec_mono ha.le ha'.2 _).trans (hi_upSec hh))

theorem lo_sound {pos : Bool} {l u z v : ℕ} {a ρ : ℝ}
    (ha : 0 < a) (ha' : a ∈ Icc (r l) (r u)) (hρ : 0 ≤ ρ)
    (hρ' : ρ ≤ r 1000) (hh : loCheck pos l u z v = true) :
    r v ≤ SG (if pos then 1 else -1) a ρ (r z) := by
  cases pos
  · exact (lo_dnSec hh).trans ((dnSec_anti ha.le ha'.2 _).trans (sg_minus ha hρ _).1)
  · obtain ⟨hp,ht⟩ := lo_upSec hh
    refine ht.trans (le_trans ?_ (sg_plus ha hρ _).1)
    have hf := sub_le_sub (le_refl (1:ℝ)) (signal_factor (z := z) ha ha'.2 hρ hρ')
    exact mul_le_mul hf (upSec_mono (r_nonneg l) ha'.1 _)
      (upSec_nonneg (r_nonneg l) (r_nonneg z)) (hp.trans hf)

end Nicholson.Tail
end

end

/- TailBounds.lean -/
section
/-!
A two-sided obstruction uniform down to amplitude zero. Normalize by the
actual limiting deficit a = 1+c-m. First bound the opposite excursion
twice, then feed its new upper bound back into the lower face. A bound
strictly below one contradicts the definition of a.
-/
noncomputable section
open Real Set Filter Topology
namespace Nicholson.Tail
open Caps
open Cut (Q r r_nonneg r_mono)

def test (pos : Bool) (l u A B S D : ℕ) (t : Chart) : Bool :=
  valid (loCheck pos l u) (hiCheck pos l u) (hiCheck (!pos) l u) A B 1000 S D t

theorem test_sound {pos : Bool} {l u A B S D : ℕ} {t : Chart}
    {ρ s d a : ℝ} {y : ℝ → ℝ}
    (ha : 0 < a) (hx : a ∈ Icc (r l) (r u))
    (H : Signal ρ s (r A) (r B) d y (SG (if pos then 1 else -1) a ρ))
    (hR : ρ ≤ r 1000) (hS : s ≤ r S)
    (h : test pos l u A B S D t = true) : d ≤ r D := by
  refine chart_sound H (sg_cont _ _ _) hR hS (fun _ _ => lo_sound ha hx H.hr.le hR)
    (fun _ _ => hi_sound ha hx H.hr.le hR) ?_ h
  intro j hj
  rw [sg_opp]
  have hv := hi_sound ha hx H.hr.le hR hj
  cases pos <;> simpa using hv

structure Witness where
  slope : ℕ
  initial : ℕ
  coarse : ℕ
  fine : ℕ
  first : Chart
  second : Chart
  last : Chart

def accept (l u S : ℕ) (w : Witness) : Bool :=
  hiCheck true l u Q w.slope &&
  decide (S*w.slope ≤ Q*w.initial) &&
  test true l u Q w.initial S w.coarse w.first &&
  test true l u Q w.coarse S w.fine w.second &&
  test false l u w.fine Q S 999999 w.last

def Reject (l u S : ℕ) : Prop :=
  ∀ {c τ m M : ℝ} {x y : ℝ → ℝ}, 1000 ≤ c → 0 < τ → c*τ ≤ r S →
    Extremes (1+c) τ m M x y → 1+c-m ≤ c → 1+c-m ∈ Icc (r l) (r u) → False

theorem accept_sound {l u S : ℕ} {w : Witness}
    (h : accept l u S w = true) : Reject l u S := by
  intro c τ m M x y hc ht hs H hsmall hx
  simp only [accept, Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hup,h0⟩,h1⟩,h2⟩,h3⟩ := h
  let a := 1+c-m
  let d := (M-(1+c))/a
  have ha : 0 < a := sub_pos.mpr H.lo
  have hp : 0 < c := by linarith
  have hr : c⁻¹ ≤ r 1000 := by
    rw [inv_le_comm₀ hp (by norm_num [r,Q])]
    norm_num [r,Q]
    linarith
  have hda : d*a = M-(1+c) := div_mul_cancel₀ _ ha.ne'
  have hinit : d ≤ r w.initial := by
    have hb := hi_upSec hup
    rw [units] at hb
    exact (coarse_d hp ht H rfl rfl hsmall).trans
      ((mul_le_mul hs ((upSec_mono ha.le hx.2 1).trans hb)
        (upSec_nonneg ha.le zero_le_one) (r_nonneg _)).trans (r_prod h0))
  have hu (B : ℕ) (hd : d ≤ r B) :
      Signal c⁻¹ (c*τ) (r Q) (r B) d (fun t => backwards c 1 y t/a) (SG 1 a c⁻¹) := by
    apply Signal.scale _ ha
    rw [units,one_mul,hda]
    exact upper_signal hp ht H hsmall le_rfl
      (hda.symm.trans_le (mul_le_mul_of_nonneg_right hd ha.le))
  have hc1 := test_sound ha hx (hu _ hinit) hr hs h1
  have hc2 := test_sound ha hx (hu _ hc1) hr hs h2
  have hl : Signal c⁻¹ (c*τ) (r w.fine) (r Q) 1
      (fun t => backwards c (-1) x t/a) (SG (-1) a c⁻¹) := by
    apply Signal.scale _ ha
    rw [units,one_mul]
    exact lower_signal hp ht H hsmall le_rfl
      (hda.symm.trans_le (mul_le_mul_of_nonneg_right hc2 ha.le))
  have hbad := test_sound ha hx hl hr hs h3
  norm_num [r,Q] at hbad

theorem Reject.join {l mid u S : ℕ} (h : Reject l mid S) (g : Reject mid u S) :
    Reject l u S := by
  intro c τ m M x y hc ht hs H ha hx
  rcases le_total (1+c-m) (r mid) with hm | hm
  · exact h hc ht hs H ha ⟨hx.1,hm⟩
  · exact g hc ht hs H ha ⟨hm,hx.2⟩

theorem Reject.converges {u S : ℕ} (h : Reject 0 u S)
    (ha : r S*(1+r 1000) ≤ r u) (hb : r u ≤ 1000)
    {c τ : ℝ} (hc : 1000 ≤ c) (ht : 0 < τ) (hs : c*τ ≤ r S) :
    Attracts c τ := by
  intro x hpos hd
  by_contra hn
  obtain ⟨m,M,y,z,H⟩ := extremes_of_not_convergent (by linarith : 0 < 1+c) ht hpos hd hn
  have hp : 0 < c := by linarith
  have hr : c⁻¹ ≤ r 1000 := by
    rw [inv_le_comm₀ hp (by norm_num [r,Q])]
    norm_num [r,Q]
    linarith
  have hi := (coarse_a hp ht H).trans
    ((mul_le_mul hs (add_le_add le_rfl hr) (by positivity) (r_nonneg _)).trans ha)
  exact h hc ht hs H (hi.trans (hb.trans hc)) ⟨by simpa [r] using (sub_pos.mpr H.lo).le,hi⟩

end Nicholson.Tail
end

end

/- TailPack.lean -/
section
/-!
Packing for large tables. Only cumulative losses, height bounds and level
indices are stored. The remaining values are recovered by integer division.
The same boolean checks run on the resulting data, so unpacking errors
would simply prevent acceptance.
-/
namespace Nicholson.Tail.Compact
open Nicholson.Cut (Q)

def ceil (p q : ℕ) : ℕ := (p+q-1)/q

def up (pos : Bool) (l u z : ℕ) : ℕ :=
  if pos then
    if u = 0 then z else ceil (Q^2*(highNum (u*z)-den)) (u*den)
  else
    if l = 0 then ceil ((F+C u z)*z) F
    else ceil ((F+C u z)*Q^2*(highNum (l*z)-den)) (F*l*highNum (l*z))

def down (pos : Bool) (l u z : ℕ) : ℕ :=
  if pos then
    if l = 0 then (F-C u z)*z/F
    else (F-C u z)*Q^2*(lowNum (l*z)-den)/(F*l*den)
  else
    if u = 0 then z else Q^2*(lowNum (u*z)-den)/(u*lowNum (u*z))

structure Packed where
  K : ℕ
  start : ℕ
  lower : ℕ
  upper : ℕ
  losses : List ℕ
  codes : List ℕ

def unpack (pos : Bool) (l u a : ℕ) (p : Packed) : Chart :=
  let m := p.losses.length
  let n := p.codes.length
  let pt (i : ℕ) := a * (i+1) / m
  let zt (i : ℕ) := p.start + (a-p.start)*(i+1)/n
  let levels := p.losses.zipIdx.map fun x =>
    Level.mk (pt x.2) x.1 (down pos l u (pt x.2))
  let steps := p.codes.zipIdx.map fun x =>
    let k := x.1%1000
    Step.mk (zt x.2) (x.1/1000) (up pos l u (zt x.2)) k (up pos l u (min a (pt k)))
  ⟨p.K,p.start,p.lower,p.upper,levels,steps⟩

def pack (l u h i b d : ℕ) (f g t : Packed) : Witness :=
  ⟨h,i,b,d,unpack true l u Q f,unpack true l u Q g,unpack false l u d t⟩

end Nicholson.Tail.Compact

end

/- WideTables.lean -/
section
/-! The kernel recomputes all three charts in every amplitude interval. -/
namespace Nicholson.Tail.Wide
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

def data0 : Witness := Compact.pack 0 11718 1005882 1539000 1055981 1005680
  ⟨1539028,1543,1542,1544,[
    0,4512,13536,27071,45118,67676,94745,126325,162415,
    203015,248125,297745], [
    41356012,82709012,124060012,165406012,206749012,248089012,289425012,330759012,372088012,
    413414012,454737012,496056012,537371012,578684012,619993012,661299012,702601012,743899011,
    785195011,830259010,879844009,941865007,1012756006,1112021004]⟩
  ⟨1055995,1060,1059,1061,[
    0,29,87,174,290,436,611,815,1048,
    1311,1603,1924,2274,2653,3062,3500,3967,4463,
    4989,5544,6128,6741,7383,8055,8756,9486,10245,
    11034,11852,12699,13575,14480,15415,16379,17372,18394,
    19445,20526,21636,22775,23943,25141,26368,27624,28909,
    30223,31567,32940,34342,35773,37234,38724,40243,41791,
    43368,44975,46611,48276,49970,51694,53447,55229,57040,
    58880,60750,62649,64577,66534,68521,70537,72582,74656,
    76759,78892,81054,83245,85465,87715,89994,92302,94639,
    97005,99401,101826,104280,106763,109276,111817,114388,116988,
    119617,122276,124964,127681,130427,133203,136007,138841,141704,
    144596,147518,150468,153448,156457,159496,162563,165660,168786,
    171941,175126,178339,181582,184854,188155,191485,194845,198234,
    201652,205100,208576,212082,215617,219181,222774,226397,230049,
    233730,237440,241179,244948,248745,252572,256428,260314,264229,
    268172,272145,276147,280179,284239,288329,292448,296597,300775,
    304981,309217,313482,317777,322100,326453,330834,335245,339686,
    344155,348654,353181,357738,362324,366940,371584,376258,380961,
    385693,390455,395245,400065,404914,409793,414700,419637,424603,
    429598,434623,439676,444759,449870,455012,460182,465382,470611], [
    2757180,5515180,8273180,11031180,13789180,16547180,19304180,22062180,24820180,
    27578180,30336180,33094180,35851180,38609180,41367180,44125180,46883180,49641180,
    52398180,55156180,57914180,60672180,63430180,66188180,68945180,71703180,74461180,
    77219180,79977180,82735180,85492180,88250180,91008180,93766180,96524180,99282180,
    102039180,104797180,107555180,110313180,113071180,115829180,118586180,121344180,124102180,
    126860180,129618180,132376180,135133180,137891180,140649180,143406180,146163180,148920180,
    151676180,154433180,157190180,159947180,162704180,165461180,168217180,170974180,173731180,
    176488180,179245180,182002180,184758180,187515180,190272180,193029180,195786180,198543180,
    201299180,204056180,206813180,209570180,212327180,215084180,217840180,220597180,223354180,
    226111180,228868180,231625180,234381180,237138180,239895180,242652180,245409180,248166180,
    250922180,253679180,256436180,259193180,261950180,264707180,267463180,270220180,272977180,
    275734180,278491180,281248180,284004180,286761180,289518180,292275180,295032180,297789180,
    300545180,303302180,306059180,308816180,311573180,314330180,317086180,319843180,322599180,
    325355180,328111180,330867180,333622180,336378180,339134180,341890180,344646180,347402180,
    350157180,352913180,355669180,358425180,361181180,363937180,366692180,369448180,372204180,
    374960180,377716180,380472180,383227180,385983180,388739180,391495180,394251180,397007180,
    399762180,402518180,405274180,408030180,410786180,413542180,416297180,419053180,421809180,
    424565180,427321180,430077180,432832180,435588180,438344180,441100180,443856180,446612180,
    449367180,452123180,454879180,457635180,460391180,463147180,465902180,468658180,471414180,
    474170180,476926180,479682180,482437180,485193180,487949180,490705180,493461180,496217180,
    498972180,501728180,504483180,507238180,509993180,512748180,515502180,518257180,521012180,
    523767180,526522180,529277179,532031179,534802178,537573178,540359177,543145177,545947176,
    548764175,551582175,554416174,557250174,560101173,562952173,565818172,568685172,571569171,
    574470170,577371170,580289169,583206169,586141168,589076168,592029167,594982167,597953166,
    600940165,603929165,606936164,609943164,612968163,615993163,619036162,622099161,625162161,
    628244160,631326160,634427159,637546158,640667158,643807157,646947157,650107156,653288155,
    656468155,659669154,662891153,666113153,669356152,672599152,675863151,679149150,682435150,
    685743149,689074148,692405148,695757147,699110147,702486146,705885145,709284145,712707144,
    716152143,719599143,723070142,726565141,730060141,733580140,737124139,740669139,744240138,
    747837137,751460136,755083136,758731135,762408134,766085134,769789133,773521132,777282131,
    781041131,784830130,788649129,792468129,796316128,800194127,804102126,808011126,811951125,
    815923124,819927123,823931123,827966122,832035121,836138120,840275119,844412119,848584118,
    852790117,857034116,861314115,865632114,869950114,874305113,878697112,883130111,887603110,
    892117109,896631109,901186108,905782107,910423106,915108105,919837104,924612103,929433102,
    934300101,939217100,944183099,949199098,954266097,959386096,964557095,969784094,975067093,
    980407092,985805091,991262090,996778089,1002358088,1008001087,1013709086,1019484085,1025327084,
    1031237083,1037220082,1043351080,1049559079,1055845078,1062212077,1068659076,1075281074,1081992073,
    1088795072,1095789070,1102883069,1110077068,1117489066,1125013065,1132772063,1140654062,1148794060,
    1157206058,1165766057,1174631055,1183824053,1193190052,1202923050,1213048048,1223607046,1234634044,
    1246446041,1258847039,1272249036,1286409034,1301896031,1318976028,1338771024,1362307020,1395151014]⟩
  ⟨1005882,1004,1003,1005,[
    0,31,93,186,310,465,651,868,1116,
    1395,1705,2046,2418,2821,3255,3720,4216,4743,
    5301,5890,6510,7161,7843,8556,9300,10075,10881,
    11718,12586,13485,14414,15374,16365,17387,18440,19524,
    20639,21785,22962,24170,25409,26679,27980,29312,30675,
    32069,33494,34950,36437,37954,39502,41081,42691,44332,
    46004,47707,49441,51206,53002,54829,56686,58574,60494,
    62444,64425,66437,68480,70554,72659,74795,76961,79159,
    81387,83646,85936,88257,90609,92991,95404,97848,100324,
    102830,105367,107935,110533,113162,115822,118513,121235,123988,
    126772,129586,132431,135307,138214,141152,144120,147119,150150,
    153211,156303,159426,162579,165763,168978,172224,175501,178809,
    182147,185516,188916,192347,195808,199300,202823,206377,209962,
    213577,217223,220900,224608,228346,232115,235915,239746,243608,
    247500,251423,255377,259361,263376,267422,271499,275606,279745,
    283914,288114,292344,296605,300897,305220,309573,313957,318372,
    322817,327293,331800,336338,340906,345505,350135,354795,359487,
    364209,368961,373744,378558,383403,388278,393184,398121,403089,
    408087,413116,418175,423265,428386,433537,438719,443932,449176,
    454450,459755,465090,470456,475853,481280,486738,492227,497747], [
    2774180,5549180,8324180,11099180,13873180,16648180,19423180,22198180,24972180,
    27747180,30522180,33297180,36071180,38845180,41619180,44393180,47167180,49940180,
    52714180,55488180,58262180,61035180,63809180,66583180,69357180,72130180,74904180,
    77678180,80452180,83226180,85999180,88773180,91547180,94321180,97094180,99868180,
    102642180,105416180,108189180,110963180,113737180,116511180,119284180,122058180,124832180,
    127606180,130380180,133153180,135927180,138701180,141475180,144248180,147022180,149796180,
    152570180,155343180,158117180,160891180,163665180,166439180,169212180,171986180,174760180,
    177534180,180307180,183081180,185855180,188629180,191402180,194176180,196950180,199724180,
    202497180,205271180,208045180,210819180,213593180,216366180,219139180,221912180,224685180,
    227457180,230230180,233003180,235776180,238548180,241321180,244094180,246867180,249640180,
    252412180,255185180,257958180,260731180,263503180,266276180,269049180,271822180,274594180,
    277367180,280140180,282913180,285685180,288458180,291231180,294004180,296777180,299549180,
    302322180,305095180,307868180,310640180,313413180,316186180,318959180,321731180,324504180,
    327277180,330050180,332823180,335595180,338368180,341141180,343914180,346686180,349459180,
    352232180,355005180,357777180,360550180,363323180,366096180,368868180,371641180,374414180,
    377187180,379960180,382732180,385505180,388278180,391051180,393823180,396596180,399368180,
    402140180,404911180,407683180,410455180,413227180,415999180,418770180,421542180,424314180,
    427086180,429857180,432629180,435401180,438173180,440944180,443716180,446488180,449260180,
    452031180,454803180,457575180,460347180,463119180,465890180,468662180,471434180,474206180,
    476977180,479749180,482521180,485293180,488064180,490836180,493608180,496380180,499152180,
    501923180,504695180,507467179,510239179,513025178,515812178,518615177,521418177,524236176,
    527055176,529890175,532725175,535575174,538426174,541293173,544160173,547044172,549927172,
    552828171,555728171,558645170,561579169,564514169,567466168,570418168,573386167,576355167,
    579342166,582329166,585334165,588338165,591361164,594403163,597445163,600504162,603564162,
    606643161,609722161,612819160,615917160,619035159,622172158,625308158,628465157,631622157,
    634799156,637976156,641172155,644390154,647608154,650847153,654085153,657345152,660626151,
    663907151,667209150,670512150,673837149,677184148,680531148,683900147,687270147,690663146,
    694079145,697494145,700933144,704396143,707859143,711345142,714832142,718344141,721881140,
    725416140,728978139,732565138,736152138,739765137,743403136,747043136,750709135,754402134,
    758094134,761815133,765564132,769313132,773089131,776895130,780701130,784536129,788401128,
    792295127,796190127,800116126,804073125,808028125,812016124,816036123,820089122,824140122,
    828226121,832346120,836500119,840652119,844841118,849065117,853325116,857585116,861880115,
    866214114,870586113,874997112,879406112,883856111,888346110,892877109,897447108,902061107,
    906675107,911332106,916033105,920777104,925568103,930406102,935291101,940223100,945156100,
    950139099,955172098,960254097,965390096,970580095,975824094,981122093,986479092,991894091,
    997368090,1002903089,1008498088,1014158087,1019883086,1025674085,1031531084,1037460083,1043460082,
    1049533081,1055755079,1062058078,1068442077,1074908076,1081459075,1088095074,1094915072,1101829071,
    1108840070,1116051068,1123370067,1130798066,1138454064,1146227063,1154125062,1162281060,1170573059,
    1179147057,1188029055,1197072054,1206455052,1216204050,1226346048,1236922046,1247727045,1259282042,
    1271394040,1284128038,1297547036,1312144033,1328139030,1345843027,1366475023,1391195019,1426374013]⟩

theorem bound0 : Reject 0 11718 1530000 := by
  apply accept_sound (w := data0)
  decide +kernel

def data1 : Witness := Compact.pack 11718 23436 1011811 1548071 1063233 1013225
  ⟨1534170,1553,1553,1554,[
    0,4528,13589,27187,45326,68011,95245,127033,163379,
    204287,249761,299806], [
    41113012,82224012,123331012,164435012,205536012,246633012,287727012,328817012,369904012,
    410988012,452068012,493145012,534219012,575289012,616356012,657419012,698479012,739536011,
    784362010,829184010,878528009,940306007,1010955006,1109976004]⟩
  ⟨1056664,1068,1068,1069,[
    0,29,87,174,290,436,611,815,1048,
    1310,1602,1923,2273,2652,3061,3499,3966,4462,
    4987,5542,6126,6739,7381,8053,8754,9484,10244,
    11033,11851,12698,13575,14481,15416,16380,17374,18397,
    19449,20531,21642,22782,23951,25150,26378,27635,28921,
    30237,31582,32956,34360,35793,37255,38746,40267,41817,
    43396,45005,46643,48310,50006,51732,53487,55272,57086,
    58929,60802,62704,64635,66595,68585,70604,72653,74731,
    76838,78975,81141,83336,85560,87814,90097,92410,94752,
    97123,99524,101954,104413,106901,109419,111966,114543,117149,
    119784,122449,125143,127867,130620,133402,136213,139054,141925,
    144824,147753,150711,153699,156716,159763,162839,165945,169080,
    172244,175438,178661,181914,185196,188508,191848,195218,198618,
    202047,205506,208993,212510,216056,219632,223237,226872,230537,
    234230,237953,241705,245487,249298,253139,257009,260909,264839,
    268797,272785,276802,280849,284925,289031,293166,297331,301526,
    305749,310003,314285,318597,322938,327309,331709,336139,340599,
    345087,349606,354153,358731,363337,367974,372639,377335,382060,
    386814,391598,396411,401254,406126,411028,415959,420920,425911,
    430930,435980,441058,446167,451304,456472,461668,466895,472151], [
    2741180,5483180,8225180,10967180,13709180,16450180,19192180,21934180,24676180,
    27418180,30159180,32901180,35643180,38385180,41127180,43868180,46610180,49352180,
    52094180,54836180,57578180,60319180,63061180,65803180,68545180,71287180,74028180,
    76770180,79512180,82254180,84996180,87737180,90479180,93221180,95963180,98705180,
    101447180,104188180,106930180,109672180,112413180,115154180,117894180,120635180,123376180,
    126117180,128858180,131598180,134339180,137080180,139821180,142562180,145302180,148043180,
    150784180,153525180,156266180,159007180,161747180,164488180,167229180,169970180,172711180,
    175451180,178192180,180933180,183674180,186415180,189155180,191896180,194637180,197378180,
    200119180,202860180,205600180,208341180,211082180,213823180,216564180,219304180,222045180,
    224786180,227527180,230268180,233008180,235749180,238490180,241231180,243972180,246713180,
    249453180,252194180,254935180,257676180,260417180,263157180,265898180,268639180,271380180,
    274121180,276861180,279602180,282343180,285084180,287825180,290565180,293306180,296046180,
    298786180,301526180,304266180,307005180,309745180,312485180,315225180,317965180,320704180,
    323444180,326184180,328924180,331664180,334403180,337143180,339883180,342623180,345363180,
    348103180,350842180,353582180,356322180,359062180,361802180,364541180,367281180,370021180,
    372761180,375501180,378240180,380980180,383720180,386460180,389200180,391939180,394679180,
    397419180,400159180,402899180,405639180,408378180,411118180,413858180,416598180,419338180,
    422077180,424817180,427557180,430297180,433037180,435776180,438516180,441256180,443996180,
    446736180,449476180,452215180,454955180,457695180,460435180,463175180,465914180,468654180,
    471394180,474134180,476873180,479611180,482350180,485089180,487828180,490567180,493306180,
    496044180,498783180,501522180,504261180,507000180,509738180,512477180,515216180,517955180,
    520694180,523432179,526171179,528926178,531681178,534451177,537220177,540006176,542792176,
    545594175,548396175,551214174,554031174,556866173,559717172,562568172,565436171,568303171,
    571188170,574073170,576975169,579877169,582795168,585732167,588669167,591623166,594577166,
    597549165,600520165,603511164,606520163,609529163,612557162,615584162,618630161,621676161,
    624742160,627827159,630911159,634015158,637119158,640243157,643387156,646530156,649695155,
    652860155,656045154,659251153,662457153,665683152,668932151,672181151,675451150,678721150,
    682012149,685326148,688640148,691977147,695337146,698696146,702079145,705486144,708893144,
    712323143,715778142,719231142,722710141,726214140,729718140,733247139,736800138,740355138,
    743936137,747543136,751150136,754782135,758443134,762131133,765819133,769535132,773279131,
    777022131,780795130,784597129,788429128,792261128,796122127,800015126,803939125,807863125,
    811818124,815804123,819824122,823844122,827897121,831984120,836104119,840260118,844416118,
    848607117,852834116,857098115,861398114,865699114,870038113,874416112,878833111,883289110,
    887787109,892326108,896865108,901447107,906070106,910738105,915451104,920210103,925015102,
    929867101,934766100,939716099,944716098,949767097,954871096,960026095,965237094,970504093,
    975828092,981210091,986649090,992151089,997715088,1003342087,1009034086,1014791085,1020618084,
    1026514083,1032554081,1038669080,1044861079,1051129078,1057480077,1063998075,1070603074,1077298073,
    1084082072,1091060070,1098138069,1105319068,1112714066,1120219065,1127962063,1135827062,1143951060,
    1152350058,1160894057,1169740055,1178917053,1188267052,1197983050,1208096048,1218635046,1229646044,
    1241442041,1253827039,1267213036,1281357034,1296828031,1313892028,1333671024,1357191020,1390019014]⟩
  ⟨1011811,1004,1003,1004,[
    0,31,93,186,311,467,654,873,1123,
    1404,1716,2060,2435,2841,3278,3747,4247,4778,
    5340,5934,6559,7215,7902,8621,9371,10152,10964,
    11807,12682,13588,14525,15493,16492,17523,18585,19678,
    20802,21957,23143,24361,25610,26890,28201,29543,30916,
    32320,33755,35222,36720,38249,39809,41400,43022,44675,
    46359,48074,49820,51598,53407,55247,57118,59020,60953,
    62917,64912,66938,68995,71083,73202,75352,77533,79746,
    81989,84263,86568,88904,91271,93669,96098,98558,101049,
    103571,106124,108708,111323,113969,116646,119354,122093,124863,
    127664,130495,133357,136250,139174,142129,145115,148132,151180,
    154259,157369,160510,163681,166883,170116,173380,176675,180001,
    183358,186745,190163,193612,197092,200603,204145,207718,211321,
    214955,218620,222316,226043,229800,233588,237407,241257,245138,
    249049,252991,256964,260968,265002,269067,273163,277290,281447,
    285635,289854,294104,298384,302695,307037,311410,315813,320248,
    324713,329208,333734,338291,342878,347496,352145,356824,361534,
    366275,371046,375848,380681,385544,390438,395363,400318,405304,
    410321,415368,420446,425554,430693,435863,441063,446294,451555,
    456847,462170,467523,472907,478321,483766,489242,494748,500286], [
    2790180,5581180,8372180,11162180,13953180,16744180,19535180,22325180,25116180,
    27907180,30697180,33488180,36279180,39070180,41860180,44651180,47442180,50233180,
    53023180,55814180,58605180,61395180,64186180,66977180,69768180,72558180,75349180,
    78140180,80931180,83721180,86512180,89303180,92093180,94884180,97675180,100466180,
    103256180,106047180,108838180,111629180,114419180,117210180,120001180,122791180,125582180,
    128373180,131164180,133954180,136744180,139534180,142323180,145113180,147903180,150693180,
    153482180,156272180,159062180,161852180,164641180,167431180,170221180,173010180,175800180,
    178590180,181380180,184169180,186959180,189749180,192539180,195328180,198118180,200908180,
    203697180,206487180,209277180,212067180,214856180,217646180,220436180,223226180,226015180,
    228805180,231595180,234384180,237174180,239964180,242754180,245543180,248333180,251123180,
    253912180,256702180,259492180,262282180,265071180,267861180,270651180,273441180,276230180,
    279020180,281810180,284599180,287389180,290179180,292969180,295758180,298548180,301338180,
    304128180,306917180,309707180,312496180,315284180,318073180,320862180,323651180,326439180,
    329228180,332017180,334806180,337594180,340383180,343172180,345960180,348749180,351538180,
    354327180,357115180,359904180,362693180,365481180,368270180,371059180,373848180,376636180,
    379425180,382214180,385003180,387791180,390580180,393369180,396157180,398946180,401735180,
    404524180,407312180,410101180,412890180,415679180,418467180,421256180,424045180,426833180,
    429622180,432411180,435200180,437988180,440777180,443566180,446355180,449143180,451932180,
    454721180,457509180,460298180,463087180,465876180,468664180,471453180,474242180,477030180,
    479819180,482608180,485397180,488185180,490974180,493762180,496550180,499337180,502125180,
    504913180,507700180,510488180,513276179,516064179,518867178,521686177,524505177,527340176,
    530174176,533025175,535876175,538742174,541609174,544493173,547377173,550276172,553176172,
    556093171,559010171,561943170,564877170,567828169,570778169,573746168,576732167,579718167,
    582721166,585725166,588747165,591768165,594808164,597848164,600906163,603963163,607040162,
    610136161,613232161,616346160,619461160,622595159,625728159,628882158,632055157,635228157,
    638420156,641613156,644827155,648041155,651274154,654529153,657784153,661059152,664335152,
    667633151,670952150,674270150,677611149,680952149,684316148,687701147,691087147,694496146,
    697927145,701359145,704815144,708271144,711749143,715253142,718757142,722284141,725837140,
    729390140,732968139,736571138,740175138,743805137,747461136,751116136,754799135,758509134,
    762218134,765955133,769720132,773485132,777277131,781099130,784921130,788773129,792653128,
    796534128,800445127,804386126,808359125,812332125,816337124,820372123,824441122,828510122,
    832612121,836747120,840917119,845087119,849291118,853532117,857809116,862086116,866398115,
    870749114,875138113,879564112,883991112,888457111,892963110,897509109,902098108,906729107,
    911360107,916032106,920750105,925512104,930318103,935172102,940074101,944976101,949924100,
    954923099,959972098,965072097,970223096,975429095,980690094,986004093,991377092,996808091,
    1002298090,1007847089,1013460088,1019137087,1024878086,1030684085,1036560084,1042505083,1048519082,
    1054609081,1060850079,1067170078,1073568077,1080051076,1086619075,1093271074,1100107072,1107037071,
    1114065070,1121293068,1128629067,1136074066,1143747064,1151536063,1159451062,1167624060,1175929059,
    1184522057,1193421055,1202480054,1211876052,1221642050,1231804048,1242396046,1253213045,1264785042,
    1276918040,1289664038,1303100036,1317713033,1333730030,1351444027,1372092023,1396829019,1432025013]⟩

theorem bound1 : Reject 11718 23436 1530000 := by
  apply accept_sound (w := data1)
  decide +kernel

def data2 : Witness := Compact.pack 23436 35642 1018035 1557594 1071685 1021269
  ⟨1529593,1562,1562,1563,[
    0,4544,13641,27300,45529,68337,95733,127725,164323,
    205534,251368,301833], [
    40862012,81721012,122576012,163429012,204277012,245123012,285966012,326804012,367640012,
    408472012,449301012,490127012,530949012,571768012,612583012,653396012,694204012,735010011,
    779585010,824155010,873248009,934773007,1005171006,1103941004]⟩
  ⟨1058380,1076,1076,1077,[
    0,29,87,174,290,435,610,814,1047,
    1309,1600,1920,2270,2649,3057,3494,3961,4457,
    4982,5536,6119,6732,7374,8045,8745,9475,10234,
    11022,11840,12687,13563,14468,15403,16367,17360,18382,
    19434,20515,21625,22765,23934,25132,26359,27616,28902,
    30217,31562,32936,34340,35773,37235,38726,40247,41797,
    43376,44985,46623,48291,49988,51715,53471,55256,57071,
    58915,60788,62691,64623,66584,68575,70595,72645,74724,
    76832,78970,81137,83334,85560,87816,90101,92416,94760,
    97133,99536,101968,104430,106921,109442,111992,114572,117182,
    119821,122490,125188,127916,130673,133460,136276,139122,141997,
    144901,147835,150798,153791,156813,159865,162946,166057,169198,
    172368,175568,178797,182056,185344,188662,192009,195387,198794,
    202230,205696,209191,212716,216270,219855,223469,227113,230787,
    234490,238223,241985,245777,249598,253449,257329,261240,265180,
    269149,273149,277178,281237,285325,289443,293590,297768,301975,
    306211,310478,314774,319100,323455,327841,332255,336700,341175,
    345679,350213,354776,359370,363993,368646,373328,378041,382783,
    387554,392356,397187,402048,406938,411859,416809,421789,426799,
    431838,436908,442007,447136,452294,457483,462701,467950,473229], [
    2724180,5449180,8174180,10899180,13623180,16348180,19073180,21798180,24523180,
    27247180,29972180,32697180,35422180,38147180,40871180,43596180,46321180,49046180,
    51770180,54495180,57220180,59945180,62670180,65394180,68119180,70844180,73569180,
    76294180,79018180,81743180,84468180,87193180,89918180,92642180,95367180,98092180,
    100817180,103541180,106266180,108991180,111716180,114441180,117165180,119890180,122615180,
    125340180,128065180,130789180,133514180,136239180,138964180,141689180,144413180,147138180,
    149863180,152588180,155312180,158036180,160760180,163484180,166208180,168931180,171655180,
    174379180,177103180,179827180,182550180,185274180,187998180,190722180,193446180,196169180,
    198893180,201617180,204341180,207064180,209788180,212512180,215236180,217960180,220683180,
    223407180,226131180,228855180,231579180,234302180,237026180,239750180,242474180,245198180,
    247921180,250645180,253369180,256093180,258816180,261540180,264264180,266988180,269712180,
    272435180,275159180,277883180,280607180,283331180,286054180,288778180,291502180,294226180,
    296949180,299673180,302397180,305121180,307845180,310568180,313292180,316016180,318740180,
    321464180,324187180,326911180,329635180,332359180,335083180,337806180,340529180,343252180,
    345975180,348697180,351420180,354143180,356866180,359589180,362311180,365034180,367757180,
    370480180,373203180,375925180,378648180,381371180,384094180,386817180,389539180,392262180,
    394985180,397708180,400430180,403153180,405876180,408599180,411322180,414044180,416767180,
    419490180,422213180,424936180,427658180,430381180,433104180,435827180,438550180,441272180,
    443995180,446718180,449441180,452163180,454886180,457609180,460332180,463055180,465777180,
    468500180,471223180,473946180,476669180,479391180,482114180,484837180,487560180,490283180,
    493005180,495728180,498451180,501174180,503896180,506619180,509342180,512065180,514788180,
    517510180,520233179,522955179,525693178,528431178,531184177,533938177,536707176,539492175,
    542276175,545078174,547880174,550698173,553516173,556349172,559183172,562034171,564885171,
    567753170,570637169,573522169,576424168,579326168,582246167,585165167,588103166,591041166,
    593997165,596970164,599944164,602936163,605928163,608939162,611949162,614979161,618028160,
    621077160,624145159,627212159,630300158,633408157,636515157,639643156,642769156,645917155,
    649085154,652253154,655441153,658630153,661840152,665072151,668304151,671556150,674831149,
    678106149,681404148,684702148,688021147,691364146,694707146,698073145,701463144,704852144,
    708266143,711704142,715142142,718603141,722090140,725577140,729089139,732627138,736164138,
    739728137,743318136,746908136,750525135,754168134,757839133,761510133,765209132,768937131,
    772663131,776419130,780205129,784020128,787834128,791679127,795555126,799462125,803369125,
    807306124,811277123,815280122,819283122,823320121,827389120,831494119,835633118,839772118,
    843945117,848156116,852403115,856688114,860973114,865294113,869655112,874055111,878495110,
    882976109,887497108,892020108,896585107,901193106,905845105,910540104,915282103,920070102,
    924906101,929788100,934721099,939704098,944738097,949825096,954963095,960158094,965408093,
    970715092,976080091,981503090,986988089,992535088,998146087,1003821086,1009561085,1015371084,
    1021250083,1027274081,1033370080,1039545079,1045799078,1052133077,1058635075,1065221074,1071899073,
    1078669072,1085631070,1092692069,1099853068,1107232066,1114723065,1122449063,1130298062,1138402060,
    1146784058,1155311057,1164143055,1173300053,1182633052,1192333050,1202429048,1212955046,1223945044,
    1235724041,1248092039,1261462036,1275594034,1291042031,1308089028,1327852024,1351356020,1384168014]⟩
  ⟨1018035,1004,1003,1004,[
    0,31,94,188,314,472,661,882,1134,
    1418,1733,2080,2458,2868,3309,3782,4287,4823,
    5391,5990,6621,7283,7977,8702,9458,10246,11065,
    11916,12798,13712,14657,15633,16641,17680,18751,19853,
    20987,22152,23348,24576,25835,27126,28448,29801,31186,
    32602,34049,35528,37038,38579,40151,41755,43390,45056,
    46754,48483,50243,52034,53857,55711,57596,59512,61460,
    63438,65448,67489,69561,71664,73799,75965,78162,80390,
    82649,84940,87261,89614,91998,94413,96859,99336,101844,
    104383,106954,109556,112188,114852,117547,120273,123029,125817,
    128636,131486,134367,137279,140222,143196,146201,149237,152304,
    155402,158531,161691,164881,168103,171356,174639,177954,181300,
    184677,188084,191522,194991,198491,202022,205584,209177,212800,
    216455,220141,223857,227604,231382,235191,239030,242901,246802,
    250734,254696,258690,262715,266770,270856,274973,279121,283299,
    287508,291748,296018,300319,304651,309014,313407,317831,322286,
    326771,331287,335834,340412,345020,349659,354329,359029,363760,
    368522,373314,378136,382989,387873,392787,397732,402708,407714,
    412750,417818,422916,428044,433203,438393,443613,448863,454144,
    459456,464798,470171,475574,481008,486472,491967,497492,503048], [
    2808180,5616180,8424180,11232180,14040180,16848180,19656180,22464180,25272180,
    28080180,30888180,33696180,36504180,39312180,42120180,44927180,47734180,50541180,
    53348180,56155180,58962180,61769180,64576180,67383180,70190180,72997180,75804180,
    78611180,81419180,84226180,87033180,89840180,92647180,95454180,98261180,101068180,
    103875180,106682180,109489180,112296180,115103180,117910180,120717180,123525180,126332180,
    129139180,131946180,134753180,137560180,140367180,143174180,145981180,148788180,151595180,
    154402180,157209180,160016180,162824180,165631180,168438180,171245180,174052180,176859180,
    179666180,182473180,185280180,188087180,190894180,193701180,196508180,199315180,202123180,
    204930180,207737180,210544180,213351180,216158180,218964180,221770180,224576180,227382180,
    230188180,232994180,235800180,238606180,241412180,244219180,247025180,249831180,252637180,
    255443180,258249180,261055180,263861180,266667180,269473180,272279180,275085180,277891180,
    280697180,283504180,286310180,289116180,291922180,294728180,297534180,300340180,303146180,
    305952180,308758180,311564180,314370180,317176180,319982180,322788180,325595180,328401180,
    331207180,334013180,336819180,339625180,342431180,345237180,348043180,350849180,353655180,
    356461180,359267180,362073180,364880180,367686180,370492180,373298180,376104180,378910180,
    381716180,384522180,387328180,390134180,392940180,395746180,398551180,401356180,404162180,
    406967180,409772180,412577180,415382180,418187180,420992180,423797180,426602180,429407180,
    432212180,435017180,437822180,440627180,443432180,446238180,449043180,451848180,454653180,
    457458180,460263180,463068180,465873180,468678180,471483180,474288180,477093180,479898180,
    482703180,485509180,488314180,491119180,493924180,496729180,499534180,502339180,505144180,
    507949180,510754180,513559180,516364179,519169179,521989178,524809178,527646177,530482177,
    533334176,536186176,539054175,541922175,544806174,547690174,550590173,553507172,556424172,
    559357171,562290171,565240170,568191170,571158169,574125169,577110168,580095168,583097167,
    586099167,589119166,592157165,595195165,598251164,601307164,604382163,607457163,610551162,
    613644162,616756161,619887160,623018160,626168159,629318159,632488158,635658158,638848157,
    642058156,645268156,648498155,651728155,654979154,658252153,661524153,664817152,668110152,
    671424151,674760150,678096150,681454149,684812149,688192148,691595147,694998147,698423146,
    701848146,705298145,708770144,712242144,715738143,719258142,722778142,726323141,729892140,
    733461140,737056139,740651139,744271138,747917137,751563137,755235136,758935135,762634135,
    766360134,770114133,773896132,777678132,781488131,785327130,789166130,793034129,796932128,
    800830128,804758127,808716126,812707125,816696125,820717124,824770123,828823123,832909122,
    837028121,841180120,845332120,849519119,853740118,857997117,862290116,866583116,870914115,
    875281114,879686113,884129112,888572112,893055111,897578110,902141109,906746108,911351108,
    915998107,920688106,925422105,930200104,935024103,939896102,944814101,949732101,954698100,
    959713099,964778098,969895097,975064096,980286095,985563094,990895093,996284092,1001731091,
    1007237090,1012806089,1018435088,1024128087,1029885086,1035709085,1041601084,1047562083,1053595082,
    1059700081,1065957079,1072292078,1078708077,1085207076,1091790075,1098461074,1105315072,1112261071,
    1119304070,1126550068,1133902067,1141362066,1149050064,1156858063,1164788062,1172977060,1181441058,
    1190050057,1198964055,1208039054,1217457052,1227238050,1237416048,1248024046,1259099044,1270686042,
    1282834040,1295600038,1309421035,1324049033,1340081030,1357816027,1378478023,1403229019,1438449013]⟩

theorem bound2 : Reject 23436 35642 1530000 := by
  apply accept_sound (w := data2)
  decide +kernel

def data3 : Witness := Compact.pack 35642 48336 1024563 1567582 1080558 1029659
  ⟨1524711,1572,1572,1573,[
    0,4561,13696,27419,45744,68684,96251,128460,165325,
    206858,253073,303985], [
    40601012,81199012,121794012,162386012,202974012,243560012,284142012,324720012,365295012,
    405867012,446435012,487001012,527563012,568122012,608677012,649229012,689778012,730324011,
    774639010,818950010,867782009,929047007,999183006,1097692004]⟩
  ⟨1060071,1085,1085,1086,[
    0,29,87,174,290,435,609,812,1045,
    1307,1598,1918,2267,2645,3053,3490,3956,4451,
    4975,5529,6112,6724,7365,8036,8736,9465,10223,
    11011,11828,12674,13550,14455,15389,16352,17345,18367,
    19418,20499,21609,22748,23916,25114,26341,27598,28884,
    30199,31544,32918,34322,35755,37217,38709,40230,41781,
    43361,44970,46609,48277,49974,51701,53457,55243,57059,
    58904,60779,62683,64616,66579,68571,70593,72645,74726,
    76836,78976,81145,83344,85572,87830,90117,92434,94781,
    97157,99563,101998,104463,106957,109481,112035,114619,117232,
    119874,122547,125249,127981,130742,133533,136353,139203,142083,
    144992,147931,150900,153899,156927,159985,163072,166190,169337,
    172514,175721,178957,182223,185518,188844,192199,195584,198999,
    202443,205918,209422,212956,216519,220113,223736,227389,231072,
    234784,238527,242299,246102,249934,253796,257688,261610,265562,
    269543,273555,277596,281668,285769,289900,294060,298251,302472,
    306722,311003,315313,319654,324024,328425,332855,337316,341807,
    346327,350878,355458,360069,364709,369380,374080,378811,383572,
    388362,393183,398033,402914,407824,412765,417735,422736,427767,
    432827,437918,443039,448191,453372,458584,463825,469097,474399], [
    2707180,5415180,8123180,10831180,13538180,16246180,18954180,21662180,24369180,
    27077180,29785180,32493180,35200180,37908180,40616180,43324180,46031180,48739180,
    51447180,54155180,56863180,59570180,62278180,64986180,67694180,70401180,73109180,
    75817180,78525180,81232180,83940180,86648180,89355180,92062180,94769180,97476180,
    100183180,102890180,105596180,108303180,111010180,113717180,116423180,119130180,121837180,
    124544180,127250180,129957180,132664180,135371180,138077180,140784180,143491180,146198180,
    148905180,151611180,154318180,157025180,159732180,162438180,165145180,167852180,170559180,
    173265180,175972180,178679180,181386180,184092180,186799180,189506180,192213180,194920180,
    197626180,200333180,203040180,205747180,208453180,211160180,213867180,216574180,219280180,
    221987180,224694180,227401180,230107180,232814180,235521180,238228180,240934180,243641180,
    246348180,249055180,251762180,254468180,257175180,259882180,262589180,265295180,268002180,
    270709180,273415180,276121180,278827180,281533180,284239180,286944180,289650180,292356180,
    295062180,297768180,300473180,303179180,305885180,308591180,311296180,314002180,316708180,
    319414180,322119180,324825180,327531180,330237180,332942180,335648180,338354180,341060180,
    343766180,346471180,349177180,351883180,354589180,357294180,360000180,362706180,365412180,
    368117180,370823180,373529180,376235180,378940180,381646180,384352180,387058180,389764180,
    392469180,395175180,397881180,400587180,403292180,405998180,408704180,411410180,414115180,
    416821180,419527180,422233180,424938180,427644180,430350180,433056180,435761180,438467180,
    441173180,443879180,446585180,449290180,451996180,454702180,457407180,460112180,462817180,
    465522180,468227180,470931180,473636180,476341180,479046180,481750180,484455180,487160180,
    489865180,492570180,495274180,497979180,500684180,503389180,506093180,508798180,511503180,
    514208180,516912179,519633178,522354178,525090177,527825177,530577176,533329176,536097175,
    538865175,541648174,544432174,547233173,550034173,552850172,555667172,558501171,561352170,
    564202170,567070169,569938169,572823168,575707168,578610167,581513167,584433166,587371165,
    590308165,593265164,596222164,599197163,602171163,605165162,608177161,611189161,614219160,
    617250160,620301159,623371158,626440158,629530157,632620157,635730156,638859155,641990155,
    645141154,648292154,651464153,654656152,657849152,661063151,664277151,667512150,670770149,
    674028149,677308148,680610147,683913147,687239146,690588145,693936145,697308144,700704143,
    704100143,707520142,710939142,714384141,717854140,721324140,724818139,728339138,731886137,
    735433137,739005136,742605135,746205135,749832134,753485133,757139133,760821132,764531131,
    768270130,772008130,775776129,779574128,783372128,787199127,791058126,794948125,798838125,
    802758124,806711123,810697122,814716121,818734121,822787120,826874119,830996118,835118118,
    839274117,843467116,847697115,851964114,856268113,860573113,864917112,869300111,873721110,
    878185109,882690108,887238107,891784107,896374106,901008105,905687104,910410103,915181102,
    919999101,924865100,929781099,934745098,939762097,944831096,949954095,955129094,960362093,
    965652092,971000091,976405090,981873089,987403088,992996087,998652086,1004376085,1010168084,
    1016030083,1022036081,1028115080,1034273079,1040509078,1046826077,1053308075,1059879074,1066540073,
    1073293072,1080235070,1087279069,1094426068,1101787066,1109258065,1116966063,1124797062,1132887060,
    1141252058,1149759057,1158574055,1167717053,1177033052,1186712050,1196791048,1207300046,1218277044,
    1230035041,1242386039,1255387037,1269502034,1284933031,1301963028,1321709024,1345196020,1377991014]⟩
  ⟨1024563,1004,1003,1004,[
    0,31,94,189,316,475,666,889,1144,
    1431,1749,2099,2481,2895,3341,3819,4328,4869,
    5442,6047,6683,7351,8051,8783,9546,10341,11168,
    12027,12917,13839,14793,15778,16795,17844,18924,20036,
    21180,22355,23562,24800,26070,27371,28704,30068,31464,
    32892,34351,35842,37364,38918,40503,42120,43768,45448,
    47159,48901,50675,52481,54318,56186,58086,60017,61979,
    63973,65998,68054,70142,72261,74411,76593,78806,81050,
    83326,85633,87971,90341,92742,95174,97637,100132,102658,
    105215,107804,110423,113074,115756,118469,121213,123989,126795,
    129633,132502,135402,138333,141296,144289,147313,150369,153455,
    156572,159721,162901,166112,169354,172627,175931,179266,182632,
    186029,189457,192915,196404,199925,203476,207058,210672,214316,
    217991,221698,225435,229203,233002,236832,240692,244583,248506,
    252459,256443,260458,264503,268579,272686,276824,280992,285192,
    289422,293683,297975,302297,306650,311034,315448,319893,324369,
    328875,333412,337980,342578,347207,351867,356557,361278,366030,
    370812,375624,380468,385341,390245,395180,400145,405141,410168,
    415225,420312,425431,430579,435758,440968,446208,451478,456779,
    462110,467471,472864,478286,483739,489223,494736,500280,505855], [
    2825180,5650180,8476180,11301180,14126180,16952180,19777180,22603180,25428180,
    28253180,31079180,33904180,36729180,39555180,42380180,45206180,48031180,50856180,
    53682180,56507180,59332180,62158180,64983180,67809180,70634180,73459180,76285180,
    79110180,81935180,84761180,87586180,90412180,93237180,96062180,98888180,101713180,
    104538180,107364180,110189180,113015180,115840180,118665180,121491180,124316180,127141180,
    129967180,132792180,135618180,138443180,141267180,144092180,146916180,149740180,152565180,
    155389180,158214180,161038180,163862180,166687180,169511180,172335180,175160180,177984180,
    180809180,183633180,186457180,189282180,192106180,194930180,197755180,200579180,203404180,
    206228180,209052180,211877180,214701180,217525180,220350180,223174180,225999180,228823180,
    231647180,234472180,237296180,240120180,242945180,245769180,248594180,251418180,254242180,
    257067180,259891180,262715180,265540180,268364180,271189180,274013180,276837180,279662180,
    282486180,285310180,288135180,290959180,293784180,296608180,299432180,302257180,305081180,
    307905180,310730180,313554180,316378180,319201180,322024180,324848180,327671180,330494180,
    333318180,336141180,338965180,341788180,344611180,347435180,350258180,353081180,355905180,
    358728180,361552180,364375180,367198180,370022180,372845180,375668180,378492180,381315180,
    384139180,386962180,389785180,392609180,395432180,398255180,401079180,403902180,406726180,
    409549180,412372180,415196180,418019180,420842180,423666180,426489180,429313180,432136180,
    434959180,437783180,440606180,443429180,446253180,449076180,451900180,454723180,457546180,
    460370180,463193180,466016180,468840180,471663180,474487180,477310180,480133180,482957180,
    485780180,488603180,491427180,494250180,497073180,499895180,502717180,505540180,508362180,
    511184180,514007180,516829180,519652179,522474179,525312178,528151178,531004177,533857177,
    536727176,539596176,542482175,545367175,548268174,551170174,554088173,557006173,559941172,
    562875172,565827171,568778171,571746170,574732169,577717169,580719168,583722168,586742167,
    589763167,592801166,595839166,598896165,601951165,605025164,608118163,611210163,614322162,
    617433162,620562161,623693161,626842160,630010159,633179159,636366158,639555158,642762157,
    645969157,649197156,652445155,655693155,658962154,662230154,665520153,668830152,672140152,
    675473151,678804151,682157150,685533149,688908149,692307148,695704148,699124147,702568146,
    706011146,709477145,712968144,716457144,719972143,723485143,727022142,730585141,734147141,
    737734140,741347139,744959139,748598138,752261137,755924137,759615136,763331135,767047135,
    770792134,774563133,778335133,782134132,785961131,789790131,793646130,797531129,801447128,
    805362128,809308127,813284126,817260126,821268125,825306124,829376123,833448123,837551122,
    841688121,845858120,850028120,854233119,858472118,862746117,867058116,871368116,875716115,
    880100114,884522113,888945113,893406112,897906111,902447110,907028109,911652108,916274108,
    920938107,925647106,930398105,935194104,940037103,944925102,949862101,954797101,959780100,
    964814099,969896098,975030097,980218096,985457095,990753094,996102093,1001508092,1006974091,
    1012498090,1018082089,1023730088,1029440087,1035217086,1041058085,1046967084,1052947083,1058997082,
    1065119081,1071395079,1077747078,1084182077,1090698076,1097298075,1103988074,1110857072,1117820071,
    1124883070,1132146068,1139517067,1146994066,1154699064,1162526063,1170600061,1178805060,1187289058,
    1195915057,1204849055,1213941054,1223372052,1233173050,1243367048,1253991046,1265087044,1276690042,
    1288858040,1301640038,1315477035,1330126033,1346174030,1363924027,1384609023,1409374019,1444607013]⟩

theorem bound3 : Reject 35642 48336 1530000 := by
  apply accept_sound (w := data3)
  decide +kernel

def data4 : Witness := Compact.pack 48336 61518 1031400 1578042 1089064 1038436
  ⟨1519508,1583,1583,1584,[
    0,4579,13755,27547,45973,69052,96802,129241,166389,
    208264,254884,306269], [
    40331012,80660012,120986012,161308012,201627012,241943012,282255012,322565012,362871012,
    403174012,443473012,483770012,524063012,564352012,604639012,644923012,685203012,725479011,
    769525010,818092009,866653009,927648007,997514006,1095751004]⟩
  ⟨1060967,1094,1094,1095,[
    0,29,87,174,290,435,609,812,1044,
    1306,1597,1917,2266,2644,3052,3489,3955,4450,
    4974,5528,6111,6723,7364,8035,8735,9464,10223,
    11011,11828,12674,13550,14455,15389,16353,17346,18368,
    19420,20501,21611,22751,23920,25119,26347,27605,28892,
    30208,31554,32929,34334,35768,37232,38725,40248,41800,
    43381,44992,46632,48302,50002,51731,53490,55278,57096,
    58943,60820,62726,64662,66628,68624,70649,72704,74788,
    76902,79046,81219,83422,85654,87916,90208,92530,94882,
    97263,99674,102114,104584,107084,109614,112173,114762,117381,
    120030,122709,125417,128155,130923,133721,136548,139406,142294,
    145211,148158,151135,154142,157178,160245,163341,166468,169625,
    172811,176027,179273,182549,185855,189191,192557,195953,199379,
    202835,206321,209837,213383,216959,220565,224201,227867,231563,
    235289,239046,242832,246649,250495,254372,258278,262215,266182,
    270179,274207,278264,282352,286469,290617,294795,299004,303243,
    307511,311810,316139,320499,324888,329308,333758,338239,342750,
    347291,351863,356464,361096,365758,370451,375173,379927,384711,
    389524,394369,399243,404148,409083,414049,419045,424072,429129,
    434216,439334,444482,449661,454870,460110,465380,470681,476013], [
    2689180,5379180,8069180,10758180,13448180,16138180,18828180,21517180,24207180,
    26897180,29587180,32276180,34966180,37656180,40346180,43035180,45725180,48415180,
    51105180,53794180,56484180,59174180,61863180,64553180,67243180,69933180,72622180,
    75312180,78002180,80692180,83381180,86071180,88761180,91451180,94140180,96830180,
    99519180,102208180,104896180,107585180,110274180,112963180,115651180,118340180,121029180,
    123717180,126406180,129095180,131784180,134472180,137161180,139850180,142539180,145227180,
    147916180,150605180,153294180,155982180,158671180,161360180,164049180,166737180,169426180,
    172115180,174804180,177492180,180181180,182870180,185558180,188247180,190936180,193625180,
    196313180,199002180,201691180,204380180,207068180,209757180,212446180,215135180,217823180,
    220512180,223201180,225890180,228578180,231267180,233956180,236645180,239333180,242022180,
    244711180,247399180,250088180,252777180,255466180,258154180,260843180,263532180,266221180,
    268909180,271598180,274287180,276976180,279664180,282353180,285041180,287729180,290416180,
    293104180,295792180,298480180,301167180,303855180,306543180,309230180,311918180,314606180,
    317294180,319981180,322669180,325357180,328045180,330732180,333420180,336108180,338796180,
    341483180,344171180,346859180,349547180,352234180,354922180,357610180,360298180,362985180,
    365673180,368361180,371048180,373736180,376424180,379112180,381799180,384487180,387175180,
    389863180,392550180,395238180,397926180,400614180,403301180,405989180,408677180,411365180,
    414052180,416740180,419428180,422116180,424803180,427491180,430179180,432866180,435554180,
    438242180,440930180,443617180,446305180,448993180,451681180,454368180,457056180,459744180,
    462432180,465119180,467807180,470494180,473181180,475867180,478554180,481241180,483928180,
    486614180,489301180,491988180,494674180,497361180,500048180,502735180,505421180,508108180,
    510795179,513482179,516184178,518887178,521605177,524323177,527056176,529790176,532540175,
    535306174,538071174,540854173,543637173,546435172,549234172,552050171,554866171,557698170,
    560531170,563381169,566248168,569114168,571999167,574884167,577786166,580687166,583607165,
    586527165,589466164,592422163,595379163,598355162,601331162,604324161,607318161,610332160,
    613364159,616397159,619449158,622501158,625572157,628664156,631756156,634869155,637980155,
    641113154,644267153,647421153,650595152,653770152,656967151,660185150,663402150,666642149,
    669904148,673166148,676450147,679735147,683043146,686373145,689704145,693059144,696437143,
    699814143,703217142,706644141,710071141,713522140,716999139,720476139,723979138,727506137,
    731035137,734590136,738172135,741752135,745361134,748997133,752661132,756324132,760016131,
    763737130,767457130,771207129,774987128,778797127,782606127,786447126,790319125,794222124,
    798124124,802059123,806027122,810028121,814028121,818063120,822132119,826236118,830374117,
    834513117,838688116,842900115,847148114,851435113,855722113,860046112,864411111,868816110,
    873262109,877748108,882278107,886807107,891379106,895994105,900655104,905362103,910115102,
    914913101,919761100,924659099,929607098,934604097,939655096,944760095,949919094,955132093,
    960404092,965734091,971121090,976571089,982083088,987658087,993296086,999002085,1004776084,
    1010620083,1016606081,1022669080,1028809079,1035027078,1041323077,1047789075,1054342074,1060985073,
    1067717072,1074643070,1081669069,1088904067,1096245066,1103701065,1111391063,1119202062,1127274060,
    1135621058,1144113057,1152907055,1162032053,1171330052,1180994050,1191051048,1201542046,1212501044,
    1224245041,1236573039,1249556037,1263653034,1279072031,1296078028,1315806024,1339275020,1372053014]⟩
  ⟨1031400,1004,1003,1004,[
    0,32,96,192,320,481,674,899,1156,
    1445,1767,2121,2507,2925,3375,3857,4371,4917,
    5495,6106,6749,7424,8131,8870,9641,10444,11279,
    12146,13044,13974,14936,15930,16956,18014,19104,20226,
    21380,22566,23783,25032,26313,27626,28971,30347,31755,
    33195,34667,36170,37705,39272,40870,42500,44162,45856,
    47581,49338,51127,52947,54799,56682,58597,60543,62521,
    64531,66572,68645,70749,72885,75052,77251,79481,81743,
    84036,86360,88716,91103,93522,95972,98454,100967,103511,
    106086,108693,111331,114000,116701,119433,122196,124991,127817,
    130674,133562,136482,139433,142415,145428,148472,151547,154654,
    157792,160961,164162,167393,170655,173948,177272,180627,184013,
    187431,190880,194360,197871,201413,204986,208590,212225,215890,
    219586,223313,227071,230860,234680,238531,242413,246326,250270,
    254244,258249,262285,266352,270450,274578,278737,282927,287148,
    291399,295681,299994,304338,308712,313117,317553,322019,326516,
    331044,335602,340192,344811,349461,354142,358853,363595,368367,
    373170,378003,382867,387761,392687,397642,402628,407644,412691,
    417768,422876,428014,433183,438382,443611,448872,454162,459482,
    464833,470214,475625,481067,486539,492041,497574,503137,508731], [
    2844180,5689180,8534180,11379180,14223180,17068180,19913180,22758180,25602180,
    28447180,31292180,34137180,36981180,39826180,42671180,45516180,48360180,51205180,
    54050180,56895180,59739180,62584180,65429180,68273180,71116180,73960180,76804180,
    79648180,82491180,85335180,88179180,91023180,93866180,96710180,99554180,102398180,
    105241180,108085180,110929180,113773180,116616180,119460180,122304180,125148180,127992180,
    130835180,133679180,136523180,139367180,142210180,145054180,147898180,150742180,153585180,
    156429180,159273180,162117180,164960180,167804180,170648180,173492180,176335180,179179180,
    182023180,184867180,187710180,190554180,193398180,196242180,199085180,201929180,204773180,
    207617180,210460180,213304180,216148180,218992180,221835180,224679180,227523180,230367180,
    233210180,236054180,238898180,241742180,244585180,247428180,250271180,253114180,255957180,
    258799180,261642180,264485180,267328180,270170180,273013180,275856180,278699180,281541180,
    284384180,287227180,290070180,292912180,295755180,298598180,301441180,304283180,307126180,
    309969180,312812180,315654180,318497180,321340180,324183180,327025180,329868180,332711180,
    335554180,338396180,341239180,344082180,346925180,349767180,352610180,355453180,358296180,
    361138180,363981180,366824180,369667180,372509180,375352180,378195180,381038180,383881180,
    386723180,389566180,392409180,395252180,398094180,400937180,403780180,406623180,409465180,
    412308180,415151180,417994180,420836180,423678180,426520180,429362180,432203180,435045180,
    437887180,440729180,443570180,446412180,449254180,452096180,454937180,457779180,460621180,
    463463180,466304180,469146180,471988180,474830180,477671180,480513180,483355180,486197180,
    489038180,491880180,494722180,497564180,500405180,503247180,506089180,508931180,511773180,
    514614180,517456180,520298180,523140180,525981179,528823179,531680178,534537178,537409177,
    540282177,543171176,546060176,548964175,551869175,554790174,557727173,560663173,563617172,
    566571172,569541171,572510171,575497170,578484170,581489169,584492169,587514168,590536168,
    593575167,596631166,599688166,602763165,605838165,608930164,612023164,615135163,618247163,
    621376162,624525161,627674161,630842160,634009160,637196159,640383159,643590158,646817157,
    650043157,653290156,656537156,659804155,663091154,666379154,669688153,672997153,676326152,
    679677151,683028151,686401150,689773150,693168149,696585148,700002148,703440147,706902146,
    710364146,713850145,717334145,720843144,724376143,727909143,731465142,735047141,738629141,
    742235140,745865139,749497139,753154138,756837137,760519137,764228136,767964135,771700135,
    775462134,779253133,783044133,786863132,790709131,794556131,798432130,802337129,806272128,
    810205128,814170127,818165126,822160126,826185125,830243124,834333123,838423123,842544122,
    846700121,850889120,855078120,859300119,863558118,867852117,872146117,876474116,880841115,
    885245114,889687113,894127113,898607112,903127111,907687110,912286109,916928108,921570108,
    926254107,930979106,935750105,940565104,945426103,950332102,955239102,960194101,965197100,
    970247099,975349098,980503097,985709096,990966095,996280094,1001649093,1007075092,1012559091,
    1018101090,1023705089,1029371088,1035101087,1040894086,1046755085,1052684084,1058682083,1064749082,
    1070892081,1077186079,1083559078,1090010077,1096546076,1103167075,1109875074,1116762072,1123745071,
    1130825070,1138108068,1145494067,1152992066,1160718064,1168563063,1176655061,1184881060,1193382058,
    1202028057,1210976055,1220088054,1229540052,1239359050,1249570048,1260215046,1271328044,1282952042,
    1295133040,1307936038,1321795035,1336461033,1352525030,1370297027,1390997023,1415786019,1451033013]⟩

theorem bound4 : Reject 48336 61518 1530000 := by
  apply accept_sound (w := data4)
  decide +kernel

def data5 : Witness := Compact.pack 61518 72747 1037272 1587027 1096315 1046840
  ⟨1512192,1592,1592,1593,[
    0,4604,13835,27717,46273,69528,97504,130226,167719,
    210006,257111,309060], [
    40103012,80203012,120301012,160394012,200484012,240572012,280656012,320737012,360815012,
    400889012,440960012,481029012,521093012,561154012,601213012,641268012,681320012,721369011,
    765186010,813524009,867387008,928151007,997785006,1095792004]⟩
  ⟨1060248,1101,1101,1102,[
    0,48,144,288,480,720,1009,1346,1731,
    2164,2646,3176,3754,4381,5056,5780,6552,7373,
    8242,9160,10126,11141,12204,13316,14476,15685,16943,
    18249,19604,21008,22461,23962,25512,27111,28759,30455,
    32200,33994,35837,37729,39670,41660,43699,45787,47924,
    50110,52345,54629,56962,59344,61776,64257,66787,69366,
    71995,74673,77400,80176,83002,85877,88802,91776,94799,
    97871,100993,104165,107386,110657,113977,117347,120766,124235,
    127754,131322,134940,138608,142325,146092,149909,153776,157693,
    161659,165675,169741,173856,178022,182238,186504,190820,195186,
    199602,204067,208583,213149,217765,222431,227147,231913,236729,
    241596,246513,251480,256498,261566,266684,271852,277071,282340,
    287660,293030,298451,303922,309443,315015,320638,326311,332035,
    337809,343634,349509,355435,361412,367440,373519,379648,385828,
    392058,398340,404673,411056,417490,423975,430511,437097,443735,
    450424,457164,463955,470797,477690], [
    3438140,6876140,10315140,13753140,17192140,20630140,24069140,27507140,30946140,
    34384140,37823140,41261140,44700140,48138140,51577140,55015140,58454140,61892140,
    65331140,68769140,72208140,75646140,79085140,82523140,85962140,89400140,92839140,
    96277140,99716140,103154140,106593140,110031140,113470140,116908140,120346140,123783140,
    127221140,130658140,134096140,137533140,140971140,144408140,147846140,151283140,154721140,
    158158140,161596140,165033140,168471140,171908140,175346140,178783140,182221140,185658140,
    189096140,192533140,195971140,199408140,202846140,206283140,209721140,213158140,216596140,
    220033140,223471140,226908140,230346140,233783140,237221140,240658140,244096140,247533140,
    250971140,254408140,257846140,261283140,264720140,268156140,271593140,275029140,278466140,
    281902140,285339140,288775140,292212140,295648140,299085140,302521140,305958140,309394140,
    312831140,316267140,319704140,323140140,326577140,330013140,333450140,336886140,340323140,
    343759140,347196140,350632140,354069140,357505140,360942140,364378140,367815140,371251140,
    374688140,378124140,381561140,384997140,388434140,391870140,395307140,398743140,402180140,
    405616140,409052140,412487140,415923140,419358140,422794140,426229140,429665140,433100140,
    436536140,439971140,443407140,446842140,450278140,453713140,457149140,460584140,464020140,
    467455140,470891140,474326140,477762140,481197140,484632140,488068140,491503140,494939140,
    498374140,501810140,505245140,508681139,512116139,515577138,519063137,522550137,526063136,
    529577136,533116135,536656135,540222134,543789134,547383133,550978133,554600132,558223132,
    561873131,565553130,569232130,572941129,576649129,580388128,584126128,587895127,591663127,
    595463126,599293125,603124125,606985124,610847124,614740123,618634123,622560122,626520121,
    630479121,634473120,638466120,642494119,646556118,650619118,654716117,658851116,662984116,
    667155115,671325115,675533114,679778113,684024113,688308112,692632111,696955111,701319110,
    705723109,710128109,714573108,719062107,723550107,728082106,732656105,737232105,741851104,
    746517103,751182103,755894102,760652101,765460100,770267100,775124099,780030098,784989097,
    789946097,794957096,800020095,805139094,810257094,815432093,820662092,825952091,831240091,
    836589090,841997089,847469088,853003087,858603086,864202086,869869085,875602084,881406083,
    887280082,893229081,899251080,905351079,911528078,917707078,923965077,930307076,936732075,
    943246074,949848073,956544072,963332071,970220070,977206069,984402067,991705066,999123065,
    1006654064,1014307063,1022081062,1029984061,1038152059,1046462058,1054915057,1063520056,1072440054,
    1081529053,1090969051,1100599050,1110420049,1120657047,1131341045,1142267044,1153702042,1165703040,
    1178320038,1191627036,1205694034,1220622032,1236512030,1254114027,1273826024,1296232021,1323598017,
    1361435012]⟩
  ⟨1037272,1004,1003,1004,[
    0,53,160,321,536,805,1127,1503,1933,
    2416,2953,3544,4188,4886,5637,6442,7300,8212,
    9177,10195,11267,12392,13570,14802,16087,17425,18816,
    20260,21757,23307,24910,26566,28275,30037,31852,33720,
    35641,37615,39641,41720,43852,46037,48274,50564,52907,
    55302,57750,60250,62803,65408,68066,70776,73539,76354,
    79221,82141,85113,88137,91214,94342,97523,100756,104041,
    107378,110767,114208,117701,121246,124843,128492,132193,135945,
    139750,143606,147514,151474,155486,159549,163664,167831,172049,
    176319,180640,185013,189437,193912,198439,203017,207647,212328,
    217061,221844,226679,231566,236503,241492,246531,251622,256764,
    261957,267201,272496,277842,283239,288687,294185,299734,305335,
    310986,316688,322440,328244,334098,340002,345958,351964,358021,
    364128,370286,376494,382752,389061,395420,401830,408290,414801,
    421361,427972,434634,441345,448107,454918,461780,468692,475654,
    482667,489729,496842,504004,511217], [
    3683140,7366140,11049140,14732140,18415140,22098140,25781140,29465140,33148140,
    36831140,40514140,44197140,47880140,51563140,55246140,58930140,62613140,66296140,
    69979140,73662140,77345140,81028140,84711140,88395140,92078140,95761140,99443140,
    103125140,106807140,110489140,114171140,117854140,121536140,125218140,128900140,132582140,
    136264140,139946140,143629140,147311140,150993140,154675140,158357140,162039140,165721140,
    169403140,173086140,176768140,180450140,184132140,187814140,191496140,195178140,198860140,
    202543140,206225140,209907140,213589140,217271140,220953140,224635140,228317140,232000140,
    235681140,239362140,243043140,246724140,250405140,254086140,257768140,261449140,265130140,
    268811140,272492140,276173140,279854140,283535140,287217140,290898140,294579140,298260140,
    301941140,305622140,309303140,312984140,316666140,320347140,324028140,327709140,331390140,
    335071140,338752140,342433140,346115140,349796140,353477140,357158140,360839140,364520140,
    368201140,371881140,375562140,379242140,382922140,386602140,390282140,393962140,397642140,
    401323140,405003140,408683140,412363140,416043140,419723140,423403140,427083140,430764140,
    434444140,438124140,441804140,445484140,449164140,452844140,456524140,460205140,463885140,
    467565140,471245140,474925140,478605140,482285140,485965140,489646140,493326140,497006140,
    500686140,504366140,508045140,511724140,515404140,519083140,522762140,526441140,530120140,
    533799139,537478139,541183138,544915137,548646137,552403136,556160136,559944135,563728135,
    567539134,571350134,575189133,579027133,582893132,586759132,590654131,594549131,598472130,
    602425129,606379129,610361128,614343128,618355127,622367127,626410126,630484125,634558125,
    638665124,642771124,646909123,651047123,655217122,659421121,663625121,667863120,672100120,
    676372119,680678118,684984118,689326117,693668117,698046116,702462115,706876115,711328114,
    715818113,720308113,724836112,729364112,733932111,738541110,743149110,747797109,752487108,
    757177108,761909107,766684106,771459106,776279105,781143104,786007104,790916103,795872102,
    800827102,805830101,810882100,815982099,821082099,826233098,831435097,836689096,841943096,
    847250095,852613094,857975094,863393093,868868092,874401091,879993090,885585090,891238089,
    896954088,902732087,908575086,914418086,920328085,926306084,932353083,938471082,944664081,
    950930080,957196080,963539079,969961078,976463077,983048076,989718075,996477074,1003324073,
    1010262072,1017295071,1024425070,1031655069,1038988068,1046429067,1053977066,1061637065,1069413064,
    1077308063,1085326062,1093603060,1102015059,1110570058,1119267057,1128115056,1137279054,1146610053,
    1156114052,1165986050,1176052049,1186534047,1197233046,1208401044,1219819043,1231773041,1244317039,
    1257512037,1271431035,1286162033,1301798031,1318464029,1336959026,1356915024,1380625020,1408236017,
    1446318012]⟩

theorem bound5 : Reject 61518 72747 1530000 := by
  apply accept_sound (w := data5)
  decide +kernel

def data6 : Witness := Compact.pack 72747 84953 1043706 1596871 1105068 1055183
  ⟨1507813,1601,1601,1602,[
    0,4619,13885,27827,46472,69849,97986,130912,168656,
    211246,258711,311082], [
    39855012,79708012,119557012,159403012,199246012,239086012,278923012,318757012,358587012,
    398414012,438238012,478059012,517877012,557692012,597503012,637311012,677116012,716918011,
    760488010,808578009,862192008,922708007,992094006,1089849004]⟩
  ⟨1061916,1110,1110,1111,[
    0,48,144,288,480,720,1008,1344,1729,
    2162,2643,3172,3750,4376,5050,5773,6544,7364,
    8232,9149,10114,11128,12190,13301,14461,15669,16926,
    18232,19586,20989,22441,23942,25492,27090,28737,30433,
    32178,33972,35815,37707,39648,41638,43677,45765,47903,
    50090,52326,54611,56945,59328,61761,64243,66774,69355,
    71985,74665,77394,80172,83000,85877,88804,91781,94807,
    97882,101007,104182,107407,110681,114005,117379,120802,124276,
    127799,131372,134995,138668,142391,146163,149986,153859,157782,
    161755,165778,169851,173974,178148,182372,186646,190970,195345,
    199770,204245,208771,213347,217973,222650,227377,232155,236982,
    241861,246790,251770,256800,261881,267013,272195,277428,282712,
    288047,293432,298868,304355,309892,315481,321121,326812,332554,
    338347,344191,350085,356031,362028,368076,374175,380325,386527,
    392779,399083,405438,411845,418303,424812,431373,437984,444648,
    451363,458130,464948,471818,478739], [
    3417140,6834140,10252140,13669140,17087140,20504140,23922140,27339140,30757140,
    34174140,37592140,41009140,44427140,47844140,51261140,54679140,58096140,61514140,
    64931140,68349140,71766140,75184140,78601140,82019140,85436140,88853140,92270140,
    95687140,99103140,102519140,105936140,109352140,112769140,116185140,119602140,123018140,
    126435140,129851140,133268140,136684140,140101140,143517140,146933140,150350140,153766140,
    157183140,160599140,164016140,167432140,170849140,174265140,177682140,181098140,184515140,
    187931140,191348140,194764140,198180140,201597140,205013140,208430140,211846140,215263140,
    218679140,222096140,225512140,228929140,232345140,235761140,239177140,242592140,246008140,
    249423140,252839140,256254140,259670140,263085140,266501140,269916140,273332140,276747140,
    280163140,283578140,286994140,290409140,293824140,297240140,300655140,304071140,307486140,
    310902140,314317140,317733140,321148140,324564140,327979140,331395140,334810140,338225140,
    341641140,345056140,348472140,351887140,355303140,358718140,362134140,365549140,368965140,
    372380140,375796140,379211140,382626140,386040140,389454140,392869140,396283140,399698140,
    403112140,406527140,409941140,413356140,416770140,420185140,423599140,427014140,430428140,
    433842140,437257140,440671140,444086140,447500140,450915140,454329140,457744140,461158140,
    464573140,467987140,471402140,474816140,478231140,481645140,485059140,488474140,491888140,
    495303140,498717140,502132139,505546139,508986138,512425138,515891137,519356137,522848136,
    526339136,529857135,533376135,536921134,540467134,544040133,547614133,551215132,554845131,
    558474131,562133130,565791130,569479129,573166129,576884128,580601128,584348127,588126126,
    591903126,595713125,599521125,603362124,607202124,611075123,614980122,618886122,622824121,
    626763121,630735120,634741119,638748119,642789118,646831118,650907117,655020116,659132116,
    663282115,667468114,671655114,675879113,680104113,684367112,688670111,692972111,697314110,
    701698109,706081109,710506108,714972107,719440107,723949106,728503105,733056105,737655104,
    742298103,746943103,751633102,756370101,761157100,765942100,770778099,775663098,780600097,
    785536097,790526096,795568095,800666094,805762094,810915093,816124092,821392091,826659091,
    831985090,837373089,842822088,848336087,853913086,859492086,865136085,870849084,876630083,
    882484082,888410081,894412080,900489079,906645078,912802078,919038077,925359076,931763075,
    938256074,944837073,951511072,958278071,965144070,972108069,979283067,986565066,993961065,
    1001471064,1009100063,1016855062,1024734061,1032883059,1041170058,1049604057,1058186056,1067087054,
    1076152053,1085573051,1095179050,1104982049,1115195047,1125857045,1136762044,1148176042,1160155040,
    1172750038,1186035036,1200081034,1214987032,1230855030,1248436027,1268127024,1290512021,1317857017,
    1355673012]⟩
  ⟨1043706,1004,1003,1004,[
    0,54,162,325,542,813,1138,1518,1952,
    2440,2982,3578,4228,4932,5690,6502,7368,8288,
    9262,10289,11370,12505,13693,14935,16231,17580,18983,
    20439,21949,23512,25129,26799,28522,30299,32129,34012,
    35948,37937,39980,42076,44225,46427,48682,50990,53351,
    55764,58231,60750,63322,65947,68624,71354,74137,76972,
    79860,82800,85793,88838,91936,95086,98289,101544,104851,
    108210,111622,115086,118602,122170,125790,129462,133186,136962,
    140790,144670,148602,152586,156622,160710,164849,169040,173283,
    177578,181924,186322,190771,195272,199824,204428,209083,213790,
    218548,223357,228218,233131,238094,243108,248173,253290,258458,
    263677,268947,274268,279640,285063,290537,296061,301636,307262,
    312939,318667,324445,330274,336154,342084,348065,354096,360178,
    366310,372493,378726,385009,391343,397727,404161,410646,417181,
    423766,430401,437086,443821,450606,457441,464326,471261,478246,
    485281,492366,499501,506686,513921], [
    3705140,7411140,11117140,14823140,18529140,22235140,25941140,29647140,33353140,
    37059140,40765140,44471140,48177140,51882140,55588140,59294140,63000140,66705140,
    70410140,74115140,77820140,81525140,85230140,88935140,92640140,96345140,100049140,
    103754140,107459140,111164140,114869140,118574140,122279140,125984140,129689140,133394140,
    137099140,140804140,144509140,148214140,151918140,155623140,159328140,163033140,166738140,
    170443140,174148140,177853140,181558140,185263140,188968140,192673140,196378140,200082140,
    203786140,207490140,211194140,214898140,218602140,222306140,226010140,229714140,233418140,
    237122140,240826140,244530140,248233140,251937140,255641140,259345140,263049140,266753140,
    270457140,274161140,277865140,281569140,285273140,288977140,292681140,296385140,300088140,
    303792140,307496140,311200140,314904140,318608140,322312140,326016140,329720140,333424140,
    337127140,340830140,344533140,348235140,351938140,355641140,359344140,363047140,366750140,
    370453140,374156140,377859140,381562140,385265140,388968140,392671140,396373140,400076140,
    403779140,407482140,411185140,414888140,418591140,422294140,425997140,429700140,433403140,
    437106140,440809140,444512140,448214140,451917140,455620140,459323140,463026140,466729140,
    470431140,474133140,477835140,481537140,485239140,488941140,492643140,496344140,500046140,
    503748140,507450140,511152140,514854140,518556140,522258140,525960140,529662140,533364140,
    537066139,540768139,544495138,548223138,551976137,555729137,559509136,563289136,567095135,
    570929134,574763134,578624133,582485133,586374132,590263132,594180131,598096131,602042130,
    605988130,609963129,613968128,617973128,622008127,626043127,630109126,634175126,638272125,
    642400124,646528124,650687123,654847123,659040122,663233122,667459121,671719120,675979120,
    680273119,684567119,688896118,693260117,697624117,702024116,706460115,710897115,715371114,
    719845114,724357113,728908112,733459112,738049111,742679110,747309110,751980109,756692108,
    761404108,766159107,770955106,775753106,780594105,785480104,790366104,795298103,800276102,
    805254102,810279101,815353100,820476099,825599099,830772098,835995097,841219097,846496096,
    851826095,857211094,862596094,868036093,873533092,879088091,884703090,890318090,895993089,
    901730088,907529087,913395086,919261086,925193085,931193084,937263083,943404082,949618081,
    955907080,962196080,968562079,975006078,981531077,988139076,994830075,1001610074,1008479073,
    1015440072,1022496071,1029649070,1036902069,1044257068,1051718067,1059288066,1066971065,1074769064,
    1082687063,1090726062,1099025060,1107460059,1116035058,1124755057,1133625056,1142812054,1152166053,
    1161693052,1171587050,1181676049,1192178047,1202900046,1214087044,1225528043,1237505041,1250071039,
    1263289037,1277231035,1291981033,1307640031,1324329029,1342847026,1362826024,1386559020,1414193017,
    1452289012]⟩

theorem bound6 : Reject 72747 84953 1530000 := by
  apply accept_sound (w := data6)
  decide +kernel

def data7 : Witness := Compact.pack 84953 98135 1050713 1607591 1114611 1064253
  ⟨1502886,1612,1612,1613,[
    0,4637,13943,27952,46696,70210,98526,131678,169701,
    212628,260494,313334], [
    39589012,79176012,118759012,158340012,197917012,237491012,277061012,316629012,356193012,
    395755012,435313012,474869012,514420012,553969012,593514012,633057012,672596012,712133011,
    755436010,803260009,856606008,916855007,985972006,1083459004]⟩
  ⟨1063584,1119,1119,1120,[
    0,47,142,286,478,718,1006,1342,1726,
    2158,2639,3168,3745,4371,5045,5767,6538,7357,
    8225,9141,10106,11119,12181,13291,14450,15658,16915,
    18220,19574,20977,22429,23929,25478,27076,28723,30419,
    32164,33958,35801,37693,39635,41626,43666,45755,47893,
    50081,52318,54604,56940,59325,61759,64243,66776,69359,
    71991,74673,77404,80185,83016,85896,88826,91806,94836,
    97915,101044,104223,107452,110731,114060,117439,120867,124346,
    127875,131454,135083,138762,142492,146271,150101,153981,157912,
    161893,165924,170006,174138,178321,182554,186838,191172,195557,
    199992,204477,209014,213601,218239,222928,227668,232459,237300,
    242192,247135,252129,257174,262270,267417,272614,277863,283163,
    288515,293918,299372,304877,310433,316041,321700,327411,333173,
    338986,344851,350767,356735,362755,368826,374949,381123,387349,
    393626,399956,406337,412770,419255,425792,432381,439021,445714,
    452459,459256,466105,473006,479959], [
    3394140,6788140,10183140,13577140,16972140,20366140,23761140,27155140,30549140,
    33944140,37338140,40733140,44127140,47522140,50916140,54310140,57705140,61099140,
    64494140,67888140,71283140,74677140,78071140,81466140,84860140,88255140,91649140,
    95044140,98438140,101832140,105227140,108621140,112016140,115410140,118804140,122198140,
    125591140,128985140,132378140,135772140,139165140,142559140,145952140,149346140,152739140,
    156132140,159526140,162919140,166313140,169706140,173100140,176493140,179886140,183280140,
    186673140,190067140,193460140,196854140,200247140,203640140,207034140,210427140,213821140,
    217214140,220608140,224001140,227394140,230788140,234181140,237575140,240968140,244362140,
    247755140,251148140,254542140,257935140,261329140,264722140,268115140,271508140,274901140,
    278293140,281685140,285078140,288470140,291863140,295255140,298648140,302040140,305432140,
    308825140,312217140,315610140,319002140,322395140,325787140,329179140,332572140,335964140,
    339357140,342749140,346142140,349534140,352926140,356319140,359711140,363104140,366496140,
    369889140,373281140,376673140,380066140,383458140,386851140,390243140,393636140,397028140,
    400420140,403813140,407205140,410598140,413990140,417382140,420773140,424165140,427556140,
    430947140,434339140,437730140,441122140,444513140,447905140,451296140,454687140,458079140,
    461470140,464862140,468253140,471645140,475036140,478427140,481819140,485210140,488602140,
    491993140,495385140,498776139,502167139,505584138,509000138,512443137,515885137,519355136,
    522824136,526319135,529815135,533338134,536889133,540439133,544018132,547596132,551203131,
    554809131,558444130,562080130,565744129,569409129,573103128,576828127,580552127,584307126,
    588063126,591849125,595636125,599453124,603303123,607152123,611034122,614917122,618832121,
    622748121,626697120,630681119,634664119,638682118,642736117,646789117,650879116,654968116,
    659095115,663258114,667421114,671623113,675863112,680104112,684383111,688663111,692982110,
    697342109,701703109,706104108,710549107,714992107,719480106,724010105,728542105,733117104,
    737737103,742405102,747072102,751788101,756550100,761314100,766126099,770988098,775903097,
    780816097,785783096,790802095,795877094,800950094,806079093,811266092,816510091,821815090,
    827118090,832483089,837909088,843399087,848955086,854509086,860131085,865820084,871580083,
    877410082,883313081,889292080,895346079,901481078,907694077,913909077,920205076,926588075,
    933056074,939614073,946265072,953009071,959852070,966793069,973945067,981204066,988575065,
    996064064,1003670063,1011401062,1019257061,1027383059,1035647058,1044056057,1052617056,1061492054,
    1070537053,1079933051,1089518050,1099295049,1109485047,1120127045,1131006044,1142400042,1154353040,
    1166929038,1180187036,1194210034,1209093032,1224938030,1242496027,1262164024,1284526021,1311848017,
    1349642012]⟩
  ⟨1050713,1004,1003,1004,[
    0,54,163,327,546,820,1149,1532,1970,
    2463,3010,3612,4269,4980,5745,6565,7439,8368,
    9351,10388,11479,12624,13824,15078,16386,17747,19163,
    20632,22155,23732,25363,27048,28786,30578,32424,34323,
    36276,38282,40342,42455,44622,46842,49115,51442,53822,
    56255,58741,61280,63872,66517,69215,71966,74770,77627,
    80537,83500,86515,89583,92704,95877,99103,102382,105713,
    109097,112533,116021,119562,123155,126800,130498,134248,138050,
    141903,145809,149767,153777,157839,161952,166118,170336,174606,
    178927,183299,187724,192200,196728,201308,205939,210621,215355,
    220140,224977,229865,234804,239795,244837,249930,255074,260269,
    265515,270812,276160,281559,287009,292510,298062,303665,309319,
    315022,320777,326583,332439,338346,344303,350310,356368,362477,
    368636,374845,381104,387414,393774,400184,406644,413154,419715,
    426326,432987,439698,446458,453268,460128,467038,473998,481007,
    488066,495175,502334,509542,516800], [
    3731140,7462140,11193140,14924140,18654140,22384140,26115140,29845140,33575140,
    37306140,41036140,44766140,48497140,52227140,55957140,59688140,63418140,67148140,
    70879140,74609140,78339140,82069140,85800140,89530140,93260140,96991140,100721140,
    104451140,108182140,111912140,115642140,119373140,123103140,126833140,130564140,134294140,
    138024140,141755140,145485140,149214140,152944140,156673140,160402140,164131140,167861140,
    171590140,175319140,179049140,182778140,186507140,190237140,193966140,197695140,201425140,
    205154140,208883140,212613140,216342140,220071140,223801140,227530140,231259140,234989140,
    238718140,242447140,246176140,249906140,253635140,257364140,261094140,264823140,268552140,
    272282140,276011140,279740140,283469140,287197140,290925140,294654140,298382140,302110140,
    305839140,309567140,313295140,317024140,320752140,324480140,328208140,331937140,335665140,
    339393140,343122140,346850140,350578140,354307140,358035140,361763140,365492140,369220140,
    372948140,376677140,380405140,384133140,387862140,391590140,395318140,399047140,402775140,
    406503140,410231140,413959140,417686140,421413140,425141140,428868140,432595140,436323140,
    440050140,443777140,447505140,451232140,454959140,458687140,462414140,466141140,469869140,
    473596140,477323140,481051140,484778140,488505140,492232140,495960140,499687140,503414140,
    507142140,510869140,514596140,518324140,522051140,525778140,529506140,533233140,536960140,
    540688139,544415139,548167138,551920138,555698137,559476137,563280136,567085136,570916135,
    574747135,578606134,582464134,586350133,590237133,594150132,598092131,602035131,606006130,
    609977130,613978129,617978129,622007128,626068127,630128127,634218126,638309126,642430125,
    646551125,650704124,654890123,659075123,663292122,667511122,671762121,676046120,680331120,
    684650119,688969119,693323118,697712117,702101117,706527116,710952116,715413115,719913114,
    724412114,728949113,733525112,738100112,742714111,747368110,752024110,756719109,761414109,
    766152108,770931107,775710107,780533106,785399105,790309104,795221104,800177103,805179102,
    810183102,815233101,820331100,825430100,830577099,835774098,841024097,846273097,851574096,
    856928095,862338094,867747094,873211093,878734092,884313091,889892091,895532090,901231089,
    906992088,912818087,918708086,924598086,930556085,936580084,942674083,948841082,955079081,
    961317081,967631080,974020079,980488078,987037077,993670076,1000386075,1007189074,1014084073,
    1021069072,1028148071,1035326070,1042602069,1049981068,1057468067,1065062066,1072768065,1080592064,
    1088533063,1096597062,1104922060,1113380059,1121979058,1130725057,1139619056,1148829054,1158206053,
    1167759052,1177677050,1187789049,1198317047,1209062046,1220276044,1231743043,1243743041,1256332039,
    1269576037,1283540035,1298313033,1313999031,1330710029,1349250026,1369257024,1393012020,1420668017,
    1458794012]⟩

theorem bound7 : Reject 84953 98135 1530000 := by
  apply accept_sound (w := data7)
  decide +kernel

def data8 : Witness := Compact.pack 98135 112783 1058573 1619617 1125327 1074413
  ⟨1497736,1624,1624,1625,[
    0,4655,14004,28084,46934,70594,99101,132496,170819,
    214109,262407,315754], [
    39295012,78587012,117876012,157162012,196445012,235725012,275002012,314276012,353546012,
    392813012,432077012,471338012,510596012,549851012,589103012,628352012,667598012,706841011,
    749850010,797378009,850428008,910379007,979199006,1076385004]⟩
  ⟨1065551,1130,1130,1131,[
    0,47,142,285,476,715,1002,1337,1721,
    2153,2633,3161,3737,4362,5035,5756,6526,7344,
    8211,9126,10090,11102,12163,13273,14431,15638,16894,
    18198,19551,20953,22404,23904,25453,27051,28698,30394,
    32139,33933,35776,37668,39610,41601,43641,45730,47869,
    50057,52295,54582,56919,59305,61741,64226,66761,69345,
    71979,74663,77396,80179,83012,85895,88828,91811,94844,
    97926,101059,104242,107475,110758,114091,117475,120908,124392,
    127926,131511,135146,138832,142568,146354,150191,154079,158017,
    162006,166046,170136,174276,178468,182711,187004,191348,195743,
    200189,204685,209233,213832,218482,223183,227936,232740,237594,
    242500,247458,252467,257527,262639,267802,273016,278282,283600,
    288969,294390,299863,305387,310962,316590,322270,328001,333784,
    339619,345506,351444,357435,363478,369573,375720,381919,388171,
    394474,400830,407238,413699,420212,426778,433396,440066,446789,
    453565,460393,467274,474208,481194], [
    3369140,6738140,10108140,13477140,16846140,20216140,23585140,26955140,30324140,
    33693140,37063140,40432140,43802140,47171140,50540140,53910140,57279140,60649140,
    64018140,67387140,70757140,74126140,77496140,80865140,84234140,87603140,90972140,
    94341140,97709140,101077140,104446140,107814140,111182140,114551140,117919140,121288140,
    124656140,128024140,131393140,134761140,138130140,141498140,144866140,148235140,151603140,
    154972140,158340140,161708140,165077140,168445140,171814140,175182140,178550140,181919140,
    185287140,188656140,192024140,195392140,198761140,202129140,205497140,208866140,212234140,
    215603140,218971140,222339140,225708140,229076140,232445140,235813140,239181140,242549140,
    245916140,249284140,252651140,256018140,259386140,262753140,266121140,269488140,272855140,
    276223140,279590140,282958140,286325140,289692140,293060140,296427140,299794140,303162140,
    306529140,309897140,313264140,316631140,319999140,323366140,326734140,330101140,333468140,
    336836140,340203140,343571140,346938140,350305140,353673140,357040140,360408140,363775140,
    367142140,370510140,373877140,377245140,380612140,383979140,387346140,390713140,394079140,
    397446140,400812140,404179140,407545140,410911140,414278140,417644140,421011140,424377140,
    427743140,431110140,434476140,437843140,441209140,444575140,447942140,451308140,454675140,
    458041140,461407140,464774140,468140140,471507140,474873140,478239140,481606140,484972140,
    488338140,491705140,495071139,498438139,501829138,505220138,508638137,512082136,515527136,
    518997135,522467135,525965134,529462134,532988133,536513133,540066132,543620132,547201131,
    550783131,554393130,558003130,561643129,565312128,568982128,572681127,576380127,580110126,
    583839126,587599125,591392124,595184124,599009123,602833123,606690122,610548122,614438121,
    618363120,622286120,626244119,630203119,634196118,638225117,642253117,646317116,650382116,
    654483115,658622114,662760114,666936113,671152112,675366112,679621111,683915110,688209110,
    692545109,696921108,701297108,705716107,710177106,714639106,719144105,723694104,728245104,
    732840103,737483102,742125102,746814101,751552100,756289100,761077099,765914098,770802097,
    775691097,780631096,785626095,790674094,795722094,800827093,805987092,811207091,816485090,
    821763090,827103089,832504088,837968087,843499086,849094085,854691085,860354084,866087083,
    871893082,877770081,883724080,889753079,895860078,902050077,908238077,914510076,920866075,
    927309074,933843073,940467072,947187071,954003070,960919069,968045067,975278066,982626065,
    990087064,997668063,1005374062,1013205061,1021303059,1029543058,1037926057,1046461056,1055311054,
    1064328053,1073701051,1083258050,1093012049,1103177047,1113791045,1124647044,1136012042,1147943040,
    1160490038,1173723036,1187724034,1202577032,1218401030,1235928027,1255570024,1277906021,1305203017,
    1342972012]⟩
  ⟨1058573,1004,1003,1004,[
    0,55,166,332,554,831,1163,1551,1994,
    2492,3045,3654,4318,5037,5811,6640,7523,8461,
    9454,10502,11605,12762,13974,15240,16561,17936,19366,
    20850,22388,23981,25628,27329,29084,30893,32757,34674,
    36645,38670,40749,42882,45068,47308,49602,51949,54350,
    56805,59313,61875,64490,67158,69880,72655,75483,78364,
    81298,84285,87325,90418,93564,96763,100015,103319,106676,
    110086,113548,117063,120631,124251,127924,131649,135426,139256,
    143138,147073,151059,155097,159188,163331,167526,171773,176071,
    180422,184824,189278,193784,198341,202950,207611,212323,217087,
    221902,226768,231686,236655,241675,246747,251870,257045,262270,
    267546,272874,278252,283681,289161,294692,300274,305906,311589,
    317323,323107,328942,334827,340763,346750,352786,358873,365011,
    371198,377436,383724,390062,396451,402889,409377,415916,422504,
    429143,435830,442567,449355,456192,463078,470015,477000,484036,
    491120,498254,505438,512671,519954], [
    3758140,7517140,11275140,15034140,18793140,22551140,26310140,30068140,33827140,
    37586140,41344140,45103140,48861140,52620140,56379140,60137140,63895140,67652140,
    71410140,75168140,78925140,82683140,86440140,90198140,93956140,97713140,101471140,
    105228140,108986140,112744140,116501140,120259140,124016140,127774140,131532140,135289140,
    139047140,142804140,146562140,150320140,154077140,157835140,161592140,165350140,169108140,
    172865140,176623140,180380140,184138140,187896140,191653140,195410140,199166140,202923140,
    206680140,210436140,214193140,217950140,221706140,225463140,229219140,232976140,236733140,
    240489140,244246140,248002140,251759140,255516140,259272140,263029140,266785140,270542140,
    274299140,278055140,281812140,285568140,289325140,293082140,296838140,300595140,304351140,
    308108140,311865140,315621140,319378140,323134140,326890140,330646140,334401140,338157140,
    341912140,345668140,349424140,353179140,356935140,360690140,364446140,368202140,371957140,
    375713140,379468140,383224140,386980140,390735140,394491140,398246140,402002140,405758140,
    409513140,413269140,417024140,420780140,424536140,428291140,432047140,435803140,439558140,
    443314140,447069140,450825140,454581140,458336140,462091140,465845140,469600140,473355140,
    477109140,480864140,484618140,488373140,492128140,495882140,499637140,503391140,507146140,
    510901140,514655140,518410140,522164140,525919140,529674140,533428140,537183140,540937140,
    544692140,548447139,552201139,555981138,559760138,563566137,567372137,571204136,575063135,
    578921135,582807134,586693134,590606133,594520133,598461132,602403132,606373131,610342131,
    614341130,618368129,622396129,626454128,630511128,634599127,638687127,642804126,646953125,
    651101125,655282124,659463124,663675123,667921122,672166122,676445121,680724121,685035120,
    689382119,693728119,698110118,702492118,706908117,711361116,715813116,720303115,724830114,
    729356114,733921113,738485113,743088112,747731111,752372111,757055110,761777109,766500109,
    771265108,776071107,780878107,785727106,790621105,795515105,800452104,805436103,810419103,
    815450102,820528101,825653100,830779100,835953099,841179098,846456097,851731097,857060096,
    862441095,867878094,873315094,878806093,884356092,889962091,895570091,901237090,906963089,
    912753088,918606087,924458087,930376086,936359085,942411084,948533083,954725082,960991081,
    967256081,973597080,980015079,986510078,993087077,999745076,1006490075,1013322074,1020242073,
    1027255072,1034361071,1041566070,1048871069,1056277068,1063791067,1071412066,1079147065,1086998064,
    1094966063,1103059062,1111408060,1119895059,1128522058,1137292057,1146214056,1155451054,1164857053,
    1174436052,1184380050,1194521049,1205072047,1215846046,1227088044,1238578043,1250607041,1263222039,
    1276492037,1290486035,1305284033,1320995031,1337731029,1356301026,1376333024,1400113020,1427800017,
    1465949012]⟩

theorem bound8 : Reject 98135 112783 1530000 := by
  apply accept_sound (w := data8)
  decide +kernel

def data9 : Witness := Compact.pack 112783 129384 1067575 1633390 1137613 1086113
  ⟨1492084,1638,1638,1639,[
    0,4675,14070,28229,47197,71019,99740,133406,172064,
    215760,264541,318456], [
    38963012,77923012,116881012,155835012,194787012,233735012,272680012,311623012,350562012,
    389498012,428431012,467361012,506287012,545210012,584131012,623048012,661963012,700874011,
    743551010,790747009,843463008,903080007,971563006,1068413004]⟩
  ⟨1067814,1142,1142,1143,[
    0,47,142,285,476,715,1002,1337,1720,
    2151,2630,3157,3733,4357,5029,5750,6519,7336,
    8202,9116,10079,11090,12150,13259,14416,15622,16877,
    18181,19533,20934,22384,23883,25431,27028,28674,30369,
    32114,33908,35751,37643,39585,41576,43616,45706,47845,
    50034,52272,54560,56897,59284,61721,64208,66744,69330,
    71966,74652,77387,80173,83009,85895,88831,91817,94853,
    97939,101076,104263,107500,110788,114126,117515,120954,124444,
    127984,131575,135217,138909,142652,146445,150290,154186,158133,
    162130,166178,170277,174427,178629,182882,187186,191541,195948,
    200406,204915,209476,214088,218752,223467,228234,233052,237921,
    242843,247816,252841,257918,263047,268228,273460,278744,284081,
    289470,294911,300404,305949,311545,317194,322896,328650,334457,
    340316,346227,352190,358207,364276,370398,376572,382799,389079,
    395411,401797,408235,414726,421270,427867,434517,441220,447977,
    454787,461650,468566,475536,482559], [
    3341140,6682140,10024140,13365140,16706140,20048140,23389140,26730140,30071140,
    33412140,36752140,40093140,43433140,46773140,50114140,53454140,56794140,60135140,
    63475140,66816140,70156140,73496140,76837140,80177140,83517140,86858140,90198140,
    93538140,96879140,100219140,103559140,106900140,110240140,113580140,116921140,120261140,
    123601140,126942140,130282140,133623140,136963140,140303140,143644140,146984140,150324140,
    153665140,157005140,160345140,163686140,167026140,170366140,173707140,177047140,180387140,
    183727140,187066140,190405140,193745140,197084140,200424140,203763140,207102140,210442140,
    213781140,217120140,220460140,223799140,227138140,230478140,233817140,237156140,240496140,
    243835140,247174140,250514140,253853140,257192140,260532140,263871140,267211140,270550140,
    273889140,277229140,280568140,283907140,287247140,290586140,293925140,297265140,300604140,
    303943140,307283140,310622140,313961140,317301140,320640140,323979140,327318140,330657140,
    333996140,337334140,340672140,344011140,347349140,350687140,354026140,357364140,360702140,
    364041140,367379140,370717140,374056140,377394140,380732140,384071140,387409140,390747140,
    394086140,397424140,400763140,404101140,407439140,410778140,414116140,417454140,420793140,
    424131140,427469140,430808140,434146140,437484140,440823140,444161140,447499140,450838140,
    454176140,457514140,460853140,464191140,467530140,470868140,474206140,477544140,480882140,
    484219140,487557139,490894139,494257138,497621138,501010137,504399137,507815136,511230136,
    514672135,518115135,521584134,525053134,528550133,532046133,535571132,539095132,542648131,
    546230130,549811130,553422129,557034129,560674128,564314128,567985127,571655127,575356126,
    579089125,582821125,586585124,590350124,594146123,597942123,601771122,605632121,609494121,
    613389120,617284120,621214119,625178118,629142118,633143117,637142117,641177116,645250115,
    649322115,653431114,657541114,661688113,665874112,670061112,674286111,678551110,682817110,
    687123109,691472108,695819108,700209107,704643106,709076106,713552105,718074104,722595104,
    727162103,731776102,736389102,741049101,745759100,750517099,755275099,760084098,764943097,
    769802097,774715096,779680095,784701094,789776093,794851093,799984092,805174091,810423090,
    815674090,820984089,826356088,831793087,837293086,842860085,848428085,854063084,859767083,
    865544082,871392081,877315080,883317079,889396078,895557077,901716077,907958076,914286075,
    920700074,927203073,933800072,940490071,947277070,954166069,961262067,968467066,975786065,
    983219064,990771063,998448062,1006250061,1014319059,1022530058,1030884057,1039391056,1048212054,
    1057200053,1066364052,1075892050,1085614049,1095753047,1106338045,1117162044,1128501042,1140399040,
    1152917038,1166125036,1180093034,1194917032,1210712030,1228210027,1247823024,1270130021,1297398017,
    1335138012]⟩
  ⟨1067575,1004,1003,1004,[
    0,56,168,336,561,842,1179,1572,2021,
    2526,3086,3702,4374,5102,5885,6724,7618,8568,
    9573,10633,11749,12920,14146,15427,16763,18154,19600,
    21101,22657,24268,25933,27653,29428,31257,33141,35079,
    37072,39119,41220,43375,45584,47848,50166,52538,54964,
    57444,59977,62564,65205,67900,70648,73450,76305,79214,
    82176,85192,88261,91383,94558,97786,101067,104402,107790,
    111230,114723,118269,121868,125520,129224,132981,136790,140652,
    144566,148533,152552,156623,160747,164923,169151,173431,177762,
    182146,186582,191070,195610,200201,204844,209539,214285,219083,
    223932,228833,233785,238789,243844,248950,254107,259315,264574,
    269885,275246,280658,286121,291635,297200,302816,308482,314199,
    319966,325784,331652,337571,343540,349560,355630,361750,367920,
    374140,380410,386730,393099,399519,405989,412509,419079,425698,
    432367,439086,445854,452672,459539,466456,473422,480437,487501,
    494615,501778,508990,516251,523561], [
    3790140,7580140,11371140,15161140,18951140,22742140,26532140,30322140,34111140,
    37900140,41690140,45479140,49269140,53058140,56847140,60637140,64426140,68216140,
    72005140,75794140,79584140,83373140,87162140,90952140,94741140,98531140,102320140,
    106109140,109899140,113688140,117478140,121267140,125056140,128846140,132635140,136425140,
    140214140,144003140,147793140,151582140,155371140,159160140,162948140,166737140,170525140,
    174313140,178102140,181890140,185679140,189467140,193255140,197044140,200832140,204621140,
    208409140,212197140,215986140,219774140,223562140,227351140,231139140,234928140,238716140,
    242504140,246293140,250081140,253870140,257658140,261446140,265235140,269023140,272812140,
    276600140,280388140,284177140,287965140,291753140,295541140,299328140,303116140,306903140,
    310690140,314478140,318265140,322053140,325840140,329627140,333415140,337202140,340990140,
    344777140,348564140,352352140,356139140,359926140,363714140,367501140,371289140,375076140,
    378863140,382651140,386438140,390226140,394013140,397800140,401588140,405375140,409163140,
    412950140,416737140,420525140,424312140,428098140,431885140,435671140,439458140,443244140,
    447030140,450817140,454603140,458390140,462176140,465962140,469749140,473535140,477322140,
    481108140,484894140,488681140,492467140,496253140,500040140,503826140,507613140,511399140,
    515185140,518972140,522758140,526545140,530331140,534117140,537904140,541690140,545477140,
    549263140,553049139,556835139,560646138,564458138,568295137,572132137,575996136,579859136,
    583749135,587640135,591557134,595475134,599419133,603391132,607364132,611365131,615367131,
    619396130,623425130,627485129,631573128,635662128,639780127,643898127,648048126,652197126,
    656377125,660590124,664801124,669046123,673290123,677566122,681876121,686185121,690529120,
    694872120,699249119,703662118,708074118,712523117,716970117,721453116,725974115,730494115,
    735051114,739647113,744242113,748877112,753550111,758223111,762937110,767691109,772446109,
    777241108,782078107,786917107,791797106,796722105,801646105,806615104,811631103,816645103,
    821706102,826815101,831971100,837129100,842334099,847590098,852847098,858154097,863514096,
    868926095,874338095,879806094,885329093,890910092,896548091,902185091,907883090,913640089,
    919460088,925345087,931228087,937177086,943191085,949273084,955426083,961649082,967947081,
    974243081,980614080,987063079,993589078,1000197077,1006886076,1013660075,1020523074,1027474073,
    1034517072,1041656071,1048890070,1056226069,1063663068,1071206067,1078860066,1086624065,1094506064,
    1102505063,1110627062,1119010060,1127526059,1136184058,1144985057,1153936056,1163206054,1172641053,
    1182249052,1192226050,1202395049,1212980047,1223782046,1235053044,1246577043,1258634041,1271284039,
    1284582037,1298603035,1313436033,1329174031,1345946029,1364543026,1384601024,1408418020,1436129017,
    1474310012]⟩

theorem bound9 : Reject 112783 129384 1530000 := by
  apply accept_sound (w := data9)
  decide +kernel

def data10 : Witness := Compact.pack 129384 145497 1076409 1646906 1149690 1098704
  ⟨1483624,1651,1651,1652,[
    0,4705,14167,28437,47566,71607,100613,134637,173734,
    217957,267362,322005], [
    38642012,77282012,115919012,154553012,193184012,231812012,270437012,309059012,347677012,
    386293012,424906012,463516012,502123012,540727012,579328012,617926012,656520012,695112011,
    737469010,784342009,836735008,896027007,964185006,1060706004]⟩
  ⟨1068447,1154,1154,1155,[
    0,74,223,447,746,1120,1569,2093,2692,
    3366,4116,4941,5842,6819,7871,8999,10203,11483,
    12839,14272,15781,17366,19028,20766,22581,24473,26442,
    28488,30610,32810,35087,37441,39872,42381,44967,47631,
    50373,53192,56089,59064,62118,65250,68460,71748,75114,
    78559,82082,85684,89365,93125,96964,100882,104879,108955,
    113111,117346,121660,126054,130528,135082,139715,144429,149223,
    154096,159050,164084,169199,174394,179670,185027,190464,195982,
    201581,207262,213023,218866,224790,230795,236882,243050,249301,
    255633,262047,268543,275121,281782,288524,295349,302256,309246,
    316319,323474,330713,338034,345439,352926,360497,368151,375888,
    383709,391613,399602,407674,415830,424070,432394,440803,449295,
    457872,466533,475279,484110], [
    4142112,8284112,12426112,16568112,20710112,24852112,28994112,33137112,37279112,
    41421112,45563112,49705112,53847112,57989112,62131112,66272112,70413112,74554112,
    78695112,82836112,86977112,91118112,95260112,99401112,103542112,107683112,111824112,
    115965112,120106112,124248112,128389112,132530112,136671112,140812112,144953112,149094112,
    153235112,157377112,161518112,165659112,169800112,173941112,178082112,182222112,186363112,
    190503112,194643112,198783112,202923112,207063112,211203112,215343112,219484112,223624112,
    227764112,231904112,236044112,240184112,244324112,248465112,252605112,256745112,260885112,
    265025112,269165112,273305112,277445112,281586112,285726112,289866112,294006112,298146112,
    302285112,306424112,310564112,314703112,318842112,322981112,327120112,331259112,335398112,
    339537112,343677112,347816112,351955112,356094112,360233112,364372112,368511112,372651112,
    376790112,380929112,385068112,389207112,393346112,397485112,401624112,405764112,409903112,
    414042112,418181112,422319112,426457112,430595112,434734112,438872112,443010112,447148112,
    451286112,455424112,459562112,463701112,467839112,471977112,476115112,480253112,484391111,
    488529111,492707110,496886110,501105109,505324109,509584108,513844108,518146107,522448107,
    526794106,531139106,535528105,539962104,544396104,548875103,553354103,557880102,562407102,
    566980101,571553101,576174100,580844099,585514099,590235098,594957098,599729097,604501097,
    609325096,614203095,619081095,624013094,628945094,633934093,638979092,644024092,649127091,
    654230091,659392090,664615089,669839089,675124088,680472087,685820087,691233086,696713085,
    702192085,707740084,713358083,718975083,724663082,730424081,736185081,742021080,747934079,
    753927078,759919078,765991077,772146076,778386075,784626075,790953074,797370073,803880072,
    810389072,816992071,823692070,830492069,837395068,844404067,851415067,858533066,865763065,
    873109064,880575063,888164062,895880061,903727060,911712059,919835058,928104057,936523056,
    945097055,953833054,962736053,971814052,981070051,990513050,1000354048,1010406047,1020678046,
    1031179045,1042171043,1053427042,1064955041,1077074039,1089511038,1102635036,1116524034,1130830033,
    1146049031,1162297029,1179723027,1199268024,1220532022,1245015019,1275654015,1316525011]⟩
  ⟨1076409,1004,1003,1004,[
    0,89,267,534,890,1335,1869,2491,3202,
    4001,4888,5863,6926,8077,9316,10642,12056,13557,
    15145,16820,18582,20431,22367,24389,26498,28693,30974,
    33341,35794,38333,40958,43668,46464,49345,52311,55362,
    58498,61719,65025,68415,71890,75449,79092,82820,86632,
    90527,94506,98569,102715,106944,111257,115653,120132,124694,
    129339,134066,138876,143768,148743,153800,158939,164160,169463,
    174847,180313,185861,191490,197200,202991,208863,214816,220850,
    226965,233160,239436,245792,252228,258744,265340,272016,278772,
    285608,292523,299518,306591,313744,320976,328287,335677,343146,
    350693,358318,366022,373804,381665,389604,397621,405715,413886,
    422136,430463,438868,447350,455909,464545,473257,482047,490914,
    499857,508877,517973,527145], [
    4783112,9566112,14350112,19133112,23917112,28700112,33484112,38267112,43051112,
    47834112,52617112,57400112,62182112,66965112,71747112,76530112,81312112,86095112,
    90877112,95659112,100442112,105224112,110007112,114789112,119572112,124354112,129137112,
    133919112,138701112,143484112,148266112,153049112,157831112,162613112,167394112,172176112,
    176957112,181738112,186520112,191301112,196083112,200864112,205646112,210427112,215209112,
    219990112,224771112,229553112,234334112,239116112,243897112,248679112,253460112,258242112,
    263023112,267804112,272584112,277364112,282145112,286925112,291706112,296486112,301267112,
    306047112,310828112,315608112,320388112,325169112,329949112,334730112,339510112,344291112,
    349071112,353852112,358632112,363412112,368193112,372972112,377752112,382531112,387311112,
    392090112,396870112,401649112,406428112,411208112,415987112,420767112,425546112,430326112,
    435105112,439885112,444664112,449443112,454223112,459002112,463782112,468561112,473340112,
    478118112,482897112,487675112,492453112,497232112,502010112,506789112,511567112,516346112,
    521124112,525903112,530681112,535460112,540238112,545016112,549795112,554573112,559352112,
    564130111,568909111,573727110,578546110,583404109,588304108,593205108,598147107,603090107,
    608075106,613061106,618090105,623120105,628193104,633312103,638432103,643597102,648763102,
    653976101,659190101,664451100,669762099,675072099,680432098,685793098,691204097,696669096,
    702133096,707651095,713168095,718741094,724368093,729995093,735680092,741422091,747165091,
    752966090,758829089,764691089,770616088,776540088,782527087,788581086,794700085,800820085,
    807007084,813265083,819521083,825850082,832251081,838653081,845128080,851680079,858312078,
    864943078,871656077,878450076,885330075,892209075,899176074,906231073,913378072,920621071,
    927863071,935204070,942643069,950186068,957834067,965592066,973349066,981218065,989204064,
    997308063,1005537062,1013891061,1022378060,1030999059,1039762058,1048669057,1057726056,1066940055,
    1076314054,1085857053,1095571052,1105467051,1115548050,1125826049,1136516047,1147425046,1158566045,
    1169944044,1181838042,1194004041,1206460040,1219534038,1232945037,1247078035,1262020033,1277406032,
    1293757030,1311213028,1329929026,1350113024,1372987021,1399406018,1430677015,1472176011]⟩

theorem bound10 : Reject 129384 145497 1530000 := by
  apply accept_sound (w := data10)
  decide +kernel

def data11 : Witness := Compact.pack 145497 160633 1084796 1659738 1161163 1110874
  ⟨1474932,1664,1664,1665,[
    0,4736,14267,28650,47944,72209,101505,135893,175435,
    220192,270229,325610], [
    38343012,76683012,115021012,153356012,191688012,230018012,268344012,306667012,344988012,
    383305012,421619012,459931012,498239012,536544012,574847012,613146012,651442012,689736011,
    731792010,778364009,830456008,889444007,957297006,1053512004]⟩
  ⟨1068574,1166,1166,1167,[
    0,115,346,693,1156,1735,2431,3244,4174,
    5221,6385,7667,9066,10583,12218,13971,15843,17834,
    19943,22171,24519,26986,29573,32279,35105,38051,41118,
    44305,47613,51042,54592,58264,62057,65972,70009,74168,
    78449,82853,87379,92028,96800,101695,106714,111857,117124,
    122515,128030,133669,139433,145322,151336,157475,163740,170131,
    176647,183289,190058,196953,203975,211124,218400,225803,233334,
    240992,248778,256692,264735,272906,281206,289635,298193,306881,
    315698,324645,333722,342929,352266,361734,371333,381063,390925,
    400918,411042,421298,431686,442206,452859,463645,474564,485617], [
    5115090,10230090,15345090,20460090,25575090,30689090,35803090,40917090,46031090,
    51145090,56259090,61373090,66488090,71602090,76716090,81830090,86944090,92058090,
    97172090,102286090,107400090,112514090,117628090,122742090,127855090,132969090,138082090,
    143195090,148308090,153421090,158534090,163647090,168760090,173873090,178986090,184099090,
    189212090,194325090,199439090,204552090,209665090,214778090,219891090,225003090,230115090,
    235227090,240339090,245451090,250563090,255675090,260787090,265900090,271012090,276124090,
    281236090,286348090,291460090,296572090,301684090,306796090,311908090,317020090,322131090,
    327242090,332354090,337465090,342576090,347687090,352798090,357909090,363020090,368131090,
    373242090,378353090,383464090,388575090,393686090,398798090,403909090,409020090,414131090,
    419241090,424351090,429461090,434571090,439681090,444791090,449901090,455011090,460122090,
    465232090,470342090,475452090,480562089,485672089,490844088,496016088,501251087,506486087,
    511786086,517086086,522453085,527820085,533255084,538689084,544193083,549768082,555343082,
    560991081,566639081,572362080,578085080,583885079,589685079,595563078,601523077,607482077,
    613524076,619566076,625693075,631907074,638121074,644424073,650727073,657122072,663612071,
    670102071,676689070,683377069,690064069,696854068,703750067,710646067,717651066,724768065,
    731885065,739118064,746471063,753947062,761423062,769026061,776762060,784632059,792502059,
    800513058,808669057,816975056,825437055,833899055,842522054,851312053,860276052,869420051,
    878751050,888279049,898008048,907948047,918108046,928498045,939128044,950009043,961152042,
    972570041,984276040,996285039,1008612038,1021627036,1035017035,1048798034,1063438032,1078547031,
    1094689029,1111401028,1129378026,1148823024,1169990022,1193205020,1220342017,1252960014,1297507010]⟩
  ⟨1084796,1004,1003,1004,[
    0,140,420,840,1399,2097,2934,3910,5024,
    6276,7666,9194,10859,12661,14599,16674,18885,21232,
    23715,26333,29086,31974,34997,38154,41445,44869,48427,
    52118,55942,59899,63988,68209,72562,77047,81663,86410,
    91288,96297,101436,106705,112104,117632,123290,129077,134993,
    141037,147209,153509,159937,166493,173176,179986,186923,193986,
    201175,208490,215931,223497,231189,239006,246947,255013,263203,
    271517,279955,288516,297200,306008,314938,323991,333166,342463,
    351882,361422,371084,380867,390770,400794,410938,421202,431586,
    442090,452713,463455,474316,485296,496394,507610,518944,530397], [
    6009090,12019090,18028090,24037090,30046090,36055090,42064090,48073090,54082090,
    60091090,66100090,72109090,78118090,84127090,90136090,96145090,102153090,108161090,
    114168090,120176090,126184090,132192090,138200090,144208090,150216090,156224090,162232090,
    168240090,174248090,180256090,186263090,192270090,198277090,204284090,210291090,216298090,
    222304090,228311090,234318090,240325090,246332090,252339090,258346090,264353090,270359090,
    276365090,282371090,288377090,294383090,300389090,306395090,312401090,318407090,324413090,
    330418090,336424090,342430090,348435090,354440090,360445090,366450090,372455090,378460090,
    384465090,390470090,396475090,402480090,408485090,414490090,420495090,426500090,432504090,
    438507090,444511090,450515090,456519090,462523090,468527090,474531090,480535090,486539090,
    492543090,498547090,504551090,510555090,516558090,522561090,528564090,534567090,540570090,
    546572090,552575090,558578090,564581090,570584089,576587089,582652088,588717088,594845087,
    600973087,607166086,613359086,619618085,625877085,632204084,638601083,644998083,651466082,
    657933082,664474081,671015081,677631080,684324079,691016079,697787078,704639077,711491077,
    718425076,725359076,732378075,739484074,746590074,753786073,761074072,768362072,775744071,
    783222070,790701070,798280069,805962068,813644068,821432067,829329066,837226066,845235065,
    853360064,861605063,869850063,878218062,886713061,895339060,903965060,912727059,921629058,
    930675057,939873056,949071056,958424055,967939054,977621053,987476052,997511051,1007734050,
    1018151049,1028568049,1039188048,1050019047,1061070046,1072351045,1083872044,1095643043,1107952041,
    1120547040,1133446039,1146663038,1160215037,1174493035,1189164034,1204252033,1220251031,1236750030,
    1254351028,1272562027,1292134025,1313293023,1336326021,1361606019,1391243016,1427092013,1476971009]⟩

theorem bound11 : Reject 145497 160633 1530000 := by
  apply accept_sound (w := data11)
  decide +kernel

def data12 : Witness := Compact.pack 160633 182605 1097124 1678600 1178054 1125681
  ⟨1471784,1683,1683,1684,[
    0,4749,14312,28753,48138,72532,102003,136618,176448,
    221561,272028,327921], [
    37912012,75822012,113728012,151632012,189532012,227430012,265324012,303216012,341105012,
    378992012,416875012,454756012,492634012,530508012,568380012,606249012,644116012,681979011,
    723604010,769741009,821396008,879945007,947359006,1043129004]⟩
  ⟨1073532,1183,1183,1184,[
    0,74,222,445,742,1114,1561,2083,2680,
    3352,4099,4922,5820,6794,7843,8968,10169,11446,
    12799,14229,15735,17317,18976,20712,22525,24414,26380,
    28424,30545,32743,35018,37371,39802,42311,44898,47562,
    50305,53126,56025,59002,62058,65193,68406,71699,75070,
    78521,82050,85659,89348,93116,96964,100891,104899,108986,
    113154,117402,121730,126139,130628,135198,139848,144580,149393,
    154287,159262,164318,169456,174675,179977,185361,190826,196374,
    202003,207715,213509,219386,225346,231388,237514,243722,250014,
    256388,262847,269389,276014,282723,289516,296393,303354,310400,
    317530,324744,332043,339426,346895,354448,362087,369811,377619,
    385514,393493,401559,409710,417948,426272,434681,443177,451759,
    460428,469183,478026,486955], [
    4064112,8128112,12192112,16256112,20320112,24384112,28448112,32512112,36575112,
    40638112,44701112,48764112,52827112,56890112,60953112,65016112,69079112,73142112,
    77205112,81268112,85331112,89394112,93457112,97520112,101583112,105646112,109709112,
    113772112,117835112,121898112,125961112,130024112,134087112,138150112,142213112,146276112,
    150339112,154402112,158464112,162526112,166588112,170650112,174712112,178774112,182836112,
    186898112,190960112,195022112,199084112,203146112,207208112,211270112,215332112,219394112,
    223456112,227518112,231580112,235642112,239704112,243766112,247828112,251890112,255952112,
    260014112,264076112,268138112,272200112,276262112,280323112,284384112,288445112,292506112,
    296567112,300628112,304689112,308750112,312811112,316872112,320933112,324994112,329055112,
    333116112,337177112,341238112,345299112,349360112,353421112,357482112,361543112,365604112,
    369665112,373726112,377787112,381848112,385909112,389970112,394031112,398092112,402153112,
    406213112,410273112,414333112,418393112,422453112,426513112,430573112,434633112,438693112,
    442753112,446813112,450873112,454933112,458993112,463053112,467113112,471173111,475233111,
    479333110,483433110,487574109,491715109,495897108,500079108,504303107,508527107,512794106,
    517061106,521372105,525683105,530038104,534393104,538794103,543195103,547642102,552137101,
    556632101,561175100,565718100,570310099,574902099,579544098,584186098,588879097,593625096,
    598371096,603170095,607969095,612822094,617731093,622640093,627606092,632572092,637596091,
    642679090,647762090,652906089,658112088,663318088,668587087,673856087,679190086,684591085,
    689991085,695459084,700997083,706535083,712144082,717826081,723583080,729340080,735174079,
    741086078,746998078,752991077,759067076,765228075,771388075,777636074,783973073,790402072,
    796926071,803450071,810071070,816792069,823616068,830545067,837583066,844621066,851772065,
    859038064,866424063,873933062,881569061,889337060,897240059,905283058,913472057,921811056,
    930305055,938960054,947783053,956779052,965955051,975318050,985079048,995051047,1005243046,
    1015664045,1026575043,1037748042,1049196041,1061234039,1073590038,1086633036,1100442034,1114667033,
    1129802031,1145969029,1163314027,1182779024,1203962022,1228364019,1258923015,1299715011]⟩
  ⟨1097124,1004,1003,1004,[
    0,91,274,549,915,1373,1922,2562,3293,
    4114,5026,6028,7120,8302,9574,10936,12387,13928,
    15558,17277,19084,20980,22965,25038,27199,29448,31785,
    34210,36722,39322,42009,44783,47643,50590,53624,56744,
    59950,63243,66622,70086,73636,77271,80992,84797,88688,
    92664,96724,100869,105098,109411,113808,118289,122854,127503,
    132235,137050,141948,146929,151993,157140,162369,167680,173074,
    178550,184108,189747,195468,201271,207154,213119,219165,225292,
    231499,237787,244156,250604,257133,263742,270431,277199,284047,
    290974,297980,305065,312229,319472,326793,334193,341672,349229,
    356863,364576,372367,380235,388181,396204,404304,412481,420735,
    429066,437474,445957,454518,463155,471867,480656,489521,498461,
    507476,516567,525733,534974], [
    4873112,9747112,14621112,19495112,24369112,29243112,34117112,38991112,43864112,
    48738112,53612112,58486112,63360112,68234112,73108112,77982112,82855112,87728112,
    92601112,97474112,102347112,107220112,112093112,116966112,121838112,126711112,131584112,
    136457112,141330112,146203112,151076112,155949112,160822112,165694112,170567112,175440112,
    180313112,185186112,190058112,194930112,199802112,204673112,209545112,214417112,219289112,
    224161112,229033112,233905112,238777112,243648112,248520112,253392112,258264112,263136112,
    268008112,272880112,277752112,282624112,287495112,292366112,297237112,302108112,306979112,
    311850112,316721112,321592112,326462112,331333112,336204112,341075112,345946112,350817112,
    355688112,360559112,365429112,370300112,375171112,380042112,384913112,389784112,394654112,
    399524112,404393112,409263112,414133112,419003112,423873112,428743112,433613112,438483112,
    443353112,448222112,453092112,457962112,462832112,467702112,472572112,477442112,482312112,
    487181112,492051112,496920112,501789112,506658112,511527112,516396112,521265112,526133112,
    531002112,535871112,540740112,545609112,550478112,555347112,560216112,565085112,569953112,
    574822112,579691111,584560111,589469110,594378110,599327109,604318108,609308108,614341107,
    619374107,624450106,629526106,634646105,639765105,644929104,650138103,655348103,660604102,
    665860102,671163101,676514100,681865100,687265099,692665099,698115098,703617097,709119097,
    714673096,720227096,725834095,731496094,737158094,742874093,748648092,754422092,760254091,
    766146090,772037090,777989089,784003088,790016088,796094087,802236086,808378086,814587085,
    820864084,827141084,833487083,839903082,846320082,852810081,859375080,866017079,872659079,
    879379078,886180077,893064076,899946076,906914075,913970074,921115073,928352072,935589072,
    942920071,950349070,957876069,965507068,973244067,980981067,988827066,996785065,1004859064,
    1013052063,1021367062,1029811061,1038386060,1047097059,1055948058,1064944057,1074090056,1083391055,
    1092854054,1102482053,1112285052,1122268051,1132438050,1142803049,1153581047,1164579046,1175807045,
    1187272044,1199252042,1211506041,1224048040,1237210038,1250707037,1264928035,1279959033,1295428032,
    1311868030,1329409028,1348213026,1368482024,1391445021,1417948018,1449308015,1494595010]⟩

theorem bound12 : Reject 160633 182605 1530000 := by
  apply accept_sound (w := data12)
  decide +kernel

def data13 : Witness := Compact.pack 182605 205553 1110196 1698600 1195994 1144079
  ⟨1460929,1703,1703,1704,[
    0,4789,14441,29030,48631,73320,103175,138275,178700,
    224531,275850,332742], [
    37464012,74926012,112386012,149842012,187296012,224747012,262195012,299641012,337084012,
    374524012,411960012,449394012,486826012,524254012,561680012,599103012,636523012,673940011,
    715116010,760803009,812003008,870097007,937052006,1032359004]⟩
  ⟨1074670,1200,1200,1201,[
    0,114,344,689,1150,1727,2420,3229,4155,
    5198,6358,7635,9030,10543,12174,13923,15790,17776,
    19881,22105,24449,26913,29497,32201,35025,37970,41036,
    44223,47532,50962,54514,58188,61985,65904,69946,74112,
    78401,82813,87349,92009,96794,101703,106737,111897,117182,
    122593,128129,133792,139581,145497,151540,157710,164007,170433,
    176986,183667,190477,197415,204482,211679,219005,226461,234048,
    241764,249611,257589,265698,273938,282310,290813,299449,308218,
    317119,326153,335320,344620,354054,363622,373324,383161,393134,
    403241,413483,423861,434375,445025,455812,466735,477795,488994], [
    4997090,9995090,14993090,19991090,24988090,29985090,34982090,39979090,44976090,
    49972090,54969090,59966090,64963090,69960090,74957090,79954090,84951090,89948090,
    94944090,99941090,104938090,109935090,114932090,119929090,124925090,129921090,134917090,
    139912090,144908090,149904090,154900090,159896090,164892090,169888090,174884090,179880090,
    184875090,189871090,194867090,199863090,204859090,209855090,214851090,219847090,224842090,
    229837090,234832090,239827090,244822090,249817090,254812090,259807090,264802090,269797090,
    274791090,279786090,284781090,289776090,294771090,299766090,304761090,309756090,314751090,
    319745090,324739090,329733090,334727090,339721090,344715090,349709090,354703090,359697090,
    364690090,369684090,374678090,379672090,384666090,389660090,394654090,399648090,404642090,
    409635090,414629090,419623090,424616090,429609090,434602090,439595090,444588090,449581090,
    454573090,459566090,464559089,469552089,474607088,479662088,484780087,489898087,495081086,
    500263086,505513085,510762085,516079084,521396084,526783083,532170083,537628082,543086082,
    548616081,554147081,559753080,565435079,571117079,576878078,582639078,588480077,594321077,
    600244076,606253075,612262075,618358074,624454074,630639073,636916072,643193072,649565071,
    655936071,662405070,668974069,675543069,682215068,688992067,695769067,702655066,709654065,
    716651065,723765064,730999063,738356062,745713062,753197061,760812060,768563059,776314059,
    784204058,792241057,800428056,808770055,817112055,825615054,834286053,843130052,852154051,
    861364050,870770049,880379048,890199047,900239046,910509045,921019044,931779043,942802042,
    954097041,965683040,977571039,989777038,1002671036,1015937035,1029597034,1044116032,1059104031,
    1075122029,1091713028,1109569026,1128893024,1149938022,1173031020,1200046017,1232543014,1276961010]⟩
  ⟨1110196,1004,1003,1004,[
    0,145,435,869,1448,2171,3037,4046,5198,
    6492,7928,9506,11225,13085,15085,17225,19505,21925,
    24484,27181,30017,32990,36101,39349,42734,46256,49914,
    53707,57636,61700,65899,70232,74699,79300,84034,88901,
    93901,99033,104297,109692,115219,120876,126664,132582,138630,
    144807,151114,157549,164113,170805,177625,184572,191647,198848,
    206176,213630,221210,228915,236745,244700,252780,260984,269312,
    277763,286338,295035,303855,312797,321861,331047,340354,349782,
    359331,369000,378789,388698,398726,408873,419139,429523,440025,
    450645,461383,472238,483210,494299,505504,516825,528261,539813], [
    6148090,12296090,18445090,24593090,30742090,36890090,43038090,49187090,55335090,
    61484090,67632090,73780090,79927090,86074090,92222090,98369090,104517090,110664090,
    116811090,122959090,129106090,135254090,141401090,147548090,153694090,159840090,165987090,
    172133090,178280090,184426090,190572090,196719090,202865090,209012090,215158090,221305090,
    227451090,233596090,239742090,245887090,252033090,258178090,264323090,270469090,276614090,
    282760090,288905090,295051090,301196090,307341090,313486090,319630090,325775090,331919090,
    338063090,344208090,350352090,356497090,362641090,368786090,374930090,381074090,387219090,
    393363090,399507090,405650090,411793090,417937090,424080090,430224090,436367090,442511090,
    448654090,454797090,460941090,467084090,473227090,479369090,485511090,491654090,497796090,
    503939090,510081090,516224090,522366090,528508090,534651090,540793090,546936090,553078090,
    559219090,565361090,571502090,577644090,583785090,589927089,596068089,602271088,608475088,
    614741087,621008087,627339086,633670086,640068085,646533084,652999084,659534083,666070083,
    672676082,679282082,685962081,692715080,699469080,706299079,713207078,720116078,727105077,
    734095077,741166076,748323075,755479075,762722074,770056073,777388073,784814072,792333071,
    799852071,807469070,815185069,822902069,830720068,838645067,846569067,854602066,862749065,
    871010064,879272064,887652063,896155062,904787061,913417061,922180060,931077059,940116058,
    949299057,958481057,967815056,977303055,986954054,996770053,1006760052,1016931051,1027101051,
    1037459050,1048010049,1058766048,1069731047,1080916046,1092332045,1103986044,1115892043,1128334041,
    1141064040,1154098039,1167448038,1181135037,1195172036,1209978034,1225198033,1241329031,1257962030,
    1275695028,1294040027,1313743025,1335032023,1358198021,1383607019,1413377016,1449354013,1499366009]⟩

theorem bound13 : Reject 182605 205553 1530000 := by
  apply accept_sound (w := data13)
  decide +kernel

def data14 : Witness := Compact.pack 205553 230454 1124613 1720658 1215815 1164425
  ⟨1449860,1725,1725,1726,[
    0,4830,14574,29317,49144,74143,104402,140012,181065,
    227654,279874,337823], [
    36983012,73964012,110943012,147919012,184891012,221861012,258829012,295794012,332756012,
    369715012,406672012,443626012,480577012,517526012,554471012,591414012,628354011,665292011,
    705985010,751185009,801897008,859499007,925959006,1020766004]⟩
  ⟨1076095,1220,1220,1221,[
    0,165,496,993,1657,2488,3487,4654,5990,
    7495,9169,11013,13028,15214,17571,20100,22801,25675,
    28722,31943,35338,38908,42653,46574,50671,54944,59395,
    64023,68829,73814,78978,84321,89845,95549,101434,107501,
    113749,120179,126793,133590,140571,147737,155087,162623,170345,
    178253,186348,194631,203102,211761,220610,229648,238876,248295,
    257905,267706,277700,287886,298265,308839,319606,330568,341726,
    353079,364629,376377,388321,400463,412805,425345,438084,451025,
    464165,477507,491051], [
    5920075,11841075,17761075,23681075,29600075,35520075,41439075,47359075,53278075,
    59198075,65117075,71037075,76956075,82876075,88796075,94715075,100634075,106553075,
    112472075,118390075,124309075,130227075,136146075,142064075,147983075,153901075,159820075,
    165738075,171657075,177576075,183494075,189412075,195329075,201247075,207164075,213082075,
    218999075,224917075,230834075,236752075,242669075,248587075,254504075,260422075,266340075,
    272257075,278174075,284090075,290007075,295923075,301840075,307756075,313673075,319589075,
    325506075,331422075,337339075,343255075,349172075,355088075,361004075,366920075,372835075,
    378751075,384666075,390582075,396497075,402413075,408328075,414244075,420159075,426075075,
    431990075,437905075,443820075,449734075,455649075,461563074,467478074,473482073,479486073,
    485581072,491677072,497867071,504058071,510345070,516633070,523019069,529406069,535896068,
    542491067,549087067,555791066,562496066,569312065,576129065,583060064,590112063,597163063,
    604338062,611512062,618814061,626115061,633548060,641117059,648684059,656393058,664246057,
    672100057,680103056,688263055,696421055,704742054,713229053,721717053,730377052,739218051,
    748245050,757273050,766496049,775920048,785557047,795192047,805049046,815134045,825460044,
    836035043,846874042,857987041,869390040,881094039,893117038,905474037,918185036,931269035,
    944745034,958640033,972975032,987782031,1003620029,1020031028,1037050027,1055433025,1074576024,
    1095445022,1118362020,1143763018,1174039015,1208728013,1257487009]⟩
  ⟨1124613,1004,1003,1004,[
    0,213,640,1279,2130,3192,4464,5945,7635,
    9533,11638,13949,16466,19188,22114,25243,28575,32109,
    35844,39780,43916,48251,52785,57516,62444,67568,72888,
    78403,84112,90015,96110,102398,108877,115546,122406,129455,
    136692,144118,151731,159530,167516,175687,184042,192582,201305,
    210210,219298,228567,238016,247646,257455,267442,277608,287952,
    298472,309169,320041,331088,342310,353705,365273,377014,388927,
    401010,413265,425690,438283,451046,463977,477075,490340,503772,
    517369,531132,545059], [
    7487075,14974075,22461075,29948075,37435075,44922075,52408075,59895075,67381075,
    74867075,82353075,89839075,97325075,104811075,112298075,119783075,127268075,134753075,
    142238075,149723075,157208075,164694075,172179075,179664075,187148075,194632075,202116075,
    209600075,217085075,224569075,232053075,239537075,247021075,254504075,261987075,269471075,
    276954075,284437075,291920075,299403075,306886075,314369075,321852075,329334075,336816075,
    344298075,351780075,359262075,366744075,374227075,381709075,389190075,396671075,404152075,
    411633075,419114075,426595075,434077075,441558075,449039075,456519075,463999075,471479075,
    478959075,486440075,493920075,501400075,508880075,516360075,523839075,531318075,538798075,
    546277075,553756075,561235075,568714075,576193075,583671075,591150075,598628075,606106074,
    613584074,621151073,628718073,636377072,644037072,651790071,659640070,667490070,675440069,
    683390069,691442068,699601067,707759067,716026066,724293066,732672065,741166064,749660064,
    758275063,767012062,775748062,784611061,793606060,802600060,811730059,821000058,830271058,
    839686057,849251056,858816056,868536055,878417054,888465053,898514053,908735052,919136051,
    929725050,940313050,951096049,962081048,973279047,984695046,996341045,1007987045,1019872044,
    1032008043,1044406042,1057080041,1070041040,1083304039,1096885038,1110801037,1125070036,1139711035,
    1154748034,1170642032,1187005031,1203868030,1221264029,1239840027,1259072026,1279775024,1301300023,
    1324701021,1350351019,1378749017,1410578015,1449523012,1499828009]⟩

theorem bound14 : Reject 205553 230454 1530000 := by
  apply accept_sound (w := data14)
  decide +kernel

def data15 : Witness := Compact.pack 230454 258773 1141309 1746203 1238811 1187780
  ⟨1438246,1751,1751,1752,[
    0,4874,14717,29625,49696,75029,105726,141890,183627,
    231044,284250,343359], [
    36441012,72881012,109318012,145751012,182183012,218612012,255037012,291461012,327882012,
    364300012,400715012,437128012,473538012,509945012,546350012,582752012,619152011,655548011,
    695697010,740350009,790509008,847555007,913456006,1007696004]⟩
  ⟨1078016,1243,1243,1244,[
    0,226,680,1363,2275,3417,4790,6395,8232,
    10303,12608,15148,17924,20937,24188,27677,31406,35375,
    39585,44037,48732,53671,58854,64283,69958,75880,82050,
    88469,95138,102058,109230,116654,124332,132264,140452,148896,
    157597,166556,175774,185252,194991,204992,215256,225783,236575,
    247632,258956,270547,282407,294536,306936,319607,332550,345767,
    359258,373024,387066,401386,415984,430861,446018,461457,477178,
    493182], [
    6835064,13671064,20507064,27343064,34178064,41014064,47850064,54686064,61522064,
    68357064,75192064,82027064,88862064,95697064,102531064,109366064,116201064,123036064,
    129870064,136705064,143539064,150373064,157207064,164040064,170874064,177708064,184542064,
    191376064,198209064,205043064,211877064,218710064,225543064,232375064,239208064,246041064,
    252874064,259706064,266539064,273372064,280205064,287038064,293870064,300702064,307534064,
    314366064,321198064,328029064,334861064,341693064,348525064,355357064,362188064,369019064,
    375850064,382681064,389511064,396342064,403173064,410004064,416835064,423665064,430496064,
    437326064,444156064,450986063,457815063,464768062,471721062,478801061,485881061,493091060,
    500302060,507648059,514994059,522479058,529965058,537596057,545227057,553008056,560788056,
    568724055,576821054,584918054,593182053,601445053,609882052,618319052,626936051,635740050,
    644543050,653541049,662742048,671943048,681354047,690986046,700618046,710479045,720580044,
    730679044,741030043,751643042,762531041,773419041,784594040,796073039,807870038,820002037,
    832487036,845343035,858594034,871845034,885513033,899621032,914201031,929815029,945999028,
    962794027,980243026,998400025,1018147023,1038792022,1061489020,1086666018,1114912016,1147038014,
    1184232012,1238274008]⟩
  ⟨1141309,1004,1003,1004,[
    0,301,901,1799,2994,4484,6268,8345,10713,
    13371,16317,19550,23068,26870,30955,35322,39969,44894,
    50097,55576,61330,67357,73656,80226,87065,94173,101547,
    109187,117091,125258,133687,142377,151326,160533,169997,179716,
    189690,199917,210396,221125,232104,243331,254805,266525,278490,
    290698,303149,315842,328774,341945,355353,368998,382879,396994,
    411342,425922,440733,455774,471044,486541,502265,518214,534388,
    550786], [
    8919064,17839064,26759064,35677064,44596064,53515064,62433064,71352064,80271064,
    89188064,98106064,107024064,115941064,124859064,133777064,142695064,151611064,160528064,
    169445064,178361064,187278064,196195064,205110064,214026064,222942064,231857064,240773064,
    249689064,258603064,267518064,276433064,285348064,294262064,303177064,312091064,321004064,
    329918064,338832064,347745064,356659064,365573064,374485064,383398064,392311064,401223064,
    410136064,419049064,427961064,436872064,445784064,454696064,463607064,472519064,481430064,
    490340064,499251064,508162064,517072064,525983064,534894064,543803064,552713064,561623064,
    570533064,579442064,588352064,597261064,606169064,615078064,623987063,632895063,641927062,
    650958062,660115061,669404060,678693060,688116059,697540059,707104058,716813057,726520057,
    736378056,746236056,756248055,766422054,776596054,786936053,797450052,807964052,818656051,
    829536050,840416050,851489049,862766048,874253047,885740047,897446046,909382045,921558044,
    933732044,946158043,958846042,971807041,985057040,998307040,1011858039,1025728038,1039933037,
    1054489036,1069419035,1084742034,1100482033,1116662032,1133314031,1150465030,1168148029,1186402028,
    1205267027,1225492025,1246481024,1268296023,1291985021,1316749020,1343995018,1374301016,1408489014,
    1450906011,1507000008]⟩

theorem bound15 : Reject 230454 258773 1530000 := by
  apply accept_sound (w := data15)
  decide +kernel

def data16 : Witness := Compact.pack 258773 297835 1164872 1782255 1271344 1219077
  ⟨1428547,1787,1787,1788,[
    0,4913,14847,29910,50214,75872,107000,143718,186147,
    234409,288632,348947], [
    35703012,71404012,107102012,142798012,178492012,214183012,249871012,285557012,321240012,
    356921012,392599012,428274012,463947012,499617012,535286012,570951012,606614011,642274011,
    681679010,725583009,774988008,831273007,896406006,989868004]⟩
  ⟨1083790,1276,1276,1277,[
    0,225,677,1356,2264,3401,4769,6368,8199,
    10263,12561,15094,17863,20869,24113,27595,31317,35280,
    39485,43932,48623,53559,58740,64168,69843,75767,81940,
    88364,95040,101968,109150,116587,124279,132228,140435,148901,
    157626,166612,175860,185371,195146,205186,215492,226066,236908,
    248019,259401,271055,282981,295181,307656,320407,333435,346741,
    360327,374193,388341,402771,417485,432484,447769,463342,479203,
    495354], [
    6697064,13395064,20092064,26790064,33487064,40185064,46882064,53579064,60275064,
    66972064,73668064,80365064,87061064,93758064,100454064,107151064,113848064,120544064,
    127240064,133935064,140631064,147326064,154022064,160717064,167413064,174108064,180804064,
    187499064,194195064,200890064,207585064,214280064,220974064,227669064,234363064,241058064,
    247752064,254447064,261141064,267836064,274530064,281224064,287917064,294611064,301304064,
    307998064,314691064,321385064,328079064,334772064,341466064,348159064,354852064,361544064,
    368237064,374929064,381622064,388314064,395007064,401699064,408392064,415084064,421776064,
    428468064,435159064,441851063,448542063,455357062,462171062,469112061,476052061,483124060,
    490195060,497402059,504608059,511955058,519301058,526793057,534284057,541925056,549566056,
    557361055,565318054,573274054,581398053,589521053,597818052,606294051,614770051,623432050,
    632095050,640951049,650011048,659069048,668339047,677829046,687318046,697037045,706995044,
    716954044,727162043,737633042,748377041,759411040,770443040,781779039,793431038,805420037,
    817760036,830474035,843186035,856293034,869817033,883781032,898216031,913683029,929722028,
    946370027,963676026,981685025,1001286023,1021782022,1044333020,1069364018,1097463016,1129438014,
    1166484012,1220379008]⟩
  ⟨1164872,1004,1003,1004,[
    0,310,929,1855,3086,4621,6458,8595,11030,
    13762,16789,20110,23723,27626,31817,36295,41058,46105,
    51434,57043,62931,69096,75536,82250,89237,96495,104022,
    111817,119879,128205,136795,145647,154759,164130,173758,183642,
    193781,204173,214817,225710,236852,248242,259878,271758,283881,
    296246,308851,321696,334778,348097,361651,375439,389459,403710,
    418190,432899,447835,462997,478383,493992,509823,525875,542147,
    558638], [
    9098064,18196064,27294064,36391064,45488064,54586064,63683064,72780064,81877064,
    90973064,100070064,109166064,118262064,127358064,136454064,145550064,154645064,163740064,
    172835064,181930064,191026064,200120064,209214064,218308064,227402064,236497064,245591064,
    254684064,263777064,272870064,281964064,291057064,300150064,309242064,318334064,327427064,
    336519064,345611064,354703064,363794064,372886064,381977064,391068064,400159064,409250064,
    418340064,427431064,436521064,445611064,454701064,463791064,472881064,481970064,491059064,
    500148064,509237064,518327064,527415064,536503064,545591064,554679064,563768064,572856064,
    581943064,591030064,600117064,609205064,618292064,627379064,636465064,645551063,654638063,
    663847062,673182061,682517061,691983060,701449060,711049059,720789058,730529058,740413057,
    750448056,760482056,770671055,780859055,791208054,801724053,812240053,822928052,833796051,
    844850050,855904050,867153049,878603048,890053048,901713047,913593046,925703045,937812045,
    950160044,962758043,975618042,988753041,1001887041,1015308040,1029031039,1043072038,1057449037,
    1072177036,1087277035,1102770034,1118679033,1135032032,1151852031,1169172030,1187025029,1205447028,
    1224481027,1244875025,1266031024,1288012023,1311869021,1336800020,1364210018,1394683016,1429033014,
    1471611011,1527870008]⟩

theorem bound16 : Reject 258773 297835 1530000 := by
  apply accept_sound (w := data16)
  decide +kernel

def data17 : Witness := Compact.pack 297835 342267 1192450 1824449 1308270 1259938
  ⟨1408440,1829,1829,1830,[
    0,4992,15101,30455,51185,77426,109315,146994,190608,
    240305,296238,358563], [
    34876012,69750012,104622012,139491012,174358012,209222012,244084012,278943012,313800012,
    348654012,383507012,418356012,453203012,488048012,522890012,557730012,592567011,631143010,
    669715010,712778009,761333008,816762007,881030006,973611004]⟩
  ⟨1083989,1313,1313,1314,[
    0,457,1374,2754,4600,6915,9703,12966,16708,
    20931,25639,30836,36524,42707,49388,56570,64256,72450,
    81155,90375,100113,110372,121157,132469,144313,156693,169612,
    183073,197080,211637,226747,242414,258641,275433,292793,310725,
    329232,348318,367987,388243,409091,430533,452574,475218,498470], [
    9305045,18610045,27914045,37219045,46523045,55828045,65132045,74436045,83739045,
    93043045,102346045,111650045,120953045,130256045,139558045,148861045,158163045,167466045,
    176767045,186069045,195370045,204672045,213974045,223275045,232576045,241876045,251177045,
    260477045,269778045,279078045,288378045,297677045,306977045,316276045,325576045,334875045,
    344174045,353472045,362771045,372069045,381368045,390666045,399964045,409261045,418559045,
    427857045,437154044,446451044,455997043,465543043,475350042,485157042,495237041,505318041,
    515684040,526051040,536719039,547704038,558688038,570007037,581325037,592995036,605036035,
    617078035,629511034,641945034,654794033,668085032,681376032,695135031,709394030,724184029,
    738975029,754334028,770305027,786930026,804262025,822355024,840449024,859368023,879186022,
    901056020,924108019,948462018,974267017,1003511015,1034821014,1071207012,1114516010,1174661007]⟩
  ⟨1192450,1004,1003,1004,[
    0,654,1956,3900,6479,9688,13520,17970,23032,
    28700,34968,41830,49281,57315,65926,75109,84859,95170,
    106036,117453,129415,141916,154952,168517,182608,197218,212342,
    227976,244115,260753,277887,295511,313621,332212,351279,370819,
    390826,411295,432223,453605,475437,497715,520433,543589,567177], [
    13309045,26617045,39925045,53233045,66540045,79847045,93155045,106461045,119767045,
    133073045,146378045,159683045,172988045,186292045,199596045,212899045,226202045,239505045,
    252807045,266110045,279412045,292713045,306014045,319315045,332615045,345916045,359216045,
    372515045,385814045,399112045,412410045,425708045,439006045,452303045,465600045,478896045,
    492192045,505488045,518784045,532079045,545374045,558668045,571962045,585256045,598550045,
    611843045,625135045,638427045,651719045,665010045,678301044,691593044,705132043,718932042,
    732731042,746803041,760875041,775234040,789892039,804550039,819524038,834831037,850137037,
    865794036,881823035,898243034,914662034,931497033,948772032,966515031,984259031,1002500030,
    1021272029,1040613028,1060563027,1081168026,1102477025,1124549024,1147445023,1171238022,1196009021,
    1221851020,1248872019,1277198018,1308588016,1341798015,1379427013,1419773012,1471525009,1530000007]⟩

theorem bound17 : Reject 297835 342267 1530000 := by
  apply accept_sound (w := data17)
  decide +kernel

def data18 : Witness := Compact.pack 342267 401836 1230767 1883074 1361450 1314791
  ⟨1389097,1888,1888,1889,[
    0,5070,15358,31013,52190,79048,111751,150467,195370,
    246638,304454,369008], [
    33789012,67575012,101359012,135141012,168920012,202697012,236472012,270245012,304015012,
    337783012,371549012,405313012,439074012,472833012,506590012,540344012,574096011,611573010,
    649048010,691000009,738433008,792726007,855847006,947255004]⟩
  ⟨1088868,1366,1366,1367,[
    0,711,2141,4297,7185,10813,15187,20315,26204,
    32860,40292,48507,57512,67314,77922,89342,101583,114652,
    128557,143307,158909,175372,192702,210910,230003,249990,270879,
    292677,315396,339043,363626,389154,415638,443086,471507,500910], [
    11268036,22537036,33805036,45073036,56341036,67608036,78875036,90142036,101409036,
    112675036,123941036,135207036,146472036,157737036,169002036,180267036,191532036,202796036,
    214060036,225324036,236588036,247851036,259114036,270377036,281639036,292901036,304163036,
    315425036,326687036,337948036,349209036,360470036,371731036,382991036,394251036,405511036,
    416770035,428029035,439288035,450937034,462586034,474649033,486711033,499212032,512180031,
    525148031,538613030,552077030,566071029,580065029,594626028,609796027,624965027,640787026,
    657313025,673839025,691125024,709235023,727345023,746351022,766333021,787388020,809622019,
    833159018,858143017,884746016,913170015,943657014,979225012,1017966011,1064957009,1133127006]⟩
  ⟨1230767,1004,1003,1004,[
    0,1075,3210,6390,10600,15824,22047,29255,37434,
    46569,56647,67654,79576,92400,106112,120700,136151,152452,
    169591,187555,206333,225912,246281,267429,289344,312015,335430,
    359579,384451,410036,436323,463302,490963,519296,548291,577938], [
    17224036,34448036,51671036,68894036,86116036,103337036,120558036,137778036,154998036,
    172217036,189435036,206653036,223870036,241087036,258303036,275519036,292734036,309948036,
    327162036,344375036,361588036,378800036,396011036,413223036,430433036,447643036,464852036,
    482060036,499268036,516475036,533682036,550888036,568093036,585298036,602502036,619706036,
    636909036,654111036,671313036,688514036,705715036,722915035,740504034,758092034,776092033,
    794091033,812528032,831430031,850331031,869727030,889651029,910141028,930630028,951725027,
    973471026,995919025,1018366025,1041572024,1065600023,1090522022,1116419021,1143385020,1171527019,
    1200970018,1231858017,1264362016,1298683015,1337422013,1378878012,1427252010,1485611008,1530000006]⟩

theorem bound18 : Reject 342267 401836 1530000 := by
  apply accept_sound (w := data18)
  decide +kernel

def data19 : Witness := Compact.pack 401836 495586 1294347 1980351 1448687 1403589
  ⟨1366995,1985,1985,1986,[
    0,5165,15671,31700,53438,81079,114823,154878,201458,
    254783,315083,382595], [
    32125012,64249012,96371012,128491012,160609012,192724012,224837012,256948012,289057012,
    321164012,353269012,385372012,417473012,449572012,481669012,513764011,545857011,581651010,
    621900009,662146009,707849008,760388007,821732006,911316004]⟩
  ⟨1098987,1453,1453,1454,[
    0,1017,3066,6160,10313,15540,21855,29273,37808,
    47475,58290,70268,83424,97775,113337,130125,148156,167448,
    188016,209878,233052,257554,283403,310618,339215,369214,400635,
    433494,467812,503610], [
    12857030,25713030,38570030,51426030,64282030,77137030,89993030,102847030,115702030,
    128556030,141409030,154263030,167116030,179969030,192821030,205674030,218525030,231377030,
    244228030,257079030,269929030,282779030,295629030,308478030,321328030,334177030,347026030,
    359874030,372722030,385569030,398416029,411263029,424671028,438080028,452090027,466101027,
    480759026,495417026,510772025,526128025,542238024,558347024,575276023,593095022,610914022,
    629705021,649563020,669419020,690450019,712777018,736548017,760319017,785702016,812903015,
    842162014,876497012,914000011,955253010,1006499008,1073443006]⟩
  ⟨1294347,1004,1003,1004,[
    0,1671,4975,9875,16335,24318,33790,44716,57062,
    70797,85888,102304,120015,138991,159203,180623,203223,226975,
    251853,277832,304886,332990,362121,392255,423368,455438,488444,
    522363,557175,592859], [
    21774030,43547030,65320030,87091030,108862030,130631030,152399030,174167030,195934030,
    217701030,239466030,261231030,282994030,304756030,326518030,348278030,370038030,391796030,
    413553030,435310030,457065030,478820030,500573030,522326030,544077030,565827030,587577030,
    609326030,631075030,652822030,674568030,696314030,718058030,739802030,761544030,783286029,
    805026029,827324028,850221027,873116027,896656026,920889025,945873024,970856024,996653023,
    1023337022,1050988021,1079702020,1108413020,1138293019,1169467018,1202078017,1236298016,1272328015,
    1310411014,1353559012,1399869011,1454415009,1514444008,1530000005]⟩

theorem bound19 : Reject 401836 495586 1530000 := by
  apply accept_sound (w := data19)
  decide +kernel

def data20 : Witness := Compact.pack 495586 661112 1417226 2168356 1616792 1584012
  ⟨1330773,2173,2174,2175,[
    0,5327,16205,32867,55556,84525,120038,162370,211808,
    268649,333205,405801], [
    29335012,58668012,87999012,117329012,146657012,175983012,205307012,234630012,263951012,
    293270012,322588012,351904012,381218012,410530012,439841012,469151011,502109010,535064010,
    572420009,615181008,657938008,707478007,777479005,863902004]⟩
  ⟨1113482,1621,1621,1622,[
    0,2273,6876,13867,23306,35254,49773,66928,86785,
    109411,134876,163250,194606,229019,266565,307323,351372,398795,
    449677,504103], [
    17610020,35220020,52830020,70438020,88047020,105654020,123261020,140867020,158473020,
    176078020,193683020,211287020,228891020,246493020,264095020,281696020,299297020,316897020,
    334497020,352096020,369694019,387292019,406156018,425020018,443883018,464159017,486017016,
    507875016,531518015,555161015,580833014,608832013,636828013,667514012,701343011,738895010,
    780919009,828420008,882769007,957698005]⟩
  ⟨1417226,1004,1003,1004,[
    0,4312,12716,25003,40974,60442,83228,109162,138084,
    169840,204286,241285,280706,322425,366325,412294,460227,510022,
    561586,614827], [
    36021020,72039020,108055020,144068020,180079020,216087020,252092020,288095020,324095020,
    360093020,396088020,432080020,468070020,504057020,540043020,576025020,612004020,647981020,
    683955020,719928020,755897020,791863020,827827020,863788020,899748020,935704019,972907018,
    1010107018,1048699017,1088855016,1130775015,1174703014,1220935013,1269833012,1321853011,1377570010,
    1437735009,1503347008,1530000006,1530000004]⟩

theorem bound20 : Reject 495586 661112 1530000 := by
  apply accept_sound (w := data20)
  decide +kernel

def data21 : Witness := Compact.pack 661112 1082010 1802761 2758225 2158223 2165909
  ⟨1272164,2763,2765,2768,[
    0,5611,17150,34951,59367,90772,129559,176146,230973,
    294504,367231,449673], [
    23047012,46094012,69139012,92184012,115227012,138270012,161311012,184352012,207391012,
    230429012,253466012,276502012,299537012,322571012,345604011,368636011,395120010,425806009,
    456490009,492377008,534845007,585860006,648374005,727101004]⟩
  ⟨1152158,2163,2164,2166,[
    0,8971,27524,56311,96029,147422,211284,288465,379872,
    486473], [
    27673010,55345010,83016010,110685010,138353010,166019010,193683010,221346010,249008010,
    276668010,304327010,331984009,359640009,392369008,425096008,464274007,511870006,559462006,
    618424005,717842003]⟩
  ⟨1802761,1004,1003,1004,[
    0,23197,64743,120801,188337,264950,348741,438207,532160,
    629660], [
    93789010,187561010,281315010,375053010,468772010,562474010,656158010,749825010,843474010,
    937105010,1030719010,1124316010,1217895010,1311456010,1405000010,1498527009,1530000007,1530000006,
    1530000005,1530000003]⟩

theorem bound21 : Reject 661112 1082010 1530000 := by
  apply accept_sound (w := data21)
  decide +kernel

def data22 : Witness := Compact.pack 1082010 1532000 2367770 3622689 2892130 3027777
  ⟨910893,3627,3634,3638,[
    0,7976,24679,50930,87626,135750,196376,270680,359951,
    465594,589152,732313], [
    17533012,35065012,52596012,70127012,87657012,105187012,122716012,140245011,157773011,
    175300011,195989010,216678010,237366010,261958009,286550009,311140009,340629008,370115008,
    405871007,441624007,485607006,540763005,611805004,706969003]⟩
  ⟨887690,2897,2901,2904,[
    0,50292,162981,353093,639276], [
    42109005,84214005,126316005,168415005,210510004,252601004,294689004,358121003,421545003,
    522745002]⟩
  ⟨2367770,1004,1003,1004,[
    0,100920,241725,398276,561029], [
    338669005,677109005,1015320005,1353303005,1530000005,1530000005,1530000005,1530000005,1530000005,
    1530000003]⟩

theorem bound22 : Reject 1082010 1532000 1530000 := by
  apply accept_sound (w := data22)
  decide +kernel

theorem all_bounds : Reject 0 1532000 1530000 :=
  (Reject.join (Reject.join (Reject.join (Reject.join bound0 bound1) (Reject.join bound2 (Reject.join bound3 bound4))) (Reject.join (Reject.join bound5 (Reject.join bound6 bound7)) (Reject.join bound8 (Reject.join bound9 bound10)))) (Reject.join (Reject.join (Reject.join bound11 (Reject.join bound12 bound13)) (Reject.join bound14 (Reject.join bound15 bound16))) (Reject.join (Reject.join bound17 (Reject.join bound18 bound19)) (Reject.join bound20 (Reject.join bound21 bound22)))))

theorem tail {c τ : ℝ} (hc : 1000 ≤ c) (ht : 0 < τ)
    (hs : c*τ ≤ 1530/1000) : Attracts c τ := by
  apply all_bounds.converges (by norm_num [Cut.r,Cut.Q]) (by norm_num [Cut.r,Cut.Q]) hc ht
  norm_num [Cut.r,Cut.Q]
  linarith

end Nicholson.Tail.Wide

end

/- WideResult.lean -/
section
/-! Large-parameter theorem in normalized and original variables,
with both finite and countably infinite families of rational boxes. -/
noncomputable section
open Real Filter Topology Set MeasureTheory
namespace Nicholson.Tail.Wide

theorem strip {c τ : ℝ} (hc : 1000 ≤ c) (hl : 1501/1000 ≤ c*τ) (hu : c*τ ≤ 1530/1000) :
    InGap c τ ∧ Attracts c τ := by
  have hg := gap_sharp hc hl hu
  exact ⟨hg, tail hc hg.2.1 hu⟩

theorem finite (n : ℕ) :
    MeasurableSet (region n) ∧
    volume (region n) = ENNReal.ofReal ((n:ℝ)*1399/10100000) ∧
    (∀ k < n, rationalTile k) ∧
    (∀ c τ, (c,τ) ∈ region n → InGap c τ ∧ Attracts c τ) :=
  certified (fun _ _ hc hl hu => (strip hc hl hu).2) n

theorem evidence :
    volume (region 101000000) = ENNReal.ofReal 13990 ∧
    (∀ k < 101000000, rationalTile k) ∧
    (∀ c τ, (c,τ) ∈ region 101000000 → InGap c τ ∧ Attracts c τ) := by
  obtain ⟨_,he,ht,hg⟩ := finite 101000000
  exact ⟨by rw [he]; norm_num,ht,hg⟩

theorem infinite :
    MeasurableSet tiledRegion ∧ volume tiledRegion = ⊤ ∧ (∀ k, rationalTile k) ∧
    (∀ c τ, (c,τ) ∈ tiledRegion → InGap c τ ∧ Attracts c τ) :=
  certified_infinite (fun _ _ hc hl hu => (strip hc hl hu).2)

theorem first_box : CertifiedOn 1000 1010 (1501/1000000) (153/101000) := by
  have hg := tile_sound (fun _ _ hc hl hu => (strip hc hl hu).2) 0
  norm_num [column,low,high] at hg ⊢
  exact hg

def Solution (q τ : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    HasDerivAt x (-x t + q*x (t-τ)*exp (-x (t-τ))) t

theorem Solution.equation {q τ : ℝ} {x : ℝ → ℝ} (hd : Solution q τ x)
    (hq : 0 < q) : Equation (log q) τ x := by
  intro t ht
  have he := hd t ht
  unfold birth
  rw [exp_sub,exp_log hq]
  rw [exp_neg] at he
  convert he using 1
  ring

def Convergence (q τ : ℝ) : Prop :=
  ∀ x, (∀ᶠ t in atTop, 0 < x t) → Solution q τ x → Tendsto x atTop (𝓝 (log q))

theorem convergence {c τ q : ℝ} (h : Attracts c τ)
    (hq : 0 < q) (hc : log q = 1+c) : Convergence q τ := by
  intro x hp hd
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.1 hp
  let t₁ := max t₀ 0
  have h1 : 0 ≤ t₁ := le_max_right _ _
  have h0 : t₀ ≤ t₁ := le_max_left _ _
  let y : ℝ → ℝ := fun t => x (t+t₁)
  have hyp : Positive y := fun t ht => ht₀ _ (by linarith)
  have hyd : Equation (1+c) τ y := by
    intro t ht
    have hy := (hd.equation hq (t+t₁) (by linarith)).comp t ((hasDerivAt_id' t).add_const t₁)
    rw [hc, mul_one, show t+t₁-τ = t-τ+t₁ by ring] at hy
    exact hy
  have hm : Tendsto (fun t : ℝ => t-t₁) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b+t₁,fun t he => by linarith⟩
  rw [hc]
  simpa only [Function.comp_def,y,sub_add_cancel] using (h y hyp hyd).comp hm

theorem original {q τ : ℝ} (hq : 1 < q) (ht : 0 < τ) (hc : 1001 ≤ log q)
    (hs : (log q-1)*τ ≤ 1530/1000) :
    ∀ x : ℝ → ℝ, (∀ᶠ t in atTop, 0 < x t) →
      (∀ t : ℝ, 0 < t → HasDerivAt x (-x t + q*x (t-τ)*exp (-x (t-τ))) t) →
        Tendsto x atTop (𝓝 (log q)) :=
  convergence (tail (by linarith) ht hs) (by linarith) (by ring)

end Nicholson.Tail.Wide
end

end

#print axioms Nicholson.Tail.Wide.tail
#print axioms Nicholson.Tail.Wide.strip
#print axioms Nicholson.Tail.Wide.first_box
#print axioms Nicholson.Tail.Wide.finite
#print axioms Nicholson.Tail.Wide.evidence
#print axioms Nicholson.Tail.Wide.infinite
#print axioms Nicholson.Tail.Wide.original
```
