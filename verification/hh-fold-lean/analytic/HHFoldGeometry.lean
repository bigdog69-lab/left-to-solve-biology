import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith

/-!
# Local turning of a Poincaré fixed-point curve

The unknown x consists of the section variables and the current. The first
component of F is the section residual P(y,J) - y. The last component fixes
the continuation coordinate, such as h - h₀. No existence of a branch is
assumed. We construct it by local inversion and differentiate the identity
twice. The hypotheses concern the jet of F at one point.

All spaces here are real. The theorem can be applied to shooting rather than
a single section by using a larger space for the matching equations.
-/
noncomputable section
open Set Filter Topology
namespace HHFold

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A smooth local parametrization of *all* solutions of the matching equations.
Parameter zero is the certified solution. The two inverse identities give
both directions, including local exhaustiveness. -/
structure SectionCurve (F : E → Y × ℝ) (x v : E) (g : ℝ → E) : Prop where
  center : g 0 = x
  smooth : ContDiffAt ℝ 2 g 0
  tangent : HasDerivAt g v 0
  solves : ∀ᶠ t in 𝓝 (0 : ℝ), F (g t) = (0, t)
  covers : ∀ᶠ z in 𝓝 x, (F z).1 = 0 → g (F z).2 = z

/-- Local inversion gives the section curve from a nonsingular bordered derivative. -/
theorem construct_curve [CompleteSpace E]
    {F : E → Y × ℝ} {x v : E} {A : E ≃L[ℝ] Y × ℝ}
    (zero : F x = (0,0)) (smooth : ContDiffAt ℝ 2 F x)
    (diff : HasFDerivAt F (A : E →L[ℝ] Y × ℝ) x) (tan : A v = (0,1)) :
    ∃ g, SectionCurve F x v g := by
  let e := ContinuousLinearMap.inr ℝ Y ℝ
  have e0 : e 0 = F x := by rw [zero]; rfl
  have nz : (2 : WithTop ℕ∞) ≠ 0 := by decide
  let inv := smooth.localInverse diff nz
  have strict := smooth.hasStrictFDerivAt' diff nz
  have i0 : inv (F x) = x := smooth.localInverse_apply_image diff nz
  have i2 : ContDiffAt ℝ 2 inv (F x) := smooth.to_localInverse diff nz
  have i1 : HasFDerivAt inv (A.symm : Y × ℝ →L[ℝ] E) (F x) :=
    strict.to_localInverse.hasFDerivAt
  have rinv : ∀ᶠ w in 𝓝 (F x), F (inv w) = w := strict.eventually_right_inverse
  have linv : ∀ᶠ z in 𝓝 x, inv (F z) = z := strict.eventually_left_inverse
  refine ⟨inv ∘ e, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, e0, i0]
  · rw [← e0] at i2
    exact i2.comp 0 e.contDiff.contDiffAt
  · have q := i1.comp_hasDerivAt_of_eq 0 e.hasDerivAt e0.symm
    have ev : (A.symm : Y × ℝ →L[ℝ] E) (e 1) = v := by
      change A.symm (0, 1) = v
      rw [← tan, A.symm_apply_apply]
    rw [ev] at q
    exact q
  · rw [← e0] at rinv
    exact (e.continuous.continuousAt (x := 0)).eventually rinv
  · filter_upwards [linv] with z hz zr
    change inv (0, (F z).2) = z
    rw [← zr]
    exact hz

/-- The curvature and tangent come from differentiating the section equation.
For the return residual, L is the normalized left neutral vector, the
quadratic coefficient is a, and b is current transversality. -/
theorem curvature
    {F : E → Y × ℝ} {x v : E} {g : ℝ → E} (curve : SectionCurve F x v g)
    {A : E ≃L[ℝ] Y × ℝ} (diff : HasFDerivAt F (A : E →L[ℝ] Y × ℝ) x)
    (tan : A v = (0,1)) (smooth : ContDiffAt ℝ 2 F x)
    (J : E →L[ℝ] ℝ) (L : Y →L[ℝ] ℝ)
    {a b : ℝ} (hb : 0 < b)
    (left : ∀ u, L (A u).1 = b * J u)
    (quad : L (fderiv ℝ (fderiv ℝ F) x v v).1 = 2 * a) :
    deriv (J ∘ g) 0 = 0 ∧ HasDerivAt (deriv (J ∘ g)) (-2 * a / b) 0 := by
  have nz : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have top : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) := by decide
  have vc := left v
  rw [tan, map_zero] at vc
  have v0 : J v = 0 := (mul_eq_zero.mp vc.symm).resolve_left hb.ne'
  refine ⟨(J.hasFDerivAt.comp_hasDerivAt 0 curve.tangent).deriv.trans v0, ?_⟩
  have gc : ContDiffAt ℝ 1 (deriv g) 0 := curve.smooth.derivWithin (by exact le_rfl)
  have fc : ContDiffAt ℝ 1 (fderiv ℝ F) x := smooth.fderiv_right (by exact le_rfl)
  have hp := ((fc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
      0 curve.tangent curve.center.symm).clm_apply
        (gc.differentiableAt one_ne_zero).hasDerivAt
  let e := ContinuousLinearMap.inr ℝ Y ℝ
  have s : F ∘ g =ᶠ[𝓝 0] e := curve.solves
  have gdiff := curve.smooth.eventually top
  have fnear := smooth.eventually top
  rw [← curve.center] at fnear
  have hs : (fun t => ((fderiv ℝ F) ∘ g) t (deriv g t)) =ᶠ[𝓝 0] (fun _ => e 1) := by
    filter_upwards [gdiff, curve.tangent.continuousAt.eventually fnear, s.deriv] with t c d st
    exact (((d.differentiableAt nz).hasFDerivAt.comp_hasDerivAt t
      (c.differentiableAt nz).hasDerivAt).deriv.symm.trans st).trans e.hasDerivAt.deriv
  have he := (hp.congr_of_eventuallyEq hs.symm).unique (hasDerivAt_const _ _)
  rw [curve.tangent.deriv, Function.comp_apply, curve.center, diff.fderiv] at he
  change fderiv ℝ (fderiv ℝ F) x v v + A (deriv (deriv g) 0) = 0 at he
  have hLe := congrArg (fun w : Y × ℝ => L w.1) he
  change L ((fderiv ℝ (fderiv ℝ F) x v v).1 + (A (deriv (deriv g) 0)).1) = L 0 at hLe
  rw [map_add, quad, left, map_zero] at hLe
  have hJ : J (deriv (deriv g) 0) = -2 * a / b :=
    (eq_div_iff hb.ne').mpr (by linarith)
  have hj := J.hasFDerivAt.comp_hasDerivAt 0 (gc.differentiableAt one_ne_zero).hasDerivAt
  rw [hJ] at hj
  refine hj.congr_of_eventuallyEq ?_
  filter_upwards [gdiff] with t c
  exact (J.hasFDerivAt.comp_hasDerivAt t (c.differentiableAt nz).hasDerivAt).deriv


/-- Orientation of the zero crossing for a scalar observable. -/
theorem oriented {f : ℝ → ℝ} {c : ℝ} (h : HasDerivAt f c 0) (hc : 0 < c)
    (h₀ : f 0 = 0) : ∀ᶠ t in 𝓝 (0 : ℝ), (t < 0 → f t < 0) ∧ (0 < t → 0 < f t) := by
  have s := (hasDerivAt_iff_tendsto_slope.mp h).eventually (lt_mem_nhds hc)
  rw [eventually_nhdsWithin_iff] at s
  filter_upwards [s] with t ht
  have hpos : t ≠ 0 → 0 < f t / t := by
    intro hne
    have p : 0 < slope f 0 t := ht hne
    simpa [slope_def_field, h₀] using p
  constructor
  · intro neg
    have n := (lt_div_iff_of_neg neg).mp (hpos neg.ne)
    simpa using n
  · intro pos
    have p := (lt_div_iff₀ pos).mp (hpos pos.ne')
    simpa using p

/-- Exact two-sided local count, including all nearby solutions and
direction-dependent properties of the two branches. -/
def Fold (F : E → Y × ℝ) (x : E) (J : E →L[ℝ] ℝ) (lower upper : E → Prop) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ δ > (0 : ℝ), (F x).1 = 0 ∧
    (∀ z ∈ U, (F z).1 = 0 → J x ≤ J z ∧ (J z = J x → z = x)) ∧
    ∀ k ∈ Ioo (J x) (J x + δ), ∃ l ∈ U, ∃ u ∈ U,
      (F l).2 < 0 ∧ 0 < (F u).2 ∧ l ≠ u ∧ lower l ∧ upper u ∧
      ∀ z ∈ U, ((F z).1 = 0 ∧ J z = k) ↔ z = l ∨ z = u

omit [NormedSpace ℝ Y] in
/-- Turning at the nondegenerate minimum creates exactly two local solutions
at every sufficiently small positive offset in current. The optional
constraint B allows the neighborhood to be shrunk for the section domain. -/
theorem classify_curve
    {F : E → Y × ℝ} {x v : E} {g : ℝ → E} (curve : SectionCurve F x v g)
    (cont : ContinuousAt F x)
    {J : E →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (flat : deriv (J ∘ g) 0 = 0) (turn : HasDerivAt (deriv (J ∘ g)) c 0)
    {B lower upper : E → Prop} (hb : ∀ᶠ z in 𝓝 x, B z)
    (sides : ∀ᶠ t in 𝓝 (0 : ℝ), (t < 0 → lower (g t)) ∧ (0 < t → upper (g t))) :
    Fold F x J (fun z => B z ∧ lower z) (fun z => B z ∧ upper z) := by
  let f := J ∘ g
  have f0 : f 0 = J x := by simp [f, curve.center]
  have Fx : F x = (0, 0) := by simpa only [curve.center] using curve.solves.self_of_nhds
  have c0 : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt f t := by
    filter_upwards [curve.smooth.eventually (by decide)] with t h
    exact J.continuous.continuousAt.comp h.continuousAt
  have nb : ∀ᶠ t in 𝓝 (0 : ℝ), B (g t) := by
    rw [← curve.center] at hb
    exact curve.smooth.continuousAt.eventually hb
  have near := (((c0.and (oriented turn hc flat)).and curve.solves).and sides).and nb
  obtain ⟨r, hr, all⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp near
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at all
  have hl : -r < 0 := neg_neg_of_pos hr
  have cl : ContinuousOn f (Icc (-r) 0) := fun _ ht =>
    (all ⟨ht.1, ht.2.trans hr.le⟩).1.1.1.1.continuousWithinAt
  have cu : ContinuousOn f (Icc 0 r) := fun _ ht =>
    (all ⟨hl.le.trans ht.1, ht.2⟩).1.1.1.1.continuousWithinAt
  have ml : StrictAntiOn f (Icc (-r) 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) cl
    rw [interior_Icc]
    intro t ht
    exact (all ⟨ht.1.le, ht.2.le.trans hr.le⟩).1.1.1.2.1 ht.2
  have mu : StrictMonoOn f (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cu
    rw [interior_Icc]
    intro t ht
    exact (all ⟨hl.le.trans ht.1.le, ht.2.le⟩).1.1.1.2.2 ht.1
  have hmin : J x < min (f (-r)) (f r) := by
    rw [← f0]
    exact lt_min (ml (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le) hl)
      (mu (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr)
  let U := {z : E | ((F z).1 = 0 → g (F z).2 = z) ∧ (F z).2 ∈ Icc (-r) r}
  have hU : U ∈ 𝓝 x := by
    have hparam : Icc (-r) r ∈ 𝓝 (F x).2 := by
      rw [Fx]; exact Icc_mem_nhds hl hr
    exact curve.covers.and (cont.snd.eventually hparam)
  have gin : ∀ t ∈ Icc (-r) r, g t ∈ U := by
    intro t ht
    have hg := (all ht).1.1.2
    simp [U, hg]
    exact ht
  refine ⟨U, hU, min (f (-r)) (f r) - J x, sub_pos.mpr hmin, ?_, ?_, ?_⟩
  · rw [Fx]
  · intro z hz hs
    let t := (F z).2
    have ht : t ∈ Icc (-r) r := hz.2
    have zt : g t = z := hz.1 hs
    have ft : f t = J z := by simp [f, zt]
    rcases lt_trichotomy t 0 with l|m|u
    · have q := ml ⟨ht.1, l.le⟩ (right_mem_Icc.mpr hl.le) l
      rw [ft, f0] at q
      exact ⟨q.le, fun e => (q.ne' e).elim⟩
    · rw [m, curve.center] at zt
      exact ⟨by rw [zt], fun _ => zt.symm⟩
    · have q := mu (left_mem_Icc.mpr hr.le) ⟨u.le, ht.2⟩ u
      rw [ft, f0] at q
      exact ⟨q.le, fun e => (q.ne' e).elim⟩
  · intro k hk
    have kk : k < min (f (-r)) (f r) := by linarith [hk.2]
    have fk : f 0 < k := f0 ▸ hk.1
    obtain ⟨s, hs, sk⟩ := intermediate_value_Icc' hl.le cl
      (show k ∈ Icc (f 0) (f (-r)) from ⟨fk.le, (lt_min_iff.mp kk).1.le⟩)
    obtain ⟨t, ht, tk⟩ := intermediate_value_Icc hr.le cu
      (show k ∈ Icc (f 0) (f r) from ⟨fk.le, (lt_min_iff.mp kk).2.le⟩)
    have sn : s < 0 := hs.2.lt_of_ne (fun e => fk.ne (e ▸ sk))
    have tp : 0 < t := ht.1.lt_of_ne (fun e => fk.ne (e.symm ▸ tk))
    have s' : s ∈ Icc (-r) r := ⟨hs.1, hs.2.trans hr.le⟩
    have t' : t ∈ Icc (-r) r := ⟨hl.le.trans ht.1, ht.2⟩
    have ls := (all s').1.1.2
    have ut := (all t').1.1.2
    refine ⟨g s, gin s s', g t, gin t t', by rw [ls]; exact sn,
      by rw [ut]; exact tp, ?_, ⟨(all s').2, (all s').1.2.1 sn⟩,
      ⟨(all t').2, (all t').1.2.2 tp⟩, ?_⟩
    · intro e
      have q := congrArg F e
      rw [ls, ut] at q
      exact (sn.trans tp).ne (congrArg Prod.snd q)
    · intro z hz
      constructor
      · rintro ⟨h, hj⟩
        have ze := hz.1 h
        have zk : f (F z).2 = k := by simp [f, ze, hj]
        rcases le_total (F z).2 0 with ll|uu
        · left
          exact ze.symm.trans (congrArg g (ml.injOn ⟨hz.2.1, ll⟩ hs (zk.trans sk.symm)))
        · right
          exact ze.symm.trans (congrArg g (mu.injOn ⟨uu, hz.2.2⟩ ht (zk.trans tk.symm)))
      · rintro (rfl|rfl)
        · exact ⟨by rw [ls], sk⟩
        · exact ⟨by rw [ut], tk⟩

end HHFold
