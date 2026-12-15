import HHFoldReturn

/-!
# Analytic fold of the three-gate return map

This result deals with the implications of a validated section jet.
The map P is to be supplied by the first-return construction. The critical
point, neutral vector and bounds are required only at a single point.
-/
noncomputable section
open Set Filter Topology
namespace HHFold

def augmented (P : Point → Gates) (x z : Point) : Point := (P z - z.1, z.1 2 - x.1 2)
def jet (P : Point → Gates) (x : Point) (v : Gates) : Gates :=
  fderiv ℝ (fderiv ℝ P) x (v,0) (v,0)

def traceAt (P : Point → Gates) (x : Point) := tr (mat (fderiv ℝ P x))
def minorsAt (P : Point → Gates) (x : Point) := minors (mat (fderiv ℝ P x))
def detAt (P : Point → Gates) (x : Point) := det (mat (fderiv ℝ P x))
def atOne (P : Point → Gates) (x : Point) := rp (traceAt P x) (minorsAt P x) (detAt P x) 1
def IsStable (P : Point → Gates) (x : Point) := Stable (traceAt P x) (minorsAt P x) (detAt P x)
def IsSaddle (P : Point → Gates) (x : Point) := Saddle (traceAt P x) (minorsAt P x) (detAt P x)

variable {P : Point → Gates} {x : Point} {v : Gates}

theorem aug_smooth (s : ContDiffAt ℝ 2 P x) : ContDiffAt ℝ 2 (augmented P x) x := by
  exact (s.sub gates.contDiff.contDiffAt).prodMk
    ((((π 2).comp gates).contDiff.contDiffAt).sub contDiffAt_const)

theorem aug_diff (x₀ : Point) (s : ContDiffAt ℝ 2 P x) :
    HasFDerivAt (augmented P x₀) (border (fderiv ℝ P x)) x :=
  (((s.differentiableAt (by decide)).hasFDerivAt).fun_sub gates.hasFDerivAt).prodMk
    (((π 2).comp gates).hasFDerivAt.sub_const (x₀.1 2))

theorem aug_hess (s : ContDiffAt ℝ 2 P x) (u : Point) :
    (fderiv ℝ (fderiv ℝ (augmented P x)) x u u).1 = fderiv ℝ (fderiv ℝ P) x u u := by
  let G := augmented P x
  let e := gates.comp (ContinuousLinearMap.apply ℝ Point u)
  let d := ContinuousLinearMap.apply ℝ Gates u
  have idn : e ∘ fderiv ℝ G =ᶠ[𝓝 x] (fun y => d (fderiv ℝ P y) - u.1) := by
    filter_upwards [s.eventually (by decide)] with y hy
    change e (fderiv ℝ (augmented P x) y) = d (fderiv ℝ P y) - u.1
    rw [(aug_diff x hy).fderiv]
    rfl
  have p₁ : ContDiffAt ℝ 1 (fderiv ℝ P) x := s.fderiv_right le_rfl
  have g₁ : ContDiffAt ℝ 1 (fderiv ℝ G) x := (aug_smooth s).fderiv_right le_rfl
  have he := e.hasFDerivAt.comp x (g₁.differentiableAt one_ne_zero).hasFDerivAt
  have hd := (d.hasFDerivAt.comp x (p₁.differentiableAt one_ne_zero).hasFDerivAt).sub_const u.1
  have eq := he.unique (hd.congr_of_eventuallyEq idn)
  exact DFunLike.congr_fun eq u

theorem smooth_normal (A : DP) : DifferentiableAt ℝ (fun B => dot (normal B)) A := by
  have c (j i : Fin 3) : DifferentiableAt ℝ (fun B => col B j i) A :=
    ((π i).differentiableAt.comp A ((ContinuousLinearMap.apply ℝ Gates
      (unit j, (0 : ℝ))).differentiableAt)).sub (differentiableAt_const _)
  have n0 : DifferentiableAt ℝ (fun B => normal B 0) A :=
    ((c 0 1).mul (c 1 2)).sub ((c 0 2).mul (c 1 1))
  have n1 : DifferentiableAt ℝ (fun B => normal B 1) A :=
    ((c 0 2).mul (c 1 0)).sub ((c 0 0).mul (c 1 2))
  have n2 : DifferentiableAt ℝ (fun B => normal B 2) A :=
    ((c 0 0).mul (c 1 1)).sub ((c 0 1).mul (c 1 0))
  exact ((n0.smul (differentiableAt_const (π 0))).add
    (n1.smul (differentiableAt_const (π 1)))).add (n2.smul (differentiableAt_const (π 2)))

theorem coefficient_continuity (s : ContDiffAt ℝ 2 P x) :
    ContinuousAt (traceAt P) x ∧ ContinuousAt (minorsAt P) x ∧ ContinuousAt (detAt P) x := by
  have p₁ : ContDiffAt ℝ 1 (fderiv ℝ P) x := s.fderiv_right le_rfl
  have c (i j : Fin 3) : ContinuousAt (fun y => mat (fderiv ℝ P y) i j) x :=
    (π i).continuous.continuousAt.comp (p₁.continuousAt.clm_apply
      (continuousAt_const (y := (unit j,(0:ℝ)))))
  refine ⟨((c 0 0).add (c 1 1)).add (c 2 2), ?_, ?_⟩
  · exact ((((c 0 0).mul (c 1 1)).sub ((c 0 1).mul (c 1 0))).add
      (((c 0 0).mul (c 2 2)).sub ((c 0 2).mul (c 2 0)))).add
      (((c 1 1).mul (c 2 2)).sub ((c 1 2).mul (c 2 1)))
  · exact (((((c 1 0).mul (c 2 1)).sub ((c 2 0).mul (c 1 1))).mul (c 0 2)).add
      ((((c 2 0).mul (c 0 1)).sub ((c 0 0).mul (c 2 1))).mul (c 1 2))).add
      ((((c 0 0).mul (c 1 1)).sub ((c 1 0).mul (c 0 1))).mul (c 2 2))

/-- The simple multiplier is detected by the characteristic polynomial at one.
Its first variation is computed here rather than postulated. -/
theorem det_crossing (s : ContDiffAt ℝ 2 P x) (neutral : fderiv ℝ P x (v,0) = v)
    (vh : v 2 = 1) {g : ℝ → Point} (cg : SectionCurve (augmented P x) x (v,0) g) :
    HasDerivAt (atOne P ∘ g) (-dot (normal (fderiv ℝ P x)) (jet P x v)) 0 := by
  let A := fderiv ℝ P
  let N := fun B => dot (normal B)
  have p₁ : ContDiffAt ℝ 1 A x := s.fderiv_right le_rfl
  have pg := (p₁.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
    0 cg.tangent cg.center.symm
  have dg := (smooth_normal (A x)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 pg (show A x = (A ∘ g) 0 by rw [Function.comp_apply,cg.center])
  have dw := ((ContinuousLinearMap.apply ℝ Gates (v,(0 : ℝ))).hasFDerivAt.comp_hasDerivAt
    0 pg).sub_const v
  have prod := (dg.clm_apply dw).fun_neg
  have h0 : ((ContinuousLinearMap.apply ℝ Gates (v,(0:ℝ))) ∘ (A ∘ g)) 0 - v = 0 := by
    change fderiv ℝ P (g 0) (v,0) - v = 0
    rw [cg.center,neutral,sub_self]
  rw [h0,map_zero,zero_add] at prod
  have hx : (N ∘ (A ∘ g)) 0 = N (A x) := by simp [cg.center]
  change HasDerivAt (fun t => -(N ((A ∘ g) t)) ((A ∘ g) t (v,0) - v))
    (- (N ((A ∘ g) 0)) (jet P x v)) 0 at prod
  rw [show (A ∘ g) 0 = A x by simp [cg.center]] at prod
  refine prod.congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro t
  let B := A (g t)
  change rp (tr (mat B)) (minors (mat B)) (det (mat B)) 1 =
    - dot (normal B) (B (v,0) - v)
  rw [det1]
  have e := eval_normal B (v,0)
  simpa [vh] using congrArg Neg.neg e.symm

end HHFold
