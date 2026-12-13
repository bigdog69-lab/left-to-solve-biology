import Orientation
import Reduction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local continuation from shooting derivatives

The shooting function has four coordinates. Its first output is the
chosen parameter and its other three outputs are return residuals.
At neutrality the parameter is a displacement of minus the log trough.
For an unstable cycle it is the gain. Both inverse functions are
constructed here. The identifications of their kernels with linearized
shooting data are separate inputs.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Continuation
open Set Function Filter Topology Orientation
open scoped ContDiff

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/385f48c79da9941970640ee8a9b8c921094c8423/proofs/mo-503733.lean#L896-L908 (via LTS Wiki)
lemma contDiffAt_eventually_right_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : F → F} {f' : F ≃L[ℝ] F} {a : F}
    (hf : ContDiffAt ℝ (↑(⊤ : ℕ∞)) f a) (hf' : HasFDerivAt f (f' : F →L[ℝ] F) a) :
    (∀ᶠ y in 𝓝 (f a), f (hf.localInverse hf' (by simp) y) = y) ∧
    (∀ s ∈ 𝓝 a, f '' s ∈ 𝓝 (f a)) := by
  have hne : (↑(⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  let e := hf.toOpenPartialHomeomorph f hf' hne
  have ha : a ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hf' hne
  have hfa : f a ∈ e.target := e.map_source ha
  refine ⟨?_, fun s hs => ?_⟩
  · filter_upwards [e.open_target.mem_nhds hfa] with y hy
    exact e.right_inv hy
  · exact e.image_mem_nhds ha hs

abbrev Triple := ℝ × ℝ × ℝ
abbrev Point := ℝ × Triple

/-- A local problem with a smooth multiplier on its initial data. -/
structure Shot (C : ℝ → ℝ → Prop) (g : Point → ℝ) (m r : ℝ) where
  p : Point
  F : Point → Point
  ρ : Point → ℝ
  first : ∀ v, (F v).1 = v.1
  fixed : F p = (p.1,0)
  smooth : ContDiffAt ℝ ∞ F p
  pr : ρ p = r
  pm : g p = m
  regular : ContDiffAt ℝ ∞ ρ p
  link : ∀ᶠ v in 𝓝 p, (F v).2 = 0 → C (g v) (ρ v)

namespace Shot

def D {C : ℝ → ℝ → Prop} {m r : ℝ} {g : Point → ℝ} (s : Shot C g m r) := fderiv ℝ s.F s.p

theorem first_kernel {C : ℝ → ℝ → Prop} {m r : ℝ} {g : Point → ℝ} (s : Shot C g m r) {v : Point} (hv : s.D v = 0) : v.1 = 0 := by
  have h := (s.smooth.differentiableAt (by simp)).hasFDerivAt.fst
  have eq : (fun x => (s.F x).1) = Prod.fst := funext s.first
  rw [eq] at h
  have h' := h.unique (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := Triple))
  have a := DFunLike.congr_fun h' v
  change (s.D v).1 = v.1 at a
  rw [hv] at a
  exact a.symm

/-- The implicit curve of shooting zeros through s.p, with a smooth
parameter chosen by specifying the first output of F. -/
def Curve {C : ℝ → ℝ → Prop} {m r : ℝ} {g : Point → ℝ} (s : Shot C g m r) (γ : ℝ → Point) : Prop :=
  γ 0 = s.p ∧ ContDiffAt ℝ ∞ γ 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), s.F (γ t) = (s.p.1 + t,0)

theorem curve {C : ℝ → ℝ → Prop} {m r : ℝ} {g : Point → ℝ} (s : Shot C g m r) (ker : ∀ v, s.D v = 0 → v = 0) :
    ∃ γ : ℝ → Point, s.Curve γ := by
  have inj : Injective s.D := (injective_iff_map_eq_zero s.D).mpr ker
  have sur : Surjective s.D := (LinearMap.injective_iff_surjective
    (f := s.D.toLinearMap)).mp inj
  let A := (LinearEquiv.ofBijective s.D.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have h : HasFDerivAt s.F (A : Point →L[ℝ] Point) s.p :=
    (s.smooth.differentiableAt (by simp)).hasFDerivAt
  let i := s.smooth.localInverse h (by simp)
  let e : ℝ → Point := fun t => (s.p.1+t,0)
  have he : e 0 = s.F s.p := by simp [e,s.fixed]
  have ce : ContDiffAt ℝ ∞ e 0 :=
    (contDiffAt_const.add contDiffAt_id).prodMk contDiffAt_const
  refine ⟨i ∘ e, ?_, ?_, ?_⟩
  · rw [comp_apply,he]
    exact s.smooth.localInverse_apply_image h (by simp)
  · have hi : ContDiffAt ℝ ∞ i (e 0) := by
      rw [he]
      exact s.smooth.to_localInverse h (by simp)
    exact hi.comp 0 ce
  · have ht : Tendsto e (𝓝 0) (𝓝 (s.F s.p)) := he ▸ ce.continuousAt.tendsto
    exact ht.eventually (contDiffAt_eventually_right_inv s.smooth h).1

theorem along {C : ℝ → ℝ → Prop} {m r : ℝ} {g : Point → ℝ} (s : Shot C g m r) {γ : ℝ → Point} (h : s.Curve γ) :
    (s.ρ ∘ γ) 0 = r ∧ ContDiffAt ℝ ∞ (s.ρ ∘ γ) 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), C (g (γ t)) ((s.ρ ∘ γ) t) := by
  have ht : Tendsto γ (𝓝 0) (𝓝 s.p) := h.1 ▸ h.2.1.continuousAt.tendsto
  refine ⟨by rw [comp_apply,h.1,s.pr], ContDiffAt.comp 0 (by rw [h.1]; exact s.regular)
    h.2.1, ?_⟩
  filter_upwards [ht.eventually s.link,h.2.2] with t hl hF
  exact hl (by rw [hF])

end Shot

/-- The neutral kernel is read in physical coordinates. A vector in the
kernel gives variation of (minus log trough, acceleration, T, m).
The first two initial variations h,i vanish by the section conditions.
The conclusion uses K3 and the maximum principle for the minors. -/
def AtNeutral {C : ℝ → ℝ → Prop} {m : ℝ} (s : Shot C (fun x => x.2.2.2) m 1) (b : ℝ) : Prop :=
  ∀ v, s.D v = 0 → ∃ a : Sample,
    a.Equations m b 1 v.2.2.2 ∧ a.h 0 = -v.1 ∧ a.i 0 = 0 ∧
    a.j 0 = v.2.1 ∧ a.shift = -v.2.2.1

theorem neutral_curve {C : ℝ → ℝ → Prop} {m b : ℝ} {s : Shot C (fun x => x.2.2.2) m 1} (h : AtNeutral s b) :
    ∃ γ : ℝ → Point, s.Curve γ := by
  apply s.curve
  intro v hv
  obtain ⟨a,e,hh,hi,hj,hs⟩ := h v hv
  have z := s.first_kernel hv
  obtain ⟨hj0,hs0,hm0⟩ := e.injective rfl (by rw [hh,z,neg_zero]) hi
  have hj' := hj.symm.trans hj0
  have hs' := neg_eq_zero.mp (hs.symm.trans hs0)
  exact Prod.ext z (Prod.ext hj' (Prod.ext hs' hm0))

/-- Here the shooting variables are (gain, log trough, acceleration, T).
The transverse return matrix is read on the section. The fixed-point
equation is the identity on the first two transverse variations.
The third variation is then determined by the time of return. -/
def AtUnstable {C : ℝ → ℝ → Prop} {m r : ℝ} (s : Shot C Prod.fst m r) : Prop :=
  ∃ A B D E : ℝ, r^2 - (A+E)*r + (A*E-B*D) = 0 ∧ A*E-B*D < 1 ∧
  ∀ v, s.D v = 0 →
    A*v.2.1+B*v.2.2.1 = v.2.1 ∧ D*v.2.1+E*v.2.2.1 = v.2.2.1 ∧
    (v.2.1 = 0 → v.2.2.1 = 0 → v.2.2.2 = 0)

theorem unstable {C : ℝ → ℝ → Prop} {m r : ℝ} {s : Shot C Prod.fst m r} (hr : 1 < r) (h : AtUnstable s) :
    ∃ R : Path, R m = r ∧ ContinuousAt R m ∧ ∀ᶠ x in 𝓝 m, C x (R x) := by
  obtain ⟨A,B,D,E,root,det,lin⟩ := h
  have nz : (A-1)*(E-1) - B*D ≠ 0 := by
    intro eq
    have f : (r-1)*(r-(A*E-B*D)) = 0 := by
      linear_combination root - r * eq
    exact (mul_pos (sub_pos.mpr hr) (sub_pos.mpr (det.trans hr))).ne' f
  obtain ⟨γ,hγ⟩ := s.curve (by
    intro v hv
    obtain ⟨h1,h2,h3⟩ := lin v hv
    have x : v.2.1 = 0 := by
      apply (mul_eq_zero.mp (show ((A-1)*(E-1)-B*D)*v.2.1 = 0 by
        linear_combination (E-1)*h1 - B*h2)).resolve_left nz
    have y : v.2.2.1 = 0 := by
      apply (mul_eq_zero.mp (show ((A-1)*(E-1)-B*D)*v.2.2.1 = 0 by
        linear_combination (A-1)*h2 - D*h1)).resolve_left nz
    exact Prod.ext (s.first_kernel hv) (Prod.ext x (Prod.ext y (h3 x y))))
  obtain ⟨hρ,cρ,links⟩ := s.along hγ
  let d := fun x : ℝ => x-m
  have z : d m = 0 := sub_self m
  have cd : ContinuousAt d m := continuousAt_id.sub continuousAt_const
  have ht : Tendsto d (𝓝 m) (𝓝 0) := z ▸ cd.tendsto
  refine ⟨(s.ρ ∘ γ) ∘ d, by rw [comp_apply,z,hρ], ?_, ?_⟩
  · exact (show ContinuousAt (s.ρ ∘ γ) (d m) by rw [z]; exact cρ.continuousAt).comp cd
  filter_upwards [ht.eventually links, ht.eventually hγ.2.2] with x hx eq
  have fst : (γ (d x)).1 = x := by
    have tmp := congrArg Prod.fst eq
    change (s.F (γ (d x))).1 = s.p.1 + (x-m) at tmp
    have hpm : s.p.1 = m := s.pm
    rw [s.first,hpm] at tmp
    exact tmp.trans (by ring)
  rw [fst] at hx
  exact hx

#print axioms contDiffAt_eventually_right_inv
#print axioms neutral_curve
#print axioms unstable
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Continuation
