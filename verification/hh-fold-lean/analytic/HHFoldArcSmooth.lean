import HHFoldClassification

/-!
# From joint smoothness of each arc to all the derivative hypotheses

For the chain, it suffices to know smoothness at a zero of the matching
residual, so the first-return differentiability proof needs no global
continuation through mismatched nodes.
-/
noncomputable section
open Set Filter Topology
namespace HHShooting
open HHBound (I V)

def joint (A : Arcs) (k : ℕ) (p : ℝ × Phase) : Phase := A k p.1 p.2

def ArcSmooth (A : Arcs) (z : V) : Prop :=
  ∀ k, k < 48 → ContDiffAt ℝ 2 (joint A k) (z 3,state z k)

variable {A : Arcs} {z : V}

theorem arc_partial (h : ArcSmooth A z) (k : ℕ) (lk : k < 48) :
    DifferentiableAt ℝ (A k (z 3)) (state z k) := by
  have inj : DifferentiableAt ℝ (fun y : Phase => (z 3, y)) (state z k) := by fun_prop
  exact ((h k lk).differentiableAt (by decide)).comp _ inj

theorem d_read (i : ℕ) : DifferentiableAt ℝ (fun w => read w i) z := by
  unfold read
  split <;> fun_prop

theorem d_tan : DifferentiableAt ℝ tangent z := differentiableAt_pi.mpr fun _ => d_read _
theorem d_start : DifferentiableAt ℝ start z :=
  (differentiableAt_pi.mpr fun _ => d_read _).prodMk (by fun_prop)
theorem d_state (k : ℕ) : DifferentiableAt ℝ (fun w => state w k) z := by
  cases k
  · exact (differentiableAt_const _).prodMk d_start.fst
  · exact (d_read _).prodMk (differentiableAt_pi.mpr fun _ => d_read _)

theorem d_var (k : ℕ) : DifferentiableAt ℝ (fun w => variation w k) z := by
  cases k
  · exact (differentiableAt_const _).prodMk d_tan
  · exact (d_read _).prodMk (differentiableAt_pi.mpr fun _ => d_read _)

theorem d_gate {f : V → HHSpectrum.Vec} (h : DifferentiableAt ℝ f z) (i : ℕ) :
    DifferentiableAt ℝ (fun w => gate (f w) i) z := by
  unfold gate
  split
  · exact differentiableAt_pi.mp h _
  · exact differentiableAt_const _

theorem d_coord {f : V → Phase} (h : DifferentiableAt ℝ f z) (i : ℕ) :
    DifferentiableAt ℝ (fun w => coord (f w) i) z := by
  by_cases hi : i = 0
  · subst i; exact h.fst
  simp only [coord, if_neg hi]
  exact d_gate h.snd _

theorem d_advance (h : ArcSmooth A z) (k : ℕ) (lk : k < 48) :
    DifferentiableAt ℝ (fun w => advance A w k) z := by
  have hj : DifferentiableAt ℝ (fun w : V => w 3) z := by fun_prop
  exact ((h k lk).differentiableAt (by decide)).comp z (hj.prodMk (d_state k))

theorem d_propagate (h : ArcSmooth A z) (k : ℕ) (lk : k < 48) :
    DifferentiableAt ℝ (fun w => propagate A w k) z := by
  let a : V → ℝ × Phase := fun w => (w 3,state w k)
  have hj : DifferentiableAt ℝ (fun w : V => w 3) z := by fun_prop
  have ha : DifferentiableAt ℝ a z := hj.prodMk (d_state k)
  have hb : ContDiffAt ℝ 1 (fderiv ℝ (joint A k)) (a z) := (h k lk).fderiv_right le_rfl
  have hc := ((hb.differentiableAt one_ne_zero).comp z ha).clm_apply
    ((differentiableAt_const (0:ℝ)).prodMk (d_var k))
  apply hc.congr_of_eventuallyEq
  have hd : ContDiffAt ℝ 2 (joint A k) (a z) := h k lk
  filter_upwards [ha.continuousAt.eventually (hd.eventually (by decide))] with w hw
  have ins : HasFDerivAt (fun y : Phase => (w 3,y))
      (ContinuousLinearMap.inr ℝ ℝ Phase) (state w k) :=
    (hasFDerivAt_const (𝕜:=ℝ) (w 3) (state w k)).prodMk (hasFDerivAt_id _)
  have eq := ((hw.differentiableAt (by decide)).hasFDerivAt.comp (f := fun y : Phase => (w 3, y)) (state w k) ins).fderiv
  change fderiv ℝ (A k (w 3)) (state w k) (variation w k) = _
  exact DFunLike.congr_fun eq _

theorem d_residual (h : ArcSmooth A z) : DifferentiableAt ℝ (residual A) z := by
  apply differentiableAt_pi.mpr
  intro i
  unfold residual
  split
  · dsimp only
    split
    · exact (d_coord (d_advance h _ (by omega)) _).sub (d_coord (d_state _) _)
    · exact (d_coord (d_propagate h _ (by omega)) _).sub (d_coord (d_var _) _)
  · split
    · exact (d_gate (d_advance h 47 (by decide)).snd _).sub (d_gate d_start.fst _)
    · split
      · exact (d_gate (d_propagate h 47 (by decide)).snd _).sub (d_gate d_tan _)
      · exact (differentiableAt_pi.mp d_tan 2).sub (differentiableAt_const _)

theorem smooth_at_root (h : ArcSmooth A z) (zero : residual A z = 0) :
    ContDiffAt ℝ 2 (returnMap A) (start z) := by
  have step (k : ℕ) (lk : k ≤ 48) :
      ContDiffAt ℝ 2 (fun p : Point => orbit A p.2 k p.1) (start z) := by
    induction k with
    | zero => exact contDiffAt_const.prodMk contDiffAt_fst
    | succ k ih =>
      have hh := h k (by omega)
      rw [← (transport zero (arc_partial h) k (by omega)).1] at hh
      exact hh.comp (start z) (contDiffAt_snd.prodMk (ih (by omega)))
  exact (step 48 le_rfl).snd


open Metric
open HHBound (radius)

/-- Reduced interface. Only the 48 individual arcs need C² regularity,
jointly with current. The physical neighborhood need only be justified at
solutions in the certified box. -/
structure ArcBounds (A : Arcs) (R : HHBound.Linear) : Prop where
  smooth : ∀ z ∈ closedBall trial radius, ArcSmooth A z
  centerError : ∀ i, |R (residual A trial) i| ≤ HHBound.residual i
  matrixError : ∀ z ∈ closedBall trial radius, ∀ i j,
    |HHBound.e j i - R (fderiv ℝ (residual A) z (HHBound.e j)) i| ≤ HHBound.g i j
  spectrum : ∀ z ∈ closedBall trial radius, residual A z = 0 →
    HHFold.Enclosed (returnMap A) (start z) (tangent z)
  physical : ∀ z ∈ closedBall trial radius, residual A z = 0 →
    ∀ᶠ p in 𝓝 (start z), HHFold.ArcPhysical A p

theorem classify_arcs {R : HHBound.Linear} (validation : ArcBounds A R) :
    HHFold.Target := by
  obtain ⟨z,hz,zero,_,_,lo,l,u,hi⟩ := HHBound.shooting (residual A)
    (fderiv ℝ (residual A)) R trial trial_current
    (fun w hw => (d_residual (validation.smooth w hw)).hasFDerivAt)
    validation.centerError validation.matrixError
  have c := validation.smooth z hz
  have d := smooth_at_root c zero
  obtain ⟨fixed,neutral,_⟩ := closure zero (arc_partial c) (d.differentiableAt (by decide))
  have near : ∀ᶠ y in 𝓝 (start z), HHFold.ReturnSegment (returnMap A) y := by
    filter_upwards [validation.physical z hz zero,rising_start hz] with p hp hr
    exact HHFold.first_return hp hr
  have r := HHFold.section_fold d fixed neutral (validation.spectrum z hz zero) near
  exact ⟨start z,⟨lo.trans l,u.trans hi⟩,⟨l,u⟩,HHFold.fire near.self_of_nhds fixed,
    HHFold.intrinsic_count near r,returnMap A,d,near,HHFold.unique_germ near,
    ⟨tangent z,r⟩,HHFold.branches r⟩

#print axioms HHShooting.classify_arcs
end HHShooting
