import HHFlow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Time variations of an actual flow

The elapsed-time derivative of the endpoint is the vector field there.
Further differentiation with respect to initial data or time therefore
only needs the spatial derivative of the vector field.
-/
noncomputable section
open Set Filter Topology
namespace HHFlow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : E → E} {T : ℝ} {γ : ℝ → E}

theorem d_time (hF : ContDiff ℝ 2 F) (hp : 0 < T)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt γ (F (γ t)) t) :
    fderiv ℝ (endpoint F) (γ 0,T) (0,1) = F (γ T) := by
  have ins : HasFDerivAt (fun t : ℝ => (γ 0,t))
      (ContinuousLinearMap.inr ℝ E ℝ) T :=
    (hasFDerivAt_const (𝕜:=ℝ) (γ 0) T).prodMk (hasFDerivAt_id _)
  have d := (((smooth_endpoint hF hp h).differentiableAt two_ne_zero).hasFDerivAt.comp T
    ins).hasDerivAt
  have dd : HasDerivWithinAt (fun t => endpoint F (γ 0,t)) (F (γ T)) (Icc 0 T) T := by
    apply (h T (right_mem_Icc.mpr hp.le)).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with t ht htp
      exact endpoint_eq hF htp (γ:=γ) fun s hs => h s ⟨hs.1,hs.2.trans ht.2⟩
    · exact endpoint_eq hF hp h
  have uq := uniqueDiffOn_Icc hp T (right_mem_Icc.mpr hp.le)
  exact (d.hasDerivWithinAt.derivWithin uq).symm.trans (dd.derivWithin uq)

theorem d_time_right (hF : ContDiff ℝ 2 F) (hp : 0 < T)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt γ (F (γ t)) t) (u : E × ℝ) :
    fderiv ℝ (fderiv ℝ (endpoint F)) (γ 0,T) u (0,1) =
      fderiv ℝ F (γ T) (fderiv ℝ (endpoint F) (γ 0,T) u) := by
  let L := ContinuousLinearMap.apply ℝ E ((0,1) : E × ℝ)
  have heq : L ∘ fderiv ℝ (endpoint F) =ᶠ[𝓝 (γ 0,T)] F ∘ endpoint F := by
    have hpos : ∀ᶠ p : E × ℝ in 𝓝 (γ 0,T), 0 < p.2 :=
      continuousAt_snd.eventually (eventually_gt_nhds hp)
    filter_upwards [hpos, eventually_reaches hF hp h] with p ht he
    obtain ⟨δ,h0,hT,hδ⟩ := he
    have e := d_time hF ht hδ
    rw [h0, hT, Prod.mk.eta] at e
    exact e
  have cd := smooth_endpoint hF hp h
  have cd' : ContDiffAt ℝ 1 (fderiv ℝ (endpoint F)) (γ 0,T) := cd.fderiv_right le_rfl
  have dl := L.hasFDerivAt.comp _ (cd'.differentiableAt one_ne_zero).hasFDerivAt
  have dr := (hF.differentiable two_ne_zero _).hasFDerivAt.comp _
    (cd.differentiableAt two_ne_zero).hasFDerivAt
  rw [← endpoint_eq hF hp h]
  exact DFunLike.congr_fun (dl.unique (dr.congr_of_eventuallyEq heq)) u

theorem d_time_left (hF : ContDiff ℝ 2 F) (hp : 0 < T)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt γ (F (γ t)) t) (u : E × ℝ) :
    fderiv ℝ (fderiv ℝ (endpoint F)) (γ 0,T) (0,1) u =
      fderiv ℝ F (γ T) (fderiv ℝ (endpoint F) (γ 0,T) u) := by
  have sym := (smooth_endpoint hF hp h).isSymmSndFDerivAt (by simp)
  exact (sym _ u).trans (d_time_right hF hp h u)

#print axioms d_time
#print axioms d_time_right
#print axioms d_time_left
end HHFlow
