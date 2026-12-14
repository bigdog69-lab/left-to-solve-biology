import NeutralChart
import BuildFamily
import Unstable
import Poincare

/-!
# Wilhelm–Heinrich uniqueness above the Hopf threshold

The only reference to the proposed statement uses its type. The proof
constructs the positive flow, compactness, continuation and basin arguments
from the original equations. Neither convergence to cycles nor the
existence of a Floquet eigenvector is assumed.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle
open Function Filter Topology Basins RoundNine
open scoped ContDiff
namespace RoundTen

/-- A neutral return would force another failing cycle at a higher gain.
The local branch uses minus the concentration at a trough as its parameter.
Only the central return needs to be primitive. -/
theorem neutral {b m : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2) (hm : 1 < m)
    (h : cycles b m 1) : ∃ x r, m < x ∧ cycles b x r ∧ 1 ≤ r := by
  have hb₁ : b < 1 := by linarith only [hb']
  have upper : m ≤ 11*(1-b) :=
    le_of_not_gt fun e => (lt_irrefl _) (high hb hb' m 1 e.le h)
  obtain ⟨c,T,hT,v0,a0,⟨w⟩⟩ := Ascend.trough hm hb hb₁ h
  obtain ⟨M,X,a,L,hm0,hx0,ha0,hl0,cm,cx,ca,cl,dx,hz⟩ :=
    Neutral.branch hm hb hb' hT v0 a0 w
  subst m
  subst T
  let R := fun s => (Perron.eig (transfer b (M s) (X s,0,a s) (L s))).1
  have hi : c.state 0 = (X 0,0,a 0) := by simp only [Cycle.state,hx0,ha0,v0]
  have hr : R 0 = 1 := by
    have e := identify c hm hb hb₁ hT w
    rw [hi] at e
    exact e
  have ha : 0 < a 0 := ha0.symm ▸ a0
  obtain ⟨f,⟨adj⟩,primitive⟩ := build_family M X a L hb hb' cm cx ca cl dx ha hz hr c hi hT
  obtain ⟨θ,hθ⟩ := adj.factor
  have hM : HasDerivAt M 0 0 := by
    simpa only [hr,sub_self,mul_zero] using
      (show HasDerivAt M (θ 0 * (1 - R 0)) 0 from hθ.self_of_nhds.2)
  have smooth : ContDiffAt ℝ ∞ R 0 := by
    have input : ContDiffAt ℝ ∞ (fun s => (M s,(X s,(0:ℝ),a s),L s)) 0 :=
      cm.prodMk ((cx.prodMk (contDiffAt_const.prodMk ca)).prodMk cl)
    exact ((smooth_eigenpair hm hb hb₁ hz.self_of_nhds.2.2.1 hT.1).comp 0 input).fst
  have hR := (smooth.differentiableAt (by simp)).hasDerivAt
  have two := Cone.two hm hb hb₁ (f.cycle rfl) f.posT
    (fun t => ⟨f.perX.base_per t,f.perv.base_per t,f.pera.base_per t⟩) primitive
  have neg := sign hb hb' hm upper (f.raw hM hR rfl hr) two (fun _ => rfl)
  let C := fun x r : ℝ => 1 < r → ∃ u, cycles b x u ∧ 1 ≤ u
  have link : ∀ᶠ t in 𝓝 (0:ℝ), C (M t) (R t) := by
    filter_upwards [hz,ca.continuousAt.eventually (lt_mem_nhds ha)] with t H ht
    exact Ascend.read_return H.1 hb hb₁ H.2.1 H.2.2.1 ht H.2.2.2
  obtain ⟨x,r,hx,H,hr'⟩ := higher_detached (m := M 0) (C := C)
    ⟨M,R,θ,_,rfl,hr,hR,neg,link.and hθ⟩
  obtain ⟨u,hu,hu'⟩ := H hr'
  exact ⟨x,u,hx,hu,hu'⟩

/-- No cycle can have a principal transverse multiplier at least one. -/
theorem strict {m b r : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b ≤ 1/2)
    (h : cycles b m r) : r < 1 := by
  by_contra! hr
  exact no_failure_of_neutral (Ascend.up hb hb') (fun _ => neutral hb hb') hm
    (Ascend.compact hm hb hb') ⟨m,le_rfl,r,h,hr⟩

theorem attracts {m b : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b ≤ 1/2)
    (c : Cycle m b) : Attracts c := by
  have hb₁ : b < 1 := by linarith only [hb']
  obtain ⟨r,hr,st⟩ := Exterior.stability hm hb hb' (multiplier hb hb₁)
    (fun _ _ hT _ _ => PhysicalFlow.jet hm hb hb₁ hT) c
  exact st (strict hm hb hb' hr)

theorem ordered {m b : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b ≤ 1/2) :
    Reduced m b :=
  ordered_of_attracts hm hb (by linarith only [hb']) (attracts hm hb hb')

end RoundTen

theorem proof : (type_of% @Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.statement) := by
  rw [project_iff_ordered]
  exact fun _ _ hm hb hb' => RoundTen.ordered hm hb hb'

#print axioms RoundTen.neutral
#print axioms RoundTen.strict
#print axioms RoundTen.attracts
#print axioms RoundTen.ordered
#print axioms proof
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle
