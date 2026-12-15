import HHEvent
import HHJointRules

/-!
# Differentiating fixed and variable duration endpoints

All directions below include the current component. The endpoint before
projection is the actual autonomous flow with current adjoined. The graph
of an elapsed-time function selects a slice of that flow.
-/
noncomputable section
open Set Filter Topology
namespace HHShooting

abbrev TimeInput := StartData × ℝ
abbrev D1 (p : StartData) (T : ℝ) := fderiv ℝ (HHFlow.endpoint augmented) (p,T)
abbrev D2 (p : StartData) (T : ℝ) := fderiv ℝ (fderiv ℝ (HHFlow.endpoint augmented)) (p,T)

namespace Event

variable {p : StartData} {Y : StartData → Phase} {T L U : ℝ} {γ : ℝ → Phase}
    {τ : StartData → ℝ}

theorem joinTime (c : ContDiffAt ℝ 2 τ p) (u v : StartData) :
    let g := fun q => (q,τ q)
    fderiv ℝ g p u = (u, fderiv ℝ τ p u) ∧
    fderiv ℝ (fderiv ℝ g) p u v = (0, fderiv ℝ (fderiv ℝ τ) p u v) := by
  intro g
  have cg : ContDiffAt ℝ 2 g p := contDiffAt_id.prodMk c
  refine ⟨DFunLike.congr_fun ((hasFDerivAt_id (𝕜:=ℝ) p).prodMk
    (c.differentiableAt two_ne_zero).hasFDerivAt).fderiv u, Prod.ext ?_ ?_⟩
  · have e := HHFlow.mixed_linear cg (ContinuousLinearMap.fst ℝ StartData ℝ) u v
    change fderiv ℝ (fderiv ℝ (id : StartData → StartData)) p u v = _ at e
    rw [show fderiv ℝ (id : StartData → StartData) = fun _ => ContinuousLinearMap.id ℝ StartData
      from funext fun _ => fderiv_id, fderiv_fun_const] at e
    exact e.symm
  · exact (HHFlow.mixed_linear cg (ContinuousLinearMap.snd ℝ StartData ℝ) u v).symm

theorem smooth_at (d : HHFold.Step p.1 T γ) (i : γ 0 = p.2) :
    ContDiffAt ℝ 2 (HHFlow.endpoint augmented) (p,T) := by
  have h := HHFlow.smooth_endpoint smooth_augmented d.pos (lifted (p:=p) d)
  change ContDiffAt ℝ 2 (HHFlow.endpoint augmented) ((p.1,γ 0),T) at h
  rw [i,Prod.mk.eta] at h
  exact h

theorem chain (s : ContDiffAt ℝ 2 (HHFlow.endpoint augmented) (p,T))
    (c : ContDiffAt ℝ 2 τ p) (val : τ p = T)
    (matchY : Y =ᶠ[𝓝 p] fun q => physicalEnd (q,τ q))
    (u v : StartData) :
    fderiv ℝ Y p u = (D1 p T (u, fderiv ℝ τ p u)).2 ∧
    fderiv ℝ (fderiv ℝ Y) p u v =
      (D1 p T (0, fderiv ℝ (fderiv ℝ τ) p u v) +
      D2 p T (u, fderiv ℝ τ p u) (v, fderiv ℝ τ p v)).2 := by
  subst T
  let g : StartData → TimeInput := fun q => (q, τ q)
  let π := ContinuousLinearMap.snd ℝ ℝ Phase
  change Y =ᶠ[𝓝 p] π ∘ ((HHFlow.endpoint augmented) ∘ g) at matchY
  have cg : ContDiffAt ℝ 2 g p := contDiffAt_id.prodMk c
  have s' : ContDiffAt ℝ 2 (HHFlow.endpoint augmented) (g p) := s
  have cF := s'.comp p cg
  have ju : fderiv ℝ g p u = (u, fderiv ℝ τ p u) := (joinTime c u v).1
  have jv : fderiv ℝ g p v = (v, fderiv ℝ τ p v) := (joinTime c v u).1
  have juv : fderiv ℝ (fderiv ℝ g) p u v = (0, fderiv ℝ (fderiv ℝ τ) p u v) :=
    (joinTime c u v).2
  constructor
  · rw [matchY.fderiv_eq, HHFlow.first_linear cF π u,
      ((s'.differentiableAt two_ne_zero).hasFDerivAt.comp p
        (cg.differentiableAt two_ne_zero).hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,ju]
    rfl
  · rw [(matchY.fderiv (𝕜:=ℝ)).fderiv_eq, HHFlow.mixed_linear cF π u v,
      HHFlow.mixed_comp cg s' u v,ju,jv,juv]
    rfl

theorem voltage_zero (c : ContDiffAt ℝ 2 Y p) (fixed : ∀ᶠ q in 𝓝 p, (Y q).1 = 20)
    (u v : StartData) :
    (fderiv ℝ Y p u).1 = 0 ∧ (fderiv ℝ (fderiv ℝ Y) p u v).1 = 0 := by
  let π := ContinuousLinearMap.fst ℝ ℝ HHSpectrum.Vec
  have he : π ∘ Y =ᶠ[𝓝 p] fun _ => (20 : ℝ) := fixed
  refine ⟨(HHFlow.first_linear c π u).symm.trans ?_,
    (HHFlow.mixed_linear c π u v).symm.trans ?_⟩
  · rw [he.fderiv_eq, fderiv_fun_const]; rfl
  · rw [(he.fderiv (𝕜:=ℝ)).fderiv_eq,fderiv_fun_const]
    simp

theorem event_germ (l : 0 ≤ L) (h : ∀ᶠ q in 𝓝 p, ArrivalSegment q L U (Y q))
    (d : HHFold.Step p.1 U γ) (i : γ 0 = p.2) (ht : T ∈ Ioo L U)
    (cross : (γ T).1 = 20) (pos : 0 < (HHFold.rhs p.1 (γ T)).1) :
    ∃ τ : StartData → ℝ, ContDiffAt ℝ 2 τ p ∧ τ p = T ∧
      Y =ᶠ[𝓝 p] fun q => physicalEnd (q,τ q) := by
  obtain ⟨τ,eq,ct,near⟩ := physical_flow.time (p:=p) d i
    ⟨l.trans_lt ht.1,ht.2⟩ cross pos
  have stays : ∀ᶠ q in 𝓝 p, τ q ∈ Ioo L U :=
    ct.continuousAt.eventually (isOpen_Ioo.eventually_mem (eq.symm ▸ ht))
  refine ⟨τ,ct,eq,?_⟩
  filter_upwards [h,stays,near] with q hq sq vq
  obtain ⟨f,df,fs,inc,s,hs,vs,fe⟩ := hq
  have ve := (physical_flow.before (p:=q) df fs (l.trans_lt sq.1) sq.2.le).2
  rw [ve] at vq
  have se := (FlowCalculus.unique_crossing (p:=q) df l inc).injOn
    (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self sq) (vs.trans vq.symm)
  exact fe.symm.trans ((congrArg f se).trans ve.symm)

end Event

theorem fixed_jets {p : StartData} {T : ℝ} {Y : StartData → Phase}
    (h : ∀ᶠ q in 𝓝 p, FixedSegment q T (Y q)) (u v : StartData) :
    fderiv ℝ Y p u = (D1 p T (u,0)).2 ∧
    fderiv ℝ (fderiv ℝ Y) p u v = (D2 p T (u,0) (v,0)).2 := by
  obtain ⟨γ,d,i,_⟩ := h.self_of_nhds
  have hg : Y =ᶠ[𝓝 p] fun q => physicalEnd (q,T) := by
    filter_upwards [h] with q hq
    obtain ⟨f,df,fs,fe⟩ := hq
    exact ((physical_flow.value (p:=q) df fs).trans fe).symm
  have out := Event.chain (τ:=fun _ => T) (Event.smooth_at d i) contDiffAt_const rfl hg u v
  simpa [show ((0:StartData),(0:ℝ)) = (0:TimeInput) from rfl] using out

#print axioms fixed_jets
end HHShooting
