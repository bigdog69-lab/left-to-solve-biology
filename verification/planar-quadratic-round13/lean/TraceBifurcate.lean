import TraceReturn

/-!
# Simple cycles on the positive-trace side

Gerko's signed section flow supplies uniform small return arcs. The negative
coefficient in TraceReturn and the source-side crossing give a simple root
of the first-return displacement in every sufficiently small disk.
-/
namespace Chemical.Trace.Params
open FourCycles FourCycles.Confinement Set Filter
open scoped Topology
noncomputable section

variable (p : Chemical.Trace.Params) (R : ℝ)

def datum (s : ℝ) : Flow.Data := (Flow.coefficients (p.family R s),0)

theorem datum_cont : Continuous (p.datum R) := by
  apply Continuous.prodMk _ continuous_const
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Flow.coefficients,family] <;> first | fun_prop | constructor <;> fun_prop

def tilt (s x : ℝ) := -s*p.δ + ((1-s)*R*p.a - s*p.δ*p.r)*x

theorem launch_speed (s x : ℝ) :
    ((p.family R s).eval (launch 0 x)).2 = x * p.tilt R s x := by
  simp [launch, family, Field.eval, Poly.eval, tilt]
  ring

private theorem closed_in_ball {F : FourCycles.Field} {z : ℝ → Plane} {T ε r : ℝ}
    (hT : 0 < T) (h₀ : z 0 = launch 0 r) (h₁ : z T = launch 0 r)
    (hz : F.ArcODE z 0 T) (hbd : ∀ t ∈ Icc 0 T, ‖z t‖ < ε)
    (hd : (F.eval (launch 0 r)).2 ≠ 0)
    {Γ : FourCycles.Orbit} (hp : F.PeriodicOrbit Γ) (hm : launch 0 r ∈ Γ) :
    Γ ⊆ Metric.ball 0 ε := by
  obtain ⟨g,hg,hper,he,hr⟩ := Field.extend_closed hT (h₁.trans h₀.symm) hz
  have hs : g 0 = launch 0 r := (he (left_mem_Icc.mpr hT.le)).trans h₀
  have hmo : ∃ u v, g u ≠ g v := by
    by_contra! h
    have hconst : HasDerivAt g 0 0 := by
      rw [show g = fun _ => g 0 from funext fun v => h v 0]
      exact hasDerivAt_const _ _
    have hz' := (hg 0).unique hconst
    rw [hs] at hz'
    exact hd (congrArg Prod.snd hz')
  have pg : F.PeriodicOrbit (range g) := ⟨g,hg,hmo,⟨T,hT,hper⟩,rfl⟩
  rw [hp.eq_of_mem pg hm ⟨0,hs⟩,hr]
  rintro _ ⟨t,ht,rfl⟩
  simpa [Metric.mem_ball] using hbd t (Ico_subset_Icc_self ht)

private theorem returns (hδ : 0 < p.δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 ((1,0) : ℝ × ℝ), 0 < v.2 →
      HasRay (p.family R v.1) 0 v.2 ∧
      (delta (p.family R v.1) 0 v.2 = 0 →
        ∀ Γ, (p.family R v.1).PeriodicOrbit Γ → launch 0 v.2 ∈ Γ →
          Γ ⊆ Metric.ball 0 ε) := by
  have h := p.centered R hδ
  obtain ⟨H⟩ := h.sectionFlow
  let w : ℝ × ℝ → Flow.Data × ℝ := fun v => (p.datum R v.1,v.2)
  have hw : ContinuousAt w (1,0) := ((p.datum_cont R).comp continuous_fst).prodMk
    continuous_snd |>.continuousAt
  have hf := H.first
  rw [← Signed.init] at hf
  have hstart := start_smooth.continuous.continuousAt.eventually hf
  have hE : ContinuousAt (fun v => (Signed.endOf H (w v)).1) (1,0) :=
    (Signed.end_analytic H).continuousAt.fst.comp_of_eq hw rfl
  have hc : ContinuousAt (fun v : ℝ × ℝ => p.tilt R v.1 v.2) (1,0) :=
    by unfold tilt; fun_prop
  have hc' : ContinuousAt (fun v : ℝ × ℝ =>
      p.tilt R v.1 (v.2*(Signed.endOf H (w v)).1)) (1,0) :=
    hc.comp_of_eq (continuousAt_fst.prodMk (continuousAt_snd.mul hE)) (by simp)
  have ha := hc.eventually_ne (show p.tilt R 1 0 ≠ 0 by simp [tilt,hδ.ne'])
  have hb := hc'.eventually_ne (show p.tilt R 1 (0*(Signed.endOf H (w (1,0))).1) ≠ 0
    by simp [tilt,hδ.ne'])
  filter_upwards [ha,hb,hw.eventually hstart,hw.eventually (Signed.nearby H h),
    hw.eventually (Signed.uniform_small H h hε)] with v h₀ h₁ hs hn hbd hx
  let F := p.family R v.1
  have he : F.eval 0 = 0 := p.family_origin R v.1
  let y := (Signed.endOf H (w v)).1
  obtain ⟨⟨hy,hy'⟩,hh⟩ := hs ⟨zero_lt_one,rfl⟩
  have eh : Signed.endOf H (w v) = (y,0) := Prod.ext rfl hy'
  change 0 < y at hy
  have hhit : (zoom F 0 v.2).FirstHit Rotation.ray (1,0) (y,0) := by
    rw [← eh]
    change (Flow.field (zoomCoeff (w v))).FirstHit Rotation.ray (1,0) (Signed.endOf H (w v)) at hh
    simpa only [zoomCoeff,w,datum,Flow.field_coefficients] using hh
  have hh' := scale_hit hx he hhit
  have hxy := mul_pos hx hy
  have hret := rayReturn_eq hxy hh'
  have speed : (F.eval (launch 0 v.2)).2 ≠ 0 := by
    rw [launch_speed]
    exact mul_ne_zero hx.ne' h₀
  have speed' : (F.eval (launch 0 (v.2*y))).2 ≠ 0 := by
    rw [launch_speed]
    exact mul_ne_zero hxy.ne' h₁
  refine ⟨⟨hx,by rw [hret]; exact hxy,speed,by rw [hret]; exact speed',
    by rw [hret]; exact hh'⟩,?_⟩
  intro hfix Γ hp hm
  obtain ⟨hT,_,_,hi,hd⟩ := hn
  let z := fun t => (0:Plane) + v.2 • Signed.path H (w v) t
  have heq : v.2*y = v.2 := hret.symm.trans (sub_eq_zero.mp hfix)
  have hz : F.ArcODE z 0 (Signed.timeOf H (w v)) := by
    intro t ht
    apply zoom_ode he
    simpa only [w,datum,Flow.field_coefficients] using hd t ht
  refine closed_in_ball (z := z) hT ?_ ?_ hz ?_ speed hp hm
  · simp [z,hi,launch]
  · change (0:Plane) + v.2 • Signed.endOf H (w v) = _
    simp [eh,launch,heq]
  intro t ht
  simpa only [z,zero_add] using hbd t ht

/-- Every sufficiently small positive-trace perturbation in this family
has a hyperbolic limit cycle. The whole orbit fits in any prescribed
neighbourhood if the parameter is sufficiently close to 1. -/
theorem bifurcate (hδ : 0 < p.δ) (hN : 0 < p.N) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[<] (1:ℝ), ∃ Γ ∈ (p.family R s).cycles, (p.family R s).hyperbolic Γ ∧
      Γ ⊆ Metric.ball 0 ε := by
  obtain ⟨L,hL,hr⟩ := prod_radius (p.returns R hδ hε)
  have hc : (p.order R hδ hN).c < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hN) (sq_pos_of_pos hδ)
  have hs := (p.order R hδ hN).small_source (p.centered R hδ) hc hL
  have ht : Tendsto (p.datum R) (𝓝[<] (1:ℝ)) (𝓝 (p.datum R 1)) :=
    (p.datum_cont R).continuousAt.mono_left nhdsWithin_le_nhds
  have good : ∀ᶠ s in 𝓝 (1:ℝ), ((1-s)*R)^2 < 4*(s*p.δ) :=
    (show ContinuousAt (fun s => ((1-s)*R)^2) (1:ℝ) from by fun_prop).eventually_lt
      (show ContinuousAt (fun s => 4*(s*p.δ)) (1:ℝ) from by fun_prop)
      (by simp; positivity)
  filter_upwards [hr.filter_mono nhdsWithin_le_nhds,ht.eventually hs,
    good.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hrs hss hgs hlt
  simp only [datum, Flow.field_coefficients] at hss
  have hg : (0:Plane) ∈ (p.family R s).good :=
    ⟨p.family_origin R s,by rw [family_trace,family_det]; exact hgs⟩
  have hp : 0 < (p.family R s).trace 0 := by
    rw [family_trace]
    exact mul_pos (sub_pos.mpr hlt) hR
  have rays (x : ℝ) (hx : x ∈ Ioo 0 L) : HasRay (p.family R s) 0 x :=
    (hrs x (by rw [abs_of_pos hx.1]; exact hx.2) hx.1).1
  obtain ⟨r, H, hfix, hne⟩ := hss hg hp rays
  obtain ⟨Γ,he,hret⟩ := (rays r H).orbit hg.1 (sub_eq_zero.mp hfix)
  have hm : launch 0 r ∈ Γ ∩ markRay 0 := he.symm ▸ mem_singleton _
  have hb := (hrs r (by rw [abs_of_pos H.1]; exact H.2) H.1).2 hfix Γ hret.periodic hm.1
  rw [delta_eq (rays r H) hg.1,sub_ne_zero] at hne
  have hh : (p.family R s).hyperbolic Γ := ⟨_,_,hret,hne⟩
  exact ⟨Γ,hyperbolic_cycle hh,hh,hb⟩

end
end Chemical.Trace.Params
