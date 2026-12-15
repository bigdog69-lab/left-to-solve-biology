import HHVariations
import HHEventChain

/-!
# Physical equations and the variations needed for a shooting column

Parameter increments are constant along a trajectory of the augmented
field. The center calculation therefore uses eight real variables; one
column of the derivative calculation uses sixteen. We prove that the
solutions of these reduced systems include both the actual HH trajectory
and its endpoint derivatives in the original clock.
-/
noncomputable section
open scoped ContDiff
open Set HHShooting
namespace HHVar

abbrev Pair := Phase × Phase
abbrev Quad := Pair × Pair

def centerField (J : ℝ) (x : Pair) : Pair :=
  (HHFold.rhs J x.1, (fderiv ℝ augmented (J,x.1) (0,x.2)).2)

def mixedField (J a : ℝ) (x : Quad) : Quad :=
  let p := (J,x.1.1)
  let d := fderiv ℝ augmented p
  let d2 := fderiv ℝ (fderiv ℝ augmented) p
  let u := (a,x.1.2)
  let v := ((0:ℝ),x.2.1)
  ((HHFold.rhs J x.1.1,(d u).2),((d v).2,(d (0,x.2.2) + d2 u v).2))

theorem smooth_full : ContDiff ℝ ∞ augmented :=
  contDiff_const.prodMk HHFold.smooth_field

theorem smooth_D : ContDiff ℝ ∞ (fderiv ℝ augmented) :=
  smooth_full.fderiv_right (by simp)

theorem smooth_D2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ augmented)) :=
  smooth_D.fderiv_right (by simp)

theorem smooth_center (J : ℝ) : ContDiff ℝ ∞ (centerField J) := by
  exact ((HHFold.smooth_at_current J).comp contDiff_fst).prodMk
    (((smooth_D.comp (contDiff_const.prodMk contDiff_fst)).clm_apply
      (contDiff_const.prodMk contDiff_snd)).snd)

theorem smooth_mixed (J a : ℝ) : ContDiff ℝ ∞ (mixedField J a) := by
  have cx : ContDiff ℝ ∞ (fun x : Quad => (J,x.1.1)) :=
    contDiff_const.prodMk contDiff_fst.fst
  have cu : ContDiff ℝ ∞ (fun x : Quad => (a,x.1.2)) :=
    contDiff_const.prodMk contDiff_fst.snd
  have cv : ContDiff ℝ ∞ (fun x : Quad => ((0:ℝ),x.2.1)) :=
    contDiff_const.prodMk contDiff_snd.fst
  have cw : ContDiff ℝ ∞ (fun x : Quad => ((0:ℝ),x.2.2)) :=
    contDiff_const.prodMk contDiff_snd.snd
  have cd := smooth_D.comp cx
  exact (((HHFold.smooth_at_current J).comp contDiff_fst.fst).prodMk
    (cd.clm_apply cu).snd).prodMk ((cd.clm_apply cv).snd.prodMk
      ((cd.clm_apply cw).add (((smooth_D2.comp cx).clm_apply cu).clm_apply cv)).snd)

private theorem first_zero (p u : StartData) : (fderiv ℝ augmented p u).1 = 0 := by
  let L := ContinuousLinearMap.fst ℝ ℝ Phase
  have e := HHFlow.first_linear (smooth_augmented.contDiffAt (x:=p)) L u
  change fderiv ℝ (fun _ : StartData => (0:ℝ)) p u = _ at e
  rw [fderiv_fun_const] at e
  exact e.symm

private theorem second_zero (p u v : StartData) :
    (fderiv ℝ (fderiv ℝ augmented) p u v).1 = 0 := by
  let L := ContinuousLinearMap.fst ℝ ℝ Phase
  have e := HHFlow.mixed_linear (smooth_augmented.contDiffAt (x:=p)) L u v
  change fderiv ℝ (fderiv ℝ (fun _ : StartData => (0:ℝ))) p u v = _ at e
  rw [fderiv_fun_const] at e
  change fderiv ℝ (fun _ : StartData => (0 : StartData →L[ℝ] ℝ)) p u v = _ at e
  rw [fderiv_fun_const] at e
  exact e.symm

variable {p : StartData} {T : ℝ} {γ : ℝ → Phase}

private theorem keep {U D : ℝ → StartData} (ode : ∀ t ∈ Icc 0 T, HasDerivAt U (D t) t)
    (hz : ∀ t, (D t).1 = 0) (t : ℝ) (ht : t ∈ Icc 0 T) : (U t).1 = (U 0).1 := by
  have h (s : ℝ) (hs : s ∈ uIcc (0:ℝ) t) :
      HasDerivAt (fun r => (U r).1) ((fun _ : ℝ => (0:ℝ)) s) s := by
    rw [uIcc_of_le ht.1] at hs
    have hc : HasDerivAt (fun r => (U r).1) (D s).1 s := by
      simpa using (ode s ⟨hs.1,hs.2.trans ht.2⟩).hasFDerivAt.fst.hasDerivAt
    rw [hz] at hc
    exact hc
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt h (continuous_const.intervalIntegrable _ _)
  apply sub_eq_zero.mp
  simpa using e.symm

private theorem full_trace (h : HHFold.Step p.1 T γ) (i : γ 0 = p.2) (u v : StartData) :
    ∃ U V W : ℝ → StartData, U 0 = u ∧ V 0 = v ∧ W 0 = 0 ∧
      U T = D1 p T (u,0) ∧ V T = D1 p T (v,0) ∧ W T = D2 p T (u,0) (v,0) ∧
      ∀ t ∈ Icc 0 T, (U t).1 = u.1 ∧ (V t).1 = v.1 ∧ (W t).1 = 0 ∧
        HasDerivAt U (fderiv ℝ augmented (p.1,γ t) (U t)) t ∧
        HasDerivAt V (fderiv ℝ augmented (p.1,γ t) (V t)) t ∧
        HasDerivAt W (fderiv ℝ augmented (p.1,γ t) (W t) +
          fderiv ℝ (fderiv ℝ augmented) (p.1,γ t) (U t) (V t)) t := by
  obtain ⟨U,V,W,a,b,c,d,e,f,g⟩ :=
    HHFlow.fixed_jets smooth_augmented h.pos (lifted (p:=p) h) u v
  have hi : (p.1,γ 0) = p := Prod.ext rfl i
  rw [hi] at d e f
  refine ⟨U,V,W,a,b,c,d,e,f,fun t ht => ⟨?_,?_,?_,g t ht⟩⟩
  · rw [keep (fun r m => (g r m).1) (fun r => first_zero _ _) t ht,a]
  · rw [keep (fun r m => (g r m).2.1) (fun r => first_zero _ _) t ht,b]
  · rw [keep (fun r m => (g r m).2.2) (by
      intro r; rw [Prod.fst_add,first_zero,second_zero,add_zero]) t ht,c]
    rfl

theorem current (h : HHFold.Step p.1 T γ) (i : γ 0 = p.2) (u v : StartData) :
    (D1 p T (u,0)).1 = u.1 ∧ (D1 p T (v,0)).1 = v.1 ∧ (D2 p T (u,0) (v,0)).1 = 0 := by
  obtain ⟨_,_,_,_,_,_,d,e,f,g⟩ := full_trace h i u v
  obtain ⟨a,b,c,_⟩ := g T (right_mem_Icc.mpr h.pos.le)
  rw [← d,← e,← f]
  exact ⟨a,b,c⟩

private theorem vder {U : ℝ → StartData} {D : StartData} {t : ℝ}
    (h : HasDerivAt U D t) : HasDerivAt (fun r => (U r).2) D.2 t := by
  simpa using h.hasFDerivAt.snd.hasDerivAt

theorem mixed_trace (h : HHFold.Step p.1 T γ) (i : γ 0 = p.2) (u : StartData) (v : Phase) :
    ∃ f : ℝ → Quad, f 0 = ((p.2,u.2),(v,0)) ∧
      f T = ((γ T,(D1 p T (u,0)).2),((D1 p T ((0,v),0)).2,(D2 p T (u,0) ((0,v),0)).2)) ∧
      (∀ t, (f t).1.1 = γ t) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt f (mixedField p.1 u.1 (f t)) t := by
  obtain ⟨U,V,W,a,b,c,d,e,f,g⟩ := full_trace h i u (0,v)
  refine ⟨fun t => ((γ t,(U t).2),((V t).2,(W t).2)), ?_, ?_, fun _ => rfl, ?_⟩
  · simp [i,a,b,c]
  · simp [d,e,f]
  intro t ht
  obtain ⟨u1,v1,w1,du,dv,dw⟩ := g t ht
  have u0 : (u.1,(U t).2) = U t := Prod.ext u1.symm rfl
  have v0 : ((0:ℝ),(V t).2) = V t := Prod.ext v1.symm rfl
  have w0 : ((0:ℝ),(W t).2) = W t := Prod.ext w1.symm rfl
  dsimp only [mixedField]
  rw [u0,v0,w0]
  exact ((h.ode t ht).prodMk (vder du)).prodMk ((vder dv).prodMk (vder dw))

theorem center_trace (h : HHFold.Step p.1 T γ) (i : γ 0 = p.2) (v : Phase) :
    ∃ f : ℝ → Pair, f 0 = (p.2,v) ∧ f T = (γ T,(D1 p T ((0,v),0)).2) ∧
      (∀ t, (f t).1 = γ t) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt f (centerField p.1 (f t)) t := by
  obtain ⟨U,_,_,a,_,_,d,_,_,g⟩ := full_trace h i (0,v) 0
  refine ⟨fun t => (γ t,(U t).2),?_,?_,fun _ => rfl,?_⟩
  · simp [i,a]
  · simp [d]
  intro t ht
  obtain ⟨u1,_,_,du,_⟩ := g t ht
  have u0 : ((0:ℝ),(U t).2) = U t := Prod.ext u1.symm rfl
  dsimp only [centerField]
  rw [u0]
  exact (h.ode t ht).prodMk (vder du)

#print axioms smooth_center
#print axioms smooth_mixed
#print axioms center_trace
#print axioms mixed_trace
#print axioms current
end HHVar
