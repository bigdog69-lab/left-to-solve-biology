import Transition

/-!
# The adjoint by reversing the signed-minor flow

The reversed components (G, B, A) satisfy the original signed-minor system
with the orbit read backwards. Its normalized positive Perron vector supplies
positive initial data. A conserved pairing in the order 1, 1-b, b identifies
the multiplier of this reversed system with the forward multiplier.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Orientation.AdjointFlow
open Function Filter Topology Set Basins Physical

/-- The coefficient at reversed physical time, starting with reference
time t and physical time k*t. -/
def coeff (k : ℝ) (X : Path) : Path := fun s => X (-s/k)
def ret (b T k : ℝ) (X : Path) := transition b (coeff k X) (k*T)
def sol (b T k : ℝ) (X : Path) (t : ℝ) :=
  transition b (coeff k X) (-k*t) (Perron.eig (ret b T k X)).2

structure Wave (b T k σ : ℝ) (X A B G : Path) : Prop where
  pos : ∀ t, 0 < A t ∧ 0 < B t ∧ 0 < G t
  per : ∀ t, A (t+T) = σ⁻¹ * A t ∧ B (t+T) = σ⁻¹ * B t ∧ G (t+T) = σ⁻¹ * G t
  eqs : ∀ t, HasDerivAt A (k * (A t - p b * X t * G t)) t ∧
    HasDerivAt B (k * ((1-b) * B t - A t)) t ∧ HasDerivAt G (k * (b * G t - B t)) t

private theorem cont_coeff {k : ℝ} {X : Path} (hc : Continuous X) : Continuous (coeff k X) :=
  hc.comp (continuous_id.neg.div_const k)

theorem strong {b T k : ℝ} {X : Path} (hb : 0 < b) (hb' : b < 1)
    (hx : ∀ t, 0 < X t) (hc : Continuous X) (ht : 0 < T) (hk : 0 < k) :
    Perron.Strong (ret b T k X).toLinearMap :=
  transition_strong hb hb' (fun s => hx (-s/k)) (cont_coeff hc) (mul_pos hk ht)

theorem wave {b T k : ℝ} {X : Path} (hb : 0 < b) (hb' : b < 1)
    (hx : ∀ t, 0 < X t) (hc : Continuous X) (ht : 0 < T) (hp : Periodic X T) (hk : 0 < k) :
    Wave b T k (Perron.eig (ret b T k X)).1 X
      (fun t => (sol b T k X t).2.2) (fun t => (sol b T k X t).2.1)
      (fun t => (sol b T k X t).1) := by
  let v := (Perron.eig (ret b T k X)).2
  let σ := (Perron.eig (ret b T k X)).1
  let f := fun t => transition b (coeff k X) t v
  have d := transition_deriv b (cont_coeff (k := k) hc) v
  have h₀ : f 0 = v := transition_zero b (cont_coeff hc) v
  have per : Periodic (coeff k X) (k*T) := by
    intro s
    unfold coeff
    rw [neg_add,add_div,neg_div k (k*T),mul_div_cancel_left₀ _ hk.ne',← sub_eq_add_neg]
    exact hp.sub_eq _
  obtain ⟨hσ,hv,_,he⟩ := Perron.eig_spec (strong hb hb' hx hc ht hk)
  have hret : f (k*T) = σ • f 0 := by rw [h₀]; exact he
  obtain ⟨pos,shift⟩ := FloquetPower.extend hb hb' (fun s => hx (-s/k))
    (cont_coeff hc) (mul_pos hk ht) per hσ f d
    (by rw [h₀]; exact hv.nonneg) (by rw [h₀]; exact hv.ne_zero) hret
  constructor
  · intro t
    have h := pos (-k*t)
    exact ⟨h.2.2,h.2.1,h.1⟩
  · intro t
    have h : sol b T k X (t+T) = σ⁻¹ • sol b T k X t := by
      change f (-k*(t+T)) = σ⁻¹ • f (-k*t)
      conv_rhs => rw [show -k*t = -k*(t+T) + k*T by ring,shift]
      exact (inv_smul_smul₀ hσ.ne' _).symm
    rw [h]
    exact ⟨rfl,rfl,rfl⟩
  intro t
  have d' := ((d (-k*t)).scomp t ((hasDerivAt_id' t).const_mul (-k))).hasFDerivAt
  have hx' : coeff k X (-k*t) = X t := by
    unfold coeff
    congr 1
    field_simp
  refine ⟨d'.snd.snd.hasDerivAt.congr_deriv ?_,d'.snd.fst.hasDerivAt.congr_deriv ?_,
    d'.fst.hasDerivAt.congr_deriv ?_⟩ <;>
    simp only [hx'] <;> simp [minor,sol,p,v] <;> ring

#print axioms wave

/-- The factor order used for the adjoint is 1, 1-b, b. Its pairing
with a forward solution is strictly positive already at the initial point. -/
theorem Wave.identify {b T k r σ : ℝ} {X A B G w n z : Path}
    (a : Wave b T k σ X A B G) (hb : b ≤ 1/2) (ht : 0 < T) (hs : 0 < σ)
    (pos : 0 < w 0 ∧ 0 ≤ n 0 ∧ 0 ≤ z 0)
    (per : ∀ t, w (t+T) = r*w t ∧ n (t+T) = r*n t ∧ z (t+T) = r*z t)
    (eqs : ∀ t, HasDerivAt w (k * (n t - b*w t)) t ∧
      HasDerivAt n (k * (z t - (1-b)*n t)) t ∧ HasDerivAt z (k * (p b*X t*w t - z t)) t) :
    σ = r := by
  let c := 1-b
  let C : Path := fun t => n t + c*w t
  let D : Path := fun t => z t + c*n t + c*(c-b)*w t
  let L : Path := fun t => A t*w t + B t*C t + G t*D t
  have d (t : ℝ) : HasDerivAt L 0 t := by
    obtain ⟨dw,dn,dz⟩ := eqs t
    obtain ⟨da,db,dg⟩ := a.eqs t
    have dw' : HasDerivAt w (k*(C t-w t)) t := by
      apply dw.congr_deriv
      unfold C c
      ring
    have dc : HasDerivAt C (k*(D t-c*C t)) t := by
      apply (dn.add (dw.const_mul c)).congr_deriv
      unfold C D c
      ring
    have dd : HasDerivAt D (k*(p b*X t*w t-b*D t)) t := by
      apply ((dz.add (dn.const_mul c)).add (dw.const_mul (c*(c-b)))).congr_deriv
      unfold D c
      ring
    apply (((da.mul dw').add (db.mul dc)).add (dg.mul dd)).congr_deriv
    unfold c
    ring
  have mono := monotone_of_hasDerivAt_nonneg (f' := fun _ => 0) d (fun _ => le_rfl)
  have anti := antitone_of_hasDerivAt_nonpos (f' := fun _ => 0) d (fun _ => le_rfl)
  have hL : L T = L 0 := le_antisymm (anti ht.le) (mono ht.le)
  have h : L (0+T) = σ⁻¹ * r * L 0 := by
    obtain ⟨e,f,g⟩ := a.per 0
    obtain ⟨u,v,y⟩ := per 0
    unfold L C D
    rw [e,f,g,u,v,y]
    ring
  have posL : 0 < L 0 := by
    obtain ⟨ha,hb',hg⟩ := a.pos 0
    obtain ⟨hw,hn,hz⟩ := pos
    have hc : 0 < c := by unfold c; linarith only [hb]
    have hcb : 0 ≤ c-b := by unfold c; linarith only [hb]
    unfold L C D
    positivity
  rw [zero_add,hL] at h
  exact (inv_mul_eq_one₀ hs.ne').mp
    (mul_right_cancel₀ posL.ne' (h.symm.trans (one_mul _).symm))

theorem single {b T r : ℝ} {X : Path} (hb : 0 < b) (hb' : b ≤ 1/2)
    (hx : ∀ t, 0 < X t) (hc : Continuous X) (ht : 0 < T) (hp : Periodic X T)
    (w : HighGain.Minors b T r X) :
    ∃ A B G : Path, (∀ t, 0 < A t ∧ 0 < B t ∧ 0 < G t) ∧
      (∀ t, A (t+T) = r⁻¹ * A t ∧ B (t+T) = r⁻¹ * B t ∧ G (t+T) = r⁻¹ * G t) ∧
      ∀ t, HasDerivAt A (A t - (b*(1-b)*X t) * G t) t ∧
        HasDerivAt B ((1-b) * B t - A t) t ∧ HasDerivAt G (b * G t - B t) t := by
  have hb₁ : b < 1 := by linarith only [hb']
  have a := wave hb hb₁ hx hc ht hp one_pos
  have hs := (Perron.eig_spec (strong hb hb₁ hx hc ht one_pos)).1
  have h := a.identify hb' ht hs (w.pos 0) w.per
    (fun t => by simpa only [p,one_mul] using w.eqs t)
  rw [h] at a
  exact ⟨_,_,_,a.pos,a.per,fun t => by simpa only [p,one_mul] using a.eqs t⟩

#print axioms single

/- For a family on a fixed reference circle, augment the reversed solution
with the gain and time scale. Then all parameter values solve one autonomous
polynomial equation, giving continuity of the reversed return map. -/
private abbrev Full := (ℝ × ℝ) × State × State

private def dyn (b : ℝ) (y : Full) : Full :=
  ((0,0),(-y.1.1) • (field y.1.2 b y.2.1), y.1.1 • (minor b y.2.1.1 y.2.2))

private theorem lip (b : ℝ) : LocallyLipschitz (dyn b) := by
  have h : ContDiff ℝ 1 (dyn b) := by unfold dyn field minor; fun_prop
  exact h.locallyLipschitz

private structure Valid {b : ℝ} {M R : Path} (d : Family b M R) (z : ℝ) : Prop where
  k : 0 < d.scale z
  cm : ContinuousAt M z
  ck : ContinuousAt d.scale z
  cx : ∀ t, ContinuousAt d.X (z,t)
  cv : ContinuousAt d.v (z,0)
  ca : ContinuousAt d.a (z,0)
  dx : ∀ t, HasDerivAt (fun u => d.X (z,u)) (d.scale z * (d.v (z,t) * d.X (z,t))) t
  dv : ∀ t, HasDerivAt (fun u => d.v (z,u)) (d.scale z * d.a (z,t)) t
  da : ∀ t, HasDerivAt (fun u => d.a (z,u))
    (d.scale z * acc b (M z) (d.X (z,t)) (d.v (z,t)) (d.a (z,t))) t

private theorem Valid.cont {b z : ℝ} {M R : Path} {d : Family b M R} (h : Valid d z) :
    Continuous (fun t => d.X (z,t)) :=
  continuous_iff_continuousAt.mpr fun t => (h.dx t).continuousAt

private def aug {b : ℝ} {M R : Path} (d : Family b M R) (u : State) (z t : ℝ) : Full :=
  ((d.scale z,M z),(d.X (z,-t),d.v (z,-t),d.a (z,-t)),
    transition b (coeff (d.scale z) (fun s => d.X (z,s))) (d.scale z*t) u)

private theorem runs {b z : ℝ} {M R : Path} {d : Family b M R} (h : Valid d z) (u : State) :
    Shooting.Augmented.Runs (dyn b) (aug d u z) := by
  intro t _
  have dx := (h.dx (-t)).comp t (hasDerivAt_id' t).neg
  have dv := (h.dv (-t)).comp t (hasDerivAt_id' t).neg
  have da := (h.da (-t)).comp t (hasDerivAt_id' t).neg
  have dp : HasDerivAt (fun s => ((d.X (z,-s),d.v (z,-s),d.a (z,-s)) : State))
      ((-d.scale z) • field (M z) b (d.X (z,-t),d.v (z,-t),d.a (z,-t))) t := by
    apply (dx.prodMk (dv.prodMk da)).congr_deriv
    ext <;> simp only [field,acc,p,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  have d₁ := transition_deriv b (cont_coeff (k := d.scale z) h.cont) u (d.scale z*t)
  have h₁ : coeff (d.scale z) (fun s => d.X (z,s)) (d.scale z*t) = d.X (z,-t) := by
    unfold coeff
    rw [neg_div,mul_div_cancel_left₀ _ h.k.ne']
  have du := d₁.scomp t ((hasDerivAt_id' t).const_mul (d.scale z))
  rw [mul_one,h₁] at du
  exact (hasDerivAt_const t (d.scale z,M z)).prodMk (dp.prodMk du)

private theorem continuous_return {b : ℝ} {M R : Path} (d : Family b M R)
    (h : ∀ᶠ z in 𝓝 (0:ℝ), Valid d z) :
    ContinuousAt (fun z => ret b d.T (d.scale z) (fun t => d.X (z,t))) 0 := by
  let U := {z | Valid d z}
  have hU : U ∈ 𝓝 (0:ℝ) := h
  apply continuousAt_clm_apply.mpr
  intro u
  have init : ContinuousOn (fun z => aug d u z 0) U := by
    intro z hz
    change Valid d z at hz
    have hp : ContinuousAt (fun y : ℝ => (y,(0:ℝ))) z :=
      continuousAt_id.prodMk continuousAt_const
    have hi : ContinuousAt (fun y => ((d.scale y,M y),
        (d.X (y,0),d.v (y,0),d.a (y,0)),u)) z :=
      (hz.ck.prodMk hz.cm).prodMk
        (((hz.cx 0).comp (f := fun y : ℝ => (y,(0:ℝ))) hp).prodMk
          ((hz.cv.comp (f := fun y : ℝ => (y,(0:ℝ))) hp).prodMk (hz.ca.comp (f := fun y : ℝ => (y,(0:ℝ))) hp)) |>.prodMk continuousAt_const)
    have he : Set.EqOn (fun y => aug d u y 0)
        (fun y => ((d.scale y,M y),(d.X (y,0),d.v (y,0),d.a (y,0)),u)) U := by
      intro y hy
      change Valid d y at hy
      simp only [aug,neg_zero,mul_zero,transition_zero b (cont_coeff hy.cont)]
    exact hi.continuousWithinAt.congr he (he hz)
  have endmap := Shooting.Augmented.joint (lip b)
    (fun z hz => runs (show Valid d z from hz) u) init (continuous_const (y := d.T))
    (T := d.T) (fun _ _ => ⟨d.posT.le,le_rfl⟩)
  exact (endmap.snd.snd 0 h.self_of_nhds).continuousAt hU


private theorem minimum {f g : Path} {T c : ℝ} (ht : 0 < T) (hc : 0 < c)
    (per : Periodic f T) (der : ∀ t, HasDerivAt f (g t-c*f t) t) (hg : ∀ t, 0 < g t) :
    ∀ t, 0 < f t := by
  have cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (der t).continuousAt
  obtain ⟨s,_,h⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (le_add_of_nonneg_right ht.le : (0:ℝ) ≤ 0+T)) cont.continuousOn
  have hm (t : ℝ) : f s ≤ f t := by
    have mem : f t ∈ f '' Icc 0 (0+T) := by
      rw [per.image_Icc ht]
      exact mem_range_self t
    obtain ⟨u,hu,e⟩ := mem
    exact e ▸ isMinOn_iff.mp h u hu
  have hmin : IsLocalMin f s := Eventually.of_forall hm
  have e := sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (der s))
  have hs : 0 < f s := pos_of_mul_pos_right (e ▸ hg s) hc.le
  exact fun t => hs.trans_le (hm t)

private theorem initial_sign {b : ℝ} {M R : Path} (d : Family b M R) (hr : R 0 = 1) :
    ∀ᶠ z in 𝓝 (0:ℝ), 0 < d.w (z,0) ∧ 0 ≤ d.n (z,0) ∧ 0 ≤ d.r (z,0) := by
  have pos : 0 < p b := mul_pos d.hb (sub_pos.mpr d.hb')
  have r := minimum (g := fun t => p b*d.X (0,t)*d.w (0,t)) d.posT one_pos
    (d.perr.base_per hr)
    (fun t => by simpa only [one_mul,base] using d.hr.at_zero d.unit t)
    (fun t => mul_pos (mul_pos pos (d.pos t).1) (d.posw t))
  have n := minimum (g := base d.r) d.posT (sub_pos.mpr d.hb')
    (d.pern.base_per hr) (fun t => d.hn.at_zero d.unit t) r
  have h {F : Surface} (hs : Smooth F) (hp : 0 < base F 0) :
      ∀ᶠ z in 𝓝 (0:ℝ), 0 < F (z,0) :=
    continuousAt_const.eventually_lt (hs.diff 0).continuousAt hp
  filter_upwards [h d.sw (d.posw 0),h d.sn (n 0),h d.sr (r 0)] with z hw hn hz
  exact ⟨hw,hn.le,hz.le⟩

private theorem positive_X {b : ℝ} {M R : Path} (d : Family b M R) :
    ∀ᶠ z in 𝓝 (0:ℝ), ∀ t, 0 < d.X (z,t) := by
  have hl : ∀ᶠ z in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 (0+d.T), 0 < d.X (z,t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually (P := fun z t => 0 < d.X (z,t))
      (fun t _ => continuousAt_const.eventually_lt (d.sX t).continuousAt (d.pos t).1)
  filter_upwards [hl,d.perX] with z h hp
  intro t
  have mem : d.X (z,t) ∈ (fun u => d.X (z,u)) '' Icc 0 (0+d.T) := by
    rw [hp.image_Icc d.posT]
    exact mem_range_self t
  obtain ⟨u,hu,e⟩ := mem
  exact e ▸ h u hu

/-- The adjoints needed in the orientation identity follow from a smooth
physical family with a trough section. Only continuity at zero is needed
of the multiplier itself. -/
theorem forFamily {b : ℝ} {M R : Path} (d : Family b M R)
    (hb : b ≤ 1/2) (hm : 1 < M 0) (hr : R 0 = 1) (cR : ContinuousAt R 0)
    (cm : ContDiffAt ℝ 1 M 0) (ck : ContDiffAt ℝ 1 d.scale 0)
    (sx : ∀ᶠ z in 𝓝 (0:ℝ), ∀ t, ContDiffAt ℝ 2 d.X (z,t))
    (sv : ∀ᶠ z in 𝓝 (0:ℝ), ∀ t, ContDiffAt ℝ 2 d.v (z,t))
    (sa : ∀ᶠ z in 𝓝 (0:ℝ), ∀ t, ContDiffAt ℝ 2 d.a (z,t))
    (atTrough : ∀ᶠ z in 𝓝 (0:ℝ), d.v (z,0) = 0)
    (up : 0 < d.a (0,0)) (orient : vary d.X 0 < 0) : Nonempty (AdjointFamily d) := by
  have hk : ∀ᶠ z in 𝓝 (0:ℝ), 0 < d.scale z :=
    continuousAt_const.eventually_lt ck.continuousAt (by rw [d.unit]; exact one_pos)
  have h : ∀ᶠ z in 𝓝 (0:ℝ), Valid d z := by
    filter_upwards [hk,cm.eventually (by simp),ck.eventually (by simp),sx,sv,sa,
      d.hX,d.hv,d.ha] with z k m e x v a dx dv da
    exact ⟨k,m.continuousAt,e.continuousAt,fun t => (x t).continuousAt,
      (v 0).continuousAt,(a 0).continuousAt,dx,dv,da⟩
  let F := fun z => ret b d.T (d.scale z) (fun t => d.X (z,t))
  let Y := fun z => sol b d.T (d.scale z) (fun t => d.X (z,t))
  let A : Surface := fun q => (Y q.1 q.2).2.2
  let B : Surface := fun q => (Y q.1 q.2).2.1
  let G : Surface := fun q => (Y q.1 q.2).1
  have cy : ContinuousAt (fun z => Y z 0) 0 := by
    have hs : Perron.Strong (F 0).toLinearMap :=
      strong d.hb d.hb' (positive_X d).self_of_nhds h.self_of_nhds.cont d.posT hk.self_of_nhds
    have cf : ContinuousAt F 0 := continuous_return d h
    have ce : ContinuousAt (fun z => (Perron.eig (F z)).2) 0 :=
      ((Perron.smooth hs).continuousAt.comp cf).snd
    apply ce.congr_of_eventuallyEq
    filter_upwards [h] with z hz
    simp only [Y,sol,F,mul_zero,transition_zero b (cont_coeff hz.cont)]
  have hwave : ∀ᶠ z in 𝓝 (0:ℝ), Wave b d.T (d.scale z) (R z)
      (fun t => d.X (z,t)) (fun t => A (z,t)) (fun t => B (z,t)) (fun t => G (z,t)) := by
    filter_upwards [h,positive_X d,d.perX,initial_sign d hr,d.perw,d.pern,d.perr,
      d.hw,d.hn,d.hr] with z hz px per pos pw pn pr dw dn dr
    have a := wave d.hb d.hb' px hz.cont d.posT per hz.k
    have hs := (Perron.eig_spec (strong d.hb d.hb' px hz.cont d.posT hz.k)).1
    have e := a.identify (w := fun t => d.w (z,t)) (n := fun t => d.n (z,t))
      (z := fun t => d.r (z,t)) (r := R z) hb d.posT hs pos
      (fun t => ⟨pw t,pn t,pr t⟩) (fun t => ⟨dw t,dn t,dr t⟩)
    rw [e] at a
    exact a
  exact ⟨⟨A,B,G,hb,hm,hr,cR,cm,ck,sx,sv,sa,positive_X d,atTrough,up,orient,
    cy.snd.snd,cy.snd.fst,cy.fst,hwave.mono fun _ a => a.pos,
    hwave.mono fun _ a t => (a.per t).1,hwave.mono fun _ a t => (a.per t).2.1,
    hwave.mono fun _ a t => (a.per t).2.2,hwave.mono fun _ a t => (a.eqs t).1,
    hwave.mono fun _ a t => (a.eqs t).2.1,hwave.mono fun _ a t => (a.eqs t).2.2⟩⟩

#print axioms forFamily
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Orientation.AdjointFlow
