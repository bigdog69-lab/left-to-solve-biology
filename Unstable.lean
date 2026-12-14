import CompactWitness
import Exterior
import Transfer
import PhysicalFlow

/-!
# Continuation at an unstable cycle

Solve the three return equations for two section coordinates and the
return time, using the gain as parameter. At an unstable return the
transverse derivative has neither eigenvalue equal to one. Growth of
one fixed positive vector persists along this branch, so no regularity
hypothesis about the principal eigenvalue is needed.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Ascend
open Set Filter Topology Function Basins RoundNine

/-- Only the differential at a single positive return is used. -/
structure Germ {m b : ℝ} (c : Cycle m b) (T : ℝ) where
  φ : (ℝ × State) × ℝ → State
  D : ((ℝ × State) × ℝ) →L[ℝ] State
  solves : ∀ᶠ q in 𝓝 (m,c.state 0),
    Forward q.1 b (fun t => φ (q,t)) ∧ φ (q,0) = q.2
  deriv : HasStrictFDerivAt φ D ((m,c.state 0),T)

namespace Germ

theorem value {m b T : ℝ} {c : Cycle m b} (g : Germ c T) (t : ℝ) (ht : 0 ≤ t) :
    g.φ ((m,c.state 0),t) = c.state t :=
  g.solves.self_of_nhds.1.eq_on (fun s _ => c.deriv s) g.solves.self_of_nhds.2 t ht

/-- Uniqueness identifies the fixed-gain columns even when two different
choices of solution operator were made. -/
theorem fixed {m b r : ℝ} {c : Cycle m b} (s : SpectralJet c r) (g : Germ c s.T)
    (v : State) (t : ℝ) : g.D ((0,v),t) = s.D (v,t) := by
  let a := (c.state 0,s.T)
  let i (z : State × ℝ) := ((m,z.1),z.2)
  have hi := ((hasFDerivAt_const (𝕜 := ℝ) m a).prodMk
    (hasFDerivAt_fst (p := a))).prodMk (hasFDerivAt_snd (p := a))
  have h := g.deriv.hasFDerivAt.comp (f := i) a hi
  have eq : s.φ =ᶠ[𝓝 a] g.φ ∘ i := by
    have hq : Tendsto (fun z : State × ℝ => (m,z.1)) (𝓝 a) (𝓝 (m,c.state 0)) :=
      (continuousAt_const.prodMk continuousAt_fst).tendsto
    have hp : Tendsto Prod.fst (𝓝 a) (𝓝 (c.state 0)) := continuousAt_fst.tendsto
    have ht : Tendsto Prod.snd (𝓝 a) (𝓝 s.T) := continuousAt_snd.tendsto
    filter_upwards [hq.eventually g.solves,hp.eventually s.solves,
      ht.eventually (lt_mem_nhds s.posT)] with z hz hy hpos
    exact hy.1.eq_on hz.1 (hy.2.trans hz.2.symm) z.2 hpos.le
  exact DFunLike.congr_fun ((h.congr_of_eventuallyEq eq).unique s.deriv.hasFDerivAt) (v,t)

theorem time {m b r : ℝ} {c : Cycle m b} (s : SpectralJet c r) (g : Germ c s.T)
    (t : ℝ) : s.e (s.D (0,t)) = (0,t) := by
  have hv := g.deriv.hasFDerivAt.comp_hasDerivAt_of_eq s.T
    ((hasDerivAt_const s.T (m,c.state 0)).prodMk (hasDerivAt_id' s.T)) rfl
  have hv' := g.solves.self_of_nhds.1 s.T s.posT.le
  have ht : s.D (0,1) = field m b (c.state 0) := by
    rw [← g.fixed s]
    exact (hv.unique hv').trans (congrArg (field m b) ((g.value _ s.posT.le).trans s.period))
  calc
    _ = s.e (s.D (t • ((0,1) : State × ℝ))) := by simp
    _ = _ := by rw [map_smul,map_smul,ht,s.tangent]; simp

abbrev Z := Section × ℝ

def base {m b r : ℝ} {c : Cycle m b} (s : SpectralJet c r) (y : Section) : State :=
  s.e.symm (y,0) + c.state 0

theorem base_zero {m b r : ℝ} {c : Cycle m b} (s : SpectralJet c r) :
    base s 0 = c.state 0 := by
  change s.e.symm 0 + c.state 0 = _
  rw [map_zero,zero_add]

def residual {m b r : ℝ} {c : Cycle m b} (s : SpectralJet c r) (g : Germ c s.T)
    (p : ℝ × Z) : Z :=
  s.e (g.φ ((p.1,base s p.2.1),p.2.2) - base s p.2.1)

theorem residual_zero {m b r : ℝ} {c : Cycle m b} (s : SpectralJet c r) (g : Germ c s.T) :
    residual s g (m,0,s.T) = 0 := by
  simp only [residual,base_zero,g.value _ s.posT.le,s.period,sub_self,map_zero]

/-- The differential in section and time directions, omitting the
unneeded gain column. -/
theorem differential {m b r : ℝ} {c : Cycle m b} (s : SpectralJet c r) (g : Germ c s.T) :
    ∃ D : (ℝ × Z) →L[ℝ] Z, HasStrictFDerivAt (residual s g) D (m,0,s.T) ∧
    ∀ (y : Section) (t : ℝ), D (0,y,t) = s.e (s.D (s.e.symm (y,0),0)) + (0,t) - (y,0) := by
  let a : ℝ × Z := (m,0,s.T)
  let i (p : ℝ × Z) := ((p.1,base s p.2.1),p.2.2)
  have d := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := a)
  have d₁ := (s.e.symm.hasStrictFDerivAt.comp a (d.fst.prodMk
    (hasStrictFDerivAt_const (0:ℝ) a))).add_const (c.state 0)
  have d₂ := ((hasStrictFDerivAt_fst (𝕜 := ℝ) (p := a)).prodMk d₁).prodMk d.snd
  have di : HasStrictFDerivAt g.φ g.D (i a) := by
    simp only [i,a,base_zero]
    exact g.deriv
  have d₃ := s.e.hasStrictFDerivAt.comp a ((di.comp (f := i) a d₂).sub d₁)
  refine ⟨_,d₃,?_⟩
  intro y t
  change s.e (g.D ((0,s.e.symm (y,0)),t) - s.e.symm (y,0)) = _
  rw [g.fixed s,map_sub,s.e.apply_symm_apply,
    show (s.e.symm (y,0),t) = (s.e.symm (y,0),(0:ℝ)) + ((0 : State),t) by simp,
    map_add,map_add,g.time s]

theorem rigid {m b r : ℝ} {c : Cycle m b} (s : SpectralJet c r)
    (hr : 1 < r) (hdet : s.A*s.D₀-s.B*s.C < 1)
    (y : Section) (h : Transverse.block s.A s.B s.C s.D₀ y = y) : y = 0 := by
  have nz : (s.A-1)*(s.D₀-1) - s.B*s.C ≠ 0 := by
    intro eq
    have f : (r-1)*(r-(s.A*s.D₀-s.B*s.C)) = 0 := by
      linear_combination s.root - r * eq
    exact (mul_pos (sub_pos.mpr hr) (sub_pos.mpr (hdet.trans hr))).ne' f
  apply Transverse.invertible nz
  rw [map_zero]
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change s.A*y.1+s.B*y.2 = y.1 at h₁
  change s.C*y.1+s.D₀*y.2 = y.2 at h₂
  change ((s.A-1)*y.1+s.B*y.2,s.C*y.1+(s.D₀-1)*y.2) = ((0,0):Section)
  exact Prod.ext (by dsimp; linarith only [h₁]) (by dsimp; linarith only [h₂])

theorem returns {m b r : ℝ} {c : Cycle m b} (s : SpectralJet c r) (g : Germ c s.T)
    (hr : 1 < r) (hdet : s.A*s.D₀-s.B*s.C < 1) :
    ∃ (p : ℝ → State) (τ : ℝ → ℝ), p m = c.state 0 ∧ τ m = s.T ∧
      ContinuousAt p m ∧ ContinuousAt τ m ∧ ∀ᶠ x in 𝓝 m, g.φ ((x,p x),τ x) = p x := by
  obtain ⟨D,hD,eq⟩ := differential s g
  let A := D ∘L .inr ℝ ℝ Z
  have inj : Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    rintro ⟨y,t⟩ h
    change D (0,y,t) = 0 at h
    rw [eq,sub_eq_zero] at h
    have h₁ := congrArg Prod.fst h
    simp only [Prod.fst_add,s.transverse,add_zero] at h₁
    have hy := rigid s hr hdet y h₁
    subst y
    change s.e (s.D (s.e.symm 0,0)) + (0,t) = (0,0) at h
    rw [map_zero] at h
    change s.e (s.D 0) + (0,t) = (0,0) at h
    rw [map_zero,map_zero,zero_add] at h
    exact h
  have sur := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp inj
  have hi : A.IsInvertible :=
    ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv,rfl⟩
  let u := hD.implicitFunctionOfProdDomain hi
  have hu : u m = (0,s.T) :=
    (hD.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi).self_of_nhds.mp rfl
  have cu : ContinuousAt u m := (hD.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).continuousAt
  have cb : Continuous (base s) := by unfold base; fun_prop
  refine ⟨fun x => base s (u x).1,fun x => (u x).2,?_,?_,cb.continuousAt.comp cu.fst,cu.snd,?_⟩
  · simp only [hu,base_zero]
  · simp only [hu]
  filter_upwards [hD.eventually_apply_implicitFunctionOfProdDomain hi] with x hx
  rw [residual_zero] at hx
  exact sub_eq_zero.mp (s.e.injective (hx.trans (map_zero s.e).symm))

end Germ

open Shooting.Witness Perron

/-- Any fixed initial vector may be transported simultaneously on the
nearby trajectories. Get joint continuity from the seven-dimensional system. -/
theorem transported {m b T : ℝ} {c : Cycle m b} (g : Germ c T)
    (L : LinearIVP b) (w : State) :
    ∃ v : (ℝ × State) → ℝ → State,
      (∀ᶠ q in 𝓝 (m,c.state 0), v q 0 = w ∧
        ∀ t, 0 ≤ t → HasDerivAt (v q) (minor b (g.φ (q,t)).1 (v q t)) t) ∧
      ∀ t, 0 < t → ContinuousAt (fun z : (ℝ × State) × ℝ => (g.φ z,v z.1 z.2))
          ((m,c.state 0),t) := by
  let valid (q : ℝ × State) := Forward q.1 b (fun t => g.φ (q,t)) ∧ g.φ (q,0) = q.2
  have hl (q : ℝ × State) : ∃ v : ℝ → State, valid q →
      v 0 = w ∧ ∀ t, 0 ≤ t → HasDerivAt v (minor b (g.φ (q,t)).1 (v t)) t := by
    by_cases hq : valid q
    · obtain ⟨v,hv,hi⟩ := L (fun t => (g.φ (q,t)).1)
        (fun t ht => (hq.1 t ht).continuousAt.fst.continuousWithinAt) w
      exact ⟨v,fun _ => ⟨hi,hv⟩⟩
    · exact ⟨0,fun h => False.elim (hq h)⟩
  choose v hv using hl
  refine ⟨v,g.solves.mono hv,?_⟩
  intro s hs
  let a := ((m,c.state 0),s)
  let r : Set ((ℝ × State) × ℝ) := {z | valid z.1 ∧ z.2 ∈ Icc 0 (s+1)}
  have hr : r ∈ 𝓝 a := by
    have hf : Tendsto Prod.fst (𝓝 a) (𝓝 (m,c.state 0)) := continuousAt_fst.tendsto
    have ht : Tendsto Prod.snd (𝓝 a) (𝓝 s) := continuousAt_snd.tendsto
    exact inter_mem (hf.eventually g.solves) (ht.eventually (Icc_mem_nhds hs (lt_add_one s)))
  let F (z : (ℝ × State) × ℝ) (t : ℝ) : E := (z.1.1,g.φ (z.1,t),v z.1 t)
  have runs (z) (hz : z ∈ r) : Shooting.Augmented.Runs (dyn b) (F z) :=
    fun t ht => (hasDerivAt_const t z.1.1).prodMk
      ((hz.1.1 t ht).prodMk ((hv z.1 hz.1).2 t ht))
  have hi : ContinuousOn (fun z => F z 0) r := by
    have hc : Continuous (fun z : (ℝ × State) × ℝ => (z.1.1,z.1.2,w)) := by fun_prop
    apply hc.continuousOn.congr
    intro z hz
    simp only [F,hz.1.2,(hv z.1 hz.1).1]
  have hc := Shooting.Augmented.joint (lip b) runs hi continuous_snd (fun _ hz => hz.2)
  exact hc.snd.continuousAt hr

/-- The original minor witness is strictly increasing over the return
in each coordinate, even when the nonnegativity fields were weak. -/
theorem expands {m b T r : ℝ} {c : Cycle m b} (hb : 0 < b) (hb' : b < 1)
    (hT : 0 < T) (hr : 1 < r) (z : HighGain.Minors b T r c.x) :
    ∃ w : State, Pos w ∧ ∀ f : ℝ → State, f 0 = w →
      (∀ t, 0 ≤ t → HasDerivAt f (minor b (c.x t) (f t)) t) → Pos (f T - w) := by
  let V : ℝ → State := fun t => (z.x t,z.n t,z.r t)
  have hc : Continuous c.x :=
    continuous_iff_continuousAt.mpr fun t => (c.eqs.2.1 t).1.continuousAt
  have hd (t : ℝ) : HasDerivAt V (minor b (c.x t) (V t)) t := by
    obtain ⟨x,y,u⟩ := z.eqs t
    exact x.prodMk (y.prodMk u)
  have hv : 0 ≤ V 0 := ⟨(z.pos 0).1.le,(z.pos 0).2⟩
  have hn : V 0 ≠ 0 := fun e => (z.pos 0).1.ne' (congrArg Prod.fst e)
  have he : V T = r • V 0 := by
    obtain ⟨x,y,u⟩ := z.per 0
    rw [zero_add] at x y u
    exact Prod.ext x (Prod.ext y u)
  have hp : Pos (V T) :=
    FloquetPower.positive hb hb' (fun t => (c.eqs.1 t).1) V (fun t _ => hd t) hv hn T hT
  have hw : Pos (V 0) := by
    have h := hp.smul (inv_pos.mpr (zero_lt_one.trans hr))
    rwa [he,inv_smul_smul₀ (zero_lt_one.trans hr).ne'] at h
  refine ⟨V 0,hw,?_⟩
  intro f h0 df
  have eq : f T = V T := minor_eqOn hc (T := T)
    (fun t ht => df t ht.1) (fun t _ => hd t) h0 (right_mem_Icc.mpr hT.le)
  rw [eq,he]
  simpa only [sub_smul,one_smul] using hw.smul (sub_pos.mpr hr)

/-- Growth of even one positive vector over any return suffices. -/
theorem failure_of_growth {m b T : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (c : Cycle m b) (hT : 0 < T)
    (hp : ∀ t, c.x (t+T) = c.x t ∧ c.v (t+T) = c.v t ∧ c.a (t+T) = c.a t)
    (v : ℝ → State)
    (dv : ∀ t, 0 ≤ t → HasDerivAt v (minor b (c.x t) (v t)) t)
    (h₀ : Pos (v 0)) (hg : Pos (v T - v 0)) : ∃ r, cycles b m r ∧ 1 ≤ r := by
  have hc : Continuous c.x :=
    continuous_iff_continuousAt.mpr fun t => (c.eqs.2.1 t).1.continuousAt
  have hA := transition_strong hb hb' (fun t => (c.eqs.1 t).1) hc hT
  obtain ⟨r,w,_,hw,he⟩ := Perron.eigen hA
  have ev : transition b c.x T (v 0) = v T :=
    minor_eqOn hc (T := T) (fun t _ => transition_deriv b hc (v 0) t)
      (fun t ht => dv t ht.1) (transition_zero b hc (v 0)) (right_mem_Icc.mpr hT.le)
  have hr := dominates hA hw he h₀ (by exact ev.symm ▸ hg)
  apply FloquetPower.read hm hb hb' c hT hp hr.le (fun t => transition b c.x t w)
    (fun t _ => transition_deriv b hc w t)
  · rw [transition_zero b hc]; exact hw.nonneg
  · rw [transition_zero b hc]; exact hw.ne_zero
  rw [transition_zero b hc]; exact he

/-- Keep a strict sample below the initial value and the growth of a
fixed positive vector. Both conditions are open along the implicit curve. -/
theorem persists {m b r : ℝ} {c : Cycle m b} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (L : LinearIVP b) (s : SpectralJet c r) (g : Germ c s.T)
    (hr : 1 < r) (hdet : s.A*s.D₀-s.B*s.C < 1) (z : HighGain.Minors b s.T r c.x)
    (q : ℝ) (hq : 0 < q) (hlo : c.x q < c.x 0) :
    ∀ᶠ x in 𝓝 m, ∃ r', cycles b x r' ∧ 1 ≤ r' := by
  obtain ⟨p,τ,hp,hτ,cp,cτ,ret⟩ := g.returns s hr hdet
  obtain ⟨w,hw,grow⟩ := expands (c := c) hb hb' s.posT hr z
  obtain ⟨v,hv,hc⟩ := transported g L w
  let i (x : ℝ) := (x,p x)
  have ci : ContinuousAt i m := continuousAt_id.prodMk cp
  have hi : i m = (m,c.state 0) := by simp only [i,hp]
  have ti : Tendsto i (𝓝 m) (𝓝 (m,c.state 0)) := hi ▸ ci.tendsto
  have cf : ContinuousAt (fun x => (g.φ (i x,q)).1) m := by
    have h : ContinuousAt (fun z : (ℝ × State) × ℝ => (g.φ z).1) (i m,q) := by
      rw [hi]
      exact (hc _ hq).fst.fst
    exact h.comp (f := fun x => (i x,q)) (ci.prodMk continuousAt_const)
  have low : ∀ᶠ x in 𝓝 m, (g.φ (i x,q)).1 < (p x).1 :=
    cf.eventually_lt cp.fst (by simp only [hi,hp,g.value _ hq.le]; exact hlo)
  have cv : ContinuousAt (fun x => v (i x) (τ x) - w) m := by
    have h : ContinuousAt (fun z : (ℝ × State) × ℝ => v z.1 z.2) (i m,τ m) := by
      rw [hi,hτ]
      exact (hc _ s.posT).snd
    exact (h.comp (f := fun x => (i x,τ x)) (ci.prodMk cτ)).sub continuousAt_const
  have hvg : Pos (v (i m) (τ m) - w) := by
    rw [hi,hτ]
    refine grow _ hv.self_of_nhds.1 ?_
    intro t ht
    have d := hv.self_of_nhds.2 t ht
    rw [g.value t ht] at d
    exact d
  have start : ∀ᶠ x in 𝓝 m, 0 < (p x).1 :=
    continuousAt_const.eventually_lt cp.fst (by rw [hp]; exact (c.eqs.1 0).1)
  have finish : ∀ᶠ x in 𝓝 m, 0 < τ x :=
    continuousAt_const.eventually_lt cτ (by rw [hτ]; exact s.posT)
  filter_upwards [lt_mem_nhds hm,ti.eventually g.solves,ti.eventually hv,ret,low,
    hvg.eventually (f := fun x => v (i x) (τ x) - w) cv,start,finish] with x hx hf hvx he hl hg h₀ hT
  obtain ⟨d,hdi,hdp⟩ := Shooting.extend_return hb hb' hf.1
    (by rw [hf.2]; exact h₀) hT hq (he.trans hf.2.symm) (by rw [hf.2]; exact hl)
  have eq := hf.1.eq_on (show Forward x b d.state from fun t _ => d.deriv t) hdi.symm
  apply failure_of_growth hx hb hb' d hT hdp (v (i x))
  · intro t ht
    have d' := hvx.2 t ht
    rw [show g.φ (i x,t) = d.state t from eq t ht] at d'
    exact d'
  · rw [hvx.1]; exact hw
  rw [hvx.1]
  exact hg

/-- Normalize at a crest without changing the supplied multiplier. -/
theorem crest {m b r : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (h : cycles b m r) :
    ∃ (c : Cycle m b) (T q : ℝ), Shooting.fundamental c T ∧ c.v 0 = 0 ∧ m < c.x 0 ∧
      0 < q ∧ c.x q < c.x 0 ∧ Nonempty (HighGain.Minors b T r c.x) := by
  obtain ⟨c,T,hT,⟨z⟩⟩ := h
  obtain ⟨o,d,hL,ho,hx,_⟩ := Shooting.to_crest hm hb hb' c hT
  let a : Cycle m b := ⟨o.X,o.v,o.a,o.scalar hb⟩
  obtain ⟨s,hs⟩ := a.above hb hb'
  have high : m < o.X 0 := hs.trans_le (o.peak s)
  obtain ⟨q,hq,hlo⟩ := o.witness hb hb'
  have low := hlo.trans_lt (hm.trans high)
  have pos := lt_of_le_of_ne hq.1 (fun e => low.ne (by rw [e]))
  refine ⟨a,o.T,q,⟨o.posT,fun t => ⟨o.px t,o.pv t,o.pa t⟩,hL⟩,?_,high,pos,low,?_⟩
  · change m - o.Y 0 = 0
    rw [o.start,sub_self]
  · change Nonempty (HighGain.Minors b o.T r o.X)
    rw [ho,funext hx]
    exact ⟨z.translate d⟩

theorem germ {m b T : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (c : Cycle m b) (ht : 0 < T) : Nonempty (Germ c T) := by
  obtain ⟨φ,D,h,d⟩ := PhysicalFlow.joint (c := c) hm hb hb' ht
  exact ⟨⟨φ,D,h,d⟩⟩

/-- Enough for the maximum argument. The output multiplier belongs to
the least period, even if the implicit branch happens to return later. -/
theorem up {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2) :
    UpCharts (cycles b) := by
  intro m r hm h hr
  have hb₁ : b < 1 := by linarith only [hb']
  obtain ⟨c,T,q,hT,hv,hx,hq,hlo,⟨z⟩⟩ := crest hm hb hb₁ h
  have ha := ((Cone.crest hm hb hb₁ c.eqs hv).resolve_left (fun h => hx.not_ge h.1.le)).2
  obtain ⟨j⟩ := PhysicalFlow.jet hm hb hb₁ hT
  obtain ⟨s,hs,hd,_⟩ := Exterior.spectral_at hb hb' hT hv ha.ne z j
  obtain ⟨g⟩ := germ hm hb hb₁ c s.posT
  have det : s.A*s.D₀-s.B*s.C < 1 :=
    hd.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT.1))
  have hz : HighGain.Minors b s.T r c.x := hs.symm ▸ z
  have he := persists hm hb hb₁ (minor_forward b) s g hr det hz q hq hlo
  obtain ⟨x,⟨u,hu⟩,hgt⟩ :=
    ((he.filter_mono (nhdsWithin_le_nhds (s := Ioi m))).and self_mem_nhdsWithin).exists
  exact ⟨x,u,hgt,hu⟩

/-- Rephase at a minimum for the neutral argument, retaining both the
least period and the growth factor of the given witness. -/
theorem trough {m b r : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (h : cycles b m r) :
    ∃ (d : Cycle m b) (T : ℝ), Shooting.fundamental d T ∧ d.v 0 = 0 ∧
      0 < d.a 0 ∧ Nonempty (HighGain.Minors b T r d.x) := by
  obtain ⟨c,T,hT,⟨z⟩⟩ := h
  obtain ⟨o,k,_,_,hx,_⟩ := Shooting.to_crest hm hb hb' c hT
  obtain ⟨q,_,hlo⟩ := o.witness hb hb'
  have px : Periodic c.x T := fun t => (hT.2.1 t).1
  obtain ⟨s,_,hd,_,hmin⟩ := Phase.extrema (v := fun t => c.v t * c.x t) px hT.1
    (fun t => (c.eqs.2.1 t).1)
  have hv := (mul_eq_zero.mp hd).resolve_right (c.eqs.1 s).1.ne'
  have low : c.x s < m := (hmin (q+k)).1.trans_lt
    ((hx q).symm.trans_lt (hlo.trans_lt hm))
  have ha := ((Cone.crest hm hb hb' c.eqs hv).resolve_right (fun e => low.not_gt e.1)).2
  let X := Phase.move s c.x
  let V := Phase.move s c.v
  let A := Phase.move s c.a
  have per : ∀ t, X (t+T) = X t ∧ V (t+T) = V t ∧ A (t+T) = A t := by
    intro t
    simp only [X,V,A,Phase.move,add_right_comm t T s]
    exact hT.2.1 (t+s)
  have eq : ScalarCycle m b b 1 (1-b) X V A := by
    obtain ⟨pos,der,_,i,j,h⟩ := c.eqs
    refine ⟨fun t => pos (t+s),?_,⟨T,hT.1,per⟩,i-s,j-s,?_⟩
    · intro t
      obtain ⟨x,y,z'⟩ := der (t+s)
      exact ⟨x.comp_add_const _ _,y.comp_add_const _ _,z'.comp_add_const _ _⟩
    · simpa only [X,V,A,Phase.move,sub_add_cancel] using h
  let d : Cycle m b := ⟨X,V,A,eq⟩
  refine ⟨d,T,⟨hT.1,per,?_⟩,?_,?_,⟨z.translate s⟩⟩
  · intro S hS p
    apply hT.2.2 S hS
    intro t
    change ∀ u, X (u+S) = X u ∧ V (u+S) = V u ∧ A (u+S) = A u at p
    simpa only [X,V,A,Phase.move,show t-s+S+s = t+S by ring,sub_add_cancel] using p (t-s)
  · change c.v (0+s) = 0
    rw [zero_add,hv]
  · change 0 < c.a (0+s)
    rw [zero_add]
    exact ha

/-- A closing trough with expanding principal multiplier suffices even
if its return time is a multiple of the least period. -/
theorem read_return {b m T X a : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (hT : 0 < T) (hp : Positive m b (X,0,a)) (ha : 0 < a)
    (he : flow b m (X,0,a) T = (X,0,a))
    (hr : 1 < (Perron.eig (transfer b m (X,0,a) T)).1) :
    ∃ r : ℝ, cycles b m r ∧ 1 ≤ r := by
  let p : State := (X,0,a)
  let f := flow b m p
  obtain ⟨hf,hi⟩ := flow_exists hm hb hb' hp
  have change_point : ∃ s, 0 < s ∧ f s ≠ f 0 := by
    by_contra! h
    have eq : f =ᶠ[𝓝 T] fun _ => f 0 :=
      (lt_mem_nhds hT).mono fun t ht => h t ht
    have d : HasDerivAt f 0 T := (hasDerivAt_const T (f 0)).congr_of_eventuallyEq eq
    have e := (hf T hT.le).unique d
    rw [he] at e
    exact ha.ne' (congrArg (fun u : State => u.2.1) e)
  obtain ⟨s,hs,hn⟩ := change_point
  obtain ⟨d,hd,per⟩ := Shooting.extend_different hb hb' hf (by rw [hi]; exact hp.1)
    hT hs (he.trans hi.symm) hn
  have eq := hf.eq_on (show Forward m b d.state from fun t _ => d.deriv t) hd.symm
  let w := (eig (transfer b m p T)).2
  obtain ⟨_,hw,_,ev⟩ := eig_spec (transfer_strong hm hb hb' hp hT)
  apply FloquetPower.read hm hb hb' d hT per hr.le (fun t => transfer b m p t w)
  · intro t ht
    have dz := transfer_deriv hf w ht
    rw [eq t ht] at dz
    exact dz
  · rw [transfer_zero hf]
    exact hw.nonneg
  · rw [transfer_zero hf]
    exact hw.ne_zero
  rw [transfer_zero hf]
  exact ev

/-- For every gain cutoff above onset, the actual failing gains form a
compact set. All three forward and spectral inputs have been discharged. -/
theorem compact {lo b : ℝ} (hl : 1 < lo) (hb : 0 < b) (hb' : b ≤ 1/2) :
    IsCompact (FailingGains (cycles b) lo) := by
  have hb₁ : b < 1 := by linarith only [hb']
  refine Shooting.Witness.compact hl hb hb' ?_ (minor_forward b) ?_
  · exact fun m x z hm hx hz => ⟨_,flow_solves hb hb₁ m x z hm hx hz⟩
  intro m T ρ hm c hT hp hr v dv h₀ hn he
  exact FloquetPower.read hm hb hb₁ c hT hp hr v dv h₀ hn he

#print axioms Germ.returns
#print axioms persists
#print axioms up
#print axioms trough
#print axioms read_return
#print axioms compact
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Ascend
