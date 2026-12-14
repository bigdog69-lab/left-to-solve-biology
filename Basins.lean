import Reduction
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
For the reduced Wilhelm–Heinrich vector field we only need convergence
from the open quadrant v = 0, X > m, a < b m. Smith's Proposition 1.2 excludes
the two equilibrium stable branches there, since v = m − Y. A primitive
shows that the section meets *every* nonconstant positive cycle.

The inputs in Data are convergence on this section (Smith 1.1(c) and 1.2)
and the local implication from a strict multiplier bound to attraction.
The proof needs no assumed count of orbits, connectedness of the complement
of a stable manifold, or global basin properties.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Set Filter Function Topology Metric

abbrev State := ℝ × ℝ × ℝ

def field (m b : ℝ) (p : State) : State :=
  (p.2.1 * p.1, p.2.2, b * (1-b) * (m-p.2.1-p.1) - p.2.2)

/-- Forward solutions, with an arbitrary extension to negative times
that is differentiable at the initial point. -/
def Forward (m b : ℝ) (w : ℝ → State) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt w (field m b (w t)) t

/-- Actual cycles in the project reduction, without a choice of period. -/
structure Cycle (m b : ℝ) where
  x : Path
  v : Path
  a : Path
  eqs : ScalarCycle m b b 1 (1-b) x v a

def plane (m b : ℝ) : Set (ℝ × ℝ) := Ioi m ×ˢ Iio (b*m)
def start (p : ℝ × ℝ) : State := (p.1,0,p.2)

def Cycle.state {m b : ℝ} (c : Cycle m b) (t : ℝ) : State := (c.x t,c.v t,c.a t)

/-- Ordinary convergence to the compact orbit as a set. -/
def Tends {m b : ℝ} (w : ℝ → State) (c : Cycle m b) : Prop :=
  ∀ U : Set State, IsOpen U → range c.state ⊆ U → ∀ᶠ t in atTop, w t ∈ U

def Attracts {m b : ℝ} (c : Cycle m b) : Prop :=
  ∃ U : Set State, IsOpen U ∧ range c.state ⊆ U ∧
    ∀ w, Forward m b w → w 0 ∈ U → Tends w c

/-- The only external dynamical inputs to the global step. -/
structure Data (m b : ℝ) (C : ℝ → ℝ → Prop) : Prop where
  smith : ∀ p ∈ plane m b, ∃ (w : ℝ → State) (c : Cycle m b),
    Forward m b w ∧ w 0 = start p ∧ Tends w c
  stability : ∀ c : Cycle m b, ∃ r : ℝ, C m r ∧ (r < 1 → Attracts c)

theorem field_lipschitz (m b : ℝ) : LocallyLipschitz (field m b) := by
  have hs : ContDiff ℝ 1 (field m b) := by unfold field; fun_prop
  exact hs.locallyLipschitz

theorem Forward.cont {m b : ℝ} {f : ℝ → State} (hf : Forward m b f) {T : ℝ} :
    ContinuousOn f (Icc 0 T) :=
  fun t ht => (hf t ht.1).continuousAt.continuousWithinAt

theorem Forward.shift {m b : ℝ} {f : ℝ → State} (hf : Forward m b f) {s : ℝ} (hs : 0 ≤ s) :
    Forward m b (fun t => f (t+s)) :=
  fun t ht => (hf _ (add_nonneg ht hs)).comp_add_const t s

theorem Forward.eq_on {m b : ℝ} {f g : ℝ → State} (hf : Forward m b f) (hg : Forward m b g) (he : f 0 = g 0) :
    ∀ t, 0 ≤ t → f t = g t := by
  intro t ht
  let K := f '' Icc 0 t ∪ g '' Icc 0 t
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hf.cont).union
    (isCompact_Icc.image_of_continuousOn hg.cont)
  obtain ⟨_, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    (field_lipschitz m b).locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field m b) (s := fun _ => K)
    (fun _ _ => hL) hf.cont (fun u hu => (hf u hu.1).hasDerivWithinAt)
    (fun u hu => Or.inl (mem_image_of_mem f (Ico_subset_Icc_self hu)))
    hg.cont (fun u hu => (hg u hu.1).hasDerivWithinAt)
    (fun u hu => Or.inr (mem_image_of_mem g (Ico_subset_Icc_self hu))) he
    (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)

/-- Finite-time continuity in initial conditions for any two forward solutions.
The first hitting time keeps the comparison in a compact ball. -/
theorem Forward.uniform {m b : ℝ} {f : ℝ → State} (hf : Forward m b f) {T ε : ℝ} (_hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ → State, Forward m b g →
      dist (g 0) (f 0) < δ → ∀ t ∈ Icc 0 T, dist (g t) (f t) < ε := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.cont (T := T))
  let S : Set State := closedBall 0 (M+ε)
  have hS : IsCompact S := isCompact_closedBall _ _
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    (field_lipschitz m b).locallyLipschitzOn
  refine ⟨ε / Real.exp (K*T), div_pos hε (Real.exp_pos _), ?_⟩
  intro g hg hδ t ht
  by_contra! hbad
  let B := Icc 0 T ∩ (fun t => dist (g t) (f t)) ⁻¹' Ici ε
  have hB : IsCompact B :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).of_isClosed_subset
      ((continuous_dist.comp_continuousOn (hg.cont.prodMk hf.cont)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨s, ⟨hs, hs'⟩, hmin⟩ := hB.exists_isMinOn
    ⟨t, ht, hbad⟩ continuousOn_id
  change ε ≤ dist (g s) (f s) at hs'
  have hfin (t : ℝ) (ht : t ∈ Ico 0 s) : f t ∈ S := by
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    exact (hM t ⟨ht.1, ht.2.le.trans hs.2⟩).trans (le_add_of_nonneg_right hε.le)
  have hgin (t : ℝ) (ht : t ∈ Ico 0 s) : g t ∈ S := by
    have hsmall : dist (g t) (f t) < ε := by
      by_contra! hn
      exact ht.2.not_ge (isMinOn_iff.mp hmin t ⟨⟨ht.1, ht.2.le.trans hs.2⟩, hn⟩)
    apply mem_closedBall.mpr
    apply (dist_triangle _ (f t) _).trans
    rw [dist_zero_right, add_comm M]
    exact add_le_add hsmall.le (hM t ⟨ht.1, ht.2.le.trans hs.2⟩)
  have hbound := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ => field m b) (s := fun _ => S) (fun _ _ => hK)
    hg.cont (fun u hu => (hg u hu.1).hasDerivWithinAt) hgin
    hf.cont (fun u hu => (hf u hu.1).hasDerivWithinAt) hfin
    le_rfl s ⟨hs.1, le_rfl⟩
  rw [sub_zero] at hbound
  have cmp : Real.exp (K*s) ≤ Real.exp (K*T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg)
  exact ((lt_div_iff₀ (Real.exp_pos _)).mp hδ).not_ge
    (hs'.trans (hbound.trans (mul_le_mul_of_nonneg_left cmp dist_nonneg)))

theorem Forward.near {m b : ℝ} {f : ℝ → State} (hf : Forward m b f) {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ → State, Forward m b g →
      dist (g 0) (f 0) < δ → dist (g T) (f T) < ε := by
  obtain ⟨δ,hδ,h⟩ := hf.uniform hT hε
  exact ⟨δ,hδ,fun g hg he => h g hg he T ⟨hT,le_rfl⟩⟩

namespace Cycle

theorem deriv {m b : ℝ} (c : Cycle m b) (t : ℝ) : HasDerivAt c.state (field m b (c.state t)) t := by
  obtain ⟨hx,hv,ha⟩ := c.eqs.2.1 t
  apply (hx.prodMk (hv.prodMk ha)).congr_deriv
  simp only [field,state,Prod.mk.injEq,true_and]
  ring

theorem compact {m b : ℝ} (c : Cycle m b) : IsCompact (range c.state) := by
  obtain ⟨T,hT,per⟩ := c.eqs.2.2.1
  have hp : Periodic c.state T := by
    intro t
    simp only [state, (per t).1, (per t).2.1, (per t).2.2]
  have hc : Continuous c.state := continuous_iff_continuousAt.mpr fun t =>
    (c.deriv t).continuousAt
  rw [← hp.image_Icc hT 0]
  exact isCompact_Icc.image hc

/-- Two actual periodic trajectories meeting at one point differ by a
time translation. Compactness supplies a common Lipschitz bound. -/
theorem shift_of_meet {m b : ℝ} (c : Cycle m b) (d : Cycle m b) (h : (range c.state ∩ range d.state).Nonempty) :
    ∃ τ : ℝ, ∀ t, c.state t = d.state (t+τ) := by
  obtain ⟨p, ⟨s, hs⟩, ⟨u,hu⟩⟩ := h
  obtain ⟨_,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (c.compact.union d.compact) (field_lipschitz m b).locallyLipschitzOn
  have he : c.state s = d.state (s + (u-s)) := by
    rw [add_sub_cancel,hs,hu]
  have eq := ODE_solution_unique_univ (v := fun _ => field m b)
    (s := fun _ => range c.state ∪ range d.state)
    (f := c.state) (g := fun t => d.state (t+(u-s))) (fun _ => hL)
    (fun t => ⟨c.deriv t,Or.inl (mem_range_self t)⟩)
    (fun t => ⟨(d.deriv _).comp_add_const t (u-s),Or.inr (mem_range_self _)⟩) he
  exact ⟨u-s, fun t => congrFun eq t⟩

private theorem constant_of_mono {w : Path} {T : ℝ} (hT : 0 < T)
    (hp : Periodic w T) (hw : Monotone w) : ∀ t, w t = w 0 := by
  have h (s t : ℝ) : w s ≤ w t := by
    obtain ⟨r,hr,he⟩ := hp.exists_mem_Ioc hT t s
    rw [he]
    exact hw hr.1.le
  exact fun t => le_antisymm (h _ _) (h _ _)

/-- The maximum of the first concentration is above m. This does not
use uniqueness of the crest or an estimate on the period. -/
theorem above {m b : ℝ} (c : Cycle m b) (hb : 0 < b) (hb' : b < 1) : ∃ t : ℝ, m < c.x t := by
  by_contra! hlow
  obtain ⟨hpos,der,⟨T,hT,per⟩,s,t,ne⟩ := c.eqs
  let p := b*(1-b)
  have hp : 0 < p := mul_pos hb (sub_pos.mpr hb')
  let w := fun t => c.a t + c.v t + p*Real.log (c.x t)
  have pw : Periodic w T := by
    intro t
    simp only [w, (per t).1, (per t).2.1, (per t).2.2]
  have dw (s : ℝ) : HasDerivAt w (p*(m-c.x s)) s := by
    obtain ⟨hx,hv,ha⟩ := der s
    have hy : HasDerivAt (fun t => Real.log (c.x t)) (c.v s) s := by
      apply (hx.log (hpos s).1.ne').congr_deriv
      exact mul_div_cancel_right₀ _ (hpos s).1.ne'
    apply ((ha.add hv).add (hy.const_mul p)).congr_deriv
    unfold p
    ring
  have hw := constant_of_mono hT pw (monotone_of_hasDerivAt_nonneg dw
    (fun t => mul_nonneg hp.le (sub_nonneg.mpr (hlow t))))
  have hx (s : ℝ) : c.x s = m := by
    have hd := dw s
    have hw' : w = fun _ => w 0 := funext hw
    rw [hw'] at hd
    exact (sub_eq_zero.mp ((mul_eq_zero.mp
      (hd.unique (hasDerivAt_const s (w 0)))).resolve_left hp.ne')).symm
  have hv (s : ℝ) : c.v s = 0 := by
    have hd := (der s).1
    have hx' : c.x = fun _ => m := funext hx
    have hz : HasDerivAt c.x 0 s := hx'.symm ▸ hasDerivAt_const s m
    exact (mul_eq_zero.mp (hd.unique hz)).resolve_right (hpos s).1.ne'
  have ha (s : ℝ) : c.a s = 0 := by
    have hd := (der s).2.1
    rw [show c.v = fun _ => 0 from funext hv] at hd
    exact hd.unique (hasDerivAt_const s 0)
  simp only [hx,hv,ha,ne_eq,not_true_eq_false,or_self] at ne

theorem meets_plane {m b : ℝ} (c : Cycle m b) (hb : 0 < b) (hb' : b < 1) :
    ∃ p ∈ plane m b, ∃ s : ℝ, c.state s = start p := by
  obtain ⟨t, ht⟩ := c.above hb hb'
  obtain ⟨T,hT,per⟩ := c.eqs.2.2.1
  have hp : Periodic c.x T := fun t => (per t).1
  have hx : Continuous c.x := continuous_iff_continuousAt.mpr fun t =>
    (c.eqs.2.1 t).1.continuousAt
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_add_of_nonneg_right hT.le : (0:ℝ) ≤ 0+T)) hx.continuousOn
  have top (t : ℝ) : c.x t ≤ c.x s := by
    obtain ⟨r,hr,he⟩ := hp.exists_mem_Ioc hT t 0
    rw [he]
    exact isMaxOn_iff.mp hs r ⟨hr.1.le,hr.2⟩
  have hlocal : IsLocalMax c.x s := Filter.Eventually.of_forall top
  have hz := (mul_eq_zero.mp (hlocal.hasDerivAt_eq_zero (c.eqs.2.1 s).1)).resolve_right
    (c.eqs.1 s).1.ne'
  have ha := (c.eqs.1 s).2.2
  rw [hz, sub_zero] at ha
  exact ⟨(c.x s,c.a s), ⟨ht.trans_le (top t),ha⟩,s,by simp [state,start,hz]⟩

end Cycle

/-- Points of the open quadrant with a trajectory converging to this orbit. -/
def basin {m b : ℝ} (c : Cycle m b) : Set (ℝ × ℝ) :=
  {p | p ∈ plane m b ∧ ∃ w, Forward m b w ∧ w 0 = start p ∧ Tends w c}

theorem represented {m b : ℝ} (c : Cycle m b) (hb : 0 < b) (hb' : b < 1) :
    (plane m b ∩ basin c).Nonempty := by
  obtain ⟨p,hp,s,hs⟩ := c.meets_plane hb hb'
  refine ⟨p,hp,hp,fun t => c.state (t+s),?_,?_,?_⟩
  · exact fun t _ => (c.deriv _).comp_add_const t s
  · simpa only [zero_add] using hs
  · exact fun _ _ hU => Eventually.of_forall (fun t => hU (mem_range_self _))

theorem intersection {m b : ℝ} {c d : Cycle m b} (h : (basin c ∩ basin d).Nonempty) :
    (range c.state ∩ range d.state).Nonempty := by
  obtain ⟨_,⟨_,f,hf,hf0,cf⟩,_,g,hg,hg0,cg⟩ := h
  have he := hf.eq_on hg (hf0.trans hg0.symm)
  by_contra hn
  obtain ⟨U,V,hU,hV,hc,hd,hdis⟩ := normal_separation c.compact.isClosed d.compact.isClosed
    (not_not.mp (not_disjoint_iff_nonempty_inter.not.mpr hn))
  obtain ⟨t, ⟨ht,ht'⟩,ht0⟩ := (((cf U hU hc).and (cg V hV hd)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  rw [← he t ht0] at ht'
  exact Set.disjoint_left.mp hdis ht ht'

theorem equal_image {m b : ℝ} {c d : Cycle m b} (h : (basin c ∩ basin d).Nonempty) :
    range c.state = range d.state := by
  obtain ⟨τ,hτ⟩ := c.shift_of_meet d (intersection h)
  ext p
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s+τ,(hτ s).symm⟩
  · rintro ⟨s,rfl⟩
    exact ⟨s-τ,by rw [hτ,sub_add_cancel]⟩

theorem open_basin_of_cover {m b : ℝ}
    (cover : ∀ p ∈ plane m b, ∃ (w : ℝ → State) (c : Cycle m b),
      Forward m b w ∧ w 0 = start p ∧ Tends w c)
    (c : Cycle m b) (ha : Attracts c) :
    IsOpen (basin c) := by
  obtain ⟨U,hU,hc,hat⟩ := ha
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hp,f,hf,hf0,cf⟩
  obtain ⟨T,hfT,hT⟩ := ((cf U hU hc).and (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨ε,hε,hin⟩ := Metric.isOpen_iff.mp hU _ hfT
  obtain ⟨δ,hδ,hclose⟩ := hf.near hT hε
  have hplane : IsOpen (plane m b) := isOpen_Ioi.prod isOpen_Iio
  have hstart : Continuous start :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hsmall : ∀ᶠ q in 𝓝 p, start q ∈ ball (f 0) δ :=
    hstart.continuousAt (by rw [hf0]; exact ball_mem_nhds _ hδ)
  filter_upwards [hplane.mem_nhds hp,hsmall] with q hq hnear
  obtain ⟨g,_,hg,hg0,_⟩ := cover q hq
  have hgT : g T ∈ U := hin (hclose g hg (by rw [hg0]; exact mem_ball.mp hnear))
  have htends := hat _ (hg.shift hT) (by simpa using hgT)
  refine ⟨hq,g,hg,hg0,?_⟩
  intro V hV hv
  obtain ⟨s,hs⟩ := eventually_atTop.mp (htends V hV hv)
  apply eventually_atTop.mpr
  refine ⟨s+T, fun t ht => ?_⟩
  simpa only [sub_add_cancel] using hs (t-T) (le_sub_iff_add_le.mpr ht)

theorem open_basin {m b : ℝ} {C : ℝ → ℝ → Prop} (h : Data m b C) (c : Cycle m b) (ha : Attracts c) :
    IsOpen (basin c) :=
  open_basin_of_cover h.smith c ha

theorem reduced_of_cover {m b : ℝ} (hb : 0 < b) (hb' : b < 1)
    (cover : ∀ p ∈ plane m b, ∃ (w : ℝ → State) (c : Cycle m b),
      Forward m b w ∧ w 0 = start p ∧ Tends w c)
    (attracts : ∀ c : Cycle m b, Attracts c) : Reduced m b := by
  have op (c : Cycle m b) : IsOpen (basin c) := open_basin_of_cover cover c (attracts c)
  obtain ⟨_,c,_⟩ := cover (m+1,b*m-1) ⟨lt_add_one m, sub_lt_self (b*m) one_pos⟩
  let V := ⋃ d : Cycle m b, ⋃ (_ : range c.state ≠ range d.state), basin d
  have hV : IsOpen V := isOpen_iUnion fun d => isOpen_iUnion fun _ => op d
  have hdis : Disjoint (basin c) V := by
    apply Set.disjoint_left.mpr
    intro p hp hv
    obtain ⟨d,hd⟩ := mem_iUnion.mp hv
    obtain ⟨hne,hd'⟩ := mem_iUnion.mp hd
    exact hne (equal_image ⟨p,hp,hd'⟩)
  have cover : plane m b ⊆ basin c ∪ V := by
    intro p hp
    obtain ⟨w,d,hw,hw0,hd⟩ := cover p hp
    by_cases eq : range c.state = range d.state
    · exact Or.inl ⟨hp,w,hw,hw0,fun U hU hu => hd U hU (eq ▸ hu)⟩
    · exact Or.inr (mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨eq,hp,w,hw,hw0,hd⟩⟩)
  have hcon : IsPreconnected (plane m b) := isPreconnected_Ioi.prod isPreconnected_Iio
  have hall := hcon.subset_left_of_subset_union (op c) hV hdis cover (represented c hb hb')
  refine ⟨c.x,c.v,c.a,c.eqs,?_⟩
  intro x v a hx
  let d : Cycle m b := ⟨x,v,a,hx⟩
  obtain ⟨p,hp,hp'⟩ := represented d hb hb'
  obtain ⟨τ,hτ⟩ := d.shift_of_meet c (intersection ⟨p,hp',hall hp⟩)
  exact ⟨τ,fun t => by simpa only [Cycle.state,d, Prod.mk.injEq] using hτ t⟩

theorem reduced {m b : ℝ} {C : ℝ → ℝ → Prop} (hb : 0 < b) (hb' : b < 1) (h : Data m b C)
    (strict : ∀ s, C m s → s < 1) : Reduced m b := by
  apply reduced_of_cover hb hb' h.smith
  intro c
  obtain ⟨s,hs,ha⟩ := h.stability c
  exact ha (strict s hs)

theorem failure {m b : ℝ} {C : ℝ → ℝ → Prop} (_hm : 1 < m) (hb : 0 < b) (hb' : b < 1) (h : Data m b C)
    (hbad : ¬Reduced m b) : ∃ s : ℝ, C m s ∧ 1 ≤ s := by
  by_contra! hgood
  exact hbad (reduced hb hb' h hgood)

#print axioms Forward.eq_on
#print axioms Forward.near
#print axioms Cycle.meets_plane
#print axioms Cycle.shift_of_meet
#print axioms open_basin
#print axioms intersection
#print axioms reduced
#print axioms failure

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
