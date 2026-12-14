import Turning
import Orbit

/-!
# A periodic orbit in a compact invariant set

On a complete trajectory through a maximum of X, take two consecutive
troughs bracketing that maximum. Compare their heights. In one ordering
the two rising arcs cross in the X,v projection. In the other ordering
the two falling arcs cross. Injectivity of the projection supplies a
repetition of the actual state at two distinct times.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Set Filter Function Topology Metric

namespace Crossing

/-- Two increasing arcs with endpoints on the same horizontal line. -/
private theorem crossing {X v : Path} {l h p q : ℝ}
    (cx : Continuous X) (cv : Continuous v)
    (a : l < h) (d : p < q) (sep : h < p)
    (ax : ∀ t ∈ Ioo l h, 0 < deriv X t)
    (bx : ∀ t ∈ Ioo p q, 0 < deriv X t)
    (vl : v l = 0) (vq : v q = 0)
    (va : ∀ t ∈ Icc l h, 0 ≤ v t) (vb : ∀ t ∈ Icc p q, 0 ≤ v t)
    (lo : X p ≤ X l) (hi : X q ≤ X h) (mid : X l ≤ X q) :
    ∃ s t : ℝ, s < t ∧ X s = X t ∧ v s = v t := by
  have ia : InjOn X (Icc l h) :=
    (strictMonoOn_of_deriv_pos (convex_Icc _ _) cx.continuousOn
      (by rwa [interior_Icc])).injOn
  have ib : InjOn X (Icc p q) :=
    (strictMonoOn_of_deriv_pos (convex_Icc _ _) cx.continuousOn
      (by rwa [interior_Icc])).injOn
  have sa : Icc (X l) (X q) ⊆ X '' Icc l h :=
    (Icc_subset_Icc le_rfl hi).trans (intermediate_value_Icc a.le cx.continuousOn)
  have sb : Icc (X l) (X q) ⊆ X '' Icc p q :=
    (Icc_subset_Icc lo le_rfl).trans (intermediate_value_Icc d.le cx.continuousOn)
  obtain ⟨x,ha,hx⟩ := sa (right_mem_Icc.mpr mid)
  obtain ⟨y,hb,hy⟩ := sb (left_mem_Icc.mpr mid)
  obtain ⟨s,hs,t,ht,eq,ev⟩ := Cone.crossing cx cv isCompact_Icc isCompact_Icc
    ia ib mid sa sb
    ⟨l,left_mem_Icc.mpr a.le,y,hb,rfl,hy,vl.trans_le (vb y hb)⟩
    ⟨q,right_mem_Icc.mpr d.le,x,ha,rfl,hx,vq.trans_le (va x ha)⟩
  exact ⟨s,t,hs.2.trans_lt (sep.trans_le ht.1),eq,ev⟩

private theorem sides {v : Path} {l r a c : ℝ} (lt : l < r)
    (vl : v l = 0) (vr : v r = 0)
    (dl : HasDerivAt v a l) (dr : HasDerivAt v c r)
    (pos : ∀ t ∈ Ioo l r, 0 < v t) :
    0 ≤ a ∧ c ≤ 0 ∧ ∀ t ∈ Icc l r, 0 ≤ v t := by
  refine ⟨?_,?_,?_⟩
  · apply ge_of_tendsto dl.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr lt))] with x hx hy
    change 0 < x at hx
    change x < r-l at hy
    simp only [smul_eq_mul,vl,sub_zero]
    exact (mul_pos (inv_pos.mpr hx) (pos _ ⟨lt_add_of_pos_right l hx,
      by linarith only [hy]⟩)).le
  · apply le_of_tendsto dr.tendsto_slope_zero_left
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (sub_neg.mpr lt))] with x hx hy
    change x < 0 at hx
    change l-r < x at hy
    simp only [smul_eq_mul,vr,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hx.le)
      (pos _ ⟨by linarith only [hy],by linarith only [hx]⟩).le
  intro t ht
  rcases ht.1.eq_or_lt with e|lt'
  · rw [← e,vl]
  rcases ht.2.eq_or_lt with e|lt''
  · rw [e,vr]
  exact (pos t ⟨lt',lt''⟩).le

/-- Classify one interval between consecutive zeros. -/
private theorem classify {X v a : Path} {m l r : ℝ}
    (dx : ∀ t, HasDerivAt X (v t*X t) t) (dv : ∀ t, HasDerivAt v (a t) t)
    (px : ∀ t, 0 < X t)
    (side : ∀ t, v t = 0 → (X t < m ∧ 0 < a t) ∨ (m < X t ∧ a t < 0))
    (lt : l < r) (vl : v l = 0) (vr : v r = 0) (miss : ∀ t ∈ Ioo l r, v t ≠ 0) :
    (X l < m ∧ m < X r ∧ (∀ t ∈ Ioo l r, 0 < deriv X t) ∧ (∀ t ∈ Icc l r, 0 ≤ v t)) ∨
    (m < X l ∧ X r < m ∧ (∀ t ∈ Ioo l r, 0 < deriv (fun u => -X u) t) ∧
      (∀ t ∈ Icc l r, 0 ≤ -v t)) := by
  have cv : ContinuousOn v (Ioo l r) :=
    fun t _ => (dv t).continuousAt.continuousWithinAt
  have no : (0:ℝ) ∉ v '' Ioo l r := by
    rintro ⟨t,ht,he⟩
    exact miss t ht he
  obtain ⟨y,hy⟩ := nonempty_Ioo.mpr lt
  rcases le_total 0 (v y) with pos|neg
  · have hv : ∀ t ∈ Ioo l r, 0 < v t := fun t ht => lt_of_not_ge fun hn => no
      (isPreconnected_Ioo.intermediate_value ht hy cv ⟨hn,pos⟩)
    obtain ⟨al,ar,nn⟩ := sides lt vl vr (dv l) (dv r) hv
    refine Or.inl ⟨((side l vl).resolve_right fun u => al.not_gt u.2).1,
      ((side r vr).resolve_left fun u => ar.not_gt u.2).1,?_,nn⟩
    intro t ht
    rw [(dx t).deriv]
    exact mul_pos (hv t ht) (px t)
  have hv : ∀ t ∈ Ioo l r, 0 < -v t := fun t ht => neg_pos.mpr (lt_of_not_ge fun hn => no
    (isPreconnected_Ioo.intermediate_value hy ht cv ⟨neg,hn⟩))
  obtain ⟨al,ar,nn⟩ := sides (v := fun t => -v t) lt (by simp [vl]) (by simp [vr])
    (dv l).neg (dv r).neg hv
  refine Or.inr ⟨((side l vl).resolve_left fun u => al.not_gt (neg_neg_of_pos u.2)).1,
    ((side r vr).resolve_right fun u => ar.not_gt (neg_pos.mpr u.2)).1,?_,nn⟩
  intro t ht
  change 0 < deriv (-X) t
  rw [(dx t).neg.deriv,← neg_mul]
  exact mul_pos (hv t ht) (px t)

private theorem repeat_at_max {m b : ℝ} {K : Set State} (h : Invariant m b K)
    (hm : 0 < m) (hb : 0 < b) (hb' : b < 1)
    (g : ℝ → State) (hg : ∀ t, g t ∈ K) (dg : ∀ t, HasDerivAt g (field m b (g t)) t)
    (top : ∀ t, (g t).1 ≤ (g 0).1) :
    (∃ u v, (g u).1 ≠ (g v).1) ∧ (∃ u v, u < v ∧ g u = g v) := by
  let X := fun t => (g t).1
  let v := fun t => (g t).2.1
  let a := fun t => (g t).2.2
  have dx (t : ℝ) : HasDerivAt X (v t*X t) t := by
    apply (dg t).hasFDerivAt.fst.hasDerivAt.congr_deriv
    simp [field,X,v]
  have dv (t : ℝ) : HasDerivAt v (a t) t := by
    apply (dg t).hasFDerivAt.snd.fst.hasDerivAt.congr_deriv
    simp [field,a]
  have cx : Continuous X := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun t => (dv t).continuousAt
  have px (t : ℝ) : 0 < X t := (h.pos _ (hg t)).1
  have side (t : ℝ) (e : v t = 0) : (X t < m ∧ 0 < a t) ∨ (m < X t ∧ a t < 0) :=
    h.crest hb hb' (hg t) e
  have high : IsLocalMax X 0 := Eventually.of_forall top
  have v0 : v 0 = 0 := (mul_eq_zero.mp (high.hasDerivAt_eq_zero (dx 0))).resolve_right (px 0).ne'
  obtain ⟨l,r,hl,hr,vl,vr,nl,nr⟩ := h.turns hb hb' g hg dg 0
  obtain ⟨low,hi,da,va⟩ := (classify dx dv px side hl vl v0 nl).resolve_right
    (fun u => (u.2.1.trans u.1).not_ge (top l))
  obtain ⟨_,low',db,vb⟩ := (classify dx dv px side hr v0 vr nr).resolve_left
    (fun u => u.1.not_ge hi.le)
  refine ⟨⟨l,0,(low.trans hi).ne⟩,?_⟩
  rcases le_total (X r) (X l) with cmp|cmp
  · obtain ⟨_,q,_,rq,_,vq,_,nq⟩ := h.turns hb hb' g hg dg r
    obtain ⟨_,hi',dc,vc⟩ := (classify dx dv px side rq vr vq nq).resolve_right
      (fun u => low'.not_ge u.1.le)
    obtain ⟨s,t,lt,hx,hv⟩ := crossing cx cv hl rq hr da dc vl vq va vc
      cmp (top q) (low.trans hi').le
    exact ⟨s,t,lt,h.projection hm hb hb' (hg s) (hg t) hx hv⟩
  obtain ⟨p,_,pl,_,vp,_,np,_⟩ := h.turns hb hb' g hg dg l
  obtain ⟨hi',_,dc,vc⟩ := (classify dx dv px side pl vp vl np).resolve_left
    (fun u => low.not_ge u.2.1.le)
  obtain ⟨s,t,lt,hx,hv⟩ := crossing (X := fun u => -X u) (v := fun u => -v u)
    cx.neg cv.neg pl hr hl dc db (by simp [v,vp]) (by simp [v,vr]) vc vb
    (neg_le_neg (top p)) (neg_le_neg cmp) (neg_le_neg (low'.trans hi').le)
  exact ⟨s,t,lt,h.projection hm hb hb' (hg s) (hg t) (neg_inj.mp hx) (neg_inj.mp hv)⟩

end Crossing

/-- A Poincaré–Bendixson conclusion specific to the three-component
oscillator. No prior existence or attraction hypothesis is used. -/
theorem poincare {m b : ℝ} (hm : 0 < m) (hb : 0 < b) (hb' : b < 1) :
    ∀ K : Set State, IsCompact K → (∀ p ∈ K, Positive m b p) → (m,0,0) ∉ K →
      (∀ p ∈ K, ∃ g : ℝ → State, g 0 = p ∧ (∀ t, g t ∈ K) ∧
        (∀ t, HasDerivAt g (field m b (g t)) t)) →
      K.Nonempty → ∃ c : Cycle m b, ∃ t, c.state t ∈ K := by
  intro K hc hp ha hf hn
  have h : Invariant m b K := ⟨hc,hp,ha,hf⟩
  obtain ⟨p,mem,upper⟩ := hc.exists_isMaxOn hn continuous_fst.continuousOn
  obtain ⟨g,hg,pg,dg⟩ := hf p mem
  obtain ⟨var,rep⟩ := Crossing.repeat_at_max h hm hb hb' g pg dg
    (fun t => by rw [hg]; exact isMaxOn_iff.mp upper _ (pg t))
  exact cycle_of_repeat hc hp hb g pg dg var rep

/-- Genuine existence for every admissible gain, independent of stability. -/
theorem exists_cycle {m b : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1) :
    Nonempty (Cycle m b) := by
  have hp : (m+1,0) ∈ plane m b :=
    ⟨lt_add_one m,mul_pos hb (one_pos.trans hm)⟩
  obtain ⟨_,K,_,_,hc,pos,ha,hf,hn,_⟩ := section_limit hm hb hb' hp
  obtain ⟨c,_⟩ := poincare (one_pos.trans hm) hb hb' K hc pos ha hf hn
  exact ⟨c⟩

/-- The existence part of the proposed statement, in the original
five-rate coordinates and on its entire parameter domain. -/
theorem project_exists (k₁ k₂ k₃ k₄ k₅ : ℝ)
    (_h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) (h₅ : 0 < k₅)
    (hosc : k₃ + k₅ < k₁ - k₄) :
    ∃ x y z : ℝ → ℝ, IsCycle k₁ k₂ k₃ k₄ k₅ x y z := by
  have hs := add_pos h₃ h₅
  have hc : 0 < k₂*k₄/(k₃*(k₃+k₅)) := by positivity
  obtain ⟨c⟩ := exists_cycle ((one_lt_div hs).mpr hosc) (div_pos h₃ hs)
    ((div_lt_one hs).mpr (lt_add_of_pos_right k₃ h₅))
  have hq : (k₃+k₅)⁻¹*k₅ = 1-k₃/(k₃+k₅) := by field_simp; ring
  have hcy : ScalarCycle ((k₃+k₅)⁻¹*(k₁-k₄)) (k₃/(k₃+k₅)) ((k₃+k₅)⁻¹*k₃)
      1 ((k₃+k₅)⁻¹*k₅) c.x c.v c.a := by
    rw [hq, inv_mul_eq_div, inv_mul_eq_div]
    exact c.eqs
  have scaled := change_scalar (P := k₂) (D := k₄) (inv_pos.mpr hs)
    (inv_pos.mpr hc) (by field_simp) hcy
  exact ⟨_,_,_,fromScalar h₂ h₅ scaled⟩

/-- The only remaining input here concerns the local dynamics of cycles. -/
theorem ordered_of_attracts {m b : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (attracts : ∀ c : Cycle m b, Attracts c) : Reduced m b :=
  reduced_of_cover hb hb' (smith hm hb hb' (poincare (one_pos.trans hm) hb hb') attracts)
    attracts

#print axioms poincare
#print axioms project_exists
#print axioms ordered_of_attracts
#print axioms exists_cycle

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
