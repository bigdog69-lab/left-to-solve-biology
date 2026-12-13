import Cone
import Phase

/-!
Graph crossing lemma for rising or falling arcs. Compactness and
connectedness of a common interval of levels replace a winding argument.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Cone
open Set Function Filter Topology

private def lowerLevels (X v : Path) (A B : Set ℝ) : Set ℝ :=
  {x | ∃ s ∈ A, ∃ t ∈ B, X s = x ∧ X t = x ∧ v s ≤ v t}

private theorem closed_lower {X v : Path} {A B : Set ℝ} (cx : Continuous X) (cv : Continuous v)
    (ha : IsCompact A) (hb : IsCompact B) :
    IsClosed (lowerLevels X v A B) := by
  let R := {p : ℝ × ℝ | X p.1 = X p.2 ∧ v p.1 ≤ v p.2}
  have hr : IsClosed R := (isClosed_eq (cx.comp continuous_fst) (cx.comp continuous_snd)).inter
    (isClosed_le (cv.comp continuous_fst) (cv.comp continuous_snd))
  have he : lowerLevels X v A B = (fun p : ℝ × ℝ => X p.1) '' ((A ×ˢ B) ∩ R) := by
    ext x
    constructor
    · rintro ⟨s,hs,t,ht,hx,hy,hv⟩
      exact ⟨(s,t),⟨⟨hs,ht⟩,hx.trans hy.symm,hv⟩,hx⟩
    · rintro ⟨⟨s,t⟩,⟨⟨hs,ht⟩,hy,hv⟩,hx⟩
      exact ⟨s,hs,t,ht,hx,hy.symm.trans hx,hv⟩
  rw [he]
  exact (((ha.prod hb).inter_right hr).image (cx.comp continuous_fst)).isClosed

private theorem crossing {X v : Path} {A B : Set ℝ} {l h : ℝ}
    (cx : Continuous X) (cv : Continuous v) (ha : IsCompact A) (hb : IsCompact B)
    (ia : InjOn X A) (ib : InjOn X B) (le : l ≤ h)
    (sa : Icc l h ⊆ X '' A) (sb : Icc l h ⊆ X '' B)
    (ll : l ∈ lowerLevels X v A B) (lh : h ∈ lowerLevels X v B A) :
    ∃ s ∈ A, ∃ t ∈ B, X s = X t ∧ v s = v t := by
  have cover : Icc l h ⊆ lowerLevels X v A B ∪ lowerLevels X v B A := by
    intro x hmem
    obtain ⟨s,hs,hx⟩ := sa hmem
    obtain ⟨t,ht,hy⟩ := sb hmem
    rcases le_total (v s) (v t) with hv|hv
    · exact .inl ⟨s,hs,t,ht,hx,hy,hv⟩
    · exact .inr ⟨t,ht,s,hs,hy,hx,hv⟩
  obtain ⟨x,_,⟨s,hs,t,ht,hx,hy,hv⟩,t',ht',s',hs',hy',hx',hv'⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc _ _
      (closed_lower cx cv ha hb) (closed_lower cx cv hb ha) cover
      ⟨l,left_mem_Icc.mpr le,ll⟩ ⟨h,right_mem_Icc.mpr le,lh⟩
  have e₁ := ia hs' hs (hx'.trans hx.symm)
  have e₂ := ib ht' ht (hy'.trans hy.symm)
  rw [e₁,e₂] at hv'
  exact ⟨s,hs,t,ht,hx.trans hy.symm,le_antisymm hv hv'⟩

private theorem next {T : ℝ} {f : Path} {l d : ℝ} (hf : Continuous f)
    (hT : 0 < T) (pf : Periodic f T) (hl : f l = 0)
    (hd : HasDerivAt f d l) (hp : 0 < d) :
    ∃ y, l < y ∧ y ≤ l+T ∧ f y = 0 ∧ ∀ t ∈ Ioo l y, 0 < f t := by
  have ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < f (l+x) := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hp),
      self_mem_nhdsWithin] with x hx hx'
    change 0 < x at hx'
    simp only [smul_eq_mul,hl,sub_zero] at hx
    exact pos_of_mul_pos_right hx (inv_pos.mpr hx').le
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  change 0 < δ at hδ
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min hδ hT)
  have he := (lt_min_iff.mp hε').1
  have ht := (lt_min_iff.mp hε').2
  have hc : IsCompact (Icc (l+ε) (l+T) ∩ {x | f x = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨y,⟨⟨hy,hy'⟩,hz⟩,hmin⟩ := hc.exists_isMinOn
    ⟨l+T,⟨add_le_add_right ht.le _,le_rfl⟩,(pf l).trans hl⟩ continuous_id.continuousOn
  refine ⟨y,(lt_add_of_pos_right l hε).trans_le hy,hy',hz,?_⟩
  intro t h
  rcases h with ⟨lt,ty⟩
  by_cases ht : t < l+ε
  · have hh : 0 < f (l+(t-l)) := hs ⟨sub_pos.mpr lt,by linarith only [ht,he]⟩
    rwa [show l+(t-l) = t by ring] at hh
  have z : 0 < f (l+ε) := hs ⟨hε,he⟩
  by_contra! hn
  obtain ⟨x,⟨xl,xr⟩,hx⟩ := intermediate_value_Icc' (le_of_not_gt ht)
    hf.continuousOn (show (0:ℝ) ∈ Icc (f t) (f (l+ε)) from ⟨hn,z.le⟩)
  have yx : y ≤ x := isMinOn_iff.mp hmin x ⟨⟨xl,xr.trans (ty.le.trans hy')⟩,hx⟩
  exact ty.not_ge (yx.trans xr)

private theorem right_end {f : Path} {l y d : ℝ} (h : l < y)
    (hp : ∀ t ∈ Ioo l y, 0 < f t) (hz : f y = 0)
    (hd : HasDerivAt f d y) : d ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (sub_neg.mpr h))] with r hr hl
  change r < 0 at hr
  change l-y < r at hl
  have hpos := hp (y+r) ⟨by linarith only [hl], by linarith only [hr]⟩
  simp only [smul_eq_mul,hz,sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hr.le) hpos.le

private structure Geometry (X v a : Path) (m T : ℝ) : Prop where
  pos : ∀ t, 0 < X t
  posT : 0 < T
  pX : Periodic X T
  pv : Periodic v T
  dX : ∀ t, HasDerivAt X (v t*X t) t
  dv : ∀ t, HasDerivAt v (a t) t
  side : ∀ t, v t = 0 → (X t < m ∧ 0 < a t) ∨ (m < X t ∧ a t < 0)
  proj : ∀ s t, X s = X t → v t = v s → ∀ r, X (s+r) = X (t+r) ∧ v (s+r) = v (t+r)

/-- A rising arc from a low crossing to a high crossing. -/
private structure Rise (X v : Path) (m l h : ℝ) : Prop where
  lt : l < h
  lo : X l < m
  hi : m < X h
  vl : v l = 0
  vh : v h = 0
  pos : ∀ t ∈ Ioo l h, 0 < v t

namespace Rise

private theorem nn {X v : Path} {m l h : ℝ} (r : Rise X v m l h) (x : ℝ) (hx : x ∈ Icc l h) : 0 ≤ v x := by
  rcases hx.1.eq_or_lt with he|hl
  · rw [← he,r.vl]
  rcases hx.2.eq_or_lt with he|hh
  · rw [he,r.vh]
  exact (r.pos x ⟨hl,hh⟩).le

private theorem inj {X v a : Path} {m T l h : ℝ} (r : Rise X v m l h) (g : Geometry X v a m T) : InjOn X (Icc l h) := by
  have cx : Continuous X := continuous_iff_continuousAt.mpr fun x => (g.dX x).continuousAt
  apply StrictMonoOn.injOn
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cx.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(g.dX t).deriv]
  exact mul_pos (r.pos t ht) (g.pos t)

end Rise

namespace Geometry

private theorem backwards {X v a : Path} {m T : ℝ} (g : Geometry X v a m T) : Geometry (fun t => X (-t)) (fun t => -v (-t))
    (fun t => a (-t)) m T := by
  exact {
    pos := fun t => g.pos (-t)
    posT := g.posT
    pX := by
      intro t
      have h := g.pX (-(t+T))
      rw [show -(t+T)+T = -t by ring] at h
      exact h.symm
    pv := by
      intro t
      have h := g.pv (-(t+T))
      rw [show -(t+T)+T = -t by ring] at h
      exact congrArg Neg.neg h.symm
    dX := by
      intro t
      apply ((g.dX (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv
      ring
    dv := by
      intro t
      apply ((g.dv (-t)).comp t (hasDerivAt_id' t).neg).neg.congr_deriv
      ring
    side := fun t h => g.side (-t) (neg_eq_zero.mp h)
    proj := by
      intro s t hx hv r
      obtain ⟨e₁,e₂⟩ := g.proj (-s) (-t) hx (neg_inj.mp hv) (-r)
      simp only [neg_add]
      exact ⟨e₁, congrArg Neg.neg e₂⟩
  }

private theorem after {X v a : Path} {m T : ℝ} (g : Geometry X v a m T) {l : ℝ} (vl : v l = 0) (lo : X l < m) :
    ∃ h, h ≤ l+T ∧ Rise X v m l h := by
  have hl := ((g.side l vl).resolve_right fun h => lo.not_ge h.1.le).2
  have cv := continuous_iff_continuousAt.mpr fun t => (g.dv t).continuousAt
  obtain ⟨y,ly,hy,vy,hp⟩ := next cv g.posT g.pv vl (g.dv l) hl
  have hn := right_end ly hp vy (g.dv y)
  have hi := ((g.side y vy).resolve_left fun h => hn.not_gt h.2).1
  exact ⟨y,hy,ly,lo,hi,vl,vy,hp⟩

private theorem before {X v a : Path} {m T : ℝ} (g : Geometry X v a m T) {h : ℝ} (vh : v h = 0) (hi : m < X h) :
    ∃ l, h ≤ l+T ∧ Rise X v m l h := by
  have hh := ((g.side h vh).resolve_left fun z => hi.not_ge z.1.le).2
  let w := fun t => v (-t)
  have dw (t : ℝ) : HasDerivAt w (-a (-t)) t := by
    apply ((g.dv (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv
    ring
  have pw : Periodic w T := by
    intro t
    have ht := g.pv (-(t+T))
    rw [show -(t+T)+T = -t by ring] at ht
    exact ht.symm
  have cw := continuous_iff_continuousAt.mpr fun t => (dw t).continuousAt
  have zw : w (-h) = 0 := by simpa only [w, neg_neg] using vh
  have hp : 0 < -a (- -h) := by rw [neg_neg]; exact neg_pos.mpr hh
  obtain ⟨y,hy,yt,vy,hpos⟩ := next cw g.posT pw zw (dw (-h)) hp
  have hn := right_end hy hpos vy (dw y)
  have lo := ((g.side (-y) vy).resolve_right fun z => hn.not_gt (neg_pos.mpr z.2)).1
  refine ⟨-y,by linarith only [yt],by linarith only [hy],lo,hi,vy,vh,?_⟩
  rintro t ⟨ht,ht'⟩
  have h := hpos (-t) ⟨neg_lt_neg ht',by linarith only [ht]⟩
  simpa only [w,neg_neg] using h

private theorem touch {X v a : Path} {m T : ℝ} (g : Geometry X v a m T) {l h p q s t : ℝ} (A : Rise X v m l h) (B : Rise X v m p q)
    (hs : s ∈ Icc l h) (ht : t ∈ Icc p q)
    (hx : X s = X t) (hv : v s = v t) : X l = X p := by
  rcases hs.1.eq_or_lt with e|ls
  · subst s
    rcases ht.1.eq_or_lt with e|pt
    · exact hx.trans (congrArg X e.symm)
    rcases ht.2.eq_or_lt with e|tq
    · exact (A.lo.not_ge (B.hi.le.trans_eq ((congrArg X e.symm).trans hx.symm))).elim
    · exact ((B.pos t ⟨pt,tq⟩).ne' (hv.symm.trans A.vl)).elim
  rcases ht.1.eq_or_lt with e|pt
  · subst t
    rcases hs.2.eq_or_lt with e|sh
    · exact (B.lo.not_ge (A.hi.le.trans_eq ((congrArg X e.symm).trans hx))).elim
    · exact ((A.pos s ⟨ls,sh⟩).ne' (hv.trans B.vl)).elim
  have eq := g.proj s t hx hv.symm
  rcases lt_trichotomy (l-s) (p-t) with e|e|e
  · have d := (eq (p-t)).2
    rw [show t+(p-t)=p by ring,B.vl] at d
    have x := A.pos (s+(p-t)) ⟨by linarith only [e],by linarith only [pt,hs.2]⟩
    exact (x.ne' d).elim
  · have d := (eq (l-s)).1
    rwa [show s+(l-s)=l by ring, show t+(l-s)=p by linarith only [e]] at d
  · have d := (eq (l-s)).2
    rw [show s+(l-s)=l by ring,A.vl] at d
    have x := B.pos (t+(l-s)) ⟨by linarith only [e],by linarith only [ls,ht.2]⟩
    exact (x.ne d).elim

/-- On two increasing arcs, weak ordering of both endpoint heights in
the same direction forces equality of the lower heights. -/
private theorem interleave {X v a : Path} {m T : ℝ} (g : Geometry X v a m T) {l h p q : ℝ} (A : Rise X v m l h) (B : Rise X v m p q)
    (lo : X p ≤ X l) (hi : X q ≤ X h) : X l = X p := by
  have cx := continuous_iff_continuousAt.mpr fun t => (g.dX t).continuousAt
  have cv := continuous_iff_continuousAt.mpr fun t => (g.dv t).continuousAt
  have le := (A.lo.trans B.hi).le
  have sa : Icc (X l) (X q) ⊆ X '' Icc l h :=
    (Icc_subset_Icc le_rfl hi).trans (intermediate_value_Icc A.lt.le cx.continuousOn)
  have sb : Icc (X l) (X q) ⊆ X '' Icc p q :=
    (Icc_subset_Icc lo le_rfl).trans (intermediate_value_Icc B.lt.le cx.continuousOn)
  obtain ⟨x,ha,hx⟩ := sa (right_mem_Icc.mpr le)
  obtain ⟨y,hb,hy⟩ := sb (left_mem_Icc.mpr le)
  obtain ⟨s,hs,t,ht,eq,ev⟩ := crossing cx cv isCompact_Icc isCompact_Icc
    (A.inj g) (B.inj g) le sa sb
    ⟨l,left_mem_Icc.mpr A.lt.le,y,hb,rfl,hy,A.vl.trans_le (B.nn y hb)⟩
    ⟨q,right_mem_Icc.mpr B.lt.le,x,ha,rfl,hx,B.vh.trans_le (A.nn x ha)⟩
  exact g.touch A B hs ht eq ev

private theorem maximum {X v a : Path} {m T : ℝ} (g : Geometry X v a m T) {h : ℝ} (upper : ∀ t, X t ≤ X h) : v h = 0 ∧ m < X h := by
  have top : IsLocalMax X h := Eventually.of_forall upper
  have vh := (mul_eq_zero.mp (top.hasDerivAt_eq_zero (g.dX h))).resolve_right (g.pos h).ne'
  refine ⟨vh,?_⟩
  rcases g.side h vh with ⟨lo,_⟩|⟨hi,_⟩
  · obtain ⟨u,_,r⟩ := g.after vh lo
    exact (lo.not_ge (r.hi.le.trans (upper u))).elim
  · exact hi

private theorem minimum {X v a : Path} {m T : ℝ} (g : Geometry X v a m T) {l : ℝ} (lower : ∀ t, X l ≤ X t) : v l = 0 ∧ X l < m := by
  have bot : IsLocalMin X l := Eventually.of_forall lower
  have vl := (mul_eq_zero.mp (bot.hasDerivAt_eq_zero (g.dX l))).resolve_right (g.pos l).ne'
  refine ⟨vl,?_⟩
  rcases g.side l vl with ⟨lo,_⟩|⟨hi,_⟩
  · exact lo
  · obtain ⟨u,_,r⟩ := g.before vl hi
    exact (hi.not_ge ((lower u).trans r.lo.le)).elim

private theorem rising_max {X v a : Path} {m T : ℝ} (g : Geometry X v a m T) {h : ℝ} (upper : ∀ t, X t ≤ X h) :
    ∃ l, h < l+T ∧ Rise X v m l h ∧ ∀ t, X l ≤ X t := by
  obtain ⟨vh,hi⟩ := g.maximum upper
  obtain ⟨l,hl,A⟩ := g.before vh hi
  obtain ⟨p,_,_,_,bounds⟩ := Phase.extrema g.pX g.posT g.dX
  have lower (t : ℝ) : X p ≤ X t := (bounds t).1
  obtain ⟨vp,lo⟩ := g.minimum lower
  obtain ⟨q,_,B⟩ := g.after vp lo
  have eq := g.interleave A B (lower l) (upper q)
  have ne : h ≠ l+T := by
    intro e
    exact (A.lo.trans hi).ne ((g.pX l).symm.trans (congrArg X e.symm))
  exact ⟨l,hl.lt_of_ne ne,A,fun t => eq.trans_le (lower t)⟩

private theorem around {X v a : Path} {m T : ℝ} (g : Geometry X v a m T) {h : ℝ} (upper : ∀ t, X t ≤ X h) :
    ∃ l r, l < h ∧ h < r ∧ h < l+T ∧ r ≤ l+T ∧
      v l = 0 ∧ v h = 0 ∧ v r = 0 ∧ X l = X r ∧
      (∀ t ∈ Ioo l h, 0 < v t) ∧ (∀ t ∈ Ioo h r, v t < 0) := by
  obtain ⟨l,hT,A,lo⟩ := g.rising_max upper
  have high : ∀ t, X (-t) ≤ X (- -h) := by intro t; rw [neg_neg]; exact upper (-t)
  obtain ⟨k,_,B,low⟩ := g.backwards.rising_max (h := -h) high
  have kl : X (-k) ≤ X l := by simpa only [neg_neg] using low (-l)
  have hneg (t : ℝ) (ht : t ∈ Ioo h (-k)) : v t < 0 := by
    have hp := B.pos (-t) ⟨by linarith only [ht.2],neg_lt_neg ht.1⟩
    simpa only [neg_neg,neg_pos] using hp
  have le : -k ≤ l+T := by
    by_contra! hn
    exact (hneg (l+T) ⟨hT,hn⟩).ne ((g.pv l).trans A.vl)
  exact ⟨l,-k,A.lt,by linarith only [B.lt],hT,le,A.vl,A.vh,neg_eq_zero.mp B.vl,
    le_antisymm (lo (-k)) kl,A.pos,hneg⟩
end Geometry

private theorem geometry {X v a : Path} {b m T : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (c : ScalarCycle m b b 1 (1-b) X v a) (hT : 0 < T)
    (per : ∀ t, X (t+T) = X t ∧ v (t+T) = v t ∧ a (t+T) = a t) :
    Geometry X v a m T := by
  refine ⟨fun t => (c.1 t).1,hT,fun t => (per t).1,fun t => (per t).2.1,
    fun t => (c.2.1 t).1, fun t => (c.2.1 t).2.1, fun _ => crest hm hb hb' c,?_⟩
  intro s t hx hv r
  obtain ⟨h,k,_⟩ := projection hb hb' c hx hv r
  exact ⟨h,k⟩

/-- The minimum on either side of any global maximum is global, so the
distance between those minima is itself a period. The least period gives
one rising and one falling arc. -/
theorem two_from_max {X v a : Path} {b m T : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (c : ScalarCycle m b b 1 (1-b) X v a) (hT : 0 < T)
    (per : ∀ t, X (t+T) = X t ∧ v (t+T) = v t ∧ a (t+T) = a t)
    (least : ∀ s : ℝ, 0 < s →
      (∀ t, X (t+s) = X t ∧ v (t+s) = v t ∧ a (t+s) = a t) → T ≤ s)
    {h : ℝ} (upper : ∀ t, X t ≤ X h) :
    ∃ l, l < h ∧ h < l+T ∧ v l = 0 ∧ v h = 0 ∧
      (∀ t ∈ Ioo l h, 0 < v t) ∧ (∀ t ∈ Ioo h (l+T), v t < 0) := by
  have g := geometry hm hb hb' c hT per
  obtain ⟨l,r,lh,hr,ht,rt,vl,vh,vr,eq,rise,fall⟩ := g.around upper
  have tr : T ≤ r-l := by
    apply least (r-l) (sub_pos.mpr (lh.trans hr))
    intro t
    have e := projection hb hb' c eq.symm (vl.trans vr.symm) (t-l)
    rwa [show r+(t-l) = t+(r-l) by ring,show l+(t-l) = t by ring] at e
  have et : r = l+T := by linarith only [tr,rt]
  rw [et] at fall
  exact ⟨l,lh,ht,vl,vh,rise,fall⟩

theorem two_at {X v a : Path} {b m T : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (c : ScalarCycle m b b 1 (1-b) X v a) (hT : 0 < T)
    (per : ∀ t, X (t+T) = X t ∧ v (t+T) = v t ∧ a (t+T) = a t)
    (least : ∀ s : ℝ, 0 < s →
      (∀ t, X (t+s) = X t ∧ v (t+s) = v t ∧ a (t+s) = a t) → T ≤ s)
    (h : ∀ t, X t ≤ X 0) :
    ∃ l, l < 0 ∧ 0 < l+T ∧ v l = 0 ∧ v 0 = 0 ∧
      (∀ t ∈ Ioo l 0, 0 < v t) ∧ (∀ t ∈ Ioo 0 (l+T), v t < 0) :=
  two_from_max hm hb hb' c hT per least h

theorem two {X v a : Path} {b m T : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (c : ScalarCycle m b b 1 (1-b) X v a) (hT : 0 < T)
    (per : ∀ t, X (t+T) = X t ∧ v (t+T) = v t ∧ a (t+T) = a t)
    (least : ∀ s : ℝ, 0 < s →
      (∀ t, X (t+s) = X t ∧ v (t+s) = v t ∧ a (t+s) = a t) → T ≤ s) :
    Phase.Two v T := by
  have g := geometry hm hb hb' c hT per
  obtain ⟨_,h,_,_,he⟩ := Phase.extrema g.pX g.posT g.dX
  obtain ⟨l,lh,ht,vl,vh,rise,fall⟩ := two_from_max hm hb hb' c hT per least
    (show ∀ t, X t ≤ X h from fun t => (he t).2)
  exact ⟨l,h,lh,ht,vl,vh,fun t hh => (rise t hh).ne',fun t hh => (fall t hh).ne⟩

/-- The two neighboring troughs of a highest crest determine the least period. -/
theorem exists_least {X v a : Path} {b m : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (c : ScalarCycle m b b 1 (1-b) X v a) :
    ∃ T : ℝ, 0 < T ∧ (∀ t, X (t+T) = X t ∧ v (t+T) = v t ∧ a (t+T) = a t) ∧
      ∀ s : ℝ, 0 < s →
        (∀ t, X (t+s) = X t ∧ v (t+s) = v t ∧ a (t+s) = a t) → T ≤ s := by
  obtain ⟨T,hT,per⟩ := c.2.2.1
  have g := geometry hm hb hb' c hT per
  obtain ⟨_,h,_,_,he⟩ := Phase.extrema g.pX g.posT g.dX
  obtain ⟨l,r,lh,hr,_,_,vl,_,vr,eq,rise,fall⟩ := g.around
    (show ∀ t, X t ≤ X h from fun t => (he t).2)
  refine ⟨r-l,sub_pos.mpr (lh.trans hr),?_,?_⟩
  · intro t
    have e := projection hb hb' c eq.symm (vl.trans vr.symm) (t-l)
    rwa [show r+(t-l) = t+(r-l) by ring,show l+(t-l) = t by ring] at e
  intro s hs p
  by_contra! hn
  have hv := (p l).2.1.trans vl
  rcases lt_trichotomy (l+s) h with h'|h'|h'
  · exact (rise (l+s) ⟨lt_add_of_pos_right _ hs,h'⟩).ne' hv
  · have mono : StrictMonoOn X (Icc l h) := by
      have cx : Continuous X := continuous_iff_continuousAt.mpr fun t => (g.dX t).continuousAt
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cx.continuousOn
      intro t ht
      rw [interior_Icc] at ht
      rw [(g.dX t).deriv]
      exact mul_pos (rise t ht) (g.pos t)
    have xl := mono (left_mem_Icc.mpr lh.le) (right_mem_Icc.mpr lh.le) lh
    exact xl.ne ((p l).1.symm.trans (congrArg X h'))
  · exact (fall (l+s) ⟨h',by linarith only [hn]⟩).ne hv

theorem multiple {X v a : Path} {T : ℝ} {S : ℝ} (hS : 0 < S)
    (perS : ∀ t, X (t+S) = X t ∧ v (t+S) = v t ∧ a (t+S) = a t)
    (leastS : ∀ s : ℝ, 0 < s →
      (∀ t, X (t+s) = X t ∧ v (t+s) = v t ∧ a (t+s) = a t) → S ≤ s)
    (hT : 0 < T) (perT : ∀ t, X (t+T) = X t ∧ v (t+T) = v t ∧ a (t+T) = a t) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ)*S = T := by
  let n := ⌊T/S⌋₊
  have le : (n:ℝ)*S ≤ T := (le_div_iff₀ hS).mp (Nat.floor_le (div_pos hT hS).le)
  have lt : T < ((n:ℝ)+1)*S := (div_lt_iff₀ hS).mp (Nat.lt_floor_add_one _)
  have eq : (n:ℝ)*S = T := by
    by_contra hn
    have sub {f : Path} (ps : Periodic f S) (pt : Periodic f T) :
        Periodic f (T-(n:ℝ)*S) := pt.sub_period (ps.nat_mul n)
    have low := leastS _ (sub_pos.mpr (le.lt_of_ne hn)) (fun t => ⟨
      sub (f := X) (fun t => (perS t).1) (fun t => (perT t).1) t,
      sub (f := v) (fun t => (perS t).2.1) (fun t => (perT t).2.1) t,
      sub (f := a) (fun t => (perS t).2.2) (fun t => (perT t).2.2) t⟩)
    linarith only [lt,low]
  refine ⟨n,Nat.pos_of_ne_zero ?_,eq⟩
  intro hn
  rw [hn,Nat.cast_zero,zero_mul] at eq
  exact hT.ne eq

#print axioms exists_least
#print axioms multiple
#print axioms two_from_max
#print axioms two_at
#print axioms two

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Cone
