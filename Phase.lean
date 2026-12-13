import Physical
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
Choosing the phase from the two arcs of the physical velocity. No phase,
extrema or zero count of the Perron slope are inputs.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Phase
open Set Function Widen Bridge MeasureTheory

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/385f48c79da9941970640ee8a9b8c921094c8423/proofs/arxiv-2604.18903.lean#L10-L21 (via LTS Wiki)
lemma extrema {f v : ℝ → ℝ} {T : ℝ} (h : Function.Periodic f T) (hT : 0 < T)
    (hd : ∀ t, HasDerivAt f (v t) t) :
    ∃ a b, v a = 0 ∧ v b = 0 ∧ ∀ t, f a ≤ f t ∧ f t ≤ f b := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hh : IsCompact (range f) := by rw [← h.image_Icc hT 0]; exact isCompact_Icc.image hc
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := hh.exists_isMinOn (range_nonempty _) continuous_id.continuousOn
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := hh.exists_isMaxOn (range_nonempty _) continuous_id.continuousOn
  have hmin : IsMinOn f univ a := fun t _ => ha (mem_range_self t)
  have hmax : IsMaxOn f univ b := fun t _ => hb (mem_range_self t)
  exact ⟨a,b,(hd a).deriv.symm.trans (hmin.isLocalMin (by simp)).deriv_eq_zero,
    (hd b).deriv.symm.trans (hmax.isLocalMax (by simp)).deriv_eq_zero,
    fun t => ⟨hmin (mem_univ t),hmax (mem_univ t)⟩⟩

/-- The two velocity arcs in C1. -/
def Two (v : Path) (T : ℝ) : Prop :=
  ∃ l r : ℝ, l < r ∧ r < l + T ∧ v l = 0 ∧ v r = 0 ∧
    (∀ t ∈ Ioo l r, v t ≠ 0) ∧ (∀ t ∈ Ioo r (l+T), v t ≠ 0)

def move (d : ℝ) (f : Path) : Path := fun t => f (t+d)

theorem mp {T : ℝ} {f : Path} (h : Periodic f T) (d : ℝ) :
    Periodic (move d f) T := by
  intro t
  unfold move
  rw [add_right_comm, h]

theorem md {f g : Path} (h : ∀ t, HasDerivAt f (g t) t) (d t : ℝ) :
    HasDerivAt (move d f) (g (t+d)) t := by
  apply ((h (t+d)).comp t ((hasDerivAt_id' t).add_const d)).congr_deriv
  exact mul_one _

def shift (o : Orbit) (d : ℝ) : Orbit where
  T := o.T
  p := o.p
  x := move d o.x
  v := move d o.v
  a := move d o.a
  q := move d o.q
  U := move d o.U
  W := move d o.W
  posT := o.posT
  posx t := o.posx (t+d)
  posW t := o.posW (t+d)
  perx := mp o.perx d
  perv := mp o.perv d
  pera := mp o.pera d
  perq := mp o.perq d
  perU := mp o.perU d
  perW := mp o.perW d
  trough := by
    obtain ⟨t, ht⟩ := o.trough
    exact ⟨t-d, by simpa only [move,sub_add_cancel] using ht⟩
  moves := by
    obtain ⟨t, ht⟩ := o.moves
    exact ⟨t-d, by simpa only [move,sub_add_cancel] using ht⟩
  hx := md o.hx d
  hv := md o.hv d
  ha := md o.ha d
  hq := md o.hq d
  hU := md o.hU d
  hW := md o.hW d

def vary {o : Orbit} (z : Variation o) (d : ℝ) : Variation (shift o d) where
  yI := move d z.yI
  vI := move d z.vI
  aI := move d z.aI
  qI := move d z.qI
  UI := move d z.UI
  rate := move d z.rate
  perqI := mp z.perqI d
  perUI := mp z.perUI d
  orient t := z.orient (t+d)
  fact t := z.fact (t+d)
  hqI := md z.hqI d
  hUI := md z.hUI d
  orig := md z.orig d
  prod := md z.prod d

theorem jet {o : Orbit} {z : Variation o} (h : PeriodicJet z) (d : ℝ) : PeriodicJet (vary z d) where
  cy := mp h.cy d
  cv := mp h.cv d
  ca := mp h.ca d
  dy := md h.dy d
  dv := md h.dv d
  ce := h.ce.comp (continuous_id.add continuous_const)

theorem translate {o : Orbit} {z : Variation o} (h : Periodic z.rate o.T) (d : ℝ) :
    (∫ t in (0:ℝ)..o.T, ((vary z d).qI t + (shift o d).q t * (vary z d).rate t)) =
      ∫ t in (0:ℝ)..o.T, (z.qI t + o.q t * z.rate t) := by
  let f := fun t => z.qI t + o.q t * z.rate t
  have per : Periodic f o.T := by
    intro t
    simp only [f, z.perqI t, o.perq t, h t]
  change (∫ t in (0:ℝ)..o.T, f (t+d)) = _
  rw [intervalIntegral.integral_comp_add_right f d, zero_add, add_comm o.T]
  simpa only [zero_add] using per.intervalIntegral_add_eq d 0

private theorem place {o : Orbit} {l r x y : ℝ} (vl : o.v l = 0) (vr : o.v r = 0)
    (f : ∀ t ∈ Ioo l r, o.v t ≠ 0) (g : ∀ t ∈ Ioo r (l+o.T), o.v t ≠ 0)
    (xm : x ∈ Ioo l r) (ym : y ∈ Ioo r (l+o.T))
    (dx : o.dq x = 0) (dy : o.dq y = 0)
    (lev : ∀ t, o.q x ≤ o.q t ∧ o.q t ≤ o.q y) :
    Nonempty (Arcs (shift o x) (y-x)) := by
  obtain ⟨xl,xr⟩ := xm
  obtain ⟨yr,yl⟩ := ym
  refine ⟨⟨l-x, r-x, ⟨sub_neg.mpr xl,sub_pos.mpr xr⟩,
    ⟨by linarith,by change y-x < l-x+o.T; linarith⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change o.v (l-x+x) = 0
    rwa [sub_add_cancel]
  · change o.v (r-x+x) = 0
    rwa [sub_add_cancel]
  · intro t ht
    exact f (t+x) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro t ht
    change t ∈ Ioo (r-x) (l-x+o.T) at ht
    exact g (t+x) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · change o.dq (0+x) = 0
    rwa [zero_add]
  · change o.dq (y-x+x) = 0
    rwa [sub_add_cancel]
  · intro t
    change o.q (0+x) ≤ o.q (t+x) ∧ o.q (t+x) ≤ o.q (y-x+x)
    rw [zero_add,sub_add_cancel]
    exact lev (t+x)

private theorem positions (o : Orbit) {l r : ℝ} (vl : o.v l = 0) (vr : o.v r = 0)
    (t : ℝ) (ht : o.dq t = 0) :
    ∃ s, (s ∈ Ioo l r ∨ s ∈ Ioo r (l+o.T)) ∧ o.dq s = 0 ∧ o.q s = o.q t := by
  have per : Periodic (fun x => (o.q x, o.dq x)) o.T := by
    intro x
    simp only [Orbit.dq, o.perq x, o.perU x]
  obtain ⟨s, hs, he⟩ := per.exists_mem_Ioc o.posT t l
  have hz : o.dq s = 0 := (congrArg Prod.snd he.symm).trans ht
  have hn := right_ne_zero_of_mul (o.critical hz).ne'
  have hu : s < l+o.T := hs.2.lt_of_ne (fun e => hn (by rw [e,o.perv,vl]))
  refine ⟨s, ?_, hz, congrArg Prod.fst he.symm⟩
  rcases lt_trichotomy s r with h|h|h
  · exact .inl ⟨hs.1,h⟩
  · exact (hn (h ▸ vr)).elim
  · exact .inr ⟨h,hu⟩

theorem choose_phase {o : Orbit} (h : Two o.v o.T) :
    ∃ d mid, Nonempty (Arcs (shift o d) mid) := by
  obtain ⟨l,r,_,_,vl,vr,f,g⟩ := h
  obtain ⟨i,j,zi,zj,lev⟩ := extrema o.perq o.posT o.hq
  obtain ⟨x,hx,dx,ex⟩ := positions o vl vr i zi
  obtain ⟨y,hy,dy,ey⟩ := positions o vl vr j zj
  have levels (t : ℝ) : o.q x ≤ o.q t ∧ o.q t ≤ o.q y := by rw [ex,ey]; exact lev t
  have ne : x ≠ y := by
    intro e
    obtain ⟨u,hu⟩ := o.moving_slope
    have hmin : IsLocalMin o.q u := Filter.Eventually.of_forall fun t =>
      ((levels u).2.trans_eq (congrArg o.q e.symm)).trans (levels t).1
    exact hu (hmin.hasDerivAt_eq_zero (o.hq u))
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact (ne (one_turn o f hx hy dx dy)).elim
  · exact ⟨x,y-x,place vl vr f g hx hy dx dy levels⟩
  · have vn : o.v (l+o.T) = 0 := (o.perv l).trans vl
    have gn (t : ℝ) (ht : t ∈ Ioo (l+o.T) (r+o.T)) : o.v t ≠ 0 := by
      have hh := f (t-o.T) ⟨by linarith [ht.1],by linarith [ht.2]⟩
      rwa [← o.perv (t-o.T), sub_add_cancel] at hh
    have yn : y + o.T ∈ Ioo (l+o.T) (r+o.T) :=
      ⟨add_lt_add_left hy.1 _,add_lt_add_left hy.2 _⟩
    have dn : o.dq (y+o.T) = 0 := by
      simpa only [Orbit.dq, o.perq y, o.perU y] using dy
    exact ⟨x,y+o.T-x,place vr vn g gn hx yn dx dn
      (by intro t; rw [o.perq]; exact levels t)⟩
  · exact (ne (one_turn o g hx hy dx dy)).elim

theorem neutral {b m u : ℝ} (p : Physical.Raw b m u) (h : Two p.v p.T)
    (hrate : Periodic p.rate p.T) (small : b ≤ 1/8) (upper : m ≤ 3) :
    Nonempty (NeutralOrbit b m u) := by
  let z := p.data.variation
  obtain ⟨d,mid,⟨arc⟩⟩ := choose_phase (o := p.data.orbit) h
  exact ⟨⟨shift p.data.orbit d, vary z d, rfl, fun t => p.data.motion (t+d),
    jet p.data.jet d, mid, arc, (translate (z := z) hrate d).trans p.data.multiplier,
    small, upper⟩⟩

#print axioms extrema
#print axioms choose_phase
#print axioms neutral

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Phase
