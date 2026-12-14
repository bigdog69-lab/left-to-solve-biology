import Bridge
import Arcs
import Basins
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# A compact shooting formulation of the fixed-filter maximum argument

We use the crest of X and a witness X(s) ≤ 1 for some s between zero and
the return time. This excludes the equilibrium and zero duration by closed
conditions. Returning after several traversals is harmless because powers
of a positive multiplier preserve the comparison with one.
-/

noncomputable section

namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Shooting

open Function Set Filter MeasureTheory

/-- A normalized trajectory based at a crest. The period need not be least. -/
structure Crest (b m : ℝ) where
  X : Path
  Y : Path
  Z : Path
  T : ℝ
  posT : 0 < T
  px : Periodic X T
  py : Periodic Y T
  pz : Periodic Z T
  x : ∀ t, 0 < X t
  y : ∀ t, 0 < Y t
  z : ∀ t, 0 < Z t
  dx : ∀ t, HasDerivAt X (X t * (m-Y t)) t
  dy : ∀ t, HasDerivAt Y (b * (Z t-Y t)) t
  dz : ∀ t, HasDerivAt Z ((1-b) * (X t-Z t)) t
  peak : ∀ t, X t ≤ X 0
  start : Y 0 = m
  down : m ≤ Z 0
  moves : ∃ t, m - Y t ≠ 0

/-- A bound for a whole orbit, at gains no larger than eleven. -/
def cap (b : ℝ) : ℝ := 1584 / (b*(1-b))

private theorem periodic_max {w d : Path} {T : ℝ} (ht : 0 < T)
    (per : Periodic w T) (der : ∀ t, HasDerivAt w (d t) t) :
    ∃ u, d u = 0 ∧ ∀ t, w t ≤ w u := by
  have cont : Continuous w := continuous_iff_continuousAt.mpr fun t => (der t).continuousAt
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_add_of_nonneg_right ht.le : (0:ℝ) ≤ 0+T)) cont.continuousOn
  have maxi : ∀ t, w t ≤ w s := by
    intro t
    have him : w t ∈ w '' Set.Icc 0 (0+T) := by
      rw [per.image_Icc ht]
      exact Set.mem_range_self t
    obtain ⟨u, hu, he⟩ := him
    exact he ▸ (isMaxOn_iff.mp hs u hu)
  have localmax : IsLocalMax w s := Filter.Eventually.of_forall maxi
  exact ⟨s, localmax.hasDerivAt_eq_zero (der s), maxi⟩

private theorem barrier {f g : Path} {T c : ℝ} (ht : 0 < T) (hc : 0 < c)
    (per : Periodic f T) (der : ∀ t, HasDerivAt f (c*(g t-f t)) t)
    (hg : ∀ t, 0 < g t) (t : ℝ) : 0 < f t := by
  obtain ⟨s, hs, h⟩ := periodic_max ht (w := fun x => -f x) (fun x => congrArg Neg.neg (per x)) (fun x => (der x).neg)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp hs)).resolve_left hc.ne')
  linarith only [he, hg s, h t]

namespace Crest

theorem upper {b m : ℝ} (o : Crest b m) (hb : 0 < b) (hb' : b < 1) (hm : m ≤ 11) :
    m ≤ o.X 0 ∧ ∀ t, o.X t ≤ cap b ∧ o.Y t ≤ cap b ∧ o.Z t ≤ cap b := by
  let c := 1-b
  have hc : 0 < c := sub_pos.mpr hb'
  let f := fun t => (c+11)*o.Z t - c*o.X t
  let h := fun t => o.X t*(11-m+o.Y t)
  have hf : Periodic f o.T := by intro t; simp only [f,o.px t,o.pz t]
  have df (t : ℝ) : HasDerivAt f (c*(h t-f t)) t := by
    apply (((o.dz t).const_mul (c+11)).sub ((o.dx t).const_mul c)).congr_deriv
    unfold h f c
    ring
  have hp (t : ℝ) : 0 < h t := mul_pos (o.x t) (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hm) (o.y t))
  have pf := barrier o.posT hc hf df hp
  let g := fun t => (b+11)*(c+11)*o.Y t-b*c*o.X t
  let k := fun t => (b+11)*f t+c*h t
  have hg : Periodic g o.T := by intro t; simp only [g,o.px t,o.py t]
  have dg (t : ℝ) : HasDerivAt g (b*(k t-g t)) t := by
    apply (((o.dy t).const_mul ((b+11)*(c+11))).sub ((o.dx t).const_mul (b*c))).congr_deriv
    unfold g k f h
    ring
  have hk (t : ℝ) : 0 < k t := add_pos (mul_pos (by positivity) (pf t)) (mul_pos hc (hp t))
  have hg0 := sub_pos.mp (barrier o.posT hb hg dg hk 0)
  rw [o.start] at hg0
  have hC : o.X 0 ≤ cap b := by
    apply (le_div_iff₀ (mul_pos hb hc)).mpr
    have h1 : (b+11)*(c+11) ≤ (12:ℝ)*12 := mul_le_mul (by linarith only [hb'])
      (by unfold c; linarith only [hb]) (by positivity) (by norm_num)
    have h2 := mul_le_mul h1 hm (o.start ▸ (o.y 0).le) (by norm_num)
    linarith only [hg0,h2]
  obtain ⟨s, hs, hs'⟩ := periodic_max o.posT o.pz o.dz
  have hz (t : ℝ) : o.Z t ≤ o.X 0 :=
    (hs' t).trans ((sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hc.ne')).symm.le.trans (o.peak s))
  obtain ⟨u, hu, hu'⟩ := periodic_max o.posT o.py o.dy
  have hy (t : ℝ) : o.Y t ≤ o.X 0 :=
    (hu' t).trans ((sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hb.ne')).symm.le.trans (hz u))
  exact ⟨o.down.trans (hz 0),fun t => ⟨(o.peak t).trans hC,(hy t).trans hC,(hz t).trans hC⟩⟩

def v {b m : ℝ} (o : Crest b m) (t : ℝ) := m-o.Y t
def a {b m : ℝ} (o : Crest b m) (t : ℝ) := b*(o.Y t-o.Z t)

theorem pv {b m : ℝ} (o : Crest b m) : Periodic o.v o.T := by intro t; simp only [v,o.py t]
theorem pa {b m : ℝ} (o : Crest b m) : Periodic o.a o.T := by intro t; simp only [a,o.py t,o.pz t]

theorem dv {b m : ℝ} (o : Crest b m) (t : ℝ) : HasDerivAt o.v (o.a t) t := by
  apply ((o.dy t).const_sub m).congr_deriv
  unfold a
  ring

theorem da {b m : ℝ} (o : Crest b m) (t : ℝ) :
    HasDerivAt o.a (-o.a t-b*(1-b)*(o.v t+o.X t-m)) t := by
  apply (((o.dy t).sub (o.dz t)).const_mul b).congr_deriv
  unfold a v
  ring

/-- A single periodic primitive combines the two oscillator energy identities. -/
theorem witness {b m : ℝ} (o : Crest b m) (hb : 0 < b) (hb' : b < 1) : ∃ s ∈ Icc 0 o.T, o.X s ≤ 1 := by
  let p := b*(1-b)
  let f := fun t => o.v t * o.a t + o.v t^2/2 + p*(o.X t-m*Real.log (o.X t))
    + o.a t^2/2 + p*o.v t^2/2 + p*(o.X t-m)*o.v t
  have pf : Periodic f o.T := by intro t; simp only [f,o.pv t,o.pa t,o.px t]
  have df (t : ℝ) : HasDerivAt f (p*(o.X t-1)*o.v t^2) t := by
    have dx : HasDerivAt o.X (o.X t*o.v t) t := o.dx t
    have dl : HasDerivAt (fun s => Real.log (o.X s)) (o.v t) t := by
      apply (dx.log (o.x t).ne').congr_deriv
      exact mul_div_cancel_left₀ _ (o.x t).ne'
    have dv := o.dv t
    have da := o.da t
    apply ((((((dv.mul da).add ((dv.pow 2).div_const 2)).add
      ((dx.sub (dl.const_mul m)).const_mul p)).add ((da.pow 2).div_const 2)).add
      (((dv.pow 2).const_mul p).div_const 2)).add (((dx.sub_const m).const_mul p).mul dv)).congr_deriv
    unfold p
    ring
  by_contra! h
  have hp : 0 < p := mul_pos hb (sub_pos.mpr hb')
  have hx (t : ℝ) : 1 < o.X t := by
    obtain ⟨u, hu, e⟩ := o.px.exists_mem_Ioc o.posT t 0
    rw [e]
    exact h u ⟨hu.1.le,by simpa using hu.2⟩
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg df
    (fun t => mul_nonneg (mul_pos hp (sub_pos.mpr (hx t))).le (sq_nonneg _))
  obtain ⟨s, hs⟩ := o.moves
  have mx : IsLocalMax f s := by
    apply Filter.Eventually.of_forall
    intro u
    obtain ⟨z, hz, ez⟩ := pf.exists_mem_Ioc o.posT u (s-o.T)
    rw [ez]
    exact hm (by simpa using hz.2)
  exact (mul_pos (mul_pos hp (sub_pos.mpr (hx s))) (sq_pos_of_ne_zero hs)).ne'
    (mx.hasDerivAt_eq_zero (df s))
end Crest

/-! ## Uniform separation via a quadratic projection

Here h = X − m and r is chosen so that −(1+r) is the real stable root.
The two coordinates u and w kill its eigenline. The order exclusion in
C1 rules out that line on normalized directions. The input includes only
exclusion of the equilibrium itself, not any positive distance to it.
-/

def size (h v a : ℝ) := |h| + |v| + |a|

def admissible (b h v a : ℝ) : Prop :=
  (h ≤ 0 ∨ 0 ≤ v ∨ b*v+a ≤ 0) ∧ (0 ≤ h ∨ v ≤ 0 ∨ 0 ≤ b*v+a)

namespace Crest

theorem scalar {b m : ℝ} (o : Crest b m) (hb : 0 < b) : ScalarCycle m b b 1 (1-b) o.X o.v o.a := by
  refine ⟨?_,?_,⟨o.T,o.posT,fun t => ⟨o.px t,o.pv t,o.pa t⟩⟩,?_⟩
  · intro t
    refine ⟨o.x t,sub_lt_self _ (o.y t),?_⟩
    unfold v a
    linarith only [mul_pos hb (o.z t)]
  · intro t
    refine ⟨(o.dx t).congr_deriv (mul_comm _ _),o.dv t,(o.da t).congr_deriv ?_⟩
    ring
  · obtain ⟨s,h⟩ := o.moves
    exact ⟨s,0,.inr (.inl (by unfold v; rw [o.start,sub_self]; exact h))⟩

theorem order {b m : ℝ} (o : Crest b m) (hb : 0 < b) (hb' : b < 1) (hm : 1 < m) (t : ℝ) :
    admissible b (o.X t-m) (o.v t) (o.a t) ∧ 0 < size (o.X t-m) (o.v t) (o.a t) := by
  have ne := Cone.excludes hm hb hb' (o.scalar hb) t
  have e : b*o.v t+o.a t = b*(m-Cone.Z b m o.v o.a t) := by
    unfold Cone.Z
    field_simp
    ring
  constructor
  · unfold admissible
    rw [e]
    constructor
    · by_contra! h
      exact ne (.inr ⟨(sub_pos.mp h.1).le,h.2.1.le,
        (sub_pos.mp (pos_of_mul_pos_right h.2.2 hb.le)).le⟩)
    · by_contra! h
      exact ne (.inl ⟨(sub_neg.mp h.1).le,h.2.1.le,
        (sub_neg.mp (neg_of_mul_neg_right h.2.2 hb.le)).le⟩)
  · unfold size
    by_contra! h
    have hx : o.X t-m = 0 := abs_eq_zero.mp (by linarith only [h,abs_nonneg (o.X t-m),abs_nonneg (o.v t),abs_nonneg (o.a t)])
    have hy : o.v t = 0 := abs_eq_zero.mp (by linarith only [h,abs_nonneg (o.X t-m),abs_nonneg (o.v t),abs_nonneg (o.a t)])
    have ha : o.a t = 0 := abs_eq_zero.mp (by linarith only [h,abs_nonneg (o.X t-m),abs_nonneg (o.v t),abs_nonneg (o.a t)])
    rw [hy,ha,mul_zero,add_zero] at e
    have hz := (mul_eq_zero.mp e.symm).resolve_left hb.ne'
    exact ne (.inl ⟨(sub_eq_zero.mp hx).le,hy.ge,(sub_eq_zero.mp hz).le⟩)

end Crest
#print axioms Crest.order

namespace Separation

abbrev Dir := ℝ × ℝ × ℝ × ℝ

def k (p r : ℝ) := p+r+r^2
def u (p r h v : ℝ) := p*h+k p r*v
def w (p r v a : ℝ) := k p r*(a+(1+r)*v)

def Q (p r h v a : ℝ) :=
  k p r * (u p r h v)^2 - r * u p r h v * w p r v a + (w p r v a)^2

def G (p r h v a : ℝ) :=
  (2*k p r*u p r h v - r*w p r v a)*p*h*v

def directions (b p lo : ℝ) : Set Dir :=
  {z | z ∈ Icc (0,-1,-1,-1) (2,1,1,1) ∧
    p*lo ≤ (1+z.1)*k p z.1 ∧ size z.2.1 z.2.2.1 z.2.2.2 = 1 ∧
    admissible b z.2.1 z.2.2.1 z.2.2.2}

private theorem compactDirections (b p lo : ℝ) : IsCompact (directions b p lo) := by
  have hr : IsClosed {z : Dir | p*lo ≤ (1+z.1)*k p z.1} := by
    apply isClosed_le continuous_const
    unfold k
    fun_prop
  have hs : IsClosed {z : Dir | size z.2.1 z.2.2.1 z.2.2.2 = 1} := by
    apply isClosed_eq _ continuous_const
    unfold size
    fun_prop
  have ch : Continuous (fun z : Dir => z.2.1) := continuous_snd.fst
  have cv : Continuous (fun z : Dir => z.2.2.1) := continuous_snd.snd.fst
  have ca : Continuous (fun z : Dir => b*z.2.2.1+z.2.2.2) := by fun_prop
  have H₁ := (isClosed_le ch (continuous_const (y := 0))).union
    ((isClosed_le (continuous_const (y := 0)) cv).union (isClosed_le ca (continuous_const (y := 0))))
  have H₂ := (isClosed_le (continuous_const (y := 0)) ch).union
    ((isClosed_le cv (continuous_const (y := 0))).union (isClosed_le (continuous_const (y := 0)) ca))
  exact isCompact_Icc.inter_right (hr.inter (hs.inter (H₁.inter H₂)))

private theorem nonzero {b p r h v a : ℝ}
    (hp : 0 < p) (hb : b < 1) (hr : 0 ≤ r) (hs : size h v a = 1)
    (ha : admissible b h v a) : 0 < Q p r h v a := by
  have hk : 0 < k p r := by unfold k; positivity
  have hc : 0 < k p r-r^2/4 := by unfold k; linarith only [hp, hr, sq_nonneg r]
  have hh : 0 < 1+r-b := by linarith only [hr,hb]
  have e : Q p r h v a = (k p r-r^2/4)*(u p r h v)^2 +
      (w p r v a-r*u p r h v/2)^2 := by unfold Q; ring
  rw [e]
  by_cases hu : u p r h v = 0
  · rw [hu, mul_zero, zero_div, sub_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    apply sq_pos_of_ne_zero
    intro hw
    have hw' := (mul_eq_zero.mp hw).resolve_left hk.ne'
    unfold u at hu
    rcases lt_trichotomy v 0 with hv|hv|hv
    · have hv' := mul_neg_of_pos_of_neg hh hv
      have ht : 0 < h := pos_of_mul_pos_right (by linarith only [hu,mul_neg_of_pos_of_neg hk hv]) hp.le
      rcases ha.1 with h₁ | h₂ | h₃
      · exact ht.not_ge h₁
      · exact hv.not_ge h₂
      · linarith only [hv',hw',h₃]
    · rw [hv, mul_zero, add_zero] at hu hw'
      have hn := (mul_eq_zero.mp hu).resolve_left hp.ne'
      simp [size,hn,hv,hw'] at hs
    · have hv' := mul_pos hh hv
      have ht : h < 0 := neg_of_mul_neg_right (by linarith only [hu,mul_pos hk hv]) hp.le
      rcases ha.2 with h₁ | h₂ | h₃
      · exact ht.not_ge h₁
      · exact hv.not_ge h₂
      · linarith only [hv',hw',h₃]
  · exact add_pos_of_pos_of_nonneg (mul_pos hc (sq_pos_of_ne_zero hu)) (sq_nonneg _)

private theorem normalized {b p lo r h v a : ℝ} (hr : r ∈ Icc (0:ℝ) 2)
    (hl : p*lo ≤ (1+r)*k p r) (ha : admissible b h v a) (hs : 0 < size h v a) :
    (r,h/size h v a,v/size h v a,a/size h v a) ∈ directions b p lo := by
  let t := size h v a
  have H : |h/t| + |v/t| + |a/t| = 1 := by
    simp only [abs_div, abs_of_pos (show 0 < t from hs), ← add_div]
    exact div_self hs.ne'
  have Hh := abs_le.mp (show |h/t| ≤ 1 by linarith only [H, abs_nonneg (v/t), abs_nonneg (a/t)])
  have Hv := abs_le.mp (show |v/t| ≤ 1 by linarith only [H, abs_nonneg (h/t), abs_nonneg (a/t)])
  have Ha := abs_le.mp (show |a/t| ≤ 1 by linarith only [H, abs_nonneg (h/t), abs_nonneg (v/t)])
  refine ⟨⟨⟨hr.1,Hh.1,Hv.1,Ha.1⟩,⟨hr.2,Hh.2,Hv.2,Ha.2⟩⟩,hl,H,?_⟩
  change admissible b (h/t) (v/t) (a/t)
  unfold admissible
  rw [← mul_div_assoc, ← add_div]
  exact ⟨ha.1.imp (fun H => div_nonpos_of_nonpos_of_nonneg H hs.le)
    (Or.imp (fun H => div_nonneg H hs.le) (fun H => div_nonpos_of_nonpos_of_nonneg H hs.le)),
    ha.2.imp (fun H => div_nonneg H hs.le)
    (Or.imp (fun H => div_nonpos_of_nonpos_of_nonneg H hs.le) (fun H => div_nonneg H hs.le))⟩

/-- Uniform comparison of quadratic and cubic terms on normalized directions. -/
structure Bounds (b p lo : ℝ) where
  L : ℝ
  M : ℝ
  pl : 0 < L
  pm : 0 < M
  bound : ∀ r h v a : ℝ, r ∈ Icc (0:ℝ) 2 → p*lo ≤ (1+r)*k p r →
    admissible b h v a → 0 < size h v a →
    L*size h v a^2 ≤ r*Q p r h v a ∧ Q p r h v a ≤ M*size h v a^2 ∧
    |G p r h v a| ≤ M*size h v a^3

theorem bounds {b p lo : ℝ} (hb : b < 1) (hp : 0 < p) (hp' : p ≤ 1) (hlo : 1 < lo) (hl : lo ≤ 11) :
    Nonempty (Bounds b p lo) := by
  have hne : (directions b p lo).Nonempty := by
    refine ⟨(2,1,0,0),⟨⟨by norm_num,by norm_num,by norm_num,by norm_num⟩,
      ⟨by norm_num,by norm_num,by norm_num,by norm_num⟩⟩,?_,?_,?_⟩
    · change p*lo ≤ (1+2)*k p 2
      unfold k
      linarith only [mul_le_mul_of_nonneg_left hl hp.le,hp']
    · norm_num [size]
    · norm_num [admissible]
  let q := fun z : Dir => Q p z.1 z.2.1 z.2.2.1 z.2.2.2
  let g := fun z : Dir => G p z.1 z.2.1 z.2.2.1 z.2.2.2
  have cq : Continuous q := by unfold q Q u w k; fun_prop
  have cg : Continuous g := by unfold g G u w k; fun_prop
  have pos (z : Dir) (hz : z ∈ directions b p lo) : 0 < q z :=
    nonzero hp hb hz.1.1.1 hz.2.2.1 hz.2.2.2
  obtain ⟨i,hi,mi⟩ := (compactDirections b p lo).exists_isMinOn hne (continuous_fst.mul cq).continuousOn
  obtain ⟨j,hj,mj⟩ := (compactDirections b p lo).exists_isMaxOn hne (cq.add cg.abs).continuousOn
  have ir : 0 < i.1 := lt_of_le_of_ne hi.1.1.1 (by
    intro e
    have h := hi.2.1
    rw [← e] at h
    unfold k at h
    linarith only [h,mul_lt_mul_of_pos_left hlo hp])
  refine ⟨⟨i.1*q i,q j + |g j|,mul_pos ir (pos i hi),
    add_pos_of_pos_of_nonneg (pos j hj) (abs_nonneg _),?_⟩⟩
  intro r h v a hr hpr ha hs
  let t := size h v a
  let z : Dir := (r,h/t,v/t,a/t)
  have hz : z ∈ directions b p lo := normalized hr hpr ha hs
  have low : i.1*q i ≤ r*q z := isMinOn_iff.mp mi z hz
  have high : q z + |g z| ≤ q j + |g j| := isMaxOn_iff.mp mj z hz
  have eq : q z * t^2 = Q p r h v a := by
    change Q p r (h/t) (v/t) (a/t) * t^2 = _
    have ht : 0 < t := hs
    unfold Q u w
    field_simp
  have eg : |g z| * t^3 = |G p r h v a| := by
    have ht : 0 < t := hs
    rw [← abs_of_pos (pow_pos ht 3), ← abs_mul]
    congr 1
    change G p r (h/t) (v/t) (a/t) * t^3 = _
    unfold G u w
    field_simp
  refine ⟨?_,?_,?_⟩
  · rw [← eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right low (sq_nonneg t)
  · rw [← eq]
    exact mul_le_mul_of_nonneg_right (by linarith only [high,abs_nonneg (g z)]) (sq_nonneg t)
  · rw [← eg]
    exact mul_le_mul_of_nonneg_right (by linarith only [high,pos z hz]) (pow_pos hs 3).le

end Separation

namespace Separation

private theorem root {p m : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hm : 1 < m) (hm' : m ≤ 11) :
    ∃ r ∈ Icc (0:ℝ) 2, (1+r)*k p r = p*m := by
  have co : Continuous (fun r : ℝ => (1+r)*k p r) := by unfold k; fun_prop
  apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2) co.continuousOn
  constructor <;> dsimp [k]
  · linarith only [mul_lt_mul_of_pos_left hm hp]
  · linarith only [mul_le_mul_of_nonneg_left hm' hp.le,hp']

private theorem derivative {b p m : ℝ} (o : Crest b m) (e : p = b*(1-b)) {r : ℝ}
    (he : (1+r)*k p r = p*m) (t : ℝ) :
    HasDerivAt (fun s => Q p r (o.X s-m) (o.v s) (o.a s))
       (r*Q p r (o.X t-m) (o.v t) (o.a t) + G p r (o.X t-m) (o.v t) (o.a t)) t := by
  let U : Path := fun s => u p r (o.X s-m) (o.v s)
  let W : Path := fun s => w p r (o.v s) (o.a s)
  have dx : HasDerivAt o.X (o.X t * o.v t) t := o.dx t
  have du : HasDerivAt U (W t+p*(o.X t-m)*o.v t) t := by
    apply (((dx.sub_const m).const_mul p).add ((o.dv t).const_mul (k p r))).congr_deriv
    unfold W w
    linear_combination -o.v t * he
  have dw : HasDerivAt W (r*W t-k p r*U t) t := by
    apply (((o.da t).add ((o.dv t).const_mul (1+r))).const_mul (k p r)).congr_deriv
    rw [← e]
    unfold U W u w k
    ring
  apply ((((du.pow 2).const_mul (k p r)).sub ((du.const_mul r).mul dw)).add (dw.pow 2)).congr_deriv
  unfold Q G U W
  ring

def radius {b p lo : ℝ} (d : Bounds b p lo) := Real.sqrt ((d.L/d.M)^3/2)

theorem radius_pos {b p lo : ℝ} (d : Bounds b p lo) : 0 < radius d :=
  Real.sqrt_pos.mpr (half_pos (pow_pos (div_pos d.pl d.pm) _))

/-- The bound is uniform over the entire strip. No period bound or minimum
distance from equilibrium is assumed. -/
theorem separated {b p lo m : ℝ} (hp : 0 < p) (hlo : 1 < lo) (e : p = b*(1-b))
    (d : Bounds b p lo) (hm : lo ≤ m) (hm' : m ≤ 11) (o : Crest b m)
    (order : ∀ t, admissible b (o.X t-m) (o.v t) (o.a t))
    (neq : ∀ t, 0 < size (o.X t-m) (o.v t) (o.a t)) (s : ℝ) :
    radius d ≤ size (o.X s-m) (o.v s) (o.a s) := by
  obtain ⟨r, hr, he⟩ := root hp (by nlinarith only [e,sq_nonneg (2*b-1)]) (hlo.trans_le hm) hm'
  let q : Path := fun t => Q p r (o.X t-m) (o.v t) (o.a t)
  let g : Path := fun t => G p r (o.X t-m) (o.v t) (o.a t)
  let n : Path := fun t => size (o.X t-m) (o.v t) (o.a t)
  have cmp (t : ℝ) : d.L*n t^2 ≤ r*q t ∧ q t ≤ d.M*n t^2 ∧ |g t| ≤ d.M*n t^3 :=
    d.bound _ _ _ _ hr ((mul_le_mul_of_nonneg_left hm hp.le).trans he.ge) (order t) (neq t)
  have per : Periodic q o.T := by intro t; simp only [q,o.px t,o.pv t,o.pa t]
  obtain ⟨t, hz, ht⟩ := periodic_max o.posT (w := fun t => -q t)
    (fun t => congrArg Neg.neg (per t)) (fun t => (derivative o e he t).neg)
  change -(r*q t+g t) = 0 at hz
  have lower : d.L*n t^2 ≤ d.M*n t^3 := by
    linarith only [(cmp t).1, (cmp t).2.2,neg_le_abs (g t),hz]
  have l : d.L/d.M ≤ n t := by
    apply (div_le_iff₀ d.pm).mpr
    apply le_of_mul_le_mul_right _ (pow_pos (neq t) 2)
    linarith only [lower]
  have hq : 0 < q t := pos_of_mul_pos_right
    ((mul_pos d.pl (pow_pos (neq t) 2)).trans_le (cmp t).1) hr.1
  have u₁ : d.L*(d.L/d.M)^2 ≤ 2*(d.M*n s^2) := by
    calc
      d.L*(d.L/d.M)^2 ≤ d.L*n t^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_pos d.pl d.pm).le l _) d.pl.le
      _ ≤ r*q t := (cmp t).1
      _ ≤ 2*(d.M*n s^2) := mul_le_mul hr.2 ((neg_le_neg_iff.mp (ht s)).trans
        (cmp s).2.1) hq.le (by norm_num)
  apply (sq_le_sq₀ (radius_pos d).le (neq s).le).mp
  unfold radius
  rw [Real.sq_sqrt (half_pos (pow_pos (div_pos d.pl d.pm) 3)).le]
  apply le_of_mul_le_mul_left _ d.pm
  have eq : d.M*((d.L/d.M)^3 / 2) = d.L*(d.L/d.M)^2/2 := by
    have hM := d.pm
    field_simp
  rw [eq]
  linarith only [u₁]

end Separation

#print axioms Separation.bounds
#print axioms Separation.separated

/-- One increasing and one decreasing arc. Endpoints may include stationary points. -/
def swing (T : ℝ) (f : Path) : Prop :=
  ∃ l r : ℝ, l ≤ r ∧ r ≤ l+T ∧ (∀ t ∈ Icc l r, 0 ≤ f t) ∧
    ∀ t ∈ Icc r (l+T), f t ≤ 0

private theorem variation {T C : ℝ} {f g : Path} (pf : Periodic f T)
    (pg : Periodic g T) (df : ∀ t, HasDerivAt f (g t) t) (cg : Continuous g)
    (pos : ∀ t, 0 < f t) (bound : ∀ t, f t ≤ C) (arcs : swing T g) :
    (∫ t in (0:ℝ)..T, |g t|) ≤ 2*C := by
  obtain ⟨l,r,hl,hr,h₁,h₂⟩ := arcs
  have per : Periodic (fun t => |g t|) T := fun t => congrArg abs (pg t)
  have e₁ : (∫ t in l..r, |g t|) = f r-f l := by
    have e : EqOn (fun t => |g t|) g (uIcc l r) := by
      rw [uIcc_of_le hl]
      exact fun t ht => abs_of_nonneg (h₁ t ht)
    rw [intervalIntegral.integral_congr e]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => df t) (cg.intervalIntegrable l r)
  have e₂ : (∫ t in r..l+T, |g t|) = -(f l-f r) := by
    have e : EqOn (fun t => |g t|) (fun t => -g t) (uIcc r (l+T)) := by
      rw [uIcc_of_le hr]
      exact fun t ht => abs_of_nonpos (h₂ t ht)
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => df t)
        (cg.intervalIntegrable r (l+T)), pf l]
  have shift := per.intervalIntegral_add_eq 0 l
  rw [zero_add] at shift
  rw [shift, ← intervalIntegral.integral_add_adjacent_intervals
    (cg.abs.intervalIntegrable l r) (cg.abs.intervalIntegrable r (l+T)),e₁,e₂]
  linarith only [pos l,bound r]

/-- The first-order filter cannot increase total variation. The proof uses
a smooth approximation of absolute value at the critical points. -/
private theorem filter_variation {T a : ℝ} {f g : Path} (ht : 0 < T) (ha : 0 < a)
    (cf : Continuous f) (cg : Continuous g) (pg : Periodic g T)
    (dg : ∀ t, HasDerivAt g (f t-a*g t) t) :
    a*(∫ t in (0:ℝ)..T, |g t|) ≤ (∫ t in (0:ℝ)..T, |f t|) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let e := ε/(a*T)
  have he : 0 < e := div_pos hε (mul_pos ha ht)
  let U := fun t => Real.sqrt (g t ^ 2 + e ^ 2)
  let V := fun t => g t * (f t - a*g t) / U t
  have pos (t : ℝ) : 0 < g t ^ 2 + e ^ 2 := by positivity
  have up (t : ℝ) : 0 < U t := Real.sqrt_pos.mpr (pos t)
  have sq (t : ℝ) : U t ^ 2 = g t ^ 2 + e ^ 2 := Real.sq_sqrt (pos t).le
  have pu : Periodic U T := by intro t; simp only [U,pg t]
  have du (t : ℝ) : HasDerivAt U (V t) t := by
    apply ((((dg t).pow 2).add_const (e^2)).sqrt (pos t).ne').congr_deriv
    change _ / (2*U t) = _
    unfold V
    have un := (up t).ne'
    field_simp
    ring
  have cu : Continuous U := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
  have cv : Continuous V := by unfold V; exact (cg.mul (cf.sub (cg.const_mul a))).div cu (fun t => (up t).ne')
  have zero : (∫ t in (0:ℝ)..T, V t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => du t) (cv.intervalIntegrable _ _),
      show U T = U 0 by simpa using pu 0,sub_self]
  have le (t : ℝ) : a*|g t| + V t ≤ |f t| + a*e := by
    have hg : |g t| ≤ U t := by
      apply (sq_le_sq₀ (abs_nonneg _) (up t).le).mp
      rw [sq_abs, sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have ee : e ≤ U t := by
      apply (sq_le_sq₀ he.le (up t).le).mp
      rw [sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hn : g t*f t ≤ U t*|f t| :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hg (abs_nonneg _)))
    apply le_of_mul_le_mul_right _ (up t)
    rw [add_mul, show V t * U t = g t*(f t-a*g t) from div_mul_cancel₀ _ (up t).ne']
    have H : |g t| * U t ≤ (g t)^2+e*U t := by
      linarith only [sq t,mul_le_mul_of_nonneg_right hg (up t).le,mul_le_mul_of_nonneg_left ee he.le]
    linarith only [hn,mul_le_mul_of_nonneg_left H ha.le]
  have lhs : Continuous (fun t => a*|g t|+V t) := (cg.abs.const_mul a).add cv
  have rhs : Continuous (fun t => |f t|+a*e) := cf.abs.add continuous_const
  have I := intervalIntegral.integral_mono_on (μ := volume) ht.le
    (lhs.intervalIntegrable _ _) (rhs.intervalIntegrable _ _) (fun t _ => le t)
  rw [intervalIntegral.integral_add ((cg.abs.const_mul a).intervalIntegrable _ _) (cv.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,zero,add_zero,
    intervalIntegral.integral_add (cf.abs.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at I
  have H : T*(a*e) = ε := by unfold e; field_simp
  rwa [H] at I

/-- Only the least period is imposed on the chosen crest representative.
Repeated positive periods remain allowed in the converse direction. -/
def Crest.Least {b m : ℝ} (o : Crest b m) : Prop :=
  ∀ s : ℝ, 0 < s → (∀ t, o.X (t+s) = o.X t ∧ o.v (t+s) = o.v t ∧
    o.a (t+s) = o.a t) → o.T ≤ s

theorem Crest.one_swing {b m : ℝ} (o : Crest b m) (hb : 0 < b) (hb' : b < 1)
    (hm : 1 < m) (least : o.Least) : swing o.T (fun t => o.X t * o.v t) := by
  obtain ⟨l,hl,hr,vl,vr,rise,fall⟩ := Cone.two_at hm hb hb' (o.scalar hb) o.posT
    (fun t => ⟨o.px t,o.pv t,o.pa t⟩) least o.peak
  refine ⟨l,0,hl.le,hr.le,?_,?_⟩
  · intro t ht
    apply mul_nonneg (o.x t).le
    rcases ht.1.eq_or_lt with e|h
    · exact (e ▸ vl : o.v t = 0).ge
    rcases ht.2.eq_or_lt with e|h'
    · rw [e,vr]
    exact (rise t ⟨h,h'⟩).le
  · intro t ht
    apply mul_nonpos_of_nonneg_of_nonpos (o.x t).le
    rcases ht.1.eq_or_lt with e|h
    · rw [← e,vr]
    rcases ht.2.eq_or_lt with e|h'
    · rw [e,o.pv,vl]
    exact (fall t ⟨h,h'⟩).le

private theorem velocity {b m x y z : ℝ} (hb : 0 < b) (hb' : b < 1) (hm : 1 < m) :
    size (x-m) (m-y) (b*(y-z)) ≤ 6*(|x*(m-y)|+|z-y|+|x-z|)+2*(m-y) := by
  have h : |x-m| ≤ |x-z|+|z-y|+|m-y| := by
    rw [abs_le]
    constructor <;> linarith only [neg_le_abs (x-z),neg_le_abs (z-y),le_abs_self (m-y),
      le_abs_self (x-z),le_abs_self (z-y),neg_le_abs (m-y)]
  have ha : |b*(y-z)| ≤ |z-y| := by
    rw [abs_mul,abs_of_pos hb,abs_sub_comm y z]
    exact mul_le_of_le_one_left (abs_nonneg _) hb'.le
  have hv : |m-y| ≤ 2*(|x*(m-y)|+|z-y|+|x-z|)+(m-y) := by
    by_cases h₁ : 0 ≤ m-y
    · rw [abs_of_nonneg h₁]
      exact le_add_of_nonneg_left (by positivity)
    rw [abs_of_neg (not_le.mp h₁)]
    by_cases h₂ : 1 ≤ x
    · have e := mul_le_mul_of_nonpos_right h₂ (not_le.mp h₁).le
      linarith only [e,neg_le_abs (x*(m-y)),abs_nonneg (z-y),abs_nonneg (x-z)]
    · linarith only [hm,not_le.mp h₂,neg_le_abs (x-z),neg_le_abs (z-y),abs_nonneg (x*(m-y))]
  unfold size
  linarith only [h,ha,hv,abs_nonneg (x*(m-y)),abs_nonneg (x-z)]

private theorem duration {b m lo : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hlo : 1 < lo) (hl : lo ≤ m) (hm : m ≤ 11)
    (d : Separation.Bounds b (b*(1-b)) lo) (o : Crest b m) (G : o.Least) :
    o.T ≤ 12*(cap b + cap b/b + cap b/(1-b)) / Separation.radius d := by
  have hc := sub_pos.mpr hb'
  have cX : Continuous o.X := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cY : Continuous o.Y := continuous_iff_continuousAt.mpr fun t => (o.dy t).continuousAt
  have cZ : Continuous o.Z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have cv : Continuous o.v := continuous_iff_continuousAt.mpr fun t => (o.dv t).continuousAt
  have cap₀ := (o.upper hb hb' hm).2
  let f : Path := fun t => o.X t * o.v t
  let g : Path := fun t => o.Z t-o.Y t
  let h : Path := fun t => o.X t-o.Z t
  have cf : Continuous f := cX.mul cv
  have cg : Continuous g := cZ.sub cY
  have ch : Continuous h := cX.sub cZ
  have pf : Periodic f o.T := by intro t; simp only [f,o.px t,o.pv t]
  have pg : Periodic g o.T := by intro t; simp only [g,o.pz t,o.py t]
  have ph : Periodic h o.T := by intro t; simp only [h,o.px t,o.pz t]
  have H₁ := variation o.px pf o.dx cf o.x (fun t => (cap₀ t).1) (o.one_swing hb hb' (hlo.trans_le hl) G)
  have Hz := filter_variation o.posT hc cf ch ph (fun t => (o.dx t).sub (o.dz t))
  have Hy := filter_variation o.posT hb (ch.const_mul (1-b)) cg pg
    (fun t => (o.dz t).sub (o.dy t))
  simp only [abs_mul, abs_of_pos hc, intervalIntegral.integral_const_mul] at Hy
  have H₂ : (∫ t in (0:ℝ)..o.T, |g t|) ≤ 2 * (cap b / b) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hb).mpr
    rw [mul_comm]
    exact (Hy.trans Hz).trans H₁
  have H₃ : (∫ t in (0:ℝ)..o.T, |h t|) ≤ 2 * (cap b / (1-b)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    exact Hz.trans H₁
  have H₄ : (∫ t in (0:ℝ)..o.T, o.v t) = 0 := by
    have hlog (t : ℝ) : HasDerivAt (fun x => Real.log (o.X x)) (o.v t) t := by
      apply ((o.dx t).log (o.x t).ne').congr_deriv
      exact mul_div_cancel_left₀ _ (o.x t).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hlog t)
      (cv.intervalIntegrable _ _),show o.X o.T = o.X 0 by simpa using o.px 0,sub_self]
  have low (t : ℝ) : Separation.radius d ≤ 6*(|f t|+|g t|+|h t|)+2*o.v t :=
    (Separation.separated (mul_pos hb hc) hlo rfl d hl hm o
      (fun t => (o.order hb hb' (hlo.trans_le hl) t).1)
      (fun t => (o.order hb hb' (hlo.trans_le hl) t).2) t).trans
      (velocity hb hb' (hlo.trans_le hl))
  have cfg : Continuous (fun t => |f t|+|g t|) := cf.abs.add cg.abs
  have cL : Continuous (fun t => |f t|+|g t|+|h t|) := (cf.abs.add cg.abs).add ch.abs
  have hi := intervalIntegral.integral_mono_on (μ := volume) o.posT.le intervalIntegrable_const
    (((cL.const_mul 6).add (cv.const_mul 2)).intervalIntegrable _ _) (fun t _ => low t)
  simp only [Pi.add_apply] at hi
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_add ((cL.const_mul 6).intervalIntegrable _ _)
      ((cv.const_mul 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,H₄,
    intervalIntegral.integral_add (cfg.intervalIntegrable _ _)
      (ch.abs.intervalIntegrable _ _),
    intervalIntegral.integral_add (cf.abs.intervalIntegrable _ _) (cg.abs.intervalIntegrable _ _)] at hi
  apply (le_div_iff₀ (Separation.radius_pos d)).mpr
  change (∫ t in (0:ℝ)..o.T, |f t|) ≤ _ at H₁
  linarith only [H₁,H₂,H₃,hi]

/-- A single uniform time cap for all crest representatives at gains
between lo and eleven. If the strip is empty, any cap works. -/
theorem uniform_period (b lo : ℝ) :
    ∃ P : ℝ, ∀ m : ℝ, 0 < b → b < 1 → 1 < lo → lo ≤ m → m ≤ 11 →
      ∀ o : Crest b m, o.Least → o.T ≤ P := by
  by_cases h : 0 < b ∧ b < 1 ∧ 1 < lo ∧ lo ≤ 11
  · obtain ⟨d⟩ := Separation.bounds h.2.1 (mul_pos h.1 (sub_pos.mpr h.2.1))
      (by nlinarith only [sq_nonneg (2*b-1)]) h.2.2.1 h.2.2.2
    exact ⟨_,fun _ hb hb' hlo hl hm => duration hb hb' hlo hl hm d⟩
  · refine ⟨0,fun _ hb hb' hlo hl hm => ?_⟩
    exact False.elim (h ⟨hb,hb',hlo,hl.trans hm⟩)

def timeCap (b lo : ℝ) := (uniform_period b lo).choose

#print axioms Crest.one_swing
#print axioms uniform_period

/-- Gain, crest X, initial Z, return time and witness time. Initial Y equals gain. -/
abbrev Point := ℝ × ℝ × ℝ × ℝ × ℝ

def point {b m : ℝ} (o : Crest b m) (s : ℝ) : Point := (m,o.X 0,o.Z 0,o.T,s)

def box (b lo P : ℝ) : Set Point :=
  Icc (lo,lo,lo,0,0) (11,cap b,cap b,P,P)

/-- Continuous endpoint mismatch, X at the witness time and spectral radius
of the signed minors at the return time, on the initial-data rectangle. -/
structure Evaluation (b lo P : ℝ) where
  residual : Point → ℝ × ℝ × ℝ
  sample : Point → ℝ
  rho : Point → ℝ
  cr : ContinuousOn residual (box b lo P)
  cs : ContinuousOn sample (box b lo P)
  cm : ContinuousOn rho (box b lo P)
  initial : ∀ u ∈ box b lo P, u.2.2.2.2 = 0 → sample u = u.2.1

/-- A closed strip of the gain axis. The least-period condition applies only to
the chosen representatives. The reverse implication allows any positive number of
traversals. Both implications concern all cycles, regardless of stability. -/
structure Data (b : ℝ) (C : ℝ → ℝ → Prop) (lo : ℝ) where
  hb : 0 < b
  hb' : b < 1
  ev : Evaluation b lo (timeCap b lo)
  represent : ∀ m r : ℝ, lo ≤ m → m ≤ 11 → C m r →
    ∃ o : Crest b m, o.Least ∧ ∀ s ∈ Icc 0 o.T,
      ev.residual (point o s) = 0 ∧ ev.sample (point o s) = o.X s ∧ ev.rho (point o s) = r
  read : ∀ u ∈ box b lo (timeCap b lo), 0 < u.2.2.2.1 → 0 < u.2.2.2.2 → u.2.2.2.2 ≤ u.2.2.2.1 →
    ev.residual u = 0 → ev.sample u < u.2.1 →
      ∃ (r : ℝ) (n : ℕ), C u.1 r ∧ 0 < r ∧ n ≠ 0 ∧ ev.rho u = r^n

def shots {C : ℝ → ℝ → Prop} {b lo : ℝ} (d : Data b C lo) : Set Point :=
  {u | u ∈ box b lo (timeCap b lo) ∧ u.2.2.2.2 ≤ u.2.2.2.1 ∧ d.ev.residual u = 0 ∧
      d.ev.sample u ≤ 1 ∧ 1 ≤ d.ev.rho u}

theorem compact_shots {C : ℝ → ℝ → Prop} {b lo : ℝ} (d : Data b C lo) : IsCompact (shots d) := by
  have B : IsClosed (box b lo (timeCap b lo)) := isClosed_Icc
  have T : IsClosed {u : Point | u.2.2.2.2 ≤ u.2.2.2.1} :=
    isClosed_le continuous_snd.snd.snd.snd continuous_snd.snd.snd.fst
  have h₁ := B.isClosed_eq d.ev.cr (continuousOn_const (c := 0))
  have h₂ := B.isClosed_le d.ev.cs (continuousOn_const (c := 1))
  have h₃ := B.isClosed_le (continuousOn_const (c := 1)) d.ev.cm
  have h : shots d = box b lo (timeCap b lo) ∩ ({u | u.2.2.2.2 ≤ u.2.2.2.1} ∩
      ({u | u ∈ box b lo (timeCap b lo) ∧ d.ev.residual u = 0} ∩
      ({u | u ∈ box b lo (timeCap b lo) ∧ d.ev.sample u ≤ 1} ∩
       {u | u ∈ box b lo (timeCap b lo) ∧ 1 ≤ d.ev.rho u}))) := by
    ext u
    simp only [shots, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [h]
  exact isCompact_Icc.inter_right (T.inter (h₁.inter (h₂.inter h₃)))

theorem projection {C : ℝ → ℝ → Prop} {b lo : ℝ} (hlo : 1 < lo) (d : Data b C lo)
    (high : ∀ m r : ℝ, 11*(1-b) ≤ m → C m r → r < 1) :
    FailingGains C lo = Prod.fst '' shots d := by
  ext m
  constructor
  · rintro ⟨hlo', r, hr, hr'⟩
    have hm : m ≤ 11 := le_of_not_ge (fun h => hr'.not_gt (high m r (by linarith only [h,d.hb]) hr))
    obtain ⟨o, geo, ho⟩ := d.represent m r hlo' hm hr
    have ot : o.T ≤ timeCap b lo := (uniform_period b lo).choose_spec m d.hb d.hb' hlo hlo' hm o geo
    obtain ⟨s, hs, hx⟩ := o.witness d.hb d.hb'
    obtain ⟨hr₀, hs₀, hm₀⟩ := ho s hs
    obtain ⟨hl, hu⟩ := o.upper d.hb d.hb' hm
    obtain ⟨hx', -, hz'⟩ := hu 0
    have H : point o s ∈ box b lo (timeCap b lo) :=
      ⟨⟨hlo',hlo'.trans hl,hlo'.trans o.down,o.posT.le,hs.1⟩,
       ⟨hm,hx',hz',ot,hs.2.trans ot⟩⟩
    exact ⟨point o s, ⟨H,hs.2,hr₀,hs₀.le.trans hx,hr'.trans hm₀.ge⟩,rfl⟩
  · rintro ⟨u, ⟨hu, ht, he, hx, hr⟩, rfl⟩
    have hs : d.ev.sample u < u.2.1 := hx.trans_lt (hlo.trans_le hu.1.2.1)
    have hpos : 0 < u.2.2.2.2 :=
      lt_of_le_of_ne hu.1.2.2.2.2 (fun e => hs.ne (d.ev.initial u hu e.symm))
    obtain ⟨r,n,hc,hp,hn,hρ⟩ := d.read u hu (hpos.trans_le ht) hpos ht he hs
    rw [hρ] at hr
    exact ⟨hu.1.1, r, hc, le_of_not_gt fun h => hr.not_gt (pow_lt_one₀ hp.le h hn)⟩

theorem compact {C : ℝ → ℝ → Prop} {b lo : ℝ} (hlo : 1 < lo) (d : Data b C lo)
    (high : ∀ m r : ℝ, 11*(1-b) ≤ m → C m r → r < 1) : IsCompact (FailingGains C lo) := by
  rw [projection hlo d high]
  exact (compact_shots d).image continuous_fst

#print axioms Crest.upper
#print axioms Crest.witness
#print axioms compact

open Basins Topology

def initialState (b m x z : ℝ) : State := (x,0,b*(m-z))
def initialPoint (b : ℝ) (u : Point) : State := initialState b u.1 u.2.1 u.2.2.1

def fundamental {b m : ℝ} (c : Cycle m b) (T : ℝ) : Prop :=
  0 < T ∧ (∀ t, c.x (t+T) = c.x t ∧ c.v (t+T) = c.v t ∧ c.a (t+T) = c.a t) ∧
  ∀ s : ℝ, 0 < s → (∀ t, c.x (t+s) = c.x t ∧ c.v (t+s) = c.v t ∧ c.a (t+s) = c.a t) → T ≤ s

/-- On any returning trajectory, positivity of X at time zero implies
positivity of all three physical coordinates throughout. -/
private theorem positive_return {b m : ℝ} {T : ℝ} {x v a : Path} (hb : 0 < b) (hb' : b < 1)
    (h₀ : 0 < x 0) (ht : 0 < T)
    (per : ∀ t, x (t+T) = x t ∧ v (t+T) = v t ∧ a (t+T) = a t)
    (der : ∀ t, HasDerivAt x (v t * x t) t ∧ HasDerivAt v (a t) t ∧
      HasDerivAt a (b*(1-b)*(m-v t) - (b+(1-b))*a t - b*1*(1-b)*x t) t) :
    ∀ t, 0 < x t ∧ v t < m ∧ a t < b*(m-v t) := by
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun t => (der t).2.1.continuousAt
  let J := fun t => ∫ u in (0:ℝ)..t, v u
  have dj (t : ℝ) : HasDerivAt J (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable 0 t)
      cv.aestronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
  have dc (t : ℝ) : HasDerivAt (fun u => x u * Real.exp (-J u)) 0 t := by
    apply ((der t).1.mul (dj t).neg.exp).congr_deriv
    ring
  have pos (t : ℝ) : 0 < x t := by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => dc u)
      (intervalIntegrable_const (a := (0:ℝ)) (b := t) (c := (0:ℝ)))
    simp only [intervalIntegral.integral_zero] at e
    exact pos_of_mul_pos_left ((sub_eq_zero.mp e.symm).trans_gt
      (mul_pos h₀ (Real.exp_pos _))) (Real.exp_pos _).le
  let y (t : ℝ) := m-v t
  let z (t : ℝ) := m-v t-a t/b
  have py : Periodic y T := fun t => by simp only [y,(per t).2.1]
  have pz : Periodic z T := fun t => by simp only [z,(per t).2.1,(per t).2.2]
  have dz (t : ℝ) : HasDerivAt z ((1-b)*(x t-z t)) t := by
    apply (((der t).2.1.const_sub m).sub ((der t).2.2.div_const b)).congr_deriv
    unfold z
    field_simp
    ring
  have dy (t : ℝ) : HasDerivAt y (b*(z t-y t)) t := by
    apply ((der t).2.1.const_sub m).congr_deriv
    unfold z y
    field_simp
    ring
  have hz := barrier ht (sub_pos.mpr hb') pz dz pos
  have hy := barrier ht hb py dy hz
  intro t
  exact ⟨pos t,sub_pos.mp (hy t),by
    rw [mul_comm]
    exact (div_lt_iff₀ hb).mp (sub_pos.mp (hz t))⟩

/-- A forward solution that returns and visits a second point
extends uniquely to a nonconstant, two-sided periodic solution. -/
theorem extend_different {b m : ℝ} {f : ℝ → State} {T s : ℝ}
    (hb : 0 < b) (hb' : b < 1) (hf : Forward m b f) (pos : 0 < (f 0).1)
    (hT : 0 < T) (hs : 0 < s) (he : f T = f 0) (ne : f s ≠ f 0) :
    ∃ c : Cycle m b, c.state 0 = f 0 ∧
      ∀ t, c.x (t+T) = c.x t ∧ c.v (t+T) = c.v t ∧ c.a (t+T) = c.a t := by
  have per : ∀ t, 0 ≤ t → f (t+T) = f t :=
    (hf.shift hT.le).eq_on hf (by simpa using he)
  have jump (t : ℝ) (ht : 0 ≤ t) (k : ℕ) : f (t + k*T) = f t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, per _ (by positivity), ih]
  have hshift (t : ℝ) : ∃ n : ℕ, 0 < t + n*T := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-t/T)
    exact ⟨n,by linarith only [(div_lt_iff₀ hT).mp hn]⟩
  choose n hn using hshift
  let w (t : ℝ) := f (t + n t*T)
  have hw (t : ℝ) (k : ℕ) (ht : 0 < t + k*T) : w t = f (t + k*T) := by
    unfold w
    rw [← jump _ (hn t).le k, ← jump _ ht.le (n t)]
    congr 1
    ring
  have hw' (t : ℝ) (ht : 0 ≤ t) : w t = f t := jump t ht (n t)
  have pw : Periodic w T := by
    intro t
    rw [hw (t+T) (n t) (by linarith only [hn t,hT]), add_right_comm,
      per _ (hn t).le]
  have df (t : ℝ) : HasDerivAt w (field m b (w t)) t := by
    apply ((hf _ (hn t).le).comp_add_const t (n t*T)).congr_of_eventuallyEq
    have hc : ContinuousAt (fun u : ℝ => u + n t*T) t := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds (hn t))] with u hu
    exact hw u (n t) hu
  let x := fun t => (w t).1
  let v := fun t => (w t).2.1
  let a := fun t => (w t).2.2
  have hp : ∀ t, x (t+T) = x t ∧ v (t+T) = v t ∧ a (t+T) = a t := by
    intro t
    simp only [x,v,a,pw t,and_self]
  have eqs : ScalarCycle m b b 1 (1-b) x v a := by
    have pos₀ : 0 < x 0 := by unfold x; rw [hw' _ le_rfl]; exact pos
    have der : ∀ t, HasDerivAt x (v t * x t) t ∧ HasDerivAt v (a t) t ∧
        HasDerivAt a (b*(1-b)*(m-v t) - (b+(1-b))*a t - b*1*(1-b)*x t) t := by
      intro t
      have d := (df t).hasFDerivAt
      have dx : HasDerivAt x (v t*x t) t := by
        apply d.fst.hasDerivAt.congr_deriv
        simp [field,x,v]
      have dv : HasDerivAt v (a t) t := by
        apply d.snd.fst.hasDerivAt.congr_deriv
        simp [field,a]
      have da : HasDerivAt a (b*(1-b)*(m-v t-x t)-a t) t := by
        apply d.snd.snd.hasDerivAt.congr_deriv
        simp [field,x,v,a]
      exact ⟨dx,dv,da.congr_deriv (by ring)⟩
    refine ⟨positive_return hb hb' pos₀ hT hp der,der,⟨T,hT,hp⟩,s,0,?_⟩
    by_contra! heq
    apply ne
    rw [← hw' _ hs.le,← hw' _ le_rfl]
    exact Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2)
  exact ⟨⟨x,v,a,eqs⟩,hw' _ le_rfl,hp⟩

theorem extend_return {b m : ℝ} {f : ℝ → State} {T s : ℝ}
    (hb : 0 < b) (hb' : b < 1) (hf : Forward m b f) (pos : 0 < (f 0).1)
    (hT : 0 < T) (hs : 0 < s) (he : f T = f 0) (ne : (f s).1 < (f 0).1) :
    ∃ c : Cycle m b, c.state 0 = f 0 ∧
      ∀ t, c.x (t+T) = c.x t ∧ c.v (t+T) = c.v t ∧ c.a (t+T) = c.a t :=
  extend_different hb hb' hf pos hT hs he (fun e => ne.ne (congrArg Prod.fst e))

theorem to_crest {b m : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (c : Cycle m b) {T : ℝ} (hT : fundamental c T) :
    ∃ (o : Crest b m) (h : ℝ), o.Least ∧ o.T = T ∧
      (∀ t, o.X t = c.x (t+h)) ∧ initialState b m (o.X 0) (o.Z 0) = c.state h := by
  obtain ⟨ht,per,least⟩ := hT
  obtain ⟨h,hd,top⟩ := periodic_max ht (w := c.x) (d := fun t => c.v t * c.x t)
    (fun t => (per t).1) (fun t => (c.eqs.2.1 t).1)
  have hv := (mul_eq_zero.mp hd).resolve_right (c.eqs.1 h).1.ne'
  obtain ⟨s,hs⟩ := c.above hb hb'
  have ha := ((Cone.crest hm hb hb' c.eqs hv).resolve_left
    (fun h' => (hs.trans_le (top s)).not_ge h'.1.le)).2
  let X (t : ℝ) := c.x (t+h)
  let Y (t : ℝ) := m-c.v (t+h)
  let Z (t : ℝ) := m-c.v (t+h)-c.a (t+h)/b
  have hv' (t : ℝ) : m-Y t = c.v (t+h) := sub_sub_cancel _ _
  have ha' (t : ℝ) : b*(Y t-Z t) = c.a (t+h) := by
    unfold Z Y
    rw [sub_sub_cancel, mul_div_cancel₀ _ hb.ne']
  have hy : Y 0 = m := by simp [Y,hv]
  have hz : b*(m-Z 0) = c.a h := by simpa only [hy,zero_add] using ha' 0
  have hz' : m ≤ Z 0 := le_of_not_gt fun h' =>
    (hz.trans_lt ha).not_ge (mul_nonneg hb.le (sub_nonneg.mpr h'.le))
  have moves : ∃ t, m-Y t ≠ 0 := by
    by_contra! zero
    have e : c.v = fun _ => 0 := by
      funext t
      simpa only [hv',sub_add_cancel] using zero (t-h)
    have d := (c.eqs.2.1 h).2.1
    rw [e] at d
    exact ha.ne (d.unique (hasDerivAt_const _ _))
  let o : Crest b m := {
    X := X, Y := Y, Z := Z, T := T, posT := ht
    px := fun t => by unfold X; rw [add_right_comm, (per _).1]
    py := fun t => by unfold Y; rw [add_right_comm, (per _).2.1]
    pz := fun t => by unfold Z; rw [add_right_comm, (per _).2.1,(per _).2.2]
    x := fun t => (c.eqs.1 _).1
    y := fun t => sub_pos.mpr (c.eqs.1 _).2.1
    z := fun t => sub_pos.mpr ((div_lt_iff₀ hb).mpr (by
      rw [mul_comm]; exact (c.eqs.1 _).2.2))
    dx := fun t => by
      rw [hv',mul_comm]
      exact ((c.eqs.2.1 _).1).comp_add_const t h
    dy := fun t => by
      apply (((c.eqs.2.1 (t+h)).2.1.comp_add_const t h).const_sub m).congr_deriv
      linarith only [ha' t]
    dz := fun t => by
      obtain ⟨_,dv,da⟩ := c.eqs.2.1 (t+h)
      apply (((dv.comp_add_const t h).const_sub m).sub
        ((da.comp_add_const t h).div_const b)).congr_deriv
      unfold X Z
      field_simp
      ring
    peak := fun t => by simp only [X,zero_add]; exact top _
    start := hy, down := hz', moves := moves }
  refine ⟨o,h,?_,rfl,fun _ => rfl,?_⟩
  · intro S hS p
    apply least S hS
    intro t
    have h₁ (u : ℝ) : o.v u = c.v (u+h) := hv' u
    have h₂ (u : ℝ) : o.a u = c.a (u+h) := ha' u
    have h₃ (u : ℝ) : o.X u = c.x (u+h) := rfl
    simpa only [h₁,h₂,h₃,show t-h+S+h = t+S by ring,sub_add_cancel] using p (t-h)
  · change initialState b m (X 0) (Z 0) = _
    simp only [initialState,Cycle.state,X,zero_add,hv,hz]

namespace Augmented
open Metric

/-- Include the constant gain in the state so both trajectories solve
one autonomous equation. -/
private def dyn (b : ℝ) (p : ℝ × State) : ℝ × State :=
  (0, field p.1 b p.2)

/-- Solutions of an autonomous equation on the forward half line. -/
def Runs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : E → E) (f : ℝ → E) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt f (D (f t)) t

private theorem Runs.cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E → E} {f : ℝ → E} (hf : Runs D f) {T : ℝ} :
    ContinuousOn f (Icc 0 T) :=
  fun t ht => (hf t ht.1).continuousAt.continuousWithinAt

private theorem local_dyn (b : ℝ) : LocallyLipschitz (dyn b) := by
  have hs : ContDiff ℝ 1 (dyn b) := by unfold dyn field; fun_prop
  exact hs.locallyLipschitz

/-- Finite-time continuity in initial conditions for any two forward solutions.
The first hitting time keeps the comparison in a compact ball. -/
private theorem uniform {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {D : E → E} (hd : LocallyLipschitz D) {f : ℝ → E} (hf : Runs D f)
    {T ε : ℝ} (_hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ → E, Runs D g →
      dist (g 0) (f 0) < δ → ∀ t ∈ Icc 0 T, dist (g t) (f t) < ε := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.cont (T := T))
  let S : Set E := closedBall 0 (M+ε)
  have hS : IsCompact S := isCompact_closedBall _ _
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    hd.locallyLipschitzOn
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
    (v := fun _ => D) (s := fun _ => S) (fun _ _ => hK)
    hg.cont (fun u hu => (hg u hu.1).hasDerivWithinAt) hgin
    hf.cont (fun u hu => (hf u hu.1).hasDerivWithinAt) hfin
    le_rfl s ⟨hs.1, le_rfl⟩
  rw [sub_zero] at hbound
  have cmp : Real.exp (K*s) ≤ Real.exp (K*T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg)
  exact ((lt_div_iff₀ (Real.exp_pos _)).mp hδ).not_ge
    (hs'.trans (hbound.trans (mul_le_mul_of_nonneg_left cmp dist_nonneg)))

theorem Runs.eq_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {D : E → E} (hd : LocallyLipschitz D) {f g : ℝ → E} (hf : Runs D f) (hg : Runs D g)
    (he : f 0 = g 0) : ∀ t, 0 ≤ t → f t = g t := by
  intro t ht
  by_contra ne
  obtain ⟨δ,hδ,h⟩ := uniform hd hg ht (dist_pos.mpr ne)
  exact (lt_irrefl _) (h f hf (by simpa only [he, dist_self] using hδ) t ⟨ht,le_rfl⟩)

/-- Joint continuity in the gain, the initial data, and time. -/
theorem joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {D : E → E} (hd : LocallyLipschitz D) {A : Type} [TopologicalSpace A] {r : Set A} {T : ℝ}
    {f : A → ℝ → E} {τ : A → ℝ} (hf : ∀ x ∈ r, Runs D (f x))
    (h₀ : ContinuousOn (fun x => f x 0) r)
    (ht : Continuous τ) (hT : ∀ x ∈ r, τ x ∈ Icc 0 T) :
    ContinuousOn (fun x => f x (τ x)) r := by
  intro x hx
  have hc : ContinuousAt (fun y => f x (τ y)) x :=
    ((hf x hx _ (hT x hx).1).continuousAt).comp ht.continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,h⟩ := uniform hd (hf x hx) ((hT x hx).1.trans (hT x hx).2) (half_pos he)
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp (h₀ x hx) δ hδ,
    Metric.tendsto_nhds.mp hc.continuousWithinAt (ε/2) (half_pos he)] with y hy ha hb
  have e : dist (f y (τ y)) (f x (τ y)) < ε / 2 :=
    h _ (hf y hy) ha _ (hT y hy)
  exact lt_of_le_of_lt (dist_triangle _ (f x (τ y)) _) ((add_lt_add e hb).trans_eq (add_halves ε))

end Augmented

/-- The remaining analytic inputs concern the forward initial-value problem
and the radius of its signed minor matrix. Only the radius is required to
obey a phase and iteration law, and only on actual periodic orbits. -/
structure Model (b : ℝ) (C : ℝ → ℝ → Prop) (lo : ℝ) where
  hb : 0 < b
  hb' : b < 1
  hlo : 1 < lo
  flow : ℝ → State → ℝ → State
  rho : ℝ → State → ℝ → ℝ
  solves : ∀ m x z : ℝ, 1 < m → 0 < x → 0 < z →
    let f := flow m (initialState b m x z)
    Forward m b f ∧ f 0 = initialState b m x z
  cr : ContinuousOn (fun u : Point => rho u.1 (initialPoint b u) u.2.2.2.1)
    (box b lo (timeCap b lo))
  spectrum : ∀ m r : ℝ, lo ≤ m → m ≤ 11 →
    (C m r ↔ ∃ (c : Cycle m b) (T : ℝ), fundamental c T ∧ rho m (c.state 0) T = r)
  floquet : ∀ m : ℝ, lo ≤ m → m ≤ 11 → ∀ (c : Cycle m b) (T : ℝ), fundamental c T →
    0 < rho m (c.state 0) T ∧ ∀ s : ℝ, ∀ n : ℕ, 0 < n →
      rho m (c.state s) ((n:ℝ)*T) = (rho m (c.state 0) T)^n

namespace Model

theorem continuous_flow {C : ℝ → ℝ → Prop} {b lo : ℝ} (d : Model b C lo) {τ : Point → ℝ} (ht : Continuous τ)
    (hT : ∀ u ∈ box b lo (timeCap b lo), τ u ∈ Icc 0 (timeCap b lo)) :
    ContinuousOn (fun u : Point => d.flow u.1 (initialPoint b u) (τ u))
      (box b lo (timeCap b lo)) := by
  have valid (u : Point) (hu : u ∈ box b lo (timeCap b lo)) :
      Forward u.1 b (d.flow u.1 (initialPoint b u)) ∧
      d.flow u.1 (initialPoint b u) 0 = initialPoint b u := by
    have hl := zero_lt_one.trans d.hlo
    exact d.solves _ _ _ (d.hlo.trans_le hu.1.1)
      (hl.trans_le hu.1.2.1) (hl.trans_le hu.1.2.2.1)
  let f (u : Point) (t : ℝ) := (u.1,d.flow u.1 (initialPoint b u) t)
  have hf (u : Point) (hu : u ∈ box b lo (timeCap b lo)) : Augmented.Runs (Augmented.dyn b) (f u) :=
    fun t h => (hasDerivAt_const t u.1).prodMk ((valid u hu).1 t h)
  have hc : Continuous (initialPoint b) := by unfold initialPoint initialState; fun_prop
  have hi : ContinuousOn (fun u => f u 0) (box b lo (timeCap b lo)) :=
    continuous_fst.continuousOn.prodMk (hc.continuousOn.congr fun u hu => (valid u hu).2)
  exact (Augmented.joint (Augmented.local_dyn b) hf hi ht hT).snd

def evaluate {C : ℝ → ℝ → Prop} {b lo : ℝ} (d : Model b C lo) : Evaluation b lo (timeCap b lo) where
  residual := fun u => d.flow u.1 (initialPoint b u) u.2.2.2.1 - initialPoint b u
  sample := fun u => (d.flow u.1 (initialPoint b u) u.2.2.2.2).1
  rho := fun u => d.rho u.1 (initialPoint b u) u.2.2.2.1
  cr := (d.continuous_flow continuous_snd.snd.snd.fst (fun _ h =>
    ⟨h.1.2.2.2.1,h.2.2.2.2.1⟩)).sub
      (show Continuous (initialPoint b) by unfold initialPoint initialState; fun_prop).continuousOn
  cs := (d.continuous_flow continuous_snd.snd.snd.snd (fun _ h =>
    ⟨h.1.2.2.2.2,h.2.2.2.2.2⟩)).fst
  cm := d.cr
  initial := by
    intro u hu h
    rw [h]
    have hl := zero_lt_one.trans d.hlo
    exact congrArg Prod.fst (d.solves _ _ _ (d.hlo.trans_le hu.1.1)
      (hl.trans_le hu.1.2.1) (hl.trans_le hu.1.2.2.1)).2

/-- Normalize a cycle at a crest in the forward direction. In the
reverse direction build its global periodic extension from the return,
then recover the multiplier of its fundamental period. -/
def data {C : ℝ → ℝ → Prop} {b lo : ℝ} (d : Model b C lo) : Data b C lo where
  hb := d.hb
  hb' := d.hb'
  ev := d.evaluate
  represent := by
    intro m r hl hm hr
    obtain ⟨c,T,hT,rfl⟩ := (d.spectrum m r hl hm).mp hr
    obtain ⟨o,h,hL,ho,hx,hi⟩ := to_crest (d.hlo.trans_le hl) d.hb d.hb' c hT
    refine ⟨o,hL,?_⟩
    intro s hs
    let y := initialState b m (o.X 0) (o.Z 0)
    obtain ⟨hf,hf₀⟩ := d.solves _ _ _ (d.hlo.trans_le hl) (o.x 0) (o.z 0)
    have hg : Forward m b (fun t => c.state (t+h)) :=
      fun t _ => (c.deriv _).comp_add_const t h
    have eq : ∀ t, 0 ≤ t → d.flow m y t = c.state (t+h) :=
      hf.eq_on hg (by rw [hf₀,zero_add,hi])
    change d.flow m y o.T - y = 0 ∧ (d.flow m y s).1 = o.X s ∧ d.rho m y o.T = _
    refine ⟨sub_eq_zero.mpr ?_,?_,?_⟩
    · rw [eq _ o.posT.le,ho,add_comm]
      change c.state (h+T) = initialState b m (o.X 0) (o.Z 0)
      rw [hi]
      simpa only [Cycle.state,Prod.mk.injEq] using hT.2.1 h
    · rw [eq _ hs.1,hx]
      rfl
    · unfold y
      rw [hi,ho]
      simpa using (d.floquet m hl hm c T hT).2 h 1 one_pos
  read := by
    intro u hu ht hs _ he hsm
    have h₀ := zero_lt_one.trans d.hlo
    have hm := d.hlo.trans_le hu.1.1
    obtain ⟨hf,hi⟩ := d.solves _ _ _ hm (h₀.trans_le hu.1.2.1) (h₀.trans_le hu.1.2.2.1)
    change d.flow u.1 (initialPoint b u) u.2.2.2.1 - initialPoint b u = 0 at he
    obtain ⟨c,hc,pc⟩ := extend_return d.hb d.hb' hf
      (by rw [hi]; exact h₀.trans_le hu.1.2.1) ht hs
      ((sub_eq_zero.mp he).trans hi.symm) (by rw [hi]; exact hsm)
    obtain ⟨S,hS,pS,lS⟩ := Cone.exists_least hm d.hb d.hb' c.eqs
    obtain ⟨n,hn,hT⟩ := Cone.multiple hS pS lS ht pc
    have H : fundamental c S := ⟨hS,pS,lS⟩
    obtain ⟨hp₀,pow⟩ := d.floquet u.1 hu.1.1 hu.2.1 c S H
    refine ⟨_,n,(d.spectrum u.1 _ hu.1.1 hu.2.1).mpr ⟨c,S,H,rfl⟩,hp₀,hn.ne',?_⟩
    change d.rho u.1 (initialPoint b u) u.2.2.2.1 = _
    have hy : c.state 0 = initialPoint b u := hc.trans hi
    rw [← hy,← hT]
    exact pow 0 n hn

end Model

#print axioms Model.data
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Shooting
