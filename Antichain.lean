import Flow

/-!
# Ordered pairs in compact invariant sets

The compact invariant sets here exclude the interior equilibrium. Adjoin
that point for comparison before taking a maximum over ordered pairs.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Set Filter Function Topology Metric

structure Invariant (m b : ℝ) (K : Set State) : Prop where
  compact : IsCompact K
  pos : ∀ p ∈ K, Positive m b p
  away : (m,0,0) ∉ K
  full : ∀ p ∈ K, ∃ g : ℝ → State, g 0 = p ∧ (∀ t, g t ∈ K) ∧
    (∀ t, HasDerivAt g (field m b (g t)) t)


namespace Invariant

def z (m b : ℝ) (p : State) := m-p.2.1-p.2.2/b

/-- Ordered pairs in a set of scalar states. -/
def pairs (m b : ℝ) (S : Set State) : Set (State × State) :=
  (S ×ˢ S) ∩ {w | w.1.1 ≤ w.2.1 ∧ z m b w.2 ≤ z m b w.1 ∧ w.2.2.1 ≤ w.1.2.1}

def gap (m b : ℝ) (w : State × State) :=
  z m b w.1 - z m b w.2 + (w.1.2.1 - w.2.2.1)

private theorem full_insert {m b : ℝ} {K : Set State} (h : Invariant m b K)
    {p : State} (hp : p ∈ insert (m,0,0) K) :
    ∃ g : ℝ → State, g 1 = p ∧ (∀ t, g t ∈ insert (m,0,0) K) ∧
      (∀ t, HasDerivAt g (field m b (g t)) t) := by
  rcases hp with rfl|hp
  · refine ⟨fun _ => (m,0,0),rfl,fun _ => mem_insert _ _,fun t => ?_⟩
    apply (hasDerivAt_const t ((m,0,0) : State)).congr_deriv
    simp [field]
    rfl
  obtain ⟨g,hg,hgK,dg⟩ := h.full p hp
  exact ⟨fun t => g (t-1),by simpa using hg,fun _ => mem_insert_of_mem _ (hgK _),
    fun t => (dg (t-1)).comp_sub_const t 1⟩

private theorem pos_insert {m b : ℝ} {K : Set State} (h : Invariant m b K)
    (hm : 0 < m) {p : State} (hp : p ∈ insert (m,0,0) K) : 0 < p.1 := by
  rcases hp with rfl|hp
  · exact hm
  exact (h.pos p hp).1

private theorem deriv_coords {m b : ℝ} (hb : 0 < b) {g : ℝ → State}
    {t : ℝ} (d : HasDerivAt g (field m b (g t)) t) :
    HasDerivAt (fun s => (g s).1) ((g t).2.1*(g t).1) t ∧
    HasDerivAt (fun s => (g s).2.1) (b*(m-(g t).2.1-z m b (g t))) t ∧
    HasDerivAt (fun s => z m b (g s)) ((1-b)*((g t).1-z m b (g t))) t := by
  obtain ⟨dx,dy,dz⟩ := physical_deriv hb d
  refine ⟨dx.congr_deriv (by ring),?_,dz⟩
  apply d.hasFDerivAt.snd.fst.hasDerivAt.congr_deriv
  simp [field,z]
  field_simp

/-- At a maximum gap its derivative from the left is nonnegative.
The reversed-order comparison gives admissibility at all earlier times. -/
private theorem eq_of_max {m b : ℝ} {K : Set State} (h : Invariant m b K)
    (hm : 0 < m) (hb : 0 < b) (hb' : b < 1) {p q : State}
    (hpq : (p,q) ∈ pairs m b (insert (m,0,0) K))
    (hx : IsMaxOn (gap m b) (pairs m b (insert (m,0,0) K)) (p,q)) : p = q := by
  obtain ⟨g,hg,pg,dg⟩ := h.full_insert hpq.1.1
  obtain ⟨f,hf,pf,df⟩ := h.full_insert hpq.1.2
  let P := fun t => (f t).1 - (g t).1
  let Q := fun t => z m b (g t) - z m b (f t)
  let R := fun t => (g t).2.1 - (f t).2.1
  have cdg := fun t => deriv_coords hb (dg t)
  have cdf := fun t => deriv_coords hb (df t)
  have dP (t : ℝ) : HasDerivAt P ((f t).2.1*P t - (g t).1*R t) t := by
    apply ((cdf t).1.sub (cdg t).1).congr_deriv
    unfold P R
    ring
  have dQ (t : ℝ) : HasDerivAt Q ((b-1)*Q t - (1-b)*P t) t := by
    apply ((cdg t).2.2.sub (cdf t).2.2).congr_deriv
    unfold P Q
    ring
  have dR (t : ℝ) : HasDerivAt R (-b*R t - b*Q t) t := by
    apply ((cdg t).2.1.sub (cdf t).2.1).congr_deriv
    unfold Q R
    ring
  have pp : 0 ≤ P 1 := by unfold P; rw [hg,hf]; exact sub_nonneg.mpr hpq.2.1
  have pq : 0 ≤ Q 1 := by unfold Q; rw [hg,hf]; exact sub_nonneg.mpr hpq.2.2.1
  have pr : 0 ≤ R 1 := by unfold R; rw [hg,hf]; exact sub_nonneg.mpr hpq.2.2.2
  have comp := Cone.interval (A := fun t => (f t).2.1) (B := fun t => (g t).1)
    one_pos hb hb' pp pq pr
    (continuous_iff_continuousAt.mpr fun t => (cdf t).2.1.continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (cdg t).1.continuousAt)
    (fun t => (h.pos_insert hm (pg t)).le) dP dQ dR
  have best (t : ℝ) (ht : t ∈ Icc 0 1) : Q t + R t ≤ Q 1 + R 1 := by
    obtain ⟨a,c,d⟩ := comp t ht
    have he := isMaxOn_iff.mp hx (g t,f t)
      ⟨⟨pg t,pf t⟩,sub_nonneg.mp a,sub_nonneg.mp c,sub_nonneg.mp d⟩
    unfold Q R
    rw [hg,hf]
    exact he
  have sign : 0 ≤ ((b-1)*Q 1 - (1-b)*P 1)+(-b*R 1 - b*Q 1) := by
    apply ge_of_tendsto ((dQ 1).add (dR 1)).tendsto_slope_zero_left
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (neg_lt_zero.mpr one_pos))] with x hx₀ hx₁
    change x < 0 at hx₀
    change -1 < x at hx₁
    simp only [smul_eq_mul,Pi.add_apply]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hx₀.le)
      (sub_nonpos.mpr (best _ ⟨by linarith only [hx₁],by linarith only [hx₀]⟩))
  have hpn := mul_nonneg (sub_nonneg.mpr hb'.le) pp
  have hrn := mul_nonneg hb.le pr
  have ep : P 1 = 0 := (mul_eq_zero.mp (show (1-b)*P 1 = 0 by
    linarith only [sign,pq,hpn,hrn])).resolve_left (sub_pos.mpr hb').ne'
  have eq : Q 1 = 0 := by linarith only [sign,pq,hpn,hrn]
  have er : R 1 = 0 := (mul_eq_zero.mp (show b*R 1 = 0 by
    linarith only [sign,pq,hpn,hrn])).resolve_left hb.ne'
  unfold P at ep
  unfold Q at eq
  unfold R at er
  rw [hg,hf] at ep eq er
  unfold z at eq
  refine Prod.ext (sub_eq_zero.mp ep).symm (Prod.ext (sub_eq_zero.mp er) ?_)
  exact (div_left_inj' hb.ne').mp (show p.2.2/b = q.2.2/b by linarith only [eq,er])

/-- A compact invariant set and the equilibrium together contain no
distinct weakly ordered pair. -/
theorem antichain {m b : ℝ} {K : Set State} (h : Invariant m b K)
    (hm : 0 < m) (hb : 0 < b) (hb' : b < 1) {p q : State}
    (hpq : (p,q) ∈ pairs m b (insert (m,0,0) K)) : p = q := by
  have c : IsCompact (insert ((m,0,0) : State) K) := h.compact.insert _
  have cp : IsCompact (pairs m b (insert (m,0,0) K)) := by
    apply (c.prod c).inter_right
    have cz : Continuous (z m b) := by unfold z; fun_prop
    exact (isClosed_le continuous_fst.fst continuous_snd.fst).inter
      ((isClosed_le (cz.comp continuous_snd) (cz.comp continuous_fst)).inter
        (isClosed_le continuous_snd.snd.fst continuous_fst.snd.fst))
  have cg : Continuous (gap m b) := by unfold gap z; fun_prop
  obtain ⟨⟨x,y⟩,ha,hmax⟩ := cp.exists_isMaxOn ⟨(p,q),hpq⟩ cg.continuousOn
  have ex := h.eq_of_max hm hb hb' ha hmax
  subst y
  apply h.eq_of_max hm hb hb' hpq
  rw [isMaxOn_iff]
  intro w hw
  refine (isMaxOn_iff.mp hmax w hw).trans ?_
  simp only [gap,sub_self,add_zero]
  exact add_nonneg (sub_nonneg.mpr hpq.2.2.1) (sub_nonneg.mpr hpq.2.2.2)

/-- In particular, the two-coordinate projection on X,v is injective. -/
theorem projection {m b : ℝ} {K : Set State} (h : Invariant m b K)
    (hm : 0 < m) (hb : 0 < b) (hb' : b < 1)
    {p q : State} (hp : p ∈ K) (hq : q ∈ K) (hx : p.1 = q.1) (hv : p.2.1 = q.2.1) :
    p = q := by
  rcases le_total (z m b p) (z m b q) with hl|hl
  · exact (h.antichain hm hb hb' (p := q) (q := p)
      ⟨⟨mem_insert_of_mem _ hq,mem_insert_of_mem _ hp⟩,hx.ge,hl,hv.le⟩).symm
  exact h.antichain hm hb hb'
    ⟨⟨mem_insert_of_mem _ hp,mem_insert_of_mem _ hq⟩,hx.le,hl,hv.ge⟩

theorem crest {m b : ℝ} {K : Set State} (h : Invariant m b K)
    (hb : 0 < b) (hb' : b < 1) {p : State} (hp : p ∈ K) (hv : p.2.1 = 0) :
    (p.1 < m ∧ 0 < p.2.2) ∨ (m < p.1 ∧ p.2.2 < 0) := by
  have hm : 0 < m := by simpa [hv] using (h.pos p hp).2.1
  have hn : p ≠ (m,0,0) := fun e => h.away (e ▸ hp)
  have pos (hx : p.1 ≤ m) : 0 < p.2.2 := by
    by_contra! ha
    apply hn
    apply h.antichain hm hb hb'
    refine ⟨⟨mem_insert_of_mem _ hp,mem_insert _ _⟩,hx,?_,hv.ge⟩
    simp [z,hv,div_nonpos_of_nonpos_of_nonneg ha hb.le]
  have neg (hx : m ≤ p.1) : p.2.2 < 0 := by
    by_contra! ha
    apply hn
    symm
    apply h.antichain hm hb hb'
    refine ⟨⟨mem_insert _ _,mem_insert_of_mem _ hp⟩,hx,?_,hv.le⟩
    simp [z,hv,div_nonneg ha hb.le]
  rcases lt_trichotomy p.1 m with hx|hx|hx
  · exact Or.inl ⟨hx,pos hx.le⟩
  · exact ((pos hx.le).not_ge (neg hx.ge).le).elim
  exact Or.inr ⟨hx,neg hx.le⟩

#print axioms projection
#print axioms crest

end Invariant
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
