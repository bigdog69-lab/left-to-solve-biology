import Antichain

/-!
# Consecutive turns on a compact invariant set

On a segment on which v has sign s, the bounded quantity
s (C+1) X + v a increases at a rate at least X |v| + a²,
where C bounds |a'| / X. This also bounds the gaps between turns.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.Invariant
open Function Filter Set Topology

private theorem length_bound {m b : ℝ} {K : Set State} (h : Invariant m b K)
    (nz : ∀ p ∈ K, p.2.1 = 0 → p.2.2 ≠ 0)
    (g : ℝ → State) (hg : ∀ t, g t ∈ K) (dg : ∀ t, HasDerivAt g (field m b (g t)) t)
    (s : ℝ) : ∃ H : ℝ, ∀ l r : ℝ, l < r →
      (∀ t ∈ Icc l r, s*(g t).2.1 = |(g t).2.1|) → r-l ≤ H := by
  let G := fun p : State => (field m b p).2.2
  have cG : Continuous G := (field_lipschitz m b).continuous.snd.snd
  have c : ContinuousOn (fun p : State => G p / p.1) K :=
    cG.continuousOn.div continuous_fst.continuousOn (fun p hp => (h.pos p hp).1.ne')
  obtain ⟨C,hC⟩ := h.compact.exists_bound_of_continuousOn c
  let e := fun p : State => s*(C+1)*p.1 + p.2.1*p.2.2
  let d := fun p : State => |p.2.1| * p.1 + p.2.2 ^ 2
  obtain ⟨B,hB⟩ := h.compact.exists_bound_of_continuousOn
    (f := e) (by unfold e; fun_prop)
  obtain ⟨p,hp,low⟩ := h.compact.exists_isMinOn ⟨_,hg 0⟩
    (f := d) (by unfold d; fun_prop)
  have pos : 0 < d p := by
    by_cases hv : p.2.1 = 0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (abs_nonneg _) (h.pos p hp).1.le)
        (sq_pos_of_ne_zero (nz p hp hv))
    exact add_pos_of_pos_of_nonneg (mul_pos (abs_pos.mpr hv) (h.pos p hp).1) (sq_nonneg _)
  let D := fun p : State => s*(C+1)*(p.2.1*p.1) + (p.2.2*p.2.2+p.2.1*G p)
  have de (t : ℝ) : HasDerivAt (e ∘ g) (D (g t)) t := by
    have d₁ := (dg t).hasFDerivAt
    apply ((d₁.fst.hasDerivAt.const_mul (s*(C+1))).add
      (d₁.snd.fst.hasDerivAt.mul d₁.snd.snd.hasDerivAt)).congr_deriv
    simp [D,G,field]
  refine ⟨(B+B)/d p,?_⟩
  intro l r hl hs
  obtain ⟨t,ht,dt⟩ := exists_hasDerivAt_eq_slope (e ∘ g) (D ∘ g) hl
    (fun u _ => (de u).continuousAt.continuousWithinAt) (fun u _ => de u)
  have bound : |G (g t)| ≤ C * (g t).1 := by
    have H := hC _ (hg t)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (h.pos _ (hg t)).1] at H
    exact (div_le_iff₀ (h.pos _ (hg t)).1).mp H
  have aux : -((g t).2.1*G (g t)) ≤ |(g t).2.1| * (C * (g t).1) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left bound (abs_nonneg _)
  have lb : d p ≤ D (g t) := by
    refine (isMinOn_iff.mp low _ (hg t)).trans ?_
    unfold d D
    linear_combination aux - (C+1)*(g t).1*(hs t (Ioo_subset_Icc_self ht))
  change D (g t) = (e (g r)-e (g l))/(r-l) at dt
  have L := hB _ (hg l)
  have R := hB _ (hg r)
  rw [Real.norm_eq_abs] at L R
  rw [dt,le_div_iff₀ (sub_pos.mpr hl)] at lb
  rw [le_div_iff₀ pos,mul_comm]
  linarith only [lb,(neg_le_abs _).trans L,(le_abs_self _).trans R]

private theorem hits {m b : ℝ} {K : Set State} (h : Invariant m b K)
    (nz : ∀ p ∈ K, p.2.1 = 0 → p.2.2 ≠ 0)
    (g : ℝ → State) (hg : ∀ t, g t ∈ K) (dg : ∀ t, HasDerivAt g (field m b (g t)) t) :
    ∃ H : ℝ, 0 < H ∧ ∀ l r : ℝ, r-l = H → ∃ u ∈ Icc l r, (g u).2.1 = 0 := by
  obtain ⟨A,ha⟩ := h.length_bound nz g hg dg 1
  obtain ⟨B,hb⟩ := h.length_bound nz g hg dg (-1)
  let H := max (max A B) 0 + 1
  have Hpos : 0 < H := by unfold H; linarith only [le_max_right (max A B) 0]
  refine ⟨H,Hpos,?_⟩
  intro l r he
  have hl : l < r := sub_pos.mp (by rw [he]; exact Hpos)
  let v := fun t => (g t).2.1
  have cv : ContinuousOn v (Icc l r) :=
    fun u _ => (dg u).continuousAt.snd.fst.continuousWithinAt
  by_contra miss
  have no : (0:ℝ) ∉ v '' Icc l r := miss
  have mem := left_mem_Icc.mpr hl.le
  rcases le_total 0 (v l) with h₁ | h₁
  · have top := ha l r hl (fun t ht => by
      have ht' : 0 ≤ v t := le_of_not_gt fun hn => no
        (isPreconnected_Icc.intermediate_value ht mem cv ⟨hn.le,h₁⟩)
      exact (one_mul _).trans (abs_of_nonneg ht').symm)
    rw [he] at top
    unfold H at top
    linarith only [top,le_max_left A B,le_max_left (max A B) 0]
  have top := hb l r hl (fun t ht => by
    have ht' : v t ≤ 0 := le_of_not_gt fun hn => no
      (isPreconnected_Icc.intermediate_value mem ht cv ⟨h₁,hn.le⟩)
    exact (neg_one_mul _).trans (abs_of_nonpos ht').symm)
  rw [he] at top
  unfold H at top
  linarith only [top,le_max_right A B,le_max_left (max A B) 0]

theorem turns_of_nonzero {m b : ℝ} {K : Set State} (h : Invariant m b K)
    (nz : ∀ p ∈ K, p.2.1 = 0 → p.2.2 ≠ 0)
    (g : ℝ → State) (hg : ∀ t, g t ∈ K) (dg : ∀ t, HasDerivAt g (field m b (g t)) t)
    (t : ℝ) : ∃ l r : ℝ, l < t ∧ t < r ∧ (g l).2.1 = 0 ∧ (g r).2.1 = 0 ∧
      (∀ u ∈ Ioo l t, (g u).2.1 ≠ 0) ∧ (∀ u ∈ Ioo t r, (g u).2.1 ≠ 0) := by
  let v := fun u => (g u).2.1
  have cv : Continuous v :=
    continuous_iff_continuousAt.mpr fun u => (dg u).continuousAt.snd.fst
  have Z : IsClosed {u | v u = 0} := isClosed_eq cv continuous_const
  have isolated : ∀ᶠ u in 𝓝[≠] t, v u ≠ 0 := by
    by_cases e : v t = 0
    · have d : HasDerivAt v (g t).2.2 t := by
        apply (dg t).hasFDerivAt.snd.fst.hasDerivAt.congr_deriv
        simp [field]
      exact d.eventually_ne (nz _ (hg t) e)
    exact (cv.continuousAt.eventually_ne e).filter_mono nhdsWithin_le_nhds
  obtain ⟨a,hat,ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (isolated.filter_mono (nhdsLT_le_nhdsNE t))
  obtain ⟨b,htb,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (isolated.filter_mono (nhdsGT_le_nhdsNE t))
  change a < t at hat
  change t < b at htb
  obtain ⟨H,_,found⟩ := h.hits nz g hg dg
  obtain ⟨ll,hll,el⟩ := found (a-H) a (by ring)
  obtain ⟨rr,hrr,er⟩ := found b (b+H) (by ring)
  obtain ⟨l,⟨hl,ez⟩,ml⟩ := ((isCompact_Icc (a := a-H) (b := a)).inter_right Z).exists_isMaxOn
    ⟨ll,hll,el⟩ continuousOn_id
  obtain ⟨r,⟨hr,ey⟩,mr⟩ := ((isCompact_Icc (a := b) (b := b+H)).inter_right Z).exists_isMinOn
    ⟨rr,hrr,er⟩ continuousOn_id
  refine ⟨l,r,hl.2.trans_lt hat,htb.trans_le hr.1,ez,ey,?_,?_⟩
  · intro u hu eq
    rcases le_or_gt u a with h|h
    · exact hu.1.not_ge (isMaxOn_iff.mp ml u ⟨⟨hl.1.trans hu.1.le,h⟩,eq⟩)
    exact ha ⟨h,hu.2⟩ eq
  intro u hu eq
  rcases lt_or_ge u b with h|h
  · exact hb ⟨hu.1,h⟩ eq
  exact hu.2.not_ge (isMinOn_iff.mp mr u ⟨⟨h,hu.2.le.trans hr.2⟩,eq⟩)

theorem turns {m b : ℝ} {K : Set State} (h : Invariant m b K)
    (hb : 0 < b) (hb' : b < 1)
    (g : ℝ → State) (hg : ∀ t, g t ∈ K) (dg : ∀ t, HasDerivAt g (field m b (g t)) t)
    (t : ℝ) : ∃ l r : ℝ, l < t ∧ t < r ∧ (g l).2.1 = 0 ∧ (g r).2.1 = 0 ∧
      (∀ u ∈ Ioo l t, (g u).2.1 ≠ 0) ∧ (∀ u ∈ Ioo t r, (g u).2.1 ≠ 0) := by
  refine h.turns_of_nonzero ?_ g hg dg t
  intro p hp hv
  rcases h.crest hb hb' hp hv with q|q
  · exact q.2.ne'
  exact q.2.ne

#print axioms turns

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.Invariant
