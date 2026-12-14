import Flow

/-!
# Persistence in the open positive octant

Since X' ≤ mX, the two linear filters retain a positive fraction of X.
This gives an upper bound for X, hence for both filters. The primitive
log X − Y/b − Z/(1−b), with derivative m−X, then gives a lower bound.
The resulting compact set depends on the initial point.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Set Filter Function Topology

namespace Persistence

/-- A scalar lower barrier tested only strictly below the threshold. -/
theorem lower {f d : ℝ → ℝ} {L : ℝ} (df : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (d t) t)
    (init : L ≤ f 0) (rise : ∀ t : ℝ, 0 ≤ t → f t < L → 0 < d t) :
    ∀ t : ℝ, 0 ≤ t → L ≤ f t := by
  intro t ht
  by_contra! bad
  have cf : ContinuousOn f (Icc 0 t) :=
    fun u hu => (df u hu.1).continuousAt.continuousWithinAt
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht) cf
  have hs' := (isMinOn_iff.mp hmin t ⟨ht,le_rfl⟩).trans_lt bad
  have pos := rise s hs.1 hs'
  have hs0 : 0 < s := hs.1.lt_of_ne fun e => hs'.not_ge (e ▸ init)
  apply pos.not_ge
  apply le_of_tendsto (df s hs.1).tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (sub_neg.mpr hs0))] with r hr hl
  change r < 0 at hr
  change 0-s < r at hl
  have cmp := isMinOn_iff.mp hmin (s+r)
    ⟨by linarith only [hl],by linarith only [hr,hs.2]⟩
  simp only [smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hr.le) (sub_nonneg.mpr cmp)

theorem upper {f d : ℝ → ℝ} {M : ℝ} (df : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (d t) t)
    (init : f 0 ≤ M) (fall : ∀ t : ℝ, 0 ≤ t → M < f t → d t < 0) :
    ∀ t : ℝ, 0 ≤ t → f t ≤ M := by
  intro t ht
  apply neg_le_neg_iff.mp
  exact lower (f := fun u => -f u) (d := fun u => -d u) (fun u hu => (df u hu).neg)
    (neg_le_neg init) (fun u hu h => neg_pos.mpr (fall u hu (neg_lt_neg_iff.mp h))) t ht

/-- A filter with input at least a times X retains some strictly positive
fraction of X for the entire future. -/
theorem fraction {m c a : ℝ} {x f g d : ℝ → ℝ} (hm : 0 < m) (hc : 0 < c) (ha : 0 < a)
    (hx : ∀ t : ℝ, 0 ≤ t → 0 < x t) (hf : 0 < f 0)
    (dx : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (d t) t)
    (growth : ∀ t : ℝ, 0 ≤ t → d t ≤ m*x t)
    (df : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (c*(g t-f t)) t)
    (input : ∀ t : ℝ, 0 ≤ t → a*x t ≤ g t) :
    ∃ k : ℝ, 0 < k ∧ ∀ t : ℝ, 0 ≤ t → k*x t ≤ f t := by
  let k := min (f 0 / x 0) (c*a / (m+c))
  have hk : 0 < k := lt_min (div_pos hf (hx 0 le_rfl)) (by positivity)
  have hk₀ : k*x 0 ≤ f 0 := (le_div_iff₀ (hx 0 le_rfl)).mp (min_le_left _ _)
  have hk₁ : k*(m+c) ≤ c*a :=
    (le_div_iff₀ (add_pos hm hc)).mp (min_le_right _ _)
  have cmp : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t - k*x t := by
    refine lower (f := fun t => f t - k*x t) (d := fun t => c*(g t-f t)-k*d t)
      (fun t ht => (df t ht).sub ((dx t ht).const_mul k)) (sub_nonneg.mpr hk₀) ?_
    intro t ht h
    linarith only [mul_le_mul_of_nonneg_right hk₁ (hx t ht).le,
      mul_le_mul_of_nonneg_left (growth t ht) hk.le,
      mul_le_mul_of_nonneg_left (input t ht) hc.le, mul_neg_of_pos_of_neg hc h]
  exact ⟨k,hk,fun t ht => sub_nonneg.mp (cmp t ht)⟩

theorem bounds {m b : ℝ} {w : ℝ → State} (h : Forward m b w)
    (hm : 1 < m) (hb : 0 < b) (hb' : b < 1) (hp : Positive m b (w 0)) :
    ∃ L M : ℝ, 0 < L ∧ ∀ t : ℝ, 0 ≤ t →
      (w t).1 ∈ Icc L M ∧ m-(w t).2.1 ∈ Icc L M ∧ m-(w t).2.1-(w t).2.2/b ∈ Icc L M := by
  let x := fun u => (w u).1
  let y := fun u => m - (w u).2.1
  let z := fun u => m - (w u).2.1 - (w u).2.2/b
  have d (t : ℝ) (ht : 0 ≤ t) := physical_deriv hb (h t ht)
  have pos := h.positive hb hb' hp
  have px (t : ℝ) (ht : 0 ≤ t) : 0 < x t := (pos t ht).1
  have py (t : ℝ) (ht : 0 ≤ t) : 0 < y t := (pos t ht).2.1
  have pz (t : ℝ) (ht : 0 ≤ t) : 0 < z t := (pos t ht).2.2
  have dx (t : ℝ) (ht : 0 ≤ t) : HasDerivAt x ((m-y t)*x t) t := (d t ht).1
  have dy (t : ℝ) (ht : 0 ≤ t) : HasDerivAt y (b*(z t-y t)) t := (d t ht).2.1
  have dz (t : ℝ) (ht : 0 ≤ t) : HasDerivAt z ((1-b)*(x t-z t)) t := (d t ht).2.2
  have gr (t : ℝ) (ht : 0 ≤ t) : (m-y t)*x t ≤ m*x t :=
    mul_le_mul_of_nonneg_right (sub_le_self _ (py t ht).le) (px t ht).le
  have hm₀ : 0 < m := zero_lt_one.trans hm
  have hc := sub_pos.mpr hb'
  obtain ⟨a,ha,za⟩ := fraction hm₀ hc zero_lt_one px (pz 0 le_rfl) dx gr dz
    (fun _ _ => (one_mul _).le)
  obtain ⟨k,hk,yk⟩ := fraction hm₀ hb ha px (py 0 le_rfl) dx gr dy za
  let M := max (max (x 0) (y 0)) (max (z 0) (m/k))
  have cap : m/k ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have ux : ∀ t : ℝ, 0 ≤ t → x t ≤ M := by
    refine upper dx ((le_max_left _ _).trans (le_max_left _ _)) ?_
    intro t ht big
    have hh := (div_lt_iff₀ hk).mp (cap.trans_lt big)
    rw [mul_comm] at hh
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (hh.trans_le (yk t ht))) (px t ht)
  have uz : ∀ t : ℝ, 0 ≤ t → z t ≤ M :=
    upper dz ((le_max_left _ _).trans (le_max_right _ _)) fun t ht big =>
      mul_neg_of_pos_of_neg hc (sub_neg.mpr ((ux t ht).trans_lt big))
  have uy : ∀ t : ℝ, 0 ≤ t → y t ≤ M :=
    upper dy ((le_max_right _ _).trans (le_max_left _ _)) fun t ht big =>
      mul_neg_of_pos_of_neg hb (sub_neg.mpr ((uz t ht).trans_lt big))
  let G := fun t => Real.log (x t) - y t/b - z t/(1-b)
  let B := min (G 0) (Real.log m - M/b - M/(1-b))
  have dG (t : ℝ) (ht : 0 ≤ t) : HasDerivAt G (m-x t) t := by
    have ht' := px t ht
    apply ((((dx t ht).log ht'.ne').sub ((dy t ht).div_const b)).sub
      ((dz t ht).div_const (1-b))).congr_deriv
    field_simp
    ring
  have gl : ∀ t : ℝ, 0 ≤ t → B ≤ G t := by
    refine lower dG (min_le_left _ _) ?_
    intro t ht small
    have cap' : G t < Real.log m - M/b - M/(1-b) := small.trans_le (min_le_right _ _)
    apply sub_pos.mpr
    apply (Real.log_lt_log_iff (px t ht) hm₀).mp
    unfold G at cap'
    linarith only [cap',div_le_div_of_nonneg_right (uy t ht) hb.le,
      div_le_div_of_nonneg_right (uz t ht) hc.le]
  have lx (t : ℝ) (ht : 0 ≤ t) : Real.exp B ≤ x t := by
    rw [← Real.le_log_iff_exp_le (px t ht)]
    apply (gl t ht).trans
    exact (sub_le_self _ (div_pos (pz t ht) hc).le).trans
      (sub_le_self _ (div_pos (py t ht) hb).le)
  let L := min (Real.exp B) (min (k*Real.exp B) (a*Real.exp B))
  refine ⟨L,M,lt_min (Real.exp_pos _) (lt_min (by positivity) (by positivity)),?_⟩
  intro t ht
  refine ⟨⟨(min_le_left _ _).trans (lx t ht),ux t ht⟩,⟨?_,uy t ht⟩,⟨?_,uz t ht⟩⟩
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
      ((mul_le_mul_of_nonneg_left (lx t ht) hk.le).trans (yk t ht))
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
      ((mul_le_mul_of_nonneg_left (lx t ht) ha.le).trans (za t ht))

end Persistence


theorem Forward.persistent {m b : ℝ} {w : ℝ → State} (h : Forward m b w)
    (hm : 1 < m) (hb : 0 < b) (hb' : b < 1) (hp : Positive m b (w 0)) :
    ∃ K : Set State, IsCompact K ∧ (∀ p ∈ K, Positive m b p) ∧
      ∀ t : ℝ, 0 ≤ t → w t ∈ K := by
  obtain ⟨L,M,hL,bounds⟩ := Persistence.bounds h hm hb hb' hp
  let D : Set State := Icc L M ×ˢ Icc L M ×ˢ Icc L M
  let F : State → State := fun p => (p.1,m-p.2.1,b*(p.2.1-p.2.2))
  have hc : Continuous F := by unfold F; fun_prop
  have compact : IsCompact D := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine ⟨F '' D,compact.image hc,?_,?_⟩
  · rintro p ⟨q,hq,rfl⟩
    simp only [F,Positive,sub_sub_cancel,mul_div_cancel_left₀ _ hb.ne']
    exact ⟨hL.trans_le hq.1.1,hL.trans_le hq.2.1.1,hL.trans_le hq.2.2.1⟩
  · intro t ht
    refine ⟨((w t).1,m-(w t).2.1,m-(w t).2.1-(w t).2.2/b),bounds t ht,?_⟩
    simp [F,mul_div_cancel₀ _ hb.ne']

#print axioms Forward.persistent
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
