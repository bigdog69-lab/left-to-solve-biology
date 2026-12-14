import Basins

/-!
# Global existence in the positive region

Continue finite-time solutions by uniform Picard steps on each bounded time strip.
The step size depends only on that strip and an a priori estimate. For the
oscillator, positivity and the bound on X + Y + Z supply that estimate.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Set Filter Function Topology Metric
open scoped NNReal

namespace Extension

/-- A solution on a compact interval, with genuine derivatives at both ends. -/
def Segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (p : E) (T : ℝ) (f : ℝ → E) : Prop :=
  f 0 = p ∧ ∀ t ∈ Icc 0 T, HasDerivAt f (F t (f t)) t

/-- Uniform spatial Lipschitz constants on bounded time-state rectangles. -/
def Regular {E : Type*} [NormedAddCommGroup E] (F : ℝ → E → E) : Prop :=
  Continuous (uncurry F) ∧ ∀ T R : ℝ, ∃ K : ℝ≥0,
    ∀ t ∈ Icc (-1) (T+1), LipschitzOnWith K (F t) (closedBall 0 R)

theorem step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : ℝ → E → E} (reg : Regular F) (T R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 T, ∀ x : E, ‖x‖ ≤ R →
      ∃ g : ℝ → E, g s = x ∧ ∀ t ∈ Icc s (s+δ), HasDerivAt g (F t (g t)) t := by
  let J := Icc (-1 : ℝ) (T+1)
  let D := closedBall (0 : E) (R+1)
  obtain ⟨K,hK⟩ := reg.2 T (R+1)
  have compact : IsCompact (J ×ˢ D) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn reg.1.continuousOn
  let L := Real.toNNReal M
  let δ : ℝ := 1/(2*(L+1))
  have pos : 0 < δ := by unfold δ; positivity
  have size : 2*δ ≤ 1 := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [L.coe_nonneg]
  refine ⟨δ,pos,?_⟩
  intro s hs x hx
  let A := Icc (s-2*δ) (s+2*δ)
  have subT : A ⊆ J := by
    intro t ht
    exact ⟨by linarith only [ht.1,hs.1,size],by linarith only [ht.2,hs.2,size]⟩
  have subD : closedBall x (↑(1 : ℝ≥0) : ℝ) ⊆ D := by
    intro y hy
    rw [mem_closedBall,dist_zero_right]
    rw [mem_closedBall,NNReal.coe_one,dist_eq_norm] at hy
    linarith only [norm_le_norm_sub_add y x,hy,hx]
  let center : A := ⟨s,by constructor <;> linarith only [pos]⟩
  have pl : IsPicardLindelof F center x 1 0 L K := by
    constructor
    · exact fun t ht => (hK t (subT ht)).mono subD
    · intro z _
      exact (reg.1.comp (continuous_id.prodMk (continuous_const (y := z)))).continuousOn
    · intro t ht z hz
      exact (hM (t,z) ⟨subT ht,subD hz⟩).trans (Real.le_coe_toNNReal _)
    · change (L : ℝ) * max (s+2*δ-s) (s-(s-2*δ)) ≤ _ - _
      rw [add_sub_cancel_left,sub_sub_cancel,max_self,NNReal.coe_one,NNReal.coe_zero,sub_zero]
      unfold δ
      rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
  obtain ⟨g,ig,dg⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨g,ig,?_⟩
  intro t ht
  have h : t ∈ Ioo (s-2*δ) (s+2*δ) :=
    ⟨by linarith only [pos,ht.1],by linarith only [pos,ht.2]⟩
  exact (dg t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)

theorem splice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {p : E} {s t : ℝ} {f g : ℝ → E}
    (hs : 0 ≤ s) (hf : Segment F p s f) (ig : g s = f s)
    (dg : ∀ u ∈ Icc s t, HasDerivAt g (F u (g u)) u) :
    ∃ w, Segment F p t w := by
  let w := fun u : ℝ => if u ≤ s then f u else g u
  have left (u : ℝ) (hu : u ≤ s) : w u = f u := if_pos hu
  have right (u : ℝ) (hu : s ≤ u) : w u = g u := by
    rcases hu.eq_or_lt with h|h
    · subst u; exact (left s le_rfl).trans ig.symm
    exact if_neg h.not_ge
  refine ⟨w,(left 0 hs).trans hf.1,?_⟩
  intro u hu
  rcases lt_trichotomy u s with h|h|h
  · rw [left u h.le]
    apply (hf.2 u ⟨hu.1,h.le⟩).congr_of_eventuallyEq
    exact (gt_mem_nhds h).mono fun v hv => left v (le_of_lt hv)
  · subst u
    have l : HasDerivWithinAt w (F s (w s)) (Iic s) s := by
      rw [left s le_rfl]
      exact (hf.2 s ⟨hs,le_rfl⟩).hasDerivWithinAt.congr_of_mem left self_mem_Iic
    have r : HasDerivWithinAt w (F s (w s)) (Ici s) s := by
      rw [right s le_rfl]
      exact (dg s ⟨le_rfl,hu.2⟩).hasDerivWithinAt.congr_of_mem right self_mem_Ici
    exact (l.union r).hasDerivAt (by simp)
  · rw [right u h.le]
    apply (dg u ⟨h.le,hu.2⟩).congr_of_eventuallyEq
    exact (lt_mem_nhds h).mono fun v hv => right v (le_of_lt hv)


/-- For each time cap a single bound must work for *all* finite solutions. -/
def Bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (p : E) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ f, Segment F p t f → ‖f t‖ ≤ R

theorem finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : ℝ → E → E} {p : E} (reg : Regular F) (bound : Bounded F p)
    (T : ℝ) (hT : 0 ≤ T) : ∃ f, Segment F p T f := by
  obtain ⟨R,hR⟩ := bound T hT
  obtain ⟨δ,pos,next⟩ := step reg T (max R ‖p‖)
  have aux (n : ℕ) : ∀ t ∈ Icc 0 T, t ≤ (n:ℝ)*δ → ∃ f, Segment F p t f := by
    induction n with
    | zero =>
      intro t ht small
      simp only [Nat.cast_zero,zero_mul] at small
      obtain rfl := le_antisymm small ht.1
      obtain ⟨g,ig,dg⟩ := next 0 ht p (le_max_right _ _)
      exact ⟨g,ig,fun u hu => dg u ⟨hu.1,hu.2.trans (by linarith only [pos])⟩⟩
    | succ n ih =>
      intro t ht small
      rw [Nat.cast_succ,add_mul,one_mul] at small
      let s := max 0 (t-δ)
      have hs : s ∈ Icc 0 T :=
        ⟨le_max_left _ _,max_le hT (by linarith only [ht.2,pos])⟩
      obtain ⟨f,hf⟩ := ih s hs (max_le (by positivity) (by linarith only [small]))
      obtain ⟨g,ig,dg⟩ := next s hs (f s) ((hR s hs f hf).trans (le_max_left _ _))
      have le : t ≤ s+δ := sub_le_iff_le_add.mp (le_max_right _ _)
      exact splice hs.1 hf ig fun u hu => dg u ⟨hu.1,hu.2.trans le⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  exact aux n T ⟨hT,le_rfl⟩ ((div_lt_iff₀ pos).mp hn).le

theorem agree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {p : E} {f g : ℝ → E} {s t u : ℝ}
    (reg : Regular F) (hf : Segment F p s f) (hg : Segment F p t g)
    (hu : 0 ≤ u) (hus : u ≤ s) (hut : u ≤ t) : f u = g u := by
  have cf : ContinuousOn f (Icc 0 u) :=
    fun v hv => (hf.2 v ⟨hv.1,hv.2.trans hus⟩).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc 0 u) :=
    fun v hv => (hg.2 v ⟨hv.1,hv.2.trans hut⟩).continuousAt.continuousWithinAt
  obtain ⟨A,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn cf
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn cg
  obtain ⟨K,hK⟩ := reg.2 u (max A B)
  apply ODE_solution_unique_of_mem_Icc_right (v := F) (s := fun _ => closedBall 0 (max A B))
    (K := K) _ cf _ _ cg _ _ (hf.1.trans hg.1.symm) (show u ∈ Icc 0 u from ⟨hu,le_rfl⟩)
  · exact fun v hv => hK v ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
  · exact fun v hv => (hf.2 v ⟨hv.1,hv.2.le.trans hus⟩).hasDerivWithinAt
  · intro v hv
    rw [mem_closedBall,dist_zero_right]
    exact (ha v (Ico_subset_Icc_self hv)).trans (le_max_left _ _)
  · exact fun v hv => (hg.2 v ⟨hv.1,hv.2.le.trans hut⟩).hasDerivWithinAt
  · intro v hv
    rw [mem_closedBall,dist_zero_right]
    exact (hb v (Ico_subset_Icc_self hv)).trans (le_max_right _ _)

/-- Continuation by a priori control on compact time intervals. -/
theorem forward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : ℝ → E → E} {p : E} (reg : Regular F) (bound : Bounded F p) :
    ∃ f : ℝ → E, f 0 = p ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt f (F t (f t)) t := by
  let cap (t : ℝ) := max t 0 + 1
  have pos (t : ℝ) : 0 ≤ cap t := add_nonneg (le_max_right _ _) zero_le_one
  choose g hg using fun t : ℝ => finite reg bound (max t 0 + 1) (pos t)
  let f := fun t => g (max t 0) t
  refine ⟨f,(hg (max 0 0)).1,?_⟩
  intro t ht
  have small : t < cap t := (le_max_left _ _).trans_lt (lt_add_one _)
  have eq : f =ᶠ[𝓝 t] g t := by
    rcases ht.eq_or_lt with h|h
    · subst t
      filter_upwards [gt_mem_nhds small] with u hu
      by_cases h : 0 ≤ u
      · have hs : u ≤ cap (max u 0) := by simp [cap,max_eq_left h]
        exact agree (f := g (max u 0)) reg (hg (max u 0)) (hg 0) h hs hu.le
      simp [f,max_eq_right (le_of_not_ge h)]
    filter_upwards [gt_mem_nhds small,lt_mem_nhds h] with u hu h0
    have hs : u ≤ cap (max u 0) := by simp [cap,max_eq_left h0.le]
    exact agree (f := g (max u 0)) reg (hg (max u 0)) (hg t) h0.le hs hu.le
  rw [eq.eq_of_nhds]
  exact (hg t).2 t ⟨ht,small.le⟩ |>.congr_of_eventuallyEq eq


/-- In particular, a time-dependent homogeneous system with a uniform
Lipschitz constant on each compact time interval has a forward solution. -/
theorem linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : ℝ → E → E} (cont : Continuous (uncurry F)) (zero : ∀ t, F t 0 = 0)
    (lip : ∀ T : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc (-1) (T+1), LipschitzWith K (F t)) (p : E) :
    ∃ f : ℝ → E, f 0 = p ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt f (F t (f t)) t := by
  have reg : Regular F := by
    refine ⟨cont,?_⟩
    intro T _
    obtain ⟨K,hK⟩ := lip T
    exact ⟨K,fun t ht => (hK t ht).lipschitzOnWith⟩
  apply forward reg
  intro T _
  obtain ⟨K,hK⟩ := lip T
  refine ⟨‖p‖ * Real.exp (K*T),?_⟩
  intro t ht f hf
  have df (u : ℝ) (hu : u ∈ Ico 0 t) := hf.2 u (Ico_subset_Icc_self hu)
  have le (u : ℝ) (hu : u ∈ Ico 0 t) : ‖F u (f u)‖ ≤ K * ‖f u‖ + 0 := by
    have hu' : u ∈ Icc (-1 : ℝ) (T+1) :=
      ⟨by linarith only [hu.1],by linarith only [hu.2,ht.2]⟩
    simpa only [zero,dist_zero_right,add_zero] using (hK u hu').dist_le_mul (f u) 0
  have b := norm_le_gronwallBound_of_norm_deriv_right_le (f' := fun u => F u (f u))
    (HasDerivAt.continuousOn hf.2) (fun u hu => (df u hu).hasDerivWithinAt)
    (le_of_eq (congrArg norm hf.1)) le t ⟨ht.1,le_rfl⟩
  rw [gronwallBound_ε0,sub_zero] at b
  exact b.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)) (norm_nonneg _))

end Extension

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
