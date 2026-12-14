import Compact
import Extension

/-!
# The positive forward Wilhelm–Heinrich flow

Work with the physical variables X, Y, Z. Integrating factors keep them
strictly positive. Their sum can grow at most exponentially, providing
the a priori bound for the continuation theorem.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Set Filter Function Topology Metric

/-- Positive physical coordinates in the scalar state space. -/
def Positive (m b : ℝ) (p : State) : Prop :=
  0 < p.1 ∧ 0 < m - p.2.1 ∧ 0 < m - p.2.1 - p.2.2/b

theorem physical_deriv {m b t : ℝ} {w : ℝ → State} (hb : 0 < b)
    (h : HasDerivAt w (field m b (w t)) t) :
    let x := fun u => (w u).1
    let y := fun u => m - (w u).2.1
    let z := fun u => m - (w u).2.1 - (w u).2.2/b
    HasDerivAt x ((m-y t)*x t) t ∧ HasDerivAt y (b*(z t-y t)) t ∧
      HasDerivAt z ((1-b)*(x t-z t)) t := by
  have d := h.hasFDerivAt
  have dy : HasDerivAt (fun u => m - (w u).2.1) (-(w t).2.2) t := by
    apply (d.snd.fst.hasDerivAt.const_sub m).congr_deriv
    simp [field]
  have da : HasDerivAt (fun u => (w u).2.2)
      (b*(1-b)*(m-(w t).2.1-(w t).1)-(w t).2.2) t := by
    apply d.snd.snd.hasDerivAt.congr_deriv
    simp [field]
  refine ⟨?_,dy.congr_deriv ?_,(dy.sub (da.div_const b)).congr_deriv ?_⟩
  · apply d.fst.hasDerivAt.congr_deriv
    simp [field]
  · field_simp
    ring
  · field_simp
    ring

/-- Stop the comparison at the first nonpositive value, so the
differential inequality is needed only in the positive region. -/
private theorem positive_of_rate {f d : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (h0 : 0 < f 0) (df : ∀ t ∈ Icc 0 T, HasDerivAt f (d t) t)
    (k : ℝ) (low : ∀ t ∈ Icc 0 T, 0 < f t → 0 ≤ k*f t+d t) : 0 < f T := by
  by_contra! h
  let B := Icc 0 T ∩ f ⁻¹' Iic 0
  have compact : IsCompact B := (isCompact_Icc (a := (0:ℝ)) (b := T)).of_isClosed_subset
    ((HasDerivAt.continuousOn df).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    inter_subset_left
  obtain ⟨s,⟨hs,hs'⟩,first⟩ := compact.exists_isMinOn ⟨T,⟨hT,le_rfl⟩,h⟩ continuousOn_id
  change f s ≤ 0 at hs'
  let F := fun t => Real.exp (k*t) * f t
  let D := fun t => Real.exp (k*t) * (k*f t+d t)
  have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have dF (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivAt F (D t) t := by
    apply (((hasDerivAt_id' t).const_mul k).exp.mul (df t (sub ht))).congr_deriv
    unfold D
    ring
  have mono : MonotoneOn F (Icc 0 s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc _ _)
      (HasDerivAt.continuousOn dF) (fun t ht => (dF t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have h' := sub (interior_subset ht)
    apply mul_nonneg (Real.exp_pos _).le (low t h' _)
    by_contra! bad
    rw [interior_Icc] at ht
    exact ht.2.not_ge (isMinOn_iff.mp first t ⟨h',bad⟩)
  have pos : 0 < F s := (show 0 < F 0 from (mul_pos (Real.exp_pos _) h0)).trans_le
    (mono ⟨le_rfl,hs.1⟩ ⟨hs.1,le_rfl⟩ hs.1)
  exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hs')

theorem segment_positive {m b T : ℝ} {w : ℝ → State}
    (h : ∀ t ∈ Icc 0 T, HasDerivAt w (field m b (w t)) t) (hb : 0 < b) (hb' : b < 1)
    (hp : Positive m b (w 0)) : ∀ t ∈ Icc 0 T, Positive m b (w t) := by
  let x := fun u => (w u).1
  let y := fun u => m - (w u).2.1
  let z := fun u => m - (w u).2.1 - (w u).2.2/b
  have d (t : ℝ) (ht : t ∈ Icc 0 T) := physical_deriv hb (h t ht)
  have cy : ContinuousOn y (Icc 0 T) := HasDerivAt.continuousOn fun t ht => (d t ht).2.1
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn cy
  have px (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < x t := by
    have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    refine positive_of_rate (f := x) (d := fun u => (m-y u)*x u) ht.1 hp.1
      (fun u hu => (d u (sub hu)).1) (K-m) ?_
    intro u hu pu
    rw [← add_mul]
    have up : y u ≤ K := (le_abs_self _).trans (by simpa using hK u (sub hu))
    exact mul_nonneg (by linarith only [up]) pu.le
  have pz (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < z t := by
    have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    refine positive_of_rate (f := z) (d := fun u => (1-b)*(x u-z u)) ht.1 hp.2.2
      (fun u hu => (d u (sub hu)).2.2) (1-b) ?_
    intro u hu _
    rw [← mul_add,add_sub_cancel]
    exact (mul_pos (sub_pos.mpr hb') (px u (sub hu))).le
  intro t ht
  refine ⟨px t ht,?_,pz t ht⟩
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  refine positive_of_rate (f := y) (d := fun u => b*(z u-y u)) ht.1 hp.2.1
    (fun u hu => (d u (sub hu)).2.1) b ?_
  intro u hu _
  rw [← mul_add,add_sub_cancel]
  exact (mul_pos hb (pz u (sub hu))).le

theorem Forward.positive {m b : ℝ} {w : ℝ → State} (h : Forward m b w)
    (hb : 0 < b) (hb' : b < 1) (hp : Positive m b (w 0)) (t : ℝ) (ht : 0 ≤ t) :
    Positive m b (w t) :=
  segment_positive (T := t) (fun u hu => h u hu.1) hb hb' hp t ⟨ht,le_rfl⟩


/-- The physical total mass. -/
def total (m b : ℝ) (p : State) : ℝ :=
  p.1 + (m-p.2.1) + (m-p.2.1-p.2.2/b)

private theorem norm_bound {m b : ℝ} {p : State}
    (hm : 1 < m) (hb : 0 < b) (hb' : b < 1) (hp : Positive m b p) :
    ‖p‖ ≤ m + total m b p := by
  let y := m-p.2.1
  let z := m-p.2.1-p.2.2/b
  have hy : 0 < y := hp.2.1
  have hz : 0 < z := hp.2.2
  have hx := hp.1
  have hv : p.2.1 = m-y := (sub_sub_cancel m p.2.1).symm
  have ha : p.2.2 = b*(y-z) := by
    unfold y z
    field_simp
    ring
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  change max |p.1| (max |p.2.1| |p.2.2|) ≤ m + (p.1+y+z)
  rw [hv,ha,abs_of_pos hx,max_le_iff,max_le_iff,abs_le,abs_le]
  have by' := mul_lt_of_lt_one_left hy hb'
  have bz' := mul_lt_of_lt_one_left hz hb'
  have py := mul_pos hb hy
  have pz := mul_pos hb hz
  constructor
  · linarith only [hm,hy,hz]
  constructor <;> constructor <;> linarith only [hm,hy,hz,hx,by',bz',py,pz]

/-- The controlling quantity is the sum of the physical concentrations.
No upper bound on a signed state coordinate alone is used for continuation. -/
theorem total_bound {m b T : ℝ} {w : ℝ → State} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt w (field m b (w t)) t)
    (hp : Positive m b (w 0)) (hT : 0 ≤ T) :
    total m b (w T) ≤ total m b (w 0) * Real.exp ((m+1)*T) := by
  let x := fun u => (w u).1
  let y := fun u => m - (w u).2.1
  let z := fun u => m - (w u).2.1 - (w u).2.2/b
  let S := fun t => total m b (w t)
  let D := fun t => (m-y t)*x t + b*(z t-y t) + (1-b)*(x t-z t)
  let F := fun t => Real.exp (-((m+1)*t))*S t
  let G := fun t => Real.exp (-((m+1)*t))*(D t-(m+1)*S t)
  have dF (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt F (G t) t := by
    obtain ⟨dx,dy,dz⟩ := physical_deriv hb (h t ht)
    have dS : HasDerivAt S (D t) t := (dx.add dy).add dz
    apply ((((hasDerivAt_id' t).const_mul (m+1)).neg.exp).mul dS).congr_deriv
    simp only [G,Pi.neg_apply]
    ring
  have anti : AntitoneOn F (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := G) (convex_Icc _ _)
      (HasDerivAt.continuousOn dF) (fun t ht => (dF t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    obtain ⟨hx,hy,hz⟩ := segment_positive h hb hb' hp t (interior_subset ht)
    change 0 < x t at hx
    change 0 < y t at hy
    change 0 < z t at hz
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    change (m-y t)*x t + b*(z t-y t) + (1-b)*(x t-z t) - (m+1)*(x t+y t+z t) ≤ 0
    linarith only [mul_pos (add_pos hb hy) hx, mul_pos (show 0 < m+1+b by linarith) hy,
      mul_pos (show 0 < m+2-2*b by linarith) hz]
  have hle : F T ≤ F 0 := anti ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩ hT
  simp only [F,mul_zero,Real.exp_zero,Real.exp_neg,inv_mul_eq_div,div_one] at hle
  exact (div_le_iff₀ (Real.exp_pos _)).mp hle

theorem extension_bound {m b : ℝ} {p : State} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (hp : Positive m b p) : Extension.Bounded (fun _ => field m b) p := by
  intro T _
  refine ⟨m+total m b p * Real.exp ((m+1)*T),?_⟩
  intro t ht f hf
  have pos : Positive m b (f 0) := hf.1.symm ▸ hp
  have bound := total_bound hm hb hb' hf.2 pos ht.1
  rw [hf.1] at bound
  have ht' := segment_positive hf.2 hb hb' pos t ⟨ht.1,le_rfl⟩
  have mass : 0 ≤ total m b p := (add_pos (add_pos hp.1 hp.2.1) hp.2.2).le
  exact (norm_bound hm hb hb' ht').trans
    (add_le_add_right (bound.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith only [hm]))) mass)) _)

theorem global_existence {m b : ℝ} {p : State} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (hp : Positive m b p) : ∃ f, Forward m b f ∧ f 0 = p := by
  have reg : Extension.Regular (fun _ => field m b) := by
    refine ⟨(field_lipschitz m b).continuous.comp continuous_snd,?_⟩
    intro T R
    obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : State) R) (field_lipschitz m b).locallyLipschitzOn
    exact ⟨K,fun _ _ => hK⟩
  obtain ⟨f,hf,df⟩ := Extension.forward reg (extension_bound hm hb hb' hp)
  exact ⟨f,df,hf⟩

/-- The chosen forward flow on positive data. Values elsewhere are arbitrary. -/
def flow (b m : ℝ) (p : State) : ℝ → State := by
  classical
  exact if h : ∃ f, Forward m b f ∧ f 0 = p then h.choose else fun _ => p

theorem flow_exists {m b : ℝ} {p : State} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (hp : Positive m b p) : Forward m b (flow b m p) ∧ flow b m p 0 = p := by
  have ex := global_existence hm hb hb' hp
  unfold flow
  rw [dif_pos ex]
  exact ex.choose_spec

theorem flow_solves {b : ℝ} (hb : 0 < b) (hb' : b < 1)
    (m x z : ℝ) (hm : 1 < m) (hx : 0 < x) (hz : 0 < z) :
    let f := flow b m (Shooting.initialState b m x z)
    Forward m b f ∧ f 0 = Shooting.initialState b m x z := by
  apply flow_exists hm hb hb'
  simp only [Positive,Shooting.initialState,sub_zero,mul_div_cancel_left₀ _ hb.ne',
    sub_sub_cancel]
  exact ⟨hx,by linarith only [hm],hz⟩

#print axioms flow_solves
#print axioms Forward.positive

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
