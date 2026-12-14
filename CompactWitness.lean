import RoundNine
import MinorFlow

/-!
# A compact shooting set with signed-minor witnesses

Carry a nonnegative unit vector and the reciprocal multiplier σ ∈ [0,1]
with each crest. This replaces any continuous choice of a spectral radius.
The equation w₀ = σ w(T) rules out the face σ = 0. The sample X(s) ≤ 1
rules out zero duration and the constant solution.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Shooting.Witness
open Set Filter Topology Basins HighGain RoundNine Metric

/-- Positive physical data on the crest and arbitrary data for its linear lift. -/
def PhysicalIVP (b : ℝ) : Prop :=
  ∀ m x z : ℝ, 1 < m → 0 < x → 0 < z →
    ∃ f : ℝ → State, Forward m b f ∧ f 0 = initialState b m x z

def LinearIVP (b : ℝ) : Prop :=
  ∀ X : ℝ → ℝ, ContinuousOn X (Ici 0) → ∀ w : State, ∃ v : ℝ → State,
    (∀ t, 0 ≤ t → HasDerivAt v (minor b (X t) (v t)) t) ∧ v 0 = w

/-- It suffices to read a nonnegative eigenvector after a possibly repeated
return. No existence, uniqueness or continuity of a principal root is required. -/
def Read (b : ℝ) : Prop :=
  ∀ {m T ρ : ℝ}, 1 < m → (c : Cycle m b) → 0 < T →
    (∀ t, c.x (t+T) = c.x t ∧ c.v (t+T) = c.v t ∧ c.a (t+T) = c.a t) →
    1 ≤ ρ → ∀ v : ℝ → State,
    (∀ t, 0 ≤ t → HasDerivAt v (minor b (c.x t) (v t)) t) →
    0 ≤ v 0 → v 0 ≠ 0 → v T = ρ • v 0 → ∃ r, cycles b m r ∧ 1 ≤ r

abbrev A := Point × State × ℝ
abbrev E := ℝ × State × State

def domain (b lo : ℝ) : Set A :=
  box b lo (timeCap b lo) ×ˢ (sphere 0 1 ∩ Ici 0) ×ˢ Icc 0 1

theorem compact_domain (b lo : ℝ) : IsCompact (domain b lo) :=
  isCompact_Icc.prod (((isCompact_sphere 0 1).inter_right isClosed_Ici).prod isCompact_Icc)

def dyn (b : ℝ) (p : E) : E :=
  (0,field p.1 b p.2.1,minor b p.2.1.1 p.2.2)

theorem lip (b : ℝ) : LocallyLipschitz (dyn b) := by
  have h : ContDiff ℝ 1 (dyn b) := by unfold dyn field minor; fun_prop
  exact h.locallyLipschitz

/-- Both trajectories are chosen before imposing any closing conditions. -/
structure Bundle (b lo : ℝ) where
  f : A → ℝ → State
  v : A → ℝ → State
  solves : ∀ u ∈ domain b lo, Forward u.1.1 b (f u) ∧ f u 0 = initialPoint b u.1 ∧
    (∀ t, 0 ≤ t → HasDerivAt (v u) (minor b (f u t).1 (v u t)) t) ∧ v u 0 = u.2.1

theorem bundle {b lo : ℝ} (hl : 1 < lo) (P : PhysicalIVP b) (L : LinearIVP b) :
    Nonempty (Bundle b lo) := by
  have h (u : A) : ∃ f v : ℝ → State, u ∈ domain b lo →
      Forward u.1.1 b f ∧ f 0 = initialPoint b u.1 ∧
      (∀ t, 0 ≤ t → HasDerivAt v (minor b (f t).1 (v t)) t) ∧ v 0 = u.2.1 := by
    by_cases hu : u ∈ domain b lo
    · have hl₀ := zero_lt_one.trans hl
      obtain ⟨f,hf,fi⟩ := P _ _ _ (hl.trans_le hu.1.1.1)
        (hl₀.trans_le hu.1.1.2.1) (hl₀.trans_le hu.1.1.2.2.1)
      obtain ⟨v,hv,vi⟩ := L (fun t => (f t).1)
        (fun t ht => (hf t ht).continuousAt.fst.continuousWithinAt) u.2.1
      exact ⟨f,v,fun _ => ⟨hf,fi,hv,vi⟩⟩
    · exact ⟨0,0,fun hu' => False.elim (hu hu')⟩
  choose f v hv using h
  exact ⟨⟨f,v,hv⟩⟩

def init (b : ℝ) (u : A) : E := (u.1.1,initialPoint b u.1,u.2.1)

theorem continuous_init (b : ℝ) : Continuous (init b) := by
  unfold init initialPoint initialState
  fun_prop

namespace Bundle

def full {b lo : ℝ} (d : Bundle b lo) (u : A) (t : ℝ) : E :=
  (u.1.1,d.f u t,d.v u t)

theorem runs {b lo : ℝ} (d : Bundle b lo) {u : A} (hu : u ∈ domain b lo) :
    Augmented.Runs (dyn b) (d.full u) := by
  obtain ⟨hf,_,hv,_⟩ := d.solves u hu
  exact fun t ht => (hasDerivAt_const t u.1.1).prodMk ((hf t ht).prodMk (hv t ht))

theorem initial {b lo : ℝ} (d : Bundle b lo) {u : A} (hu : u ∈ domain b lo) :
    d.full u 0 = init b u := by
  obtain ⟨_,fi,_,vi⟩ := d.solves u hu
  simp only [full, init, fi, vi]

theorem continuous_at_time {b lo : ℝ} (d : Bundle b lo) {τ : A → ℝ} (ht : Continuous τ)
    (hT : ∀ u ∈ domain b lo, τ u ∈ Icc 0 (timeCap b lo)) :
    ContinuousOn (fun u => d.full u (τ u)) (domain b lo) :=
  Augmented.joint (lip b) (fun _ hu => d.runs hu)
    ((continuous_init b).continuousOn.congr (fun _ hu => d.initial hu)) ht hT

def shots {b lo : ℝ} (d : Bundle b lo) : Set A :=
  {u | u ∈ domain b lo ∧ u.1.2.2.2.2 ≤ u.1.2.2.2.1 ∧
    d.f u u.1.2.2.2.1 = initialPoint b u.1 ∧ (d.f u u.1.2.2.2.2).1 ≤ 1 ∧
    u.2.1 = u.2.2 • d.v u u.1.2.2.2.1}

theorem compact_shots {b lo : ℝ} (d : Bundle b lo) : IsCompact d.shots := by
  have B := (compact_domain b lo).isClosed
  have ct : Continuous (fun u : A => u.1.2.2.2.1) := continuous_fst.snd.snd.snd.fst
  have cs : Continuous (fun u : A => u.1.2.2.2.2) := continuous_fst.snd.snd.snd.snd
  have hT := d.continuous_at_time ct (fun _ h => ⟨h.1.1.2.2.2.1,h.1.2.2.2.2.1⟩)
  have hS := d.continuous_at_time cs (fun _ h => ⟨h.1.1.2.2.2.2,h.1.2.2.2.2.2⟩)
  have h₁ := B.isClosed_eq hT.snd.fst (continuous_init b).snd.fst.continuousOn
  have h₂ := B.isClosed_le hS.snd.fst.fst (continuousOn_const (c := 1))
  have h₃ := B.isClosed_eq (continuous_init b).snd.snd.continuousOn
    (continuous_snd.snd.continuousOn.smul hT.snd.snd)
  have h : d.shots = domain b lo ∩ ({u : A | u.1.2.2.2.2 ≤ u.1.2.2.2.1} ∩
      ({u | u ∈ domain b lo ∧ d.f u u.1.2.2.2.1 = initialPoint b u.1} ∩
      ({u | u ∈ domain b lo ∧ (d.f u u.1.2.2.2.2).1 ≤ 1} ∩
       {u | u ∈ domain b lo ∧ u.2.1 = u.2.2 • d.v u u.1.2.2.2.1}))) := by
    ext u
    simp only [shots, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [h]
  exact (compact_domain b lo).inter_right ((isClosed_le cs ct).inter (h₁.inter (h₂.inter h₃)))

/-- A closed shot cannot touch either degenerate face (zero time or
zero reciprocal multiplier). Hence the readout at its return is valid. -/
theorem read {b lo : ℝ} (d : Bundle b lo) (hl : 1 < lo) (hb : 0 < b) (hb' : b < 1)
    (R : Read b) {u : A} (h : u ∈ d.shots) : u.1.1 ∈ FailingGains (cycles b) lo := by
  obtain ⟨hu,ht,he,hx,hw⟩ := h
  obtain ⟨hf,hi,hv,vi⟩ := d.solves u hu
  have hm := hl.trans_le hu.1.1.1
  have start : 1 < (d.f u 0).1 := by rw [hi]; exact hl.trans_le hu.1.1.2.1
  have ne := hx.trans_lt start
  have hs : 0 < u.1.2.2.2.2 :=
    lt_of_le_of_ne hu.1.1.2.2.2.2 (fun h => ne.ne (by rw [← h]))
  have hT := hs.trans_le ht
  obtain ⟨c,hc,pc⟩ := extend_return hb hb' hf (zero_lt_one.trans start) hT hs
    (he.trans hi.symm) ne
  have eq := hf.eq_on (show Forward u.1.1 b c.state from fun t _ => c.deriv t) hc.symm
  have dz (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (d.v u) (minor b (c.x t) (d.v u t)) t := by
    have h' := hv t ht
    rw [eq t ht] at h'
    exact h'
  have hn : u.2.1 ≠ 0 := by
    have norm := mem_sphere_zero_iff_norm.mp hu.2.1.1
    exact norm_pos_iff.mp (norm.symm ▸ zero_lt_one)
  have hp : 0 < u.2.2 := lt_of_le_of_ne hu.2.2.1 fun h => hn (by rw [hw,← h,zero_smul])
  have hret : d.v u u.1.2.2.2.1 = (u.2.2)⁻¹ • d.v u 0 := by
    rw [vi,hw,inv_smul_smul₀ hp.ne']
  exact ⟨hu.1.1.1,R hm c hT pc ((one_le_inv₀ hp).mpr hu.2.2.2) (d.v u) dz
    (by rw [vi]; exact hu.2.1.2) (by rw [vi]; exact hn) hret⟩

/-- Normalize only once, at the chosen crest, to obtain a unit vector
transported by the same linear differential equation. -/
theorem normalized {m b T ρ : ℝ} (c : Cycle m b) (z : Minors b T ρ c.x) (h : ℝ) :
    ∃ v : ℝ → State, v 0 ∈ sphere 0 1 ∩ Ici 0 ∧ v T = ρ • v 0 ∧
      Augmented.Runs (dyn b) (fun t => (m,c.state (t+h),v t)) := by
  let V (t : ℝ) : State := (z.x (t+h),z.n (t+h),z.r (t+h))
  let a := ‖V 0‖⁻¹
  have hn : V 0 ≠ 0 := fun e => (z.pos (0+h)).1.ne' (congrArg Prod.fst e)
  have ha : 0 ≤ a := inv_nonneg.mpr (norm_nonneg _)
  refine ⟨fun t => a • V t,⟨?_,?_⟩,?_,?_⟩
  · rw [mem_sphere_zero_iff_norm,norm_smul]
    unfold a
    rw [norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · obtain ⟨hx,hy,hz⟩ := z.pos (0+h)
    exact ⟨mul_nonneg ha hx.le,mul_nonneg ha hy,mul_nonneg ha hz⟩
  · have e : V T = ρ • V 0 := by
      unfold V
      rw [zero_add,add_comm T]
      obtain ⟨hx,hy,hz⟩ := z.per h
      rw [hx,hy,hz]
      rfl
    change a • V T = ρ • (a • V 0)
    rw [e,smul_comm]
  · intro t _
    refine (hasDerivAt_const t m).prodMk (((c.deriv _).comp_add_const t h).prodMk ?_)
    obtain ⟨dx,dy,dz⟩ := z.eqs (t+h)
    exact (((dx.comp_add_const t h).const_mul a).prodMk
      (((dy.comp_add_const t h).const_mul a).prodMk
      ((dz.comp_add_const t h).const_mul a))).congr_deriv (by
        simp only [minor,V,Cycle.state,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
        constructor
        · ring
        constructor <;> ring)


/-- From a failing cycle, choose a crest, a low sample and a signed-minor
direction. Uniqueness of the augmented equation identifies it with the shot. -/
theorem represent {b lo m : ℝ} (d : Bundle b lo) (hl : 1 < lo) (hb : 0 < b) (hb' : b < 1)
    (high : ∀ m r, 11*(1-b) ≤ m → cycles b m r → r < 1)
    (fail : m ∈ FailingGains (cycles b) lo) : ∃ u ∈ d.shots, u.1.1 = m := by
  obtain ⟨hlo,ρ,cyc,hr⟩ := fail
  have hr₀ := zero_lt_one.trans_le hr
  have hm : m ≤ 11 := le_of_not_ge (fun h => hr.not_gt (high m ρ (by linarith only [h,hb]) cyc))
  obtain ⟨c,T,hT,⟨z⟩⟩ := cyc
  obtain ⟨o,h,hL,ho,hx,hi⟩ := to_crest (hl.trans_le hlo) hb hb' c hT
  have ot : o.T ≤ timeCap b lo := (uniform_period b lo).choose_spec m hb hb' hl hlo hm o hL
  obtain ⟨s,hs,hsm⟩ := o.witness hb hb'
  obtain ⟨h₁,h₂⟩ := o.upper hb hb' hm
  obtain ⟨hx',-,hz'⟩ := h₂ 0
  have H : point o s ∈ box b lo (timeCap b lo) :=
    ⟨⟨hlo,hlo.trans h₁,hlo.trans o.down,o.posT.le,hs.1⟩,
     ⟨hm,hx',hz',ot,hs.2.trans ot⟩⟩
  obtain ⟨v,v₀,vT,hv⟩ := normalized c z h
  let u : A := (point o s,v 0,ρ⁻¹)
  have hu : u ∈ domain b lo :=
    ⟨H,v₀, (inv_pos.mpr hr₀).le,inv_le_one_of_one_le₀ hr⟩
  have he : d.full u 0 = (m,c.state (0+h),v 0) := by
    rw [d.initial hu,zero_add]
    change (m,initialState b m (o.X 0) (o.Z 0),v 0) = _
    rw [hi]
  have eq := Augmented.Runs.eq_on (lip b) (d.runs hu) hv he
  have eqf (t : ℝ) (ht : 0 ≤ t) : d.f u t = c.state (t+h) :=
    congrArg (fun w : E => w.2.1) (eq t ht)
  have eqv : d.v u o.T = v (o.T) := congrArg (fun w : E => w.2.2) (eq o.T o.posT.le)
  refine ⟨u,⟨hu,hs.2,?_,?_,?_⟩,rfl⟩
  · change d.f u o.T = initialState b m (o.X 0) (o.Z 0)
    rw [eqf _ o.posT.le,hi,ho,add_comm]
    simpa only [Cycle.state,Prod.mk.injEq] using hT.2.1 h
  · change (d.f u s).1 ≤ 1
    rw [eqf _ hs.1]
    exact (hx s).symm.le.trans hsm
  · change v 0 = ρ⁻¹ • d.v u o.T
    rw [eqv,ho,vT,inv_smul_smul₀ hr₀.ne']

end Bundle

/-- A compact projection argument with actual nonnegative witnesses.
The only analytic premises are the forward equations and eigenvector readout. -/
theorem compact {b lo : ℝ} (hl : 1 < lo) (hb : 0 < b) (hb' : b ≤ 1/2)
    (P : PhysicalIVP b) (L : LinearIVP b) (R : Read b) :
    IsCompact (FailingGains (cycles b) lo) := by
  have hb₁ : b < 1 := by linarith only [hb']
  obtain ⟨d⟩ := bundle hl P L
  have eq : FailingGains (cycles b) lo = (fun u : A => u.1.1) '' d.shots := by
    ext m
    constructor
    · exact d.represent hl hb hb₁ (high hb hb')
    · rintro ⟨u,hu,rfl⟩
      exact d.read hl hb hb₁ R hu
  rw [eq]
  exact d.compact_shots.image continuous_fst.fst

#print axioms compact
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Shooting.Witness
