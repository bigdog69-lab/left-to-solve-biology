import Basins
import Continuation

/-!
# The leading eigenline of a strictly positive map on triples

On the closed simplex maximize the lower bound s in s • v ≤ A v.
If the slack vector were nonzero, applying A once would make it
strictly positive in every coordinate and improve the bound.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.Perron
open Set

-- Related result for strictly positive matrices indexed by a finite type.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/mo-453111.lean#L88-L275 (via LTS Wiki)
-- The argument below works directly on the flow state and its product order.
def Pos (v : State) : Prop := 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2

def Strong (A : State →ₗ[ℝ] State) : Prop :=
  ∀ v : State, 0 ≤ v → v ≠ 0 → Pos (A v)

theorem Pos.nonneg {v : State} (h : Pos v) : 0 ≤ v :=
  ⟨h.1.le,h.2.1.le,h.2.2.le⟩

theorem Pos.ne_zero {v : State} (h : Pos v) : v ≠ 0 := by
  intro hv
  subst v
  exact (lt_irrefl (0 : ℝ)) h.1

theorem nonnegative_diff {v w : State} (h : v ≤ w) : 0 ≤ w - v :=
  ⟨sub_nonneg.mpr h.1,sub_nonneg.mpr h.2.1,sub_nonneg.mpr h.2.2⟩

theorem Pos.smul {v : State} (h : Pos v) {r : ℝ} (hr : 0 < r) : Pos (r • v) :=
  ⟨mul_pos hr h.1,mul_pos hr h.2.1,mul_pos hr h.2.2⟩

def mass (v : State) : ℝ := v.1 + v.2.1 + v.2.2

theorem mass_smul (r : ℝ) (v : State) : mass (r • v) = r * mass v := by
  change r * v.1 + r * v.2.1 + r * v.2.2 = r * (v.1 + v.2.1 + v.2.2)
  ring

theorem mass_mono {v w : State} (h : v ≤ w) : mass v ≤ mass w :=
  add_le_add (add_le_add h.1 h.2.1) h.2.2

theorem Pos.mass_pos {v : State} (h : Pos v) : 0 < mass v :=
  add_pos (add_pos h.1 h.2.1) h.2.2

def simplex : Set State := {v | 0 ≤ v ∧ mass v = 1}

theorem simplex_nonempty : simplex.Nonempty := by
  refine ⟨(1,0,0), ⟨zero_le_one,le_rfl,le_rfl⟩, ?_⟩
  norm_num [mass]

theorem simplex_ne {v : State} (h : v ∈ simplex) : v ≠ 0 := by
  intro hv
  subst v
  have hm : mass 0 = 1 := h.2
  norm_num [mass] at hm

theorem simplex_compact : IsCompact simplex := by
  have hc : Continuous mass := by unfold mass; fun_prop
  have hcl : IsClosed simplex :=
    (isClosed_Ici (a := (0 : State))).inter (isClosed_eq hc continuous_const)
  refine (isCompact_Icc (a := (0 : State)) (b := (1,1,1))).of_isClosed_subset hcl ?_
  intro v hv
  have h₁ : 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2 := hv.1
  have h₂ : v.1 + v.2.1 + v.2.2 = 1 := hv.2
  refine ⟨hv.1, ?_, ?_, ?_⟩
  · change v.1 ≤ 1
    linarith only [h₁.2.1,h₁.2.2,h₂]
  · change v.2.1 ≤ 1
    linarith only [h₁.1,h₁.2.2,h₂]
  · change v.2.2 ≤ 1
    linarith only [h₁.1,h₁.2.1,h₂]

def bound (v w : State) : ℝ := min (w.1 / v.1) (min (w.2.1 / v.2.1) (w.2.2 / v.2.2))

theorem bound_le {v : State} (h : Pos v) (w : State) : bound v w • v ≤ w := by
  have hl : bound v w ≤ min (w.2.1 / v.2.1) (w.2.2 / v.2.2) := min_le_right _ _
  exact ⟨(le_div_iff₀ h.1).mp (min_le_left _ _),
    (le_div_iff₀ h.2.1).mp (hl.trans (min_le_left _ _)),
    (le_div_iff₀ h.2.2).mp (hl.trans (min_le_right _ _))⟩

theorem lt_bound {v w : State} {r : ℝ} (h : Pos v) (hp : Pos (w - r • v)) :
    r < bound v w :=
  lt_min ((lt_div_iff₀ h.1).mpr (sub_pos.mp hp.1))
    (lt_min ((lt_div_iff₀ h.2.1).mpr (sub_pos.mp hp.2.1))
      ((lt_div_iff₀ h.2.2).mpr (sub_pos.mp hp.2.2)))

theorem optimize {A : State →ₗ[ℝ] State} (h : Strong A) :
    ∃ (r : ℝ) (v : State), 0 ≤ r ∧ v ∈ simplex ∧ r • v ≤ A v ∧
      ∀ (s : ℝ) (w : State), 0 ≤ s → w ∈ simplex → s • w ≤ A w → s ≤ r := by
  have hc := A.continuous_of_finiteDimensional
  have hmass : Continuous mass := by unfold mass; fun_prop
  obtain ⟨u,_,hu⟩ := simplex_compact.exists_isMaxOn simplex_nonempty (hmass.comp hc).continuousOn
  let K := {p : ℝ × State | 0 ≤ p.1 ∧ p.2 ∈ simplex ∧ p.1 • p.2 ≤ A p.2}
  have hK : IsCompact K := by
    have hcl : IsClosed K :=
      (isClosed_Ici.preimage continuous_fst).inter
      ((simplex_compact.isClosed.preimage continuous_snd).inter
        (isClosed_le (continuous_fst.smul continuous_snd) (hc.comp continuous_snd)))
    refine ((isCompact_Icc (a := 0) (b := mass (A u))).prod simplex_compact).of_isClosed_subset hcl ?_
    intro p hp
    have hle := mass_mono hp.2.2
    rw [mass_smul,hp.2.1.2,mul_one] at hle
    exact ⟨⟨hp.1,hle.trans (hu hp.2.1)⟩,hp.2.1⟩
  obtain ⟨w,hw⟩ := simplex_nonempty
  have h0 : K.Nonempty := by
    refine ⟨(0,w), le_rfl, hw, ?_⟩
    change (0 : ℝ) • w ≤ A w
    rw [zero_smul]
    exact (h w hw.1 (simplex_ne hw)).nonneg
  obtain ⟨p,hp,hmax⟩ := hK.exists_isMaxOn h0 continuous_fst.continuousOn
  exact ⟨p.1,p.2,hp.1,hp.2.1,hp.2.2,fun s z hs hz hle =>
    hmax (show (s,z) ∈ K from ⟨hs,hz,hle⟩)⟩

theorem normalized_eigen {A : State →ₗ[ℝ] State} (h : Strong A) :
    ∃ (r : ℝ) (v : State), 0 < r ∧ Pos v ∧ mass v = 1 ∧ A v = r • v := by
  obtain ⟨r,v,hr,hv,hle,hmax⟩ := optimize h
  have ha := h v hv.1 (simplex_ne hv)
  have he : A v = r • v := by
    by_contra ne
    have hi := h (A v - r • v) (nonnegative_diff hle) (sub_ne_zero.mpr ne)
    rw [map_sub,map_smul] at hi
    have hlt := lt_bound ha hi
    let t := (mass (A v))⁻¹
    have ht : 0 < t := inv_pos.mpr ha.mass_pos
    have hw : t • A v ∈ simplex := by
      refine ⟨(ha.smul ht).nonneg,?_⟩
      rw [mass_smul]
      exact inv_mul_cancel₀ ha.mass_pos.ne'
    apply hlt.not_ge
    apply hmax _ _ (hr.trans hlt.le) hw
    rw [map_smul,smul_comm (bound (A v) (A (A v))) t]
    exact smul_le_smul_of_nonneg_left (bound_le ha _) ht.le
  have hp : 0 < r := by
    have hpos := ha.mass_pos
    rwa [he,mass_smul,hv.2,mul_one] at hpos
  refine ⟨r,v,hp,?_,hv.2,he⟩
  have hh := ha.smul (inv_pos.mpr hp)
  rwa [he,smul_smul,inv_mul_cancel₀ hp.ne',one_smul] at hh

theorem eigen {A : State →ₗ[ℝ] State} (h : Strong A) :
    ∃ (r : ℝ) (v : State), 0 < r ∧ Pos v ∧ A v = r • v := by
  obtain ⟨r,v,hr,hv,_,he⟩ := normalized_eigen h
  exact ⟨r,v,hr,hv,he⟩

theorem Pos.bound_pos {v w : State} (hv : Pos v) (hw : Pos w) : 0 < bound v w :=
  lt_min (div_pos hw.1 hv.1)
    (lt_min (div_pos hw.2.1 hv.2.1) (div_pos hw.2.2 hv.2.2))

theorem Pos.add_nonneg {v w : State} (hv : Pos v) (hw : 0 ≤ w) : Pos (v + w) :=
  ⟨add_pos_of_pos_of_nonneg hv.1 hw.1,add_pos_of_pos_of_nonneg hv.2.1 hw.2.1,
    add_pos_of_pos_of_nonneg hv.2.2 hw.2.2⟩

/-- At a boundary point the image lies strictly above every scalar
multiple in at least one coordinate, unless the point is zero. -/
theorem boundary {A : State →ₗ[ℝ] State} (h : Strong A)
    {v w : State} (hv : Pos v) (hw : 0 ≤ w) (hb : ¬Pos w)
    {s c : ℝ} (hs : 0 < s) (he : A w = s • w + c • v) :
    0 ≤ c ∧ (c = 0 → w = 0) := by
  by_cases h0 : w = 0
  · rw [h0,map_zero,smul_zero,zero_add] at he
    have hc := (smul_eq_zero.mp he.symm).resolve_right hv.ne_zero
    exact ⟨hc.ge,fun _ => h0⟩
  have hc : 0 < c := by
    by_contra! hn
    have ha := (h w hw h0).add_nonneg (smul_nonneg (neg_nonneg.mpr hn) hv.nonneg)
    rw [he,neg_smul,add_neg_cancel_right] at ha
    have hp := ha.smul (inv_pos.mpr hs)
    rw [smul_smul,inv_mul_cancel₀ hs.ne',one_smul] at hp
    exact hb hp
  exact ⟨hc.le, fun e => (hc.ne' e).elim⟩

theorem raise {A : State →ₗ[ℝ] State} (h : Strong A)
    {v : State} {r : ℝ} (hr : 0 < r) (hv : Pos v) (he : A v = r • v)
    {w : State} {c : ℝ} (hw : A w = r • w + c • v) :
    0 ≤ c ∧ (c = 0 → w = bound v w • v) := by
  have hem : A (w - bound v w • v) = r • (w - bound v w • v) + c • v := by
    rw [map_sub,map_smul,he,hw,smul_sub,smul_comm (bound v w) r,add_sub_right_comm]
  have hbd : ¬Pos (w - bound v w • v) := fun e => (lt_irrefl _) (lt_bound hv e)
  obtain ⟨h₁,h₂⟩ := boundary h hv (nonnegative_diff (bound_le hv w)) hbd hr hem
  exact ⟨h₁,fun e => sub_eq_zero.mp (h₂ e)⟩

/-- There is a single eigenline and no nontrivial generalized
eigenvector over the positive eigenvalue. -/
theorem simple {A : State →ₗ[ℝ] State} (h : Strong A)
    {v : State} {r : ℝ} (hr : 0 < r) (hv : Pos v) (he : A v = r • v)
    {w : State} {c : ℝ} (hw : A w = r • w + c • v) :
    c = 0 ∧ ∃ a : ℝ, w = a • v := by
  have hn : A (-w) = r • (-w) + (-c) • v := by
    rw [map_neg,hw,smul_neg,neg_smul,neg_add]
  obtain ⟨h₁,h₂⟩ := raise h hr hv he hw
  have hc := le_antisymm (neg_nonneg.mp (raise h hr hv he hn).1) h₁
  exact ⟨hc,bound v w,h₂ hc⟩

theorem compare {A : State →ₗ[ℝ] State} (h : Strong A)
    {v w : State} {r s : ℝ} (hv : Pos v) (he : A v = r • v)
    (hs : 0 < s) (hw : Pos w) (hf : A w = s • w) : r ≤ s := by
  let q := bound v w
  have hem : A (w - q • v) = s • (w - q • v) + (q * (s-r)) • v := by
    rw [map_sub,map_smul,he,hf,smul_sub,smul_smul,smul_smul s q,mul_sub,mul_comm q s,
      sub_smul,sub_add_sub_cancel]
  have hbd : ¬Pos (w - q • v) := fun e => (lt_irrefl _) (lt_bound hv e)
  have hq : 0 < q := hv.bound_pos hw
  have hh := (boundary h hv (nonnegative_diff (bound_le hv w)) hbd hs hem).1
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hq)

theorem unique {A : State →ₗ[ℝ] State} (h : Strong A)
    {v w : State} {r s : ℝ} (hr : 0 < r) (hv : Pos v) (hm : mass v = 1) (he : A v = r • v)
    (hs : 0 < s) (hw : Pos w) (hn : mass w = 1) (hf : A w = s • w) : s = r ∧ w = v := by
  have hsr := le_antisymm (compare h hw hf hr hv he) (compare h hv he hs hw hf)
  subst s
  have hh : A w = r • w + (0 : ℝ) • v := by rw [hf,zero_smul,add_zero]
  obtain ⟨_,a,ha⟩ := simple h hr hv he hh
  rw [ha,mass_smul,hm,mul_one] at hn
  exact ⟨rfl, by rw [ha,hn,one_smul]⟩


theorem Strong.nonneg {A : State →ₗ[ℝ] State} (h : Strong A)
    {v : State} (hv : 0 ≤ v) : 0 ≤ A v := by
  by_cases e : v = 0
  · rw [e,map_zero]
  exact (h v hv e).nonneg

/-- A strict lower test using one trial vector. -/
theorem dominates {A : State →ₗ[ℝ] State} (h : Strong A)
    {v w : State} {r : ℝ} (hv : Pos v) (he : A v = r • v)
    (hw : Pos w) (hf : Pos (A w - w)) : 1 < r := by
  by_contra! hr
  let q := bound w v
  have hb : 0 ≤ A (v - q • w) := h.nonneg (nonnegative_diff (bound_le hw v))
  rw [map_sub,map_smul,he] at hb
  have hh := ((hf.smul (hw.bound_pos hv)).add_nonneg hb).add_nonneg
    (smul_nonneg (sub_nonneg.mpr hr) hv.nonneg)
  have eq : q • (A w - w) + (r • v - q • A w) + (1-r) • v = v - q • w := by
    rw [smul_sub,sub_smul,one_smul]
    abel
  rw [eq] at hh
  exact (lt_irrefl _) (lt_bound hw hh)

abbrev Op := State →L[ℝ] State

def Pair (A : Op) (p : ℝ × State) : Prop :=
  0 < p.1 ∧ Pos p.2 ∧ mass p.2 = 1 ∧ A p.2 = p.1 • p.2

theorem pair_exists {A : Op} (h : Strong A.toLinearMap) : ∃ p : ℝ × State, Pair A p := by
  obtain ⟨r,v,hr,hv,hm,he⟩ := normalized_eigen h
  exact ⟨(r,v),hr,hv,hm,he⟩

def eig (A : Op) : ℝ × State := by
  classical
  exact if h : Strong A.toLinearMap then (pair_exists h).choose else 0

theorem eig_spec {A : Op} (h : Strong A.toLinearMap) :
    0 < (eig A).1 ∧ Pos (eig A).2 ∧ mass (eig A).2 = 1 ∧ A (eig A).2 = (eig A).1 • (eig A).2 := by
  classical
  rw [eig,dif_pos h]
  exact (pair_exists h).choose_spec

theorem eig_eq {A : Op} (h : Strong A.toLinearMap) {p : ℝ × State} (hp : Pair A p) :
    eig A = p := by
  obtain ⟨hr,hv,hm,he⟩ := eig_spec h
  obtain ⟨hs,hw,hn,hf⟩ := hp
  obtain ⟨e,f⟩ := unique h hs hw hn hf hr hv hm he
  exact Prod.ext e f




open Filter Function Topology
open scoped ContDiff

theorem Pos.eventually {E : Type*} [TopologicalSpace E] {x : E} {f : E → State}
    (hp : Pos (f x)) (hf : ContinuousAt f x) : ∀ᶠ t in 𝓝 x, Pos (f t) :=
  (continuousAt_const.eventually_lt hf.fst hp.1).and
    ((continuousAt_const.eventually_lt hf.snd.fst hp.2.1).and
      (continuousAt_const.eventually_lt hf.snd.snd hp.2.2))

def u₁ : State := (1,0,0)
def u₂ : State := (0,1,0)
def u₃ : State := (0,0,1)

theorem expand (v : State) : v = v.1 • u₁ + v.2.1 • u₂ + v.2.2 • u₃ := by
  simp [u₁,u₂,u₃]

theorem columns {A : State →ₗ[ℝ] State} :
    Strong A ↔ Pos (A u₁) ∧ Pos (A u₂) ∧ Pos (A u₃) := by
  constructor
  · intro h
    exact ⟨h _ ⟨zero_le_one,le_rfl,le_rfl⟩ (by norm_num [u₁]),
      h _ ⟨le_rfl,zero_le_one,le_rfl⟩ (by norm_num [u₂]),
      h _ ⟨le_rfl,le_rfl,zero_le_one⟩ (by norm_num [u₃])⟩
  rintro ⟨h₁,h₂,h₃⟩ v hv hn
  have h0 : 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2 := hv
  rw [expand v,map_add,map_add,map_smul,map_smul,map_smul]
  rcases h0.1.eq_or_lt with e|p
  · rw [← e,zero_smul,zero_add]
    rcases h0.2.1.eq_or_lt with f|q
    · rw [← f,zero_smul,zero_add]
      have ht : 0 < v.2.2 := h0.2.2.lt_of_ne fun g => hn (Prod.ext e.symm (Prod.ext f.symm g.symm))
      exact h₃.smul ht
    exact (h₂.smul q).add_nonneg (smul_nonneg h0.2.2 h₃.nonneg)
  exact ((h₁.smul p).add_nonneg (smul_nonneg h0.2.1 h₂.nonneg)).add_nonneg
    (smul_nonneg h0.2.2 h₃.nonneg)

theorem Strong.eventually {A : Op} (h : Strong A.toLinearMap) :
    ∀ᶠ B : Op in 𝓝 A, Strong B.toLinearMap := by
  have hp (v : State) (hv : Pos (A v)) : ∀ᶠ B : Op in 𝓝 A, Pos (B v) :=
    Pos.eventually (f := fun B : Op => B v) hv (by fun_prop)
  obtain ⟨h₁,h₂,h₃⟩ := columns.mp h
  filter_upwards [hp u₁ h₁,hp u₂ h₂,hp u₃ h₃] with B hB₁ hB₂ hB₃
  exact columns.mpr ⟨hB₁,hB₂,hB₃⟩

abbrev Coord := Op × ℝ × State

def residual (p : Coord) : Coord := (p.1,mass p.2.2,p.1 p.2.2 - p.2.1 • p.2.2)

theorem residual_smooth (p : Coord) : ContDiffAt ℝ ∞ residual p := by
  unfold residual mass
  fun_prop

theorem residual_deriv (p q : Coord) :
    fderiv ℝ residual p q =
      (q.1,mass q.2.2,p.1 q.2.2 + q.1 p.2.2 - (p.2.1 • q.2.2 + q.2.1 • p.2.2)) := by
  have i := hasFDerivAt_id (𝕜 := ℝ) p
  have d := i.fst.prodMk
    (((i.snd.snd.fst.add i.snd.snd.snd.fst).add i.snd.snd.snd.snd).prodMk
      ((i.fst.clm_apply i.snd.snd).sub (i.snd.fst.smul i.snd.snd)))
  unfold residual mass
  exact DFunLike.congr_fun d.fderiv q

theorem residual_regular {A : Op} (h : Strong A.toLinearMap) {u : ℝ × State}
    (hp : Pair A u) : Injective (fderiv ℝ residual (A,u)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨D,c,w⟩ hD
  rw [residual_deriv] at hD
  change (D,mass w,A w + D u.2 - (u.1 • w + c • u.2)) = ((0,0,0) : Coord) at hD
  obtain ⟨rfl,hw⟩ := Prod.mk.inj hD
  obtain ⟨hm,he⟩ := Prod.mk.inj hw
  rw [zero_apply,add_zero] at he
  obtain ⟨hr,hv,hn,hv'⟩ := hp
  obtain ⟨hc,t,ht⟩ := simple h hr hv hv' (sub_eq_zero.mp he)
  rw [ht,mass_smul,hn,mul_one] at hm
  rw [ht,hc,hm,zero_smul]
  rfl

/-- The normalized eigenpair depends smoothly on the positive linear map. -/
theorem smooth {A : Op} (h : Strong A.toLinearMap) : ContDiffAt ℝ ∞ eig A := by
  let p : Coord := (A,eig A)
  have hp : Pair A (eig A) := eig_spec h
  let D := fderiv ℝ residual p
  have inj : Injective D := residual_regular h hp
  have sur : Surjective D := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp inj
  let E := (LinearEquiv.ofBijective D.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have reg := residual_smooth p
  have hd : HasFDerivAt residual (E : Coord →L[ℝ] Coord) p :=
    (reg.differentiableAt (by simp)).hasFDerivAt
  let i := reg.localInverse hd (by simp)
  let f := fun B : Op => ((B,1,0) : Coord)
  have hf : ContDiffAt ℝ ∞ f A := by unfold f; fun_prop
  have he : f A = residual p := by
    simp only [f,residual,p,hp.2.2.1,hp.2.2.2,sub_self]
  have hi : ContDiffAt ℝ ∞ i (f A) := by
    rw [he]
    exact reg.to_localInverse hd (by simp)
  let g := i ∘ f
  have hg : ContDiffAt ℝ ∞ g A := hi.comp A hf
  have ha : g A = p := by
    rw [show g A = i (f A) from rfl,he]
    exact reg.localInverse_apply_image hd (by simp)
  have ht : Tendsto f (𝓝 A) (𝓝 (residual p)) := he ▸ hf.continuousAt.tendsto
  have hright : ∀ᶠ B in 𝓝 A, residual (g B) = f B :=
    ht.eventually (Continuation.contDiffAt_eventually_right_inv reg hd).1
  have hv : Pos (g A).2.2 := by rw [ha]; exact hp.2.1
  have hr : 0 < (g A).2.1 := by rw [ha]; exact hp.1
  apply hg.snd.congr_of_eventuallyEq
  filter_upwards [hright,h.eventually,Pos.eventually (f := fun B => (g B).2.2) hv hg.continuousAt.snd.snd,
    continuousAt_const.eventually_lt hg.continuousAt.snd.fst hr] with B hB hs hvB hrB
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj hB
  obtain ⟨hm,heq⟩ := Prod.mk.inj e₂
  rw [e₁] at heq
  exact eig_eq hs ⟨hrB,hvB,hm,sub_eq_zero.mp heq⟩

#print axioms smooth

#print axioms eigen
#print axioms simple
#print axioms dominates
#print axioms eig_eq
#print axioms residual_deriv
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.Perron
