import NeutralRank
import SmoothFlow

/-!
# A smooth branch through a neutral cycle

Use coordinates (−X at the trough, acceleration, period, gain).
The inverse function theorem applies to the first coordinate together
with the three physical endpoint residuals.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.Neutral
open Set Filter Function Topology PhysicalFlow
open scoped ContDiff

abbrev Coord := ℝ × State

def start : Coord →L[ℝ] State :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (-z.1,0,z.2.1)
    map_add' := by intro x y; ext <;> simp; ring
    map_smul' := by intro r x; ext <;> simp }

def args : Coord →L[ℝ] Input × ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => ((z.2.2.2,start z),z.2.2.1)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp }

def center {m b : ℝ} (c : Cycle m b) (T : ℝ) : Coord :=
  (-c.x 0,c.a 0,T,m)

def shot (b : ℝ) (z : Coord) : Coord := (z.1, endstate b (args z) - start z)

theorem initial {m b : ℝ} (c : Cycle m b) (T : ℝ) (hv : c.v 0 = 0) :
    start (center c T) = c.state 0 := by
  change (-(-c.x 0), (0:ℝ), c.a 0) = (c.x 0,c.v 0,c.a 0)
  rw [neg_neg,hv]

theorem input {m b : ℝ} (c : Cycle m b) (T : ℝ) (hv : c.v 0 = 0) :
    args (center c T) = ((m,c.state 0),T) := by
  change ((m,start (center c T)),T) = _
  rw [initial c T hv]

theorem fixed {m b T : ℝ} {c : Cycle m b} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (hT : Shooting.fundamental c T) (hv : c.v 0 = 0) :
    shot b (center c T) = ((center c T).1,0) := by
  have he : c.state T = c.state 0 := by
    simpa only [Cycle.state,Prod.mk.injEq,zero_add] using hT.2.1 0
  rw [shot,input c T hv,initial c T hv]
  change (_,flow b m (c.state 0) T - c.state 0) = _
  rw [c.flow_eq hm hb hb' hT.1.le,he,sub_self]

theorem rank {m b T : ℝ} {c : Cycle m b}
    (hm : 1 < m) (hb : 0 < b) (hb' : b ≤ 1/2) (hT : Shooting.fundamental c T)
    (v0 : c.v 0 = 0) (a0 : 0 < c.a 0) (w : HighGain.Minors b T 1 c.x) :
    Injective (fderiv ℝ (shot b) (center c T)) := by
  have hb₁ : b < 1 := by linarith only [hb']
  let q := center c T
  let E := fderiv ℝ (endstate b) ((m,c.state 0),T)
  have h : HasFDerivAt (endstate b) E (args q) := by
    rw [input c T v0]
    exact (strict hm hb hb₁ (c.positive hb 0) hT.1).hasFDerivAt.differentiableAt.hasFDerivAt
  have ds := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := State) (p := q)).prodMk
    ((h.comp q args.hasFDerivAt).sub start.hasFDerivAt)
  change HasFDerivAt (shot b) _ q at ds
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  rw [ds.fderiv] at e
  change (x.1,E ((x.2.2.2,start x),x.2.2.1) - start x) = ((0:ℝ),(0:State)) at e
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  obtain ⟨y,hy,dy,dT⟩ := differential hm hb hb₁ hT x.2.2.2 (start x)
  have hf : y T + x.2.2.1 • field m b (c.state 0) = y 0 :=
    (dT _).symm.trans ((sub_eq_zero.mp e₂).trans hy.symm)
  have hu : (y 0).1 = 0 := by rw [hy]; change -x.1 = 0; rw [e₁,neg_zero]
  have hi : (y 0).2.1 = 0 := by rw [hy]; rfl
  obtain ⟨ha,ht,hg⟩ := kernel hm hb hb' hT v0 a0 w dy hu hi hf
  rw [hy] at ha
  exact Prod.ext e₁ (Prod.ext ha (Prod.ext ht hg))

#print axioms rank

theorem branch {m b T : ℝ} {c : Cycle m b}
    (hm : 1 < m) (hb : 0 < b) (hb' : b ≤ 1/2) (hT : Shooting.fundamental c T)
    (v0 : c.v 0 = 0) (a0 : 0 < c.a 0) (w : HighGain.Minors b T 1 c.x) :
    ∃ (M X a L : Path), M 0 = m ∧ X 0 = c.x 0 ∧ a 0 = c.a 0 ∧ L 0 = T ∧
      ContDiffAt ℝ ∞ M 0 ∧ ContDiffAt ℝ ∞ X 0 ∧ ContDiffAt ℝ ∞ a 0 ∧
      ContDiffAt ℝ ∞ L 0 ∧ HasDerivAt X (-1) 0 ∧
      ∀ᶠ s in 𝓝 (0:ℝ), 1 < M s ∧ 0 < L s ∧ Positive (M s) b (X s,0,a s) ∧
        flow b (M s) (X s,0,a s) (L s) = (X s,0,a s) := by
  have hb₁ : b < 1 := by linarith only [hb']
  let q := center c T
  let f := shot b
  have fix : f q = (q.1,0) := fixed hm hb hb₁ hT v0
  let i := fun z : Coord => (z.2.2.2,start z,z.2.2.1)
  have ci : ContDiffAt ℝ ∞ i q := by unfold i; fun_prop
  have ie : i q = (m,c.state 0,T) := by
    change (m,start (center c T),T) = _
    rw [initial c T v0]
  have cf : ContDiffAt ℝ ∞ f q := by
    have e : ContDiffAt ℝ ∞ (fun z : ℝ × State × ℝ => flow b z.1 z.2.1 z.2.2) (i q) := by
      rw [ie]
      exact smooth_flow hm hb hb₁ (c.positive hb 0) hT.1
    exact contDiffAt_fst.prodMk ((e.comp q ci).sub start.contDiff.contDiffAt)
  let D := fderiv ℝ f q
  have inj : Injective D := rank hm hb hb' hT v0 a0 w
  have sur : Surjective D := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp inj
  let e := (LinearEquiv.ofBijective D.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have df : HasFDerivAt f (e : Coord →L[ℝ] Coord) q :=
    (cf.differentiableAt (by simp)).hasFDerivAt
  let z := fun s : ℝ => (q.1 + s,(0 : State))
  have cz : ContDiffAt ℝ ∞ z 0 :=
    (contDiffAt_const.add contDiffAt_id).prodMk contDiffAt_const
  have z0 : z 0 = f q := by simp only [z,add_zero,fix]
  let γ := cf.localInverse df (by simp) ∘ z
  have g0 : γ 0 = q := by
    unfold γ
    rw [comp_apply,z0]
    exact cf.localInverse_apply_image df (by simp)
  have cg : ContDiffAt ℝ ∞ γ 0 := by
    exact ContDiffAt.comp 0 (by rw [z0]; exact cf.to_localInverse df (by simp)) cz
  have sol : ∀ᶠ s in 𝓝 (0:ℝ), f (γ s) = z s := by
    have hz : Tendsto z (𝓝 0) (𝓝 (f q)) := z0 ▸ cz.continuousAt.tendsto
    exact hz.eventually (Continuation.contDiffAt_eventually_right_inv cf df).1
  let X := fun t => -(γ t).1
  have dx : HasDerivAt X (-1) 0 := by
    apply ((hasDerivAt_id' (0:ℝ)).const_add q.1).neg.congr_of_eventuallyEq
    exact sol.mono fun s hs => congrArg (fun p => -p.1) hs
  refine ⟨fun s => (γ s).2.2.2,X,fun s => (γ s).2.1,fun s => (γ s).2.2.1,?_,?_,?_,?_,
    cg.snd.snd.snd,cg.fst.neg,cg.snd.fst,cg.snd.snd.fst,dx,?_⟩
  · simp only [g0,q,center]
  · simp only [X,g0,q,center,neg_neg]
  · simp only [g0,q,center]
  · simp only [g0,q,center]
  have adm : i q ∈ Coupled.admissible b := by rw [ie]; exact ⟨hm,c.positive hb 0,hT.1⟩
  have near : ∀ᶠ t in 𝓝 (0:ℝ), i (γ t) ∈ Coupled.admissible b := by
    have hg : Tendsto γ (𝓝 0) (𝓝 q) := g0 ▸ cg.continuousAt.tendsto
    exact (ci.continuousAt.tendsto.comp hg).eventually ((Coupled.admissible_open b).eventually_mem adm)
  filter_upwards [sol,near] with s hs hp
  exact ⟨hp.1,hp.2.2,hp.2.1,sub_eq_zero.mp (congrArg Prod.snd hs)⟩

#print axioms branch

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.Neutral
