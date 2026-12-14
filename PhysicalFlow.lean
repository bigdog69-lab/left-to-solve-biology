import Secant
import Flow
import Exterior

/-!
# Smooth first variation of the physical flow

Include the gain as a state coordinate. A divided difference of the
quadratic physical field evolves exact differences. At coincident
initial conditions it gives the variational equation on the full cycle.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.PhysicalFlow
open Set Function Topology Filter

abbrev Input := ℝ × State

def domain (b : ℝ) : Set Input := {q | 1 < q.1 ∧ Positive q.1 b q.2}

theorem domain_open (b : ℝ) : IsOpen (domain b) := by
  unfold domain Positive
  simp only [ofPred_and]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

theorem inside {m b : ℝ} (hm : 1 < m) (hb : 0 < b) (c : Cycle m b) :
    (m,c.state 0) ∈ domain b := by
  obtain ⟨x,v,a⟩ := c.eqs.1 0
  exact ⟨hm,x,sub_pos.mpr v,sub_pos.mpr ((div_lt_iff₀ hb).mpr (by rw [mul_comm]; exact a))⟩

def endstate (b : ℝ) (z : Input × ℝ) : State := flow b z.1.1 z.1.2 z.2
def φ (b : ℝ) (q : Input) (t : ℝ) : Input := (q.1,flow b q.1 q.2 t)
def F (b : ℝ) (q : Input) : Input := (0,field q.1 b q.2)
def sec (b : ℝ) (q : Input × Input) (u : Input) : Input :=
  (0,q.1.2.2.1*u.2.1+q.2.2.1*u.2.2.1,u.2.2.2,
    b*(1-b)*(u.1-u.2.2.1-u.2.1)-u.2.2.2)
def L (b : ℝ) (q : Input × Input) : Input →L[ℝ] Input :=
  LinearMap.toContinuousLinearMap {
    toFun := sec b q
    map_add' := by
      intro x y
      ext <;> simp [sec] <;> ring
    map_smul' := by
      intro r x
      ext <;> simp [sec] <;> ring }

theorem family {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    Secant.Family (F b) (L b) (φ b) (domain b) := by
  refine ⟨?_,?_,?_,domain_open b,?_,?_⟩
  · unfold F field
    fun_prop
  · apply contDiff_clm_apply_iff.mpr
    intro u
    change ContDiff ℝ 1 (fun q => sec b q u)
    unfold sec
    fun_prop
  · intro x y
    change F b x - F b y = sec b (x,y) (x-y)
    ext <;> simp [F,field,sec] <;> ring
  · intro q hq t ht
    exact (hasDerivAt_const t q.1).prodMk ((flow_exists hq.1 hb hb' hq.2).1 t ht)
  · intro q hq
    exact Prod.ext rfl (flow_exists hq.1 hb hb' hq.2).2

def D (b : ℝ) (q : Input) (T : ℝ) : Input × ℝ →L[ℝ] State :=
  ContinuousLinearMap.snd ℝ ℝ State ∘L Secant.derivative (F b) (L b) (φ b) q T

theorem strict {m b T : ℝ} {p : State} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (hp : Positive m b p) (ht : 0 < T) :
    HasStrictFDerivAt (endstate b) (D b (m,p) T) ((m,p),T) :=
  ((family hb hb').strict (p := (m,p)) ⟨hm,hp⟩ ht).snd

theorem solves {m b : ℝ} {c : Cycle m b} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1) :
    ∀ᶠ q in 𝓝 (m,c.state 0),
      Forward q.1 b (fun t => endstate b (q,t)) ∧ endstate b (q,0) = q.2 := by
  filter_upwards [(domain_open b).mem_nhds (inside hm hb c)] with q hq
  exact flow_exists hq.1 hb hb' hq.2

theorem joint {m b T : ℝ} {c : Cycle m b} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (ht : 0 < T) :
    ∃ (ψ : (ℝ × State) × ℝ → State) (d : ((ℝ × State) × ℝ) →L[ℝ] State),
      (∀ᶠ q in 𝓝 (m,c.state 0), Forward q.1 b (fun t => ψ (q,t)) ∧ ψ (q,0) = q.2) ∧
      HasStrictFDerivAt ψ d ((m,c.state 0),T) :=
  ⟨_,_,solves hm hb hb',strict hm hb hb' (inside hm hb c).2 ht⟩


theorem value {m b : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1) (c : Cycle m b)
    (t : ℝ) (ht : 0 ≤ t) : φ b (m,c.state 0) t = (m,c.state t) := by
  obtain ⟨hf,hi⟩ := flow_exists hm hb hb' (inside hm hb c).2
  exact Prod.ext rfl (hf.eq_on (g := c.state) (fun t _ => c.deriv t) hi t ht)

/-- Extend a column of the differential to negative times by solving
the linear problem along the two-sided cycle. -/
theorem column {m b T : ℝ} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (c : Cycle m b) (ht : 0 < T) (p : Input) :
    let q : Input := (m,c.state 0)
    let a : ℝ → Input := fun t => (m,c.state t)
    ∃ f : ℝ → Input, f 0 = p ∧ (∀ t, HasDerivAt f (L b (a t,a t) (f t)) t) ∧
      f T = Secant.K (L b) (φ b) (q,q) T p := by
  intro q a
  let A := fun t => L b (a t,a t)
  have ca : Continuous a :=
    continuous_const.prodMk (continuous_iff_continuousAt.mpr fun t => (c.deriv t).continuousAt)
  have h := family hb hb'
  have hc : Continuous A := h.diff.continuous.comp (ca.prodMk ca)
  obtain ⟨f,df,i⟩ := LinearTime.solve hc p
  refine ⟨f,i,df,?_⟩
  have hq : q ∈ domain b := inside hm hb c
  let g := fun t => Secant.K (L b) (φ b) (q,q) t p
  have dg (t : ℝ) (hs : 0 ≤ t) : HasDerivAt g (A t (g t)) t := by
    have d := h.applied hq hq p t hs
    rw [show φ b q t = a t from value hm hb hb' c t hs] at d
    exact d
  have e : f 0 = g 0 := by unfold g; rw [i,(h.eqn hq hq).1]; rfl
  obtain ⟨K,hK⟩ := LinearTime.bound hc 0 T
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t => A t) (s := fun _ => univ)
    (K := K) (fun t hs => (hK t (Ico_subset_Icc_self hs)).lipschitzOnWith)
    (fun t _ => (df t).continuousAt.continuousWithinAt)
    (fun t _ => (df t).hasDerivWithinAt) (fun _ _ => trivial)
    (fun t hs => (dg t hs.1).continuousAt.continuousWithinAt)
    (fun t hs => (dg t hs.1).hasDerivWithinAt) (fun _ _ => trivial)
    e (show T ∈ Icc 0 T from ⟨ht.le,le_rfl⟩)

/-- First variation in a general direction, including the gain and time. -/
theorem differential {m b T : ℝ} {c : Cycle m b}
    (hm : 1 < m) (hb : 0 < b) (hb' : b < 1) (hT : Shooting.fundamental c T)
    (d : ℝ) (p : State) :
    ∃ y : ℝ → State, y 0 = p ∧
      (∀ t, HasDerivAt y (c.v t*(y t).1 + c.x t*(y t).2.1,
        (y t).2.2,b*(1-b)*(d-(y t).2.1-(y t).1)-(y t).2.2) t) ∧
      ∀ s : ℝ, fderiv ℝ (endstate b) ((m,c.state 0),T) ((d,p),s) =
        y T + s • field m b (c.state 0) := by
  obtain ⟨f,fi,df,ft⟩ := column hm hb hb' c hT.1 (d,p)
  have cf (t : ℝ) : HasDerivAt (fun t => (f t).1) 0 t := by
    apply (df t).hasFDerivAt.fst.hasDerivAt.congr_deriv
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply,one_smul]
    rfl
  have hf (t : ℝ) : (f t).1 = d :=
    (is_const_of_deriv_eq_zero (fun t => (cf t).differentiableAt)
      (fun t => (cf t).deriv) t 0).trans (congrArg Prod.fst fi)
  refine ⟨fun t => (f t).2,congrArg Prod.snd fi,?_,?_⟩
  · intro t
    apply (df t).hasFDerivAt.snd.hasDerivAt.congr_deriv
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply,one_smul]
    rw [← hf t]
    rfl
  · intro s
    have e : c.state T = c.state 0 := by
      simpa only [Cycle.state,Prod.mk.injEq,zero_add] using hT.2.1 0
    dsimp only
    rw [(strict hm hb hb' (inside hm hb c).2 hT.1).hasFDerivAt.fderiv,ft]
    let q : Input := (m,c.state 0)
    change (Secant.K (L b) (φ b) (q,q) T (d,p) + s • F b (φ b q T)).2 = _
    rw [show φ b q T = (m,c.state T) from value hm hb hb' c T hT.1.le,e]
    rfl

#print axioms differential

/-- The variational columns in log X, v, a, with gain held fixed. -/
theorem logarithmic {m b T : ℝ} {c : Cycle m b} (hm : 1 < m) (hb : 0 < b)
    (hb' : b < 1) (hT : Shooting.fundamental c T) (p : State) :
    ∃ u : ℝ → State, Exterior.Variation b T c.x u ∧ u 0 = p ∧
      fderiv ℝ (endstate b) ((m,c.state 0),T) ((0,Exterior.lift (c.x 0) p),0) =
        Exterior.lift (c.x 0) (u T) := by
  obtain ⟨y,yi,dy,yt⟩ := differential hm hb hb' hT 0 (Exterior.lift (c.x 0) p)
  let u := fun t => ((y t).1 / c.x t,(y t).2.1,(y t).2.2)
  refine ⟨u,?_,?_,?_⟩
  · intro t _
    have dx := (c.eqs.2.1 t).1
    have hy := (dy t).hasFDerivAt
    have hx := (c.eqs.1 t).1.ne'
    refine ⟨?_,?_,?_⟩
    · apply (hy.fst.hasDerivAt.div dx hx).congr_deriv
      simp [u]
      field_simp
      ring
    · apply hy.snd.fst.hasDerivAt.congr_deriv
      simp [u]
    · apply hy.snd.snd.hasDerivAt.congr_deriv
      simp [u,mul_div_cancel₀ _ hx]
      ring
  · simp [u,yi,Exterior.lift,mul_div_cancel_left₀ _ (c.eqs.1 0).1.ne']
  · have ex := (hT.2.1 0).1
    rw [zero_add] at ex
    rw [yt]
    simp [u,Exterior.lift,ex,mul_div_cancel₀ _ (c.eqs.1 0).1.ne']

def slice (m : ℝ) (p : State × ℝ) : Input × ℝ := ((m,p.1),p.2)
def insert : State × ℝ →L[ℝ] Input × ℝ :=
  ((0 : State × ℝ →L[ℝ] ℝ).prod (.fst ℝ State ℝ)).prod (.snd ℝ State ℝ)

theorem jet {m b T : ℝ} {c : Cycle m b} (hm : 1 < m) (hb : 0 < b)
    (hb' : b < 1) (hT : Shooting.fundamental c T) : Nonempty (Exterior.Jet c T) := by
  let f := endstate b ∘ slice m
  let d := fderiv ℝ (endstate b) ((m,c.state 0),T) ∘L insert
  have h : HasStrictFDerivAt (slice m) insert (c.state 0,T) :=
    ((hasStrictFDerivAt_const m (c.state 0,T)).prodMk hasStrictFDerivAt_fst).prodMk hasStrictFDerivAt_snd
  have df : HasStrictFDerivAt f d (c.state 0,T) := by
    have he := strict hm hb hb' (inside hm hb c).2 hT.1
    unfold d
    rw [he.hasFDerivAt.fderiv]
    exact he.comp (f := slice m) (c.state 0,T) h
  obtain ⟨u,hu,iu,tu⟩ := logarithmic hm hb hb' hT (1,0,0)
  obtain ⟨v,hv,iv,tv⟩ := logarithmic hm hb hb' hT (0,0,1)
  refine ⟨⟨f,?_,d,df,u,v,hu,hv,iu,iv,?_,?_⟩⟩
  · have hc : ContinuousAt (fun p : State => (m,p)) (c.state 0) :=
      continuousAt_const.prodMk continuousAt_id
    exact hc.eventually (solves hm hb hb')
  · rw [show Exterior.lift (c.x 0) (1,0,0) = (c.x 0,0,0) by simp [Exterior.lift]] at tu
    exact tu
  · rw [show Exterior.lift (c.x 0) (0,0,1) = (0,0,1) by simp [Exterior.lift]] at tv
    exact tv

#print axioms jet
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins.PhysicalFlow
