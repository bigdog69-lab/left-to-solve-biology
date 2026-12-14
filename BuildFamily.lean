import SmoothFlow
import FullLine
import AdjointFlow

/-!
# The neutral variation and adjoint from smooth shooting zeros

Extend each returned orbit and its normalized Perron vector in both
directions. At an arbitrary reference phase choose one fixed integer
shift into positive time, valid on a neighborhood. The smooth flow
and the smooth eigenpair then give all joint derivatives.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Function Set Filter Topology Physical
open scoped ContDiff

namespace ShootingFamily

structure Data where
  b : ℝ
  M : Path
  X : Path
  a : Path
  L : Path
  hb : 0 < b
  hu : b ≤ 1/2
  cm : ContDiffAt ℝ ∞ M 0
  cx : ContDiffAt ℝ ∞ X 0
  ca : ContDiffAt ℝ ∞ a 0
  cl : ContDiffAt ℝ ∞ L 0
  dx : HasDerivAt X (-1) 0
  ha : 0 < a 0
  hz : ∀ᶠ s in 𝓝 (0:ℝ), 1 < M s ∧ 0 < L s ∧ Positive (M s) b (X s,0,a s) ∧
    flow b (M s) (X s,0,a s) (L s) = (X s,0,a s)
  hr : (Perron.eig (transfer b (M 0) (X 0,0,a 0) (L 0))).1 = 1
  c : Cycle (M 0) b
  hi : c.state 0 = (X 0,0,a 0)
  hT : Shooting.fundamental c (L 0)

namespace Data

def p₀ (d : Data) (s : ℝ) : State := (d.X s,0,d.a s)
def k (d : Data) (s : ℝ) : ℝ := d.L s / d.L 0
def eig (d : Data) (s : ℝ) := Perron.eig (transfer d.b (d.M s) (d.p₀ s) (d.L s))
def R (d : Data) (s : ℝ) := (d.eig s).1
def w (d : Data) (s : ℝ) := (d.eig s).2
def admissible (d : Data) (s : ℝ) : Prop :=
  1 < d.M s ∧ 0 < d.L s ∧ Positive (d.M s) d.b (d.p₀ s) ∧
    flow d.b (d.M s) (d.p₀ s) (d.L s) = d.p₀ s

theorem hb' (d : Data) : d.b < 1 := by linarith only [d.hu]
theorem pos (d : Data) : 0 < d.L 0 := d.hT.1
theorem unit (d : Data) : d.k 0 = 1 := div_self d.pos.ne'
theorem cp (d : Data) : ContDiffAt ℝ ∞ d.p₀ 0 := d.cx.prodMk (contDiffAt_const.prodMk d.ca)
theorem ck (d : Data) : ContDiffAt ℝ ∞ d.k 0 := d.cl.div_const _
theorem at_zero (d : Data) : d.admissible 0 := d.hz.self_of_nhds

theorem ce (d : Data) : ContDiffAt ℝ ∞ d.eig 0 := by
  have h₀ := d.at_zero
  have hc := smooth_eigenpair h₀.1 d.hb d.hb' h₀.2.2.1 h₀.2.1
  exact hc.fun_comp (f := fun s => (d.M s,d.p₀ s,d.L s)) 0
    (d.cm.prodMk (d.cp.prodMk d.cl))

abbrev Trace := ℝ → ℝ → State

def Tracks (d : Data) (f g : Trace) : Prop :=
  ∀ᶠ s in 𝓝 (0:ℝ), FullLine (d.M s) d.b (d.p₀ s) (d.k s) (d.L 0) (d.R s) (d.w s) (f s) (g s)

theorem traces (d : Data) : ∃ f g : Trace, d.Tracks f g := by
  have all (s : ℝ) : ∃ f g : ℝ → State, d.admissible s →
      FullLine (d.M s) d.b (d.p₀ s) (d.k s) (d.L 0) (d.R s) (d.w s) f g := by
    by_cases hs : d.admissible s
    · obtain ⟨hr,hw,_,he⟩ := Perron.eig_spec
        (transfer_strong hs.1 d.hb d.hb' hs.2.2.1 hs.2.1)
      have eq : d.k s * d.L 0 = d.L s := div_mul_cancel₀ _ d.pos.ne'
      obtain ⟨f,g,hfg⟩ := full_line (r := d.R s) (w := d.w s) (k := d.k s)
        hs.1 d.hb d.hb' hs.2.2.1 (div_pos hs.2.1 d.pos) d.pos
        (by rw [eq]; exact hs.2.2.2) hr hw (by rw [eq]; exact he)
      exact ⟨f,g,fun _ => hfg⟩
    exact ⟨0,0,fun h => (hs h).elim⟩
  choose f g h using all
  exact ⟨f,g,d.hz.mono fun s hs => h s hs⟩

def PairSmooth (f g : Trace) : Prop :=
  ∀ᶠ s in 𝓝 (0:ℝ), ∀ t : ℝ, ContDiffAt ℝ 2 (uncurry f) (s,t) ∧
    ContDiffAt ℝ 2 (uncurry g) (s,t)

theorem grade : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)

theorem smooth {d : Data} {f g : Trace} (hf : d.Tracks f g)
    : PairSmooth f g := by
  have h := Coupled.regular d.hb d.hb'
  have cm : ContDiffAt ℝ 2 d.M 0 := d.cm.of_le grade
  have cp : ContDiffAt ℝ 2 d.p₀ 0 := d.cp.of_le grade
  have ck : ContDiffAt ℝ 2 d.k 0 := d.ck.of_le grade
  have ce : ContDiffAt ℝ 2 d.eig 0 := d.ce.of_le grade
  filter_upwards [eventually_eventually_nhds.mpr hf,d.hz,cm.eventually (by simp),
    cp.eventually (by simp),ck.eventually (by simp),ce.eventually (by simp)]
    with s hnear hs m u k e
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt (-t/d.L 0)
  have hpos : 0 < t + n*d.L 0 := by linarith only [(div_lt_iff₀ d.pos).mp hn]
  let τ := fun z : ℝ × ℝ => z.2 + n*d.L 0
  let j := fun z : ℝ × ℝ => (d.M z.1,d.p₀ z.1,d.k z.1 * τ z)
  have ct : ContDiffAt ℝ 2 τ (s,t) := by unfold τ; fun_prop
  have cj : ContDiffAt ℝ 2 j (s,t) :=
    (m.fun_comp (f := Prod.fst) (s,t) contDiffAt_fst).prodMk
      ((u.fun_comp (f := Prod.fst) (s,t) contDiffAt_fst).prodMk ((k.fun_comp (f := Prod.fst) (s,t) contDiffAt_fst).mul ct))
  have hj : j (s,t) ∈ Coupled.admissible d.b :=
    ⟨hs.1,hs.2.2.1,mul_pos (div_pos hs.2.1 d.pos) hpos⟩
  have nh := (Coupled.admissible_open d.b).mem_nhds hj
  have cf := (((Coupled.physical h).contDiffAt nh).of_le grade).fun_comp (f := j) (s,t) cj
  have cg := (((Coupled.matrix h).contDiffAt nh).of_le grade).fun_comp (f := j) (s,t) cj
  have cr : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => d.R z.1) (s,t) := e.fst.fun_comp (f := Prod.fst) (s,t) contDiffAt_fst
  have cw : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => d.w z.1) (s,t) := e.snd.fun_comp (f := Prod.fst) (s,t) contDiffAt_fst
  have hpow := (cr.pow n).inv (pow_ne_zero _ hnear.self_of_nhds.hr.ne')
  have near : ∀ᶠ z in 𝓝 (s,t),
      f z.1 z.2 = flow d.b (d.M z.1) (d.p₀ z.1) (d.k z.1*τ z) ∧
      g z.1 z.2 = (d.R z.1^n)⁻¹ • transfer d.b (d.M z.1) (d.p₀ z.1) (d.k z.1*τ z) (d.w z.1) := by
    have hn' : Tendsto Prod.fst (𝓝 (s,t)) (𝓝 s) := continuousAt_fst.tendsto
    filter_upwards [hn'.eventually hnear,ct.continuousAt.eventually (lt_mem_nhds hpos)] with z hz hp
    exact hz.shift z.2 n hp.le
  exact ⟨cf.congr_of_eventuallyEq (near.mono fun _ hz => hz.1),
    (hpow.smul (cg.clm_apply cw)).congr_of_eventuallyEq (near.mono fun _ hz => hz.2)⟩

theorem reference {d : Data} {f g : Trace} (hf : d.Tracks f g) (t : ℝ) :
    f 0 t = d.c.state t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-t/d.L 0)
  have hpos : 0 < t + n*d.L 0 := by linarith only [(div_lt_iff₀ d.pos).mp hn]
  have hc : Periodic d.c.state (d.L 0) := by
    intro u
    obtain ⟨x,v,a⟩ := d.hT.2.1 u
    exact Prod.ext x (Prod.ext v a)
  have hi : d.p₀ 0 = d.c.state 0 := d.hi.symm
  rw [(hf.self_of_nhds.shift t n hpos.le).1,d.unit,one_mul,hi,
    d.c.flow_eq d.at_zero.1 d.hb d.hb' hpos.le,hc.nat_mul n t]

theorem starts {d : Data} {f g : Trace} (hf : d.Tracks f g) :
    ∀ᶠ s in 𝓝 (0:ℝ), f s 0 = d.p₀ s := by
  filter_upwards [hf,d.hz] with s hs hz
  rw [hs.fwd 0 le_rfl,mul_zero]
  exact (flow_exists hz.1 d.hb d.hb' hz.2.2.1).2

def x (f : Trace) : Surface := fun z => (f z.1 z.2).1
def v (f : Trace) : Surface := fun z => (f z.1 z.2).2.1
def a₁ (f : Trace) : Surface := fun z => (f z.1 z.2).2.2

theorem equations {d : Data} {f g : Trace} (hf : d.Tracks f g) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ t,
      HasDerivAt (fun y => x f (s,y)) (d.k s * (v f (s,t)*x f (s,t))) t ∧
      HasDerivAt (fun y => v f (s,y)) (d.k s * a₁ f (s,t)) t ∧
      HasDerivAt (fun y => a₁ f (s,y))
        (d.k s * acc d.b (d.M s) (x f (s,t)) (v f (s,t)) (a₁ f (s,t))) t ∧
      HasDerivAt (fun y => x g (s,y)) (d.k s * (v g (s,t)-d.b*x g (s,t))) t ∧
      HasDerivAt (fun y => v g (s,y)) (d.k s * (a₁ g (s,t)-(1-d.b)*v g (s,t))) t ∧
      HasDerivAt (fun y => a₁ g (s,y)) (d.k s * (p d.b*x f (s,t)*x g (s,t)-a₁ g (s,t))) t := by
  filter_upwards [hf] with s hs
  intro t
  have F := (hs.df t).hasFDerivAt
  have G := (hs.dg t).hasFDerivAt
  refine ⟨F.fst.hasDerivAt.congr_deriv ?_,F.snd.fst.hasDerivAt.congr_deriv ?_,
    F.snd.snd.hasDerivAt.congr_deriv ?_,G.fst.hasDerivAt.congr_deriv ?_,
    G.snd.fst.hasDerivAt.congr_deriv ?_,G.snd.snd.hasDerivAt.congr_deriv ?_⟩ <;>
    simp [x,v,a₁,field,minor,acc,p]
  left
  ring

theorem decrease {d : Data} {f g : Trace} (hf : d.Tracks f g) : vary (x f) 0 < 0 := by
  have h : HasDerivAt (fun s => x f (s,0)) (-1) 0 := by
    apply d.dx.congr_of_eventuallyEq
    exact (starts hf).mono fun s he => congrArg Prod.fst he
  have hx : Smooth (x f) := fun t => (((smooth hf).self_of_nhds t).1).fst
  rw [(hx.diff 0).unique h]
  norm_num

theorem v_zero {d : Data} {f g : Trace} (hf : d.Tracks f g) :
    ∀ᶠ s in 𝓝 (0:ℝ), v f (s,0) = 0 :=
  (starts hf).mono fun _ hs => congrArg (fun z : State => z.2.1) hs

theorem rising {d : Data} {f g : Trace} (hf : d.Tracks f g) : 0 < a₁ f (0,0) := by
  simp only [a₁,(starts hf).self_of_nhds,p₀]
  exact d.ha

def family {d : Data} {f g : Trace} (hf : d.Tracks f g) : Family d.b d.M d.R where
  T := d.L 0
  scale := d.k
  e := deriv d.k 0
  X := x f
  v := v f
  a := a₁ f
  w := x g
  n := v g
  r := a₁ g
  hb := d.hb
  hb' := d.hb'
  posT := d.pos
  unit := d.unit
  dc := (d.ck.differentiableAt (by simp)).hasDerivAt
  pos := by
    intro t
    simp only [x,v,a₁,reference hf t,Cycle.state]
    exact d.c.eqs.1 t
  posw := hf.self_of_nhds.pos
  sX := fun t => ((smooth hf).self_of_nhds t).1.fst
  sv := fun t => ((smooth hf).self_of_nhds t).1.snd.fst
  sa := fun t => ((smooth hf).self_of_nhds t).1.snd.snd
  sw := fun t => ((smooth hf).self_of_nhds t).2.fst
  sn := fun t => ((smooth hf).self_of_nhds t).2.snd.fst
  sr := fun t => ((smooth hf).self_of_nhds t).2.snd.snd
  perX := hf.mono fun _ hs t => congrArg Prod.fst (hs.fp t)
  perv := hf.mono fun _ hs t => congrArg (fun z : State => z.2.1) (hs.fp t)
  pera := hf.mono fun _ hs t => congrArg (fun z : State => z.2.2) (hs.fp t)
  perw := hf.mono fun _ hs t => congrArg Prod.fst (hs.gp t)
  pern := hf.mono fun _ hs t => congrArg (fun z : State => z.2.1) (hs.gp t)
  perr := hf.mono fun _ hs t => congrArg (fun z : State => z.2.2) (hs.gp t)
  hX := (equations hf).mono fun _ h t => (h t).1
  hv := (equations hf).mono fun _ h t => (h t).2.1
  ha := (equations hf).mono fun _ h t => (h t).2.2.1
  hw := (equations hf).mono fun _ h t => (h t).2.2.2.1
  hn := (equations hf).mono fun _ h t => (h t).2.2.2.2.1
  hr := (equations hf).mono fun _ h t => (h t).2.2.2.2.2
  trough := ⟨0,(v_zero hf).self_of_nhds,rising hf,decrease hf⟩

theorem primitive {d : Data} {f g : Trace} (hf : d.Tracks f g) : RoundNine.Primitive (family hf) := by
  intro s hs hper
  apply d.hT.2.2 s hs
  intro t
  have hp : x f (0,t+s) = x f (0,t) ∧ v f (0,t+s) = v f (0,t) ∧
      a₁ f (0,t+s) = a₁ f (0,t) := hper t
  simpa only [x,v,a₁,reference hf,Cycle.state] using hp

theorem adjoint {d : Data} {f g : Trace} (hf : d.Tracks f g) :
    Nonempty (Orientation.AdjointFamily (family hf)) := by
  have h₁ : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top)
  exact Orientation.AdjointFlow.forFamily (family hf) d.hu d.at_zero.1 d.hr
    d.ce.fst.continuousAt (d.cm.of_le h₁) (d.ck.of_le h₁)
    ((smooth hf).mono fun _ h t => (h t).1.fst)
    ((smooth hf).mono fun _ h t => (h t).1.snd.fst)
    ((smooth hf).mono fun _ h t => (h t).1.snd.snd)
    (v_zero hf) (rising hf) (decrease hf)

end Data
end ShootingFamily

/-- Smooth shooting zeros produce the physical, adjoint and primitive
data needed at neutrality. -/
theorem build_family {b : ℝ} (M X a L : Path) (hb : 0 < b) (hb' : b ≤ 1/2)
    (cm : ContDiffAt ℝ ∞ M 0) (cx : ContDiffAt ℝ ∞ X 0) (ca : ContDiffAt ℝ ∞ a 0)
    (cl : ContDiffAt ℝ ∞ L 0) (dx : HasDerivAt X (-1) 0) (ha : 0 < a 0)
    (hz : ∀ᶠ s in 𝓝 (0:ℝ), 1 < M s ∧ 0 < L s ∧ Positive (M s) b (X s,0,a s) ∧
      flow b (M s) (X s,0,a s) (L s) = (X s,0,a s))
    (hr : (Perron.eig (transfer b (M 0) (X 0,0,a 0) (L 0))).1 = 1)
    (c : Cycle (M 0) b) (hi : c.state 0 = (X 0,0,a 0)) (hT : Shooting.fundamental c (L 0)) :
    ∃ f : Family b M (fun s => (Perron.eig (transfer b (M s) (X s,0,a s) (L s))).1),
      Nonempty (Orientation.AdjointFamily f) ∧ RoundNine.Primitive f := by
  let d : ShootingFamily.Data := ⟨b,M,X,a,L,hb,hb',cm,cx,ca,cl,dx,ha,hz,hr,c,hi,hT⟩
  obtain ⟨f,g,hf⟩ := d.traces
  exact ⟨ShootingFamily.Data.family hf,ShootingFamily.Data.adjoint hf,ShootingFamily.Data.primitive hf⟩

#print axioms build_family
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
