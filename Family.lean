import Physical
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
Construct the physical neutral data directly from a C² family in a fixed
time coordinate. In the first coordinate the chart parameter varies, in
the second the reference time varies. The physical period at parameter s
is T times scale s. The equations and period relations are needed only in
a neighborhood of zero in the parameter. No mixed partial equalities,
linearized equations, or jump conditions are assumed.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Physical
open Function Filter Topology

abbrev Surface := ℝ × ℝ → ℝ

def base (F : Surface) (t : ℝ) := F (0,t)
def vary (F : Surface) (t : ℝ) := fderiv ℝ F (0,t) (1,0)
def Smooth (F : Surface) := ∀ t : ℝ, ContDiffAt ℝ 2 F (0,t)
def Repeats (F : Surface) (T : ℝ) :=
  ∀ᶠ s in 𝓝 (0:ℝ), Periodic (fun t => F (s,t)) T
def Floquet (F : Surface) (T : ℝ) (R : Path) :=
  ∀ᶠ s in 𝓝 (0:ℝ), ∀ t, F (s,t+T) = R s * F (s,t)
def Solves (F : Surface) (scale : Path) (rhs : Surface) : Prop :=
  ∀ᶠ s in 𝓝 (0:ℝ), ∀ t, HasDerivAt (fun x => F (s,x)) (scale s * rhs (s,t)) t

theorem Smooth.diff {F : Surface} (h : Smooth F) (t : ℝ) :
    HasDerivAt (fun s => F (s,t)) (vary F t) 0 :=
  ((h t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 t)) rfl

theorem Repeats.base_per {F : Surface} {T : ℝ} (h : Repeats F T) : Periodic (base F) T := h.self_of_nhds

theorem Repeats.var_per {F : Surface} {T : ℝ} (h : Repeats F T) (hs : Smooth F) : Periodic (vary F) T := by
  intro t
  apply (hs.diff (t+T)).unique
  apply (hs.diff t).congr_of_eventuallyEq
  exact h.mono fun _ hp => hp t

theorem Floquet.base_per {F : Surface} {T : ℝ} {R : Path} (h : Floquet F T R) (hr : R 0 = 1) : Periodic (base F) T := by
  intro t
  simpa only [base,hr,one_mul] using h.self_of_nhds t

theorem Floquet.jump {F : Surface} {T : ℝ} {R : Path} {u : ℝ} (h : Floquet F T R) (hs : Smooth F)
    (hR : HasDerivAt R u 0) (hr : R 0 = 1) (t : ℝ) :
    vary F (t+T) = vary F t + u*base F t := by
  apply (hs.diff (t+T)).unique
  apply ((hR.mul (hs.diff t)).congr_deriv ?_).congr_of_eventuallyEq
  · exact h.mono fun _ hp => hp t
  · simp only [base,hr,one_mul,add_comm]

theorem Solves.at_zero {F G : Surface} {c : Path} (h : Solves F c G) (hc : c 0 = 1) (t : ℝ) :
    HasDerivAt (base F) (G (0,t)) t := by
  exact (h.self_of_nhds t).congr_deriv (by rw [hc,one_mul])

/-- Pass from the linearization in the chart variable to a time
derivative of the chart variation. -/
theorem Solves.linearize {F G : Surface} {e : ℝ} {c : Path} (h : Solves F c G) (hs : Smooth F)
    (hc : c 0 = 1) (dc : HasDerivAt c e 0) {t B : ℝ}
    (dG : HasDerivAt (fun s => G (s,t)) B 0) :
    HasDerivAt (vary F) (B + e*G (0,t)) t := by
  have h0 := hs t
  have ds : DifferentiableAt ℝ (fderiv ℝ F) (0,t) :=
    (h0.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have dif : ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ F (s,t) := by
    have hc' : ContinuousAt (fun s : ℝ => (s,t)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    exact (hc'.tendsto.eventually (h0.eventually (by simp))).mono
      fun _ hh => hh.differentiableAt (by simp)
  have hp : (fun s : ℝ => fderiv ℝ F (s,t) (0,1)) =ᶠ[𝓝 0]
      (fun s => c s * G (s,t)) := by
    filter_upwards [dif,h] with s hd ho
    exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t)) rfl).unique (ho t)
  have x := ds.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 t)) rfl
  have y := ds.hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id' t)) rfl
  have hs' := h0.isSymmSndFDerivAt (by simp) (0,1) (1,0)
  have he := (x.clm_apply (hasDerivAt_const (0:ℝ) ((0,1) : ℝ × ℝ))).unique
    ((dc.mul dG).congr_of_eventuallyEq hp)
  apply (y.clm_apply (hasDerivAt_const t ((1,0) : ℝ × ℝ))).congr_deriv
  simp only [map_zero,add_zero,hc,one_mul] at he ⊢
  exact hs'.trans (he.trans (add_comm _ _))

/-- Smooth family at one fixed ratio b, with gain M, Perron multiplier R
and a common time scale. It suffices to orient the coordinate by decrease
of X at one trough of the reference cycle. -/
structure Family (b : ℝ) (M R : Path) where
  T : ℝ
  scale : Path
  e : ℝ
  X : Surface
  v : Surface
  a : Surface
  w : Surface
  n : Surface
  r : Surface
  hb : 0 < b
  hb' : b < 1
  posT : 0 < T
  unit : scale 0 = 1
  dc : HasDerivAt scale e 0
  pos : ∀ t, 0 < X (0,t) ∧ v (0,t) < M 0 ∧ a (0,t) < b*(M 0-v (0,t))
  posw : ∀ t, 0 < w (0,t)
  sX : Smooth X
  sv : Smooth v
  sa : Smooth a
  sw : Smooth w
  sn : Smooth n
  sr : Smooth r
  perX : Repeats X T
  perv : Repeats v T
  pera : Repeats a T
  perw : Floquet w T R
  pern : Floquet n T R
  perr : Floquet r T R
  hX : Solves X scale (fun z => v z * X z)
  hv : Solves v scale a
  ha : Solves a scale (fun z => acc b (M z.1) (X z) (v z) (a z))
  hw : Solves w scale (fun z => n z - b*w z)
  hn : Solves n scale (fun z => r z - (1-b)*n z)
  hr : Solves r scale (fun z => p b*X z*w z - r z)
  trough : ∃ t, v (0,t) = 0 ∧ 0 < a (0,t) ∧ vary X t < 0

namespace Family

theorem cycle {b m : ℝ} {M R : Path} (f : Family b M R) (hm : M 0 = m) :
    ScalarCycle m b b 1 (1-b) (base f.X) (base f.v) (base f.a) := by
  subst m
  refine ⟨f.pos,?_,⟨f.T,f.posT,fun t =>
    ⟨f.perX.base_per t, f.perv.base_per t, f.pera.base_per t⟩⟩,?_⟩
  · intro t
    refine ⟨f.hX.at_zero f.unit t, f.hv.at_zero f.unit t, ?_⟩
    apply (f.ha.at_zero f.unit t).congr_deriv
    simp only [base, acc, p]
    ring
  · obtain ⟨s,_,ha,_⟩ := f.trough
    by_contra! h
    have hmin : IsLocalMin (base f.v) s :=
      Filter.Eventually.of_forall fun t => (h s t).2.1.le
    exact ha.ne' (hmin.hasDerivAt_eq_zero (f.hv.at_zero f.unit s))

theorem ha_chart {b : ℝ} {M R : Path} (f : Family b M R) (hM : HasDerivAt M 0 0) (t : ℝ) :
    HasDerivAt (fun s => acc b (M s) (f.X (s,t)) (f.v (s,t)) (f.a (s,t)))
      (-vary f.a t - p b * vary f.v t - p b * vary f.X t) 0 := by
  apply ((((f.sa.diff t).neg.sub ((f.sv.diff t).const_mul (p b))).sub
    ((f.sX.diff t).const_mul (p b))).add (hM.const_mul (p b))).congr_deriv
  ring

/-- This converts an ordinary family of ODE solutions and Floquet vectors
into the data used in the signed variation theorem. -/
def raw {b m u : ℝ} {M R : Path} (f : Family b M R) (hM : HasDerivAt M 0 0) (hR : HasDerivAt R u 0)
    (hm : M 0 = m) (hr : R 0 = 1) : Raw b m u where
  T := f.T
  X := base f.X
  v := base f.v
  a := base f.a
  w := base f.w
  n := base f.n
  r := base f.r
  XI := vary f.X
  vI := vary f.v
  aI := vary f.a
  wI := vary f.w
  nI := vary f.n
  rI := vary f.r
  rate := fun _ => f.e
  hb := f.hb
  hb' := f.hb'
  posT := f.posT
  cycle := f.cycle hm
  perX := f.perX.base_per
  perv := f.perv.base_per
  pera := f.pera.base_per
  perw := f.perw.base_per hr
  pern := f.pern.base_per hr
  perr := f.perr.base_per hr
  perXI := f.perX.var_per f.sX
  pervI := f.perv.var_per f.sv
  peraI := f.pera.var_per f.sa
  posw := f.posw
  hw := f.hw.at_zero f.unit
  hn := f.hn.at_zero f.unit
  hr := f.hr.at_zero f.unit
  ce := continuous_const
  hXI := fun t => f.hX.linearize f.sX f.unit f.dc ((f.sv.diff t).mul (f.sX.diff t))
  hvI := fun t => f.hv.linearize f.sv f.unit f.dc (f.sa.diff t)
  haI := by
    intro t
    apply (f.ha.linearize f.sa f.unit f.dc (f.ha_chart hM t)).congr_deriv
    simp only [base,hm]
  hwI := fun t => f.hw.linearize f.sw f.unit f.dc
    ((f.sn.diff t).sub ((f.sw.diff t).const_mul b))
  hnI := fun t => f.hn.linearize f.sn f.unit f.dc
    ((f.sr.diff t).sub ((f.sn.diff t).const_mul (1-b)))
  hrI := fun t => f.hr.linearize f.sr f.unit f.dc
    ((((f.sX.diff t).const_mul (p b)).mul (f.sw.diff t)).sub (f.sr.diff t))
  jumpw := f.perw.jump f.sw hR hr
  jumpn := f.pern.jump f.sn hR hr
  jumpr := f.perr.jump f.sr hR hr
  trough := f.trough

#print axioms Solves.linearize
#print axioms cycle
#print axioms raw

end Family

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Physical
