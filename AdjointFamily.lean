import Family
import Orientation

/-!
Transfer from a family of periodic solutions on a fixed reference circle
to the physical-time variations of K3.  The common time scale is allowed
to vary with the parameter. Only the actual equations for the trajectories
and the reciprocal Floquet solutions are imposed.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Orientation
open Set Filter Function Topology Physical

/-- The shooting family is written with a fixed reference period.
Use the trough as time origin. A, B, G are the adjoint functions from V. -/
structure AdjointFamily {b : ℝ} {M R : Path} (d : Family b M R) where
  A : Surface
  B : Surface
  G : Surface
  hb : b ≤ 1/2
  hm : 1 < M 0
  hr : R 0 = 1
  cR : ContinuousAt R 0
  cm : ContDiffAt ℝ 1 M 0
  ck : ContDiffAt ℝ 1 d.scale 0
  sx : ∀ᶠ z in 𝓝 (0:ℝ), ∀ t, ContDiffAt ℝ 2 d.X (z,t)
  sv : ∀ᶠ z in 𝓝 (0:ℝ), ∀ t, ContDiffAt ℝ 2 d.v (z,t)
  sa : ∀ᶠ z in 𝓝 (0:ℝ), ∀ t, ContDiffAt ℝ 2 d.a (z,t)
  px : ∀ᶠ z in 𝓝 (0:ℝ), ∀ t, 0 < d.X (z,t)
  atTrough : ∀ᶠ z in 𝓝 (0:ℝ), d.v (z,0) = 0
  up : 0 < d.a (0,0)
  orient : vary d.X 0 < 0
  cA : ContinuousAt (fun z => A (z,0)) 0
  cB : ContinuousAt (fun z => B (z,0)) 0
  cG : ContinuousAt (fun z => G (z,0)) 0
  positive : ∀ᶠ z in 𝓝 (0:ℝ), ∀ t, 0 < A (z,t) ∧ 0 < B (z,t) ∧ 0 < G (z,t)
  perA : Floquet A d.T (fun z => (R z)⁻¹)
  perB : Floquet B d.T (fun z => (R z)⁻¹)
  perG : Floquet G d.T (fun z => (R z)⁻¹)
  hA : Solves A d.scale (fun y => A y - p b * d.X y * G y)
  hB : Solves B d.scale (fun y => (1-b) * B y - A y)
  hG : Solves G d.scale (fun y => b * G y - B y)

namespace AdjointFamily

def val (F : Surface) (k : Path) (z t : ℝ) := F (z,t/k z)
def grad (F : Surface) (z t : ℝ) := fderiv ℝ F (z,t) (1,0)
def gradval (F : Surface) (k : Path) (z t : ℝ) := grad F z (t/k z)
def time (k : Path) (z t : ℝ) := (t/k z) * deriv k z

private theorem diff {z : ℝ} {F : Surface} (h : ∀ t, ContDiffAt ℝ 2 F (z,t)) (t : ℝ) :
    HasDerivAt (fun s => F (s,t)) (grad F z t) z :=
  ((h t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq z
    ((hasDerivAt_id' z).prodMk (hasDerivAt_const z t)) rfl

private theorem grad_per {z T : ℝ} {F : Surface} (h : ∀ᶠ s in 𝓝 z, Periodic (fun t => F (s,t)) T)
    (hs : ∀ t, ContDiffAt ℝ 2 F (z,t)) : Periodic (grad F z) T := by
  intro t
  apply (diff hs (t+T)).unique
  apply (diff hs t).congr_of_eventuallyEq
  exact h.mono fun _ hp => hp t

private theorem rescale {f : ℝ → ℝ} {l t r : ℝ} (hl : 0 < l)
    (h : HasDerivAt f (l*r) (t/l)) :
    HasDerivAt (fun s => f (s/l)) r t := by
  apply (h.comp t ((hasDerivAt_id' t).div_const l)).congr_deriv
  field_simp

/-- Mixed differentiation at any nearby parameter, followed by evaluation
at physical time. -/
private theorem grad_diff {z : ℝ} {k : Path} {F Y : Surface}
    (h : ∀ᶠ s in 𝓝 z, ∀ t, HasDerivAt (fun x => F (s,x)) (k s * Y (s,t)) t)
    (hs : ∀ t, ContDiffAt ℝ 2 F (z,t))
    (hk : 0 < k z) (dk : DifferentiableAt ℝ k z) {t r : ℝ}
    (dY : HasDerivAt (fun s => Y (s,t/k z)) r z) :
    HasDerivAt (gradval F k z)
      (r + deriv k z / k z * val Y k z t) t := by
  let u := t/k z
  have h0 := hs u
  have ds : DifferentiableAt ℝ (fderiv ℝ F) (z,u) :=
    (h0.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have dif : ∀ᶠ s in 𝓝 z, DifferentiableAt ℝ F (s,u) := by
    have hc' : ContinuousAt (fun s : ℝ => (s,u)) z := continuousAt_id.prodMk continuousAt_const
    exact (hc'.tendsto.eventually (h0.eventually (by simp))).mono
      fun _ hh => hh.differentiableAt (by simp)
  have hp : (fun s : ℝ => fderiv ℝ F (s,u) (0,1)) =ᶠ[𝓝 z]
      (fun s => k s * Y (s,u)) := by
    filter_upwards [dif,h] with s hd ho
    exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq u
      ((hasDerivAt_const u s).prodMk (hasDerivAt_id' u)) rfl).unique (ho u)
  have x := ds.hasFDerivAt.comp_hasDerivAt_of_eq z
    ((hasDerivAt_id' z).prodMk (hasDerivAt_const z u)) rfl
  have y := ds.hasFDerivAt.comp_hasDerivAt_of_eq u
    ((hasDerivAt_const u z).prodMk (hasDerivAt_id' u)) rfl
  have hs' := h0.isSymmSndFDerivAt (by simp) (0,1) (1,0)
  have he := (x.clm_apply (hasDerivAt_const z ((0,1) : ℝ × ℝ))).unique
    ((dk.hasDerivAt.mul dY).congr_of_eventuallyEq hp)
  apply rescale (f := grad F z) hk
  apply (y.clm_apply (hasDerivAt_const u ((1,0) : ℝ × ℝ))).congr_deriv
  simp only [map_zero,add_zero] at he ⊢
  rw [hs', he]
  unfold val
  field_simp
  ring

private theorem dtime (k : Path) (z t : ℝ) :
    HasDerivAt (time k z) (deriv k z / k z) t := by
  apply (((hasDerivAt_id' t).div_const (k z)).mul_const (deriv k z)).congr_deriv
  ring

private theorem per_val {z T : ℝ} {k : Path} {F : Surface} (h : Periodic (fun t => F (z,t)) T) (hk : 0 < k z) :
    Periodic (val F k z) (k z*T) := by
  intro t
  unfold val
  rw [add_div, mul_div_cancel_left₀ _ hk.ne']
  exact h _

private theorem per_gradval {z T : ℝ} {k : Path} {F : Surface} (h : ∀ᶠ s in 𝓝 z, Periodic (fun t => F (s,t)) T)
    (hs : ∀ t, ContDiffAt ℝ 2 F (z,t)) (hk : 0 < k z) :
    Periodic (gradval F k z) (k z*T) := by
  intro t
  unfold gradval
  rw [add_div, mul_div_cancel_left₀ _ hk.ne']
  exact grad_per h hs _

private theorem per_time {z : ℝ} {k : Path} (hk : 0 < k z) (T t : ℝ) :
    time k z (t+k z*T) = time k z t + T*deriv k z := by
  unfold time
  rw [add_div, mul_div_cancel_left₀ _ hk.ne', add_mul]

private theorem reciprocal {z T : ℝ} {k : Path} {F : Surface} {r : ℝ} (h : ∀ t, F (z,t+T) = r⁻¹ * F (z,t))
    (hk : 0 < k z) (t : ℝ) :
    val F k z (t+k z*T) = r⁻¹ * val F k z t := by
  unfold val
  rw [add_div, mul_div_cancel_left₀ _ hk.ne', h]

def sample {b : ℝ} {M R : Path} {d : Family b M R} (a : AdjointFamily d) (z : ℝ) : Sample where
  T := d.scale z * d.T
  shift := -(d.T * deriv d.scale z)
  x := fun t => p b * val d.X d.scale z t
  v := val d.v d.scale z
  a := val d.a d.scale z
  A := val a.A d.scale z
  B := val a.B d.scale z
  G := val a.G d.scale z
  h := fun t => gradval d.X d.scale z t / val d.X d.scale z t -
    time d.scale z t * val d.v d.scale z t
  i := fun t => gradval d.v d.scale z t - time d.scale z t * val d.a d.scale z t
  j := fun t => gradval d.a d.scale z t - time d.scale z t *
    acc b (M z) (val d.X d.scale z t) (val d.v d.scale z t) (val d.a d.scale z t)

private structure Slice {b : ℝ} {M R : Path} (d : Family b M R) (z : ℝ) : Prop where
  hk : 0 < d.scale z
  dk : DifferentiableAt ℝ d.scale z
  dm : DifferentiableAt ℝ M z
  px : ∀ t, 0 < d.X (z,t)
  sx : ∀ t, ContDiffAt ℝ 2 d.X (z,t)
  sv : ∀ t, ContDiffAt ℝ 2 d.v (z,t)
  sa : ∀ t, ContDiffAt ℝ 2 d.a (z,t)
  hx : ∀ᶠ s in 𝓝 z, ∀ t, HasDerivAt (fun u => d.X (s,u))
    (d.scale s * (d.v (s,t) * d.X (s,t))) t
  hv : ∀ᶠ s in 𝓝 z, ∀ t, HasDerivAt (fun u => d.v (s,u)) (d.scale s * d.a (s,t)) t
  ha : ∀ᶠ s in 𝓝 z, ∀ t, HasDerivAt (fun u => d.a (s,u))
    (d.scale s * acc b (M s) (d.X (s,t)) (d.v (s,t)) (d.a (s,t))) t

namespace Slice

private theorem dx {b z : ℝ} {M R : Path} {d : Family b M R} (s : Slice d z) (t : ℝ) : HasDerivAt (val d.X d.scale z)
    (val d.v d.scale z t * val d.X d.scale z t) t :=
  rescale s.hk (s.hx.self_of_nhds _)

private theorem dv {b z : ℝ} {M R : Path} {d : Family b M R} (s : Slice d z) (t : ℝ) : HasDerivAt (val d.v d.scale z) (val d.a d.scale z t) t :=
  rescale s.hk (s.hv.self_of_nhds _)

private theorem da {b z : ℝ} {M R : Path} {d : Family b M R} (s : Slice d z) (t : ℝ) : HasDerivAt (val d.a d.scale z)
    (acc b (M z) (val d.X d.scale z t) (val d.v d.scale z t) (val d.a d.scale z t)) t :=
  rescale s.hk (s.ha.self_of_nhds _)

private theorem dgradX {b z : ℝ} {M R : Path} {d : Family b M R} (s : Slice d z) (t : ℝ) : HasDerivAt (gradval d.X d.scale z)
    (gradval d.v d.scale z t * val d.X d.scale z t +
      val d.v d.scale z t * gradval d.X d.scale z t +
      deriv d.scale z / d.scale z * (val d.v d.scale z t * val d.X d.scale z t)) t :=
  grad_diff (Y := fun y => d.v y * d.X y) s.hx s.sx s.hk s.dk
    ((diff s.sv _).mul (diff s.sx _))

private theorem dgradv {b z : ℝ} {M R : Path} {d : Family b M R} (s : Slice d z) (t : ℝ) : HasDerivAt (gradval d.v d.scale z)
    (gradval d.a d.scale z t + deriv d.scale z / d.scale z * val d.a d.scale z t) t :=
  grad_diff (Y := d.a) s.hv s.sv s.hk s.dk (diff s.sa _)

private theorem dgrada {b z : ℝ} {M R : Path} {d : Family b M R} (s : Slice d z) (t : ℝ) : HasDerivAt (gradval d.a d.scale z)
    (-gradval d.a d.scale z t - p b * gradval d.v d.scale z t -
      p b * gradval d.X d.scale z t + p b*deriv M z +
      deriv d.scale z / d.scale z *
        acc b (M z) (val d.X d.scale z t) (val d.v d.scale z t) (val d.a d.scale z t)) t :=
  grad_diff (Y := fun y => acc b (M y.1) (d.X y) (d.v y) (d.a y)) s.ha s.sa s.hk s.dk
    (((((diff s.sa _).neg).sub ((diff s.sv _).const_mul (p b))).sub
      ((diff s.sx _).const_mul (p b))).add (s.dm.hasDerivAt.const_mul (p b)))

private theorem dh {b z : ℝ} {M R : Path} {d : Family b M R} (a : AdjointFamily d) (s : Slice d z) (t : ℝ) : HasDerivAt (a.sample z).h ((a.sample z).i t) t := by
  have h : 0 < val d.X d.scale z t := s.px _
  apply (((s.dgradX t).div (s.dx t) h.ne').sub
    ((dtime d.scale z t).mul (s.dv t))).congr_deriv
  simp only [sample]
  field_simp
  ring

private theorem di {b z : ℝ} {M R : Path} {d : Family b M R} (a : AdjointFamily d) (s : Slice d z) (t : ℝ) : HasDerivAt (a.sample z).i ((a.sample z).j t) t := by
  apply ((s.dgradv t).sub ((dtime d.scale z t).mul (s.da t))).congr_deriv
  simp only [sample]
  ring

private theorem dj {b z : ℝ} {M R : Path} {d : Family b M R} (a : AdjointFamily d) (s : Slice d z) (t : ℝ) : HasDerivAt (a.sample z).j
    (Sample.p b * deriv M z - (a.sample z).j t - Sample.p b*(a.sample z).i t -
      (a.sample z).x t*(a.sample z).h t) t := by
  have h : 0 < val d.X d.scale z t := s.px _
  have dg := ((((s.da t).neg.sub ((s.dv t).const_mul (p b))).sub
    ((s.dx t).const_mul (p b))).add_const (p b*M z))
  apply ((s.dgrada t).sub ((dtime d.scale z t).mul dg)).congr_deriv
  simp only [sample, Pi.sub_apply, Pi.neg_apply, acc, Sample.p, p]
  field_simp
  ring

end Slice

private theorem near_diff {k : Path} (h : ContDiffAt ℝ 1 k 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ k s :=
  (h.eventually (by simp)).mono fun _ d' => d'.differentiableAt one_ne_zero

private theorem near {b : ℝ} {M R : Path} {d : Family b M R} (a : AdjointFamily d) : ∀ᶠ z in 𝓝 (0:ℝ), Slice d z := by
  have hp : 0 < d.scale 0 := d.unit.symm ▸ zero_lt_one
  filter_upwards [a.ck.continuousAt.eventually (lt_mem_nhds hp), near_diff a.ck, near_diff a.cm,
    a.px, a.sx, a.sv, a.sa, eventually_eventually_nhds.mpr d.hX,
    eventually_eventually_nhds.mpr d.hv, eventually_eventually_nhds.mpr d.ha]
    with z hk dk dm px sx sv sa hx hv ha
  exact ⟨hk,dk,dm,px,sx,sv,sa,hx,hv,ha⟩

/-- The physical variations solve the actual jet equations. -/
theorem equations {b : ℝ} {M R : Path} {d : Family b M R} (a : AdjointFamily d) :
    ∀ᶠ z in 𝓝 (0:ℝ), (a.sample z).Equations (M z) b (R z) (deriv M z) := by
  have hr : 0 < R 0 := a.hr.symm ▸ zero_lt_one
  have hu := (d.sa.diff 0).continuousAt.eventually (lt_mem_nhds a.up)
  filter_upwards [a.near, a.cm.continuousAt.eventually (lt_mem_nhds a.hm),
    a.cR.eventually (lt_mem_nhds hr), a.atTrough, hu, a.positive,
    eventually_eventually_nhds.mpr d.perX, eventually_eventually_nhds.mpr d.perv,
    eventually_eventually_nhds.mpr d.pera, a.perA, a.perB, a.perG, a.hA, a.hB, a.hG]
    with z s hm hr' tr up pos px pv pa pA pB pG dA dB dG
  have hp : 0 < p b := mul_pos d.hb (sub_pos.mpr d.hb')
  have xp := per_val px.self_of_nhds s.hk
  have vp := per_val pv.self_of_nhds s.hk
  have ap := per_val pa.self_of_nhds s.hk
  have xgp := per_gradval px s.sx s.hk
  have vgp := per_gradval pv s.sv s.hk
  have agp := per_gradval pa s.sa s.hk
  refine ⟨d.hb,a.hb,hm,hr',mul_pos s.hk d.posT,?_,?_,fun t => mul_pos hp (s.px _),
    fun t => (pos _).1,fun t => (pos _).2.1,fun t => (pos _).2.2,?_,vp,ap,
    reciprocal pA s.hk,reciprocal pB s.hk,reciprocal pG s.hk,?_,?_,?_,?_,s.dv,s.da,
    ?_,?_,?_,s.dh a,s.di a,s.dj a⟩
  · simpa only [sample, val, zero_div] using tr
  · simpa only [sample, val, zero_div] using up
  · intro t
    simp only [sample, xp t]
  · intro t
    simp only [sample, xgp t, xp t, vp t, per_time s.hk]
    ring
  · intro t
    simp only [sample, vgp t, ap t, per_time s.hk]
    ring
  · intro t
    simp only [sample, agp t, ap t, xp t, vp t, per_time s.hk, Sample.g, acc, p, Sample.p]
    ring
  · intro t
    apply ((s.dx t).const_mul (p b)).congr_deriv
    simp only [sample]
    ring
  · intro t
    exact rescale s.hk (dA (t/d.scale z))
  · intro t
    exact rescale s.hk (dB (t/d.scale z))
  · intro t
    exact rescale s.hk (dG (t/d.scale z))

private theorem cg {F : Surface} (h : Smooth F) : ContinuousAt (fun z => grad F z 0) 0 := by
  have c : ContinuousAt (fun z : ℝ => (z,(0:ℝ))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  exact (((h 0).continuousAt_fderiv (by simp)).comp_of_eq c rfl).clm_apply
    (g := fun _ => ((1,0) : ℝ × ℝ)) continuousAt_const

/-- The sign calculation in K3 now has no separate jet hypothesis along
the shooting family. -/
def chart {b : ℝ} {M R : Path} {d : Family b M R} (a : AdjointFamily d) : Chart b M R where
  dm := deriv M
  samples := a.sample
  hM := (near_diff a.cm).mono fun _ h => h.hasDerivAt
  eqs := a.equations
  neutral := a.hr
  orient := by
    simpa only [sample, val, gradval, time, zero_div, zero_mul, sub_zero, grad, vary]
      using div_neg_of_neg_of_pos a.orient (d.pos 0).1
  cm := (a.cm.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  cx := by simpa only [sample, val, zero_div] using (d.sX.diff 0).continuousAt.const_mul (p b)
  cv := by simpa only [sample, val, zero_div] using (d.sv.diff 0).continuousAt
  ca := by simpa only [sample, val, zero_div] using (d.sa.diff 0).continuousAt
  cA := by simpa only [sample, val, zero_div] using a.cA
  cB := by simpa only [sample, val, zero_div] using a.cB
  cG := by simpa only [sample, val, zero_div] using a.cG
  ch := by
    simp only [sample, val, gradval, time, zero_div, zero_mul, sub_zero]
    exact (cg d.sX).div (d.sX.diff 0).continuousAt (d.pos 0).1.ne'
  ci := by simpa only [sample, gradval, time, zero_div, zero_mul, sub_zero] using cg d.sv
  cj := by simpa only [sample, gradval, time, zero_div, zero_mul, sub_zero] using cg d.sa

theorem factor {b : ℝ} {M R : Path} {d : Family b M R} (a : AdjointFamily d) : ∃ θ : ℝ → ℝ, ∀ᶠ t in 𝓝 (0:ℝ),
    0 < θ t ∧ HasDerivAt M (θ t * (1-R t)) t := a.chart.factor

#print axioms equations
#print axioms chart
#print axioms factor

end AdjointFamily
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Orientation
