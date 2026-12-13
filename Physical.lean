import Bridge

/-!
The neutral-cycle identities in physical variables.

The data consist of a normalized cycle, a periodic solution of the Perron
equations, and linearized equations after identification of the periods.
The multiplier derivative is supplied at the boundary, and the direction
of the chart is fixed at just one trough. The tangent factorization, its
two linearized versions, the orientation at every phase and the integral
for the multiplier derivative are consequences.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Physical

open Function MeasureTheory Widen Bridge

def p (b : ℝ) := b * (1 - b)

def acc (b m X v a : ℝ) := -a - p b * v - p b * X + p b * m

/-- Here w is an arbitrary positive periodic normalization of the first
component of the Perron solution at neutrality. Its logarithmic derivative
is q. The derivative of the multiplier u occurs only in the endpoint
relation on wI. Only the physical equation for a is linearized. -/
structure Data (b m u : ℝ) where
  T : ℝ
  X : Path
  v : Path
  a : Path
  w : Path
  q : Path
  U : Path
  yI : Path
  vI : Path
  aI : Path
  qI : Path
  UI : Path
  wI : Path
  rate : Path
  hb : 0 < b
  hb' : b < 1
  posT : 0 < T
  cycle : ScalarCycle m b b 1 (1-b) X v a
  perX : Periodic X T
  perv : Periodic v T
  pera : Periodic a T
  perw : Periodic w T
  perq : Periodic q T
  perU : Periodic U T
  peryI : Periodic yI T
  pervI : Periodic vI T
  peraI : Periodic aI T
  perqI : Periodic qI T
  perUI : Periodic UI T
  posw : ∀ t, 0 < w t
  hw : ∀ t, HasDerivAt w (q t * w t) t
  hq : ∀ t, HasDerivAt q (U t - p b - q t - q t ^ 2) t
  hU : ∀ t, HasDerivAt U (p b * X t - (1 + q t)*U t) t
  ce : Continuous rate
  hyI : ∀ t, HasDerivAt yI (vI t + rate t * v t) t
  hvI : ∀ t, HasDerivAt vI (aI t + rate t * a t) t
  haI : ∀ t, HasDerivAt aI
    (-aI t - p b*vI t - p b*X t*yI t + rate t * acc b m (X t) (v t) (a t)) t
  hqI : ∀ t, HasDerivAt qI
    (UI t - (1 + 2*q t)*qI t + rate t * (U t - p b - q t - q t^2)) t
  hUI : ∀ t, HasDerivAt UI
    (p b*X t*yI t - (1 + q t)*UI t - U t*qI t +
      rate t * (p b*X t - (1 + q t)*U t)) t
  hwI : ∀ t, HasDerivAt wI (qI t*w t + q t*wI t + rate t*q t*w t) t
  jump : wI T = wI 0 + u*w 0
  trough : ∃ s, v s = 0 ∧ 0 < a s ∧ yI s < 0

private theorem const_of_zero {f : Path} (h : ∀ t, HasDerivAt f 0 t) (t s : ℝ) :
    f t = f s := by
  have inc : Monotone f :=
    monotone_of_hasDerivAt_nonneg (f' := fun _ => 0) h (fun _ => le_rfl)
  have dec : Antitone f :=
    antitone_of_hasDerivAt_nonpos (f' := fun _ => 0) h (fun _ => le_rfl)
  rcases le_total t s with h' | h'
  · exact le_antisymm (inc h') (dec h')
  · exact le_antisymm (dec h') (inc h')

namespace Data

theorem hX {b m u : ℝ} (d : Data b m u) (t : ℝ) : HasDerivAt d.X (d.v t * d.X t) t := (d.cycle.2.1 t).1
theorem hv {b m u : ℝ} (d : Data b m u) (t : ℝ) : HasDerivAt d.v (d.a t) t := (d.cycle.2.1 t).2.1
theorem ha {b m u : ℝ} (d : Data b m u) (t : ℝ) :
    HasDerivAt d.a (acc b m (d.X t) (d.v t) (d.a t)) t := by
  apply (d.cycle.2.1 t).2.2.congr_deriv
  unfold acc p
  ring

/-- Periodicity excludes a nonzero residual of the factorization.
Multiplication by w reduces this equation to f' = -f. -/
theorem residual {b m u : ℝ} (d : Data b m u) {f : Path} (pf : Periodic f d.T)
    (df : ∀ t, HasDerivAt f (-(1+d.q t)*f t) t) (t : ℝ) : f t = 0 := by
  let F := fun s => Real.exp s * (d.w s * f s)
  have h (s : ℝ) : HasDerivAt F 0 s := by
    apply ((Real.hasDerivAt_exp s).mul ((d.hw s).mul (df s))).congr_deriv
    simp only [Pi.mul_apply]
    ring
  have e := const_of_zero h (t+d.T) t
  simp only [F, d.perw t, pf t] at e
  have lt := Real.exp_lt_exp.mpr (lt_add_of_pos_right t d.posT)
  exact (mul_eq_zero.mp (not_not.mp fun hn => lt.ne' (mul_right_cancel₀ hn e))).resolve_left
    (d.posw t).ne'

def tangent {b m u : ℝ} (d : Data b m u) (t : ℝ) := acc b m (d.X t) (d.v t) (d.a t) - d.q t*d.a t + d.U t*d.v t

theorem tangent_zero {b m u : ℝ} (d : Data b m u) (t : ℝ) : d.tangent t = 0 := by
  apply d.residual
  · intro s
    simp only [tangent, d.perX s, d.perv s, d.pera s, d.perq s, d.perU s]
  · intro s
    have ha' := ((((d.ha s).neg.sub ((d.hv s).const_mul (p b))).sub
      ((d.hX s).const_mul (p b))).add_const (p b*m))
    apply ((ha'.sub ((d.hq s).mul (d.ha s))).add ((d.hU s).mul (d.hv s))).congr_deriv
    unfold tangent acc
    ring

theorem factor {b m u : ℝ} (d : Data b m u) (t : ℝ) :
    d.q t*d.a t - d.U t*d.v t = acc b m (d.X t) (d.v t) (d.a t) := by
  linarith only [show acc b m (d.X t) (d.v t) (d.a t) - d.q t*d.a t + d.U t*d.v t = 0
    from d.tangent_zero t]

/-- This is the factorization applied to the variation of the physical
trajectory. Its forcing vanishes because the reference tangent factors. -/
theorem factor_variation {b m u : ℝ} (d : Data b m u) (t : ℝ) :
    d.aI t = d.q t*d.vI t - d.U t*d.yI t := by
  let f := fun s => d.aI s - d.q s*d.vI s + d.U s*d.yI s
  have pf : Periodic f d.T := by
    intro s
    simp only [f, d.peraI s, d.perq s, d.pervI s, d.perU s, d.peryI s]
  have df (s : ℝ) : HasDerivAt f (-(1+d.q s)*f s) s := by
    apply (((d.haI s).sub ((d.hq s).mul (d.hvI s))).add
      ((d.hU s).mul (d.hyI s))).congr_deriv
    simp only [f, ← d.factor s]
    ring
  have h := d.residual pf df t
  unfold f at h
  linarith only [h]

/-- The linearization of the *tangent* factorization is forced as well.
This is different from applying the factorization to the variation. -/
theorem linearized_factor {b m u : ℝ} (d : Data b m u) (t : ℝ) :
    -d.aI t - p b*d.vI t - p b*d.X t*d.yI t =
      d.q t*d.aI t - d.U t*d.vI t + d.a t*d.qI t - d.v t*d.UI t := by
  let f := fun s => -d.aI s - p b*d.vI s - p b*d.X s*d.yI s -
    d.q s*d.aI s - d.a s*d.qI s + d.U s*d.vI s + d.v s*d.UI s
  have pf : Periodic f d.T := by
    intro s
    simp only [f, d.peraI s, d.perq s, d.pervI s, d.perU s, d.peryI s,
      d.perX s, d.perv s, d.pera s, d.perqI s, d.perUI s]
  have df (s : ℝ) : HasDerivAt f (-(1+d.q s)*f s) s := by
    have h := (((d.haI s).neg.sub ((d.hvI s).const_mul (p b))).sub
      (((d.hX s).const_mul (p b)).mul (d.hyI s)))
    apply ((((h.sub ((d.hq s).mul (d.haI s))).sub ((d.ha s).mul (d.hqI s))).add
      ((d.hU s).mul (d.hvI s))).add ((d.hv s).mul (d.hUI s))).congr_deriv
    simp only [f, ← d.factor s]
    ring
  have h := d.residual pf df t
  unfold f at h
  linarith only [h]

def W {b m u : ℝ} (d : Data b m u) (t : ℝ) := d.v t*d.vI t - d.a t*d.yI t

theorem hW {b m u : ℝ} (d : Data b m u) (t : ℝ) : HasDerivAt d.W (d.q t * d.W t) t := by
  apply (((d.hv t).mul (d.hvI t)).sub ((d.ha t).mul (d.hyI t))).congr_deriv
  simp only [W, ← d.factor t, d.factor_variation t]
  ring

theorem posW {b m u : ℝ} (d : Data b m u) (t : ℝ) : 0 < d.W t := by
  obtain ⟨s, hv, ha, hy⟩ := d.trough
  have hp : 0 < d.W s := by
    rw [W, hv, zero_mul, sub_pos]
    exact mul_neg_of_pos_of_neg ha hy
  have hf (x : ℝ) : HasDerivAt (fun r => d.W r / d.w r) 0 x := by
    apply ((d.hW x).div (d.hw x) (d.posw x).ne').congr_deriv
    ring
  have ht := (const_of_zero hf t s).trans_gt (div_pos hp (d.posw s))
  exact (div_pos_iff_of_pos_right (d.posw t)).mp ht

theorem moves {b m u : ℝ} (d : Data b m u) : ∃ t, d.v t ≠ 0 := by
  by_contra! hn
  obtain ⟨s, _, ha, _⟩ := d.trough
  have h : IsLocalMin d.v s := Filter.Eventually.of_forall fun x => by rw [hn s,hn x]
  exact ha.ne' (h.hasDerivAt_eq_zero (d.hv s))

def orbit {b m u : ℝ} (d : Data b m u) : Orbit where
  T := d.T
  p := p b
  x := fun t => p b * d.X t
  v := d.v
  a := d.a
  q := d.q
  U := d.U
  W := d.W
  posT := d.posT
  posx := fun t => mul_pos (mul_pos d.hb (sub_pos.mpr d.hb')) (d.cycle.1 t).1
  posW := d.posW
  perx := by intro t; simp only [d.perX t]
  perv := d.perv
  pera := d.pera
  perq := d.perq
  perU := d.perU
  perW := by intro t; simp only [W,d.perv t,d.pervI t,d.pera t,d.peryI t]
  trough := d.trough.imp fun _ h => h.1
  moves := d.moves
  hx := by
    intro t
    apply ((d.hX t).const_mul (p b)).congr_deriv
    ring
  hv := d.hv
  ha := fun t => (d.ha t).congr_deriv (d.factor t).symm
  hq := d.hq
  hU := d.hU
  hW := d.hW

def variation {b m u : ℝ} (d : Data b m u) : Variation d.orbit where
  yI := d.yI
  vI := d.vI
  aI := d.aI
  qI := d.qI
  UI := d.UI
  rate := d.rate
  perqI := d.perqI
  perUI := d.perUI
  orient := fun _ => rfl
  fact := d.factor_variation
  hqI := d.hqI
  hUI := d.hUI
  orig := by
    intro t
    apply (d.haI t).congr_deriv
    simp only [orbit, d.factor t]
  prod := by
    intro t
    apply (d.haI t).congr_deriv
    simp only [orbit, d.linearized_factor t, d.factor t]

theorem motion {b m u : ℝ} (d : Data b m u) : Motion d.orbit m := d.factor

theorem jet {b m u : ℝ} (d : Data b m u) : PeriodicJet d.variation :=
  ⟨d.peryI, d.pervI, d.peraI, d.hyI, d.hvI, d.ce⟩

theorem multiplier {b m u : ℝ} (d : Data b m u) :
    (∫ t in (0:ℝ)..d.T, (d.qI t + d.q t * d.rate t)) = u := by
  have cq := continuous_iff_continuousAt.mpr fun t => (d.hq t).continuousAt
  have cQ := continuous_iff_continuousAt.mpr fun t => (d.hqI t).continuousAt
  have df (t : ℝ) : HasDerivAt (fun s => d.wI s / d.w s)
      (d.qI t + d.q t * d.rate t) t := by
    apply ((d.hwI t).div (d.hw t) (d.posw t).ne').congr_deriv
    have hw := d.posw t
    field_simp
    ring
  have ew : d.w d.T = d.w 0 := by simpa using d.perw 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => df t)
    ((cQ.add (cq.mul d.ce)).intervalIntegrable _ _)]
  rw [ew,d.jump]
  have hw := d.posw 0
  field_simp
  ring

def neutral {b m u : ℝ} (d : Data b m u) (small : b ≤ 1/8) (upper : m ≤ 3) (mid : ℝ)
    (arcs : Arcs d.orbit mid) : NeutralOrbit b m u where
  o := d.orbit
  z := d.variation
  product := rfl
  motion := d.motion
  jet := d.jet
  mid := mid
  arcs := arcs
  multiplier := d.multiplier
  small := small
  upper := upper

#print axioms factor
#print axioms factor_variation
#print axioms linearized_factor
#print axioms posW
#print axioms multiplier
#print axioms neutral

end Data
/-- Physical variables and the first variations of the signed minors from
A2. Here w, n, r are w₁, b w₂, b w₃ respectively. The variables with
suffix I are first variations after pulling the varying period back to
the reference period. The derivative of m at this point is zero.
No slope, projected minor, orientation integral, or differentiated moment
is an input. Only the first minor needs a positivity hypothesis. -/
structure Raw (b m u : ℝ) where
  T : ℝ
  X : Path
  v : Path
  a : Path
  w : Path
  n : Path
  r : Path
  XI : Path
  vI : Path
  aI : Path
  wI : Path
  nI : Path
  rI : Path
  rate : Path
  hb : 0 < b
  hb' : b < 1
  posT : 0 < T
  cycle : ScalarCycle m b b 1 (1-b) X v a
  perX : Periodic X T
  perv : Periodic v T
  pera : Periodic a T
  perw : Periodic w T
  pern : Periodic n T
  perr : Periodic r T
  perXI : Periodic XI T
  pervI : Periodic vI T
  peraI : Periodic aI T
  posw : ∀ t, 0 < w t
  hw : ∀ t, HasDerivAt w (n t - b*w t) t
  hn : ∀ t, HasDerivAt n (r t - (1-b)*n t) t
  hr : ∀ t, HasDerivAt r (p b*X t*w t - r t) t
  ce : Continuous rate
  hXI : ∀ t, HasDerivAt XI (vI t*X t + v t*XI t + rate t*(v t*X t)) t
  hvI : ∀ t, HasDerivAt vI (aI t + rate t * a t) t
  haI : ∀ t, HasDerivAt aI
    (-aI t - p b*vI t - p b*XI t + rate t * acc b m (X t) (v t) (a t)) t
  hwI : ∀ t, HasDerivAt wI (nI t - b*wI t + rate t*(n t - b*w t)) t
  hnI : ∀ t, HasDerivAt nI (rI t - (1-b)*nI t + rate t*(r t - (1-b)*n t)) t
  hrI : ∀ t, HasDerivAt rI
    (p b*XI t*w t + p b*X t*wI t - rI t + rate t*(p b*X t*w t - r t)) t
  jumpw : ∀ t, wI (t+T) = wI t + u*w t
  jumpn : ∀ t, nI (t+T) = nI t + u*n t
  jumpr : ∀ t, rI (t+T) = rI t + u*r t
  trough : ∃ s, v s = 0 ∧ 0 < a s ∧ XI s < 0

private theorem ratio_hasDerivAt {f g : Path} {x F G d : ℝ}
    (hf : HasDerivAt f F x) (hg : HasDerivAt g G x) (hp : 0 < g x)
    (h : F = d*g x + (f x / g x)*G) :
    HasDerivAt (fun t => f t / g t) d x := by
  apply (hf.div hg hp.ne').congr_deriv
  rw [h]
  field_simp
  ring

namespace Raw

def yI {b m u : ℝ} (d : Raw b m u) (t : ℝ) := d.XI t / d.X t
def q {b m u : ℝ} (d : Raw b m u) (t : ℝ) := d.n t / d.w t - b
def U {b m u : ℝ} (d : Raw b m u) (t : ℝ) := d.r t / d.w t
def qI {b m u : ℝ} (d : Raw b m u) (t : ℝ) := (d.nI t - (d.q t + b)*d.wI t) / d.w t
def UI {b m u : ℝ} (d : Raw b m u) (t : ℝ) := (d.rI t - d.U t*d.wI t) / d.w t

theorem posX {b m u : ℝ} (d : Raw b m u) (t : ℝ) : 0 < d.X t := (d.cycle.1 t).1

theorem XI_eq {b m u : ℝ} (d : Raw b m u) (t : ℝ) : d.XI t = d.yI t*d.X t :=
  (div_mul_cancel₀ _ (d.posX t).ne').symm

theorem n_eq {b m u : ℝ} (d : Raw b m u) (t : ℝ) : d.n t = (d.q t + b)*d.w t := by
  rw [q, sub_add_cancel, div_mul_cancel₀ _ (d.posw t).ne']

theorem r_eq {b m u : ℝ} (d : Raw b m u) (t : ℝ) : d.r t = d.U t*d.w t := (div_mul_cancel₀ _ (d.posw t).ne').symm

theorem nI_eq {b m u : ℝ} (d : Raw b m u) (t : ℝ) : d.nI t = d.qI t*d.w t + (d.q t + b)*d.wI t := by
  rw [qI, div_mul_cancel₀ _ (d.posw t).ne', sub_add_cancel]

theorem rI_eq {b m u : ℝ} (d : Raw b m u) (t : ℝ) : d.rI t = d.UI t*d.w t + d.U t*d.wI t := by
  rw [UI, div_mul_cancel₀ _ (d.posw t).ne', sub_add_cancel]

theorem hyI {b m u : ℝ} (d : Raw b m u) (t : ℝ) : HasDerivAt d.yI (d.vI t + d.rate t * d.v t) t := by
  apply ratio_hasDerivAt (d.hXI t) (d.cycle.2.1 t).1 (d.posX t)
  change _ = _ + d.yI t * _
  rw [d.XI_eq t]
  ring

theorem hq {b m u : ℝ} (d : Raw b m u) (t : ℝ) :
    HasDerivAt d.q (d.U t - p b - d.q t - d.q t ^ 2) t := by
  apply HasDerivAt.sub_const
  apply ratio_hasDerivAt (d.hn t) (d.hw t) (d.posw t)
  have he : d.n t / d.w t = d.q t + b := by rw [q, sub_add_cancel]
  rw [he, d.n_eq t, d.r_eq t]
  unfold p
  ring

theorem hU {b m u : ℝ} (d : Raw b m u) (t : ℝ) :
    HasDerivAt d.U (p b * d.X t - (1 + d.q t)*d.U t) t := by
  apply ratio_hasDerivAt (d.hr t) (d.hw t) (d.posw t)
  change _ = _ + d.U t * _
  rw [d.n_eq t, d.r_eq t]
  ring

theorem hqI {b m u : ℝ} (d : Raw b m u) (t : ℝ) : HasDerivAt d.qI
    (d.UI t - (1 + 2*d.q t)*d.qI t + d.rate t * (d.U t - p b - d.q t - d.q t^2)) t := by
  apply ratio_hasDerivAt ((d.hnI t).sub (((d.hq t).add_const b).mul (d.hwI t)))
    (d.hw t) (d.posw t)
  change _ = _ + d.qI t * _
  simp only [d.n_eq t, d.r_eq t, d.nI_eq t, d.rI_eq t, p]
  ring

theorem hUI {b m u : ℝ} (d : Raw b m u) (t : ℝ) : HasDerivAt d.UI
    (p b*d.X t*d.yI t - (1 + d.q t)*d.UI t - d.U t*d.qI t +
      d.rate t * (p b*d.X t - (1 + d.q t)*d.U t)) t := by
  apply ratio_hasDerivAt ((d.hrI t).sub ((d.hU t).mul (d.hwI t)))
    (d.hw t) (d.posw t)
  change _ = _ + d.UI t * _
  rw [d.XI_eq t,d.n_eq t,d.r_eq t,d.nI_eq t,d.rI_eq t]
  ring

theorem perq {b m u : ℝ} (d : Raw b m u) : Periodic d.q d.T := by
  intro t
  simp only [q, d.perw t, d.pern t]

theorem perU {b m u : ℝ} (d : Raw b m u) : Periodic d.U d.T := by
  intro t
  simp only [U, d.perw t, d.perr t]

theorem perqI {b m u : ℝ} (d : Raw b m u) : Periodic d.qI d.T := by
  intro t
  rw [qI, d.perq t, d.jumpn t, d.jumpw t, d.perw t, d.n_eq t, qI]
  ring

theorem perUI {b m u : ℝ} (d : Raw b m u) : Periodic d.UI d.T := by
  intro t
  rw [UI, d.perU t, d.jumpr t, d.jumpw t, d.perw t, d.r_eq t, UI]
  ring

def data {b m u : ℝ} (d : Raw b m u) : Data b m u where
  T := d.T
  X := d.X
  v := d.v
  a := d.a
  w := d.w
  q := d.q
  U := d.U
  yI := d.yI
  vI := d.vI
  aI := d.aI
  qI := d.qI
  UI := d.UI
  wI := d.wI
  rate := d.rate
  hb := d.hb
  hb' := d.hb'
  posT := d.posT
  cycle := d.cycle
  perX := d.perX
  perv := d.perv
  pera := d.pera
  perw := d.perw
  perq := d.perq
  perU := d.perU
  peryI := by intro t; simp only [yI,d.perXI t,d.perX t]
  pervI := d.pervI
  peraI := d.peraI
  perqI := d.perqI
  perUI := d.perUI
  posw := d.posw
  hw := by
    intro t
    apply (d.hw t).congr_deriv
    rw [d.n_eq t]
    ring
  hq := d.hq
  hU := d.hU
  ce := d.ce
  hyI := d.hyI
  hvI := d.hvI
  haI := by
    intro t
    apply (d.haI t).congr_deriv
    rw [d.XI_eq t]
    ring
  hqI := d.hqI
  hUI := d.hUI
  hwI := by
    intro t
    apply (d.hwI t).congr_deriv
    rw [d.n_eq t,d.nI_eq t]
    ring
  jump := by simpa only [zero_add] using d.jumpw 0
  trough := by
    obtain ⟨s,hv,ha,hX⟩ := d.trough
    exact ⟨s,hv,ha,div_neg_of_neg_of_pos hX (d.posX s)⟩

#print axioms data

end Raw

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Physical
