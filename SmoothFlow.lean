import Transfer
import CompactWitness
import Quadratic

/-!
# Joint smooth dependence of the physical and signed-minor flows

Keep the gain as a coordinate with zero derivative and evolve the
physical state and the initial minor vector together. Both quadratic
terms are retained. The coefficient of a minor is the dynamically
evolving concentration of the same trajectory.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
open Function Set Filter Topology
open scoped ContDiff

namespace Coupled
open Shooting.Witness

def linear (b : ℝ) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (0,(0,x.2.1.2.2,b*(1-b)*(x.1-x.2.1.2.1-x.2.1.1)-x.2.1.2.2),
      (x.2.2.2.1-b*x.2.2.1,x.2.2.2.2-(1-b)*x.2.2.2.1,-x.2.2.2.2))
    map_add' := by
      intro x y
      ext <;> simp <;> ring
    map_smul' := by
      intro r x
      ext <;> simp <;> ring }

def bilinear (b : ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] E :=
  LinearMap.mk₂ ℝ
    (fun x y : E => ((0,(x.2.1.2.1*y.2.1.1,0,0),(0,0,b*(1-b)*x.2.1.1*y.2.2.1)) : E))
    (by intro x y z; ext <;> simp <;> ring)
    (by intro c x y; ext <;> simp <;> ring)
    (by intro x y z; ext <;> simp <;> ring)
    (by intro c x y; ext <;> simp <;> ring)

def quadratic (b : ℝ) : E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp (bilinear b))

theorem decompose (b : ℝ) (x : E) : dyn b x = dyn b 0 + linear b x + quadratic b x x := by
  change dyn b x = dyn b 0 +
    ((0,(0,x.2.1.2.2,b*(1-b)*(x.1-x.2.1.2.1-x.2.1.1)-x.2.1.2.2),
      (x.2.2.2.1-b*x.2.2.1,x.2.2.2.2-(1-b)*x.2.2.2.1,-x.2.2.2.2)) : E) +
    ((0,(x.2.1.2.1*x.2.1.1,0,0),(0,0,b*(1-b)*x.2.1.1*x.2.2.1)) : E)
  ext <;> simp [dyn,field,minor]
  ring

def allowed (b : ℝ) : Set E := {q | 1 < q.1 ∧ Positive q.1 b q.2.1}

theorem allowed_open (b : ℝ) : IsOpen (allowed b) := by
  have h₁ : IsOpen {q : E | 1 < q.1} := isOpen_lt continuous_const continuous_fst
  have h₂ : IsOpen {q : E | 0 < q.2.1.1} := isOpen_lt continuous_const (by fun_prop)
  have h₃ : IsOpen {q : E | 0 < q.1 - q.2.1.2.1} := isOpen_lt continuous_const (by fun_prop)
  have h₄ : IsOpen {q : E | 0 < q.1 - q.2.1.2.1 - q.2.1.2.2/b} :=
    isOpen_lt continuous_const (by fun_prop)
  exact h₁.inter (h₂.inter (h₃.inter h₄))

def evolution (b : ℝ) (q : E) (t : ℝ) : E :=
  (q.1,flow b q.1 q.2.1 t,transfer b q.1 q.2.1 t q.2.2)

theorem runs {b : ℝ} (hb : 0 < b) (hb' : b < 1) (q : E) (hq : q ∈ allowed b) :
    Shooting.Augmented.Runs (dyn b) (evolution b q) := by
  have hf := (flow_exists hq.1 hb hb' hq.2).1
  exact fun t ht => (hasDerivAt_const t q.1).prodMk
    ((hf t ht).prodMk (transfer_deriv hf q.2.2 ht))

theorem initial {b : ℝ} (hb : 0 < b) (hb' : b < 1) (q : E) (hq : q ∈ allowed b) :
    evolution b q 0 = q := by
  obtain ⟨hf,h₀⟩ := flow_exists hq.1 hb hb' hq.2
  exact Prod.ext rfl (Prod.ext h₀ (transfer_zero hf q.2.2))

abbrev Q := ℝ × State × ℝ

def admissible (b : ℝ) : Set Q := {q | 1 < q.1 ∧ Positive q.1 b q.2.1 ∧ 0 < q.2.2}

def insertVector (w : State) (q : Q) : E × ℝ := ((q.1,q.2.1,w),q.2.2)

theorem admissible_open (b : ℝ) : IsOpen (admissible b) := by
  let f := insertVector 0
  have hf : Continuous f := by unfold f insertVector; fun_prop
  have ho := ((allowed_open b).prod (isOpen_Ioi (a := (0:ℝ)))).preimage hf
  change IsOpen {q : Q | (1 < q.1 ∧ Positive q.1 b q.2.1) ∧ 0 < q.2.2} at ho
  simpa only [admissible,and_assoc] using ho

theorem fixed_vector {b : ℝ}
    (h : ContDiffOn ℝ ∞ (uncurry (evolution b)) (allowed b ×ˢ Ioi 0))
    (w : State) : ContDiffOn ℝ ∞
      (fun q : Q => (flow b q.1 q.2.1 q.2.2, transfer b q.1 q.2.1 q.2.2 w)) (admissible b) := by
  have hc : ContDiff ℝ ∞ (insertVector w) := by unfold insertVector; fun_prop
  exact (h.comp hc.contDiffOn (s := admissible b) (fun _ hq => ⟨⟨hq.1,hq.2.1⟩,hq.2.2⟩)).snd

theorem physical {b : ℝ}
    (h : ContDiffOn ℝ ∞ (uncurry (evolution b)) (allowed b ×ˢ Ioi 0)) :
    ContDiffOn ℝ ∞ (fun q : Q => flow b q.1 q.2.1 q.2.2) (admissible b) :=
  (fixed_vector h 0).fst

theorem matrix {b : ℝ}
    (h : ContDiffOn ℝ ∞ (uncurry (evolution b)) (allowed b ×ˢ Ioi 0)) :
    ContDiffOn ℝ ∞ (fun q : Q => transfer b q.1 q.2.1 q.2.2) (admissible b) :=
  contDiffOn_clm_apply.mpr (fun w => (fixed_vector h w).snd)

theorem regular {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    ContDiffOn ℝ ∞ (uncurry (evolution b)) (allowed b ×ˢ Ioi 0) :=
  Secant.smooth (linear b) (quadratic b) (decompose b) (allowed_open b)
    (runs hb hb') (initial hb hb')

end Coupled

theorem smooth_flow {m b t : ℝ} {p : State} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (hp : Positive m b p) (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun q : ℝ × State × ℝ => flow b q.1 q.2.1 q.2.2) (m,p,t) :=
  (Coupled.physical (Coupled.regular hb hb')).contDiffAt
    ((Coupled.admissible_open b).mem_nhds ⟨hm,hp,ht⟩)

theorem smooth_transition {m b t : ℝ} {p : State} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (hp : Positive m b p) (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun q : ℝ × State × ℝ => transfer b q.1 q.2.1 q.2.2) (m,p,t) :=
  (Coupled.matrix (Coupled.regular hb hb')).contDiffAt
    ((Coupled.admissible_open b).mem_nhds ⟨hm,hp,ht⟩)

theorem smooth_eigenpair {m b t : ℝ} {p : State} (hm : 1 < m) (hb : 0 < b) (hb' : b < 1)
    (hp : Positive m b p) (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun q : ℝ × State × ℝ => Perron.eig (transfer b q.1 q.2.1 q.2.2)) (m,p,t) :=
  (Perron.smooth (transfer_strong hm hb hb' hp ht)).fun_comp
    (f := fun q : ℝ × State × ℝ => transfer b q.1 q.2.1 q.2.2) (m,p,t)
    (smooth_transition hm hb hb' hp ht)

#print axioms smooth_flow
#print axioms smooth_transition
#print axioms smooth_eigenpair
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Basins
