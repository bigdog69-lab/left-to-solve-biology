import TraceCross
import FourCycles.WeakReverse
import FourCycles.RegularBand
import FourCycles.CycleIsolation

/-!
# Cubic term of the actual one-turn return

Use Gerko's signed section flow to pass from the polynomial identity
to a nonzero negative cubic coefficient for the physical displacement.
-/
namespace Chemical.Trace.Params
open FourCycles FourCycles.Confinement Set Filter
open scoped Topology
noncomputable section
variable (p : Chemical.Trace.Params) (R : ℝ)

theorem centered (hδ : 0 < p.δ) : ZeroTrace (p.family R 1) 0 := by
  constructor <;> simp [hδ]

def radial (s : ℝ) (z : Plane) := p.H2 z + s*p.H3 z + s^2*p.H4 z
def rate (w : ℝ × Plane) := -3*p.N*(p.Q w.2)^2 + w.1*p.fifth w.2
def chord (w : ℝ × ℝ) :=
  12*p.δ^2*(w.2+1) + w.1*p.c30*(w.2^2+w.2+1) +
    w.1^2*p.c40*(w.2^3+w.2^2+w.2+1)

theorem radial_deriv (s : ℝ) {t : ℝ} {z : ℝ → Plane}
    (hd : HasDerivAt z ((zoom (p.family R 1) 0 s).eval (z t)) t) :
    HasDerivAt (fun u => p.radial s (z u)) (s^2 * p.rate (s,z t)) t := by
  by_cases hs : s = 0
  · subst s
    have de : (zoom (p.family R 1) 0 0).eval (z t) = ((z t).2,-p.δ*(z t).1) := by
      simp [zoom,dilatePoly,family,Field.eval,Poly.eval,Poly.dx,Poly.dy]
    rw [de] at hd
    have dx : HasDerivAt (fun u => (z u).1) (z t).2 t := by
      simpa using hd.hasFDerivAt.fst.hasDerivAt
    have dy : HasDerivAt (fun u => (z u).2) (-p.δ*(z t).1) t := by
      simpa using hd.hasFDerivAt.snd.hasDerivAt
    simp [radial,H2,Q]
    convert (((dx.fun_pow 2).const_mul p.δ).fun_add (dy.fun_pow 2)).const_mul (12*p.δ) using 1
    ring
  have he : HasDerivAt (fun u => s • z u) (p.field (s • z t)) t := by
    simpa only [zero_add,family_center] using zoom_ode (p.family_origin R 1) hd
  have dx : HasDerivAt (fun u => (s • z u).1) (p.field (s • z t)).1 t := by
    simpa using he.hasFDerivAt.fst.hasDerivAt
  have dy : HasDerivAt (fun u => (s • z u).2) (p.field (s • z t)).2 t := by
    simpa using he.hasFDerivAt.snd.hasDerivAt
  have dh : HasDerivAt (fun u => p.H (s • z u)) (p.drift (s • z t)) t :=
    p.drift_deriv dx dy
  have heq : (fun u => p.H (s • z u)) = (fun u => s^2 * p.radial s (z u)) :=
    funext fun u => (p.rescale s (z u)).1
  rw [heq,(p.rescale s (z t)).2] at dh
  convert dh.div_const (s^2) using 1
  · funext u
    exact (mul_div_cancel_left₀ _ (pow_ne_zero _ hs)).symm
  · dsimp [rate]
    field_simp

theorem ellipse (hδ : 0 < p.δ) (t : ℝ) :
    p.Q (spin (p.family R 1) 0 (1,0) t) = p.δ := by
  let F := p.family R 1
  have hz := p.centered R hδ
  have hs : freq F 0 ^ 2 = p.δ := by simpa [F] using hz.wsq
  have he : Retention.jac F 0 (1,0) = (0,-p.δ) := by
    simp [F,Retention.jac,family,Poly.dx,Poly.dy]
  change p.Q (spin F 0 (1,0) t) = _
  have hw : freq F 0 ≠ 0 := hz.wpos.ne'
  rw [spin,he]
  simp only [Q,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_zero,mul_one,add_zero,zero_add]
  rw [← hs]
  field_simp
  linear_combination Real.sin_sq_add_cos_sq (freq F 0*t)

def order (hδ : 0 < p.δ) (hN : 0 < p.N) : LyapOrder (p.family R 1) 0 2 where
  E := p.radial
  C := p.rate
  K := p.chord
  c := -3*p.N*p.δ^2
  nz := ne_of_lt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hN) (sq_pos_of_pos hδ))
  pos := by simp [chord]; positivity
  contC := by unfold rate Q fifth H4x H4y U V; fun_prop
  contK := by unfold chord; fun_prop
  rate := fun s {_ _} hd => p.radial_deriv R s hd
  ends := by intro s x; simp [radial,H2,Q,H3,H4,chord]; ring
  ref := by intro t; simp [rate,p.ellipse R hδ]

theorem cubic (hδ : 0 < p.δ) (hN : 0 < p.N) :
    ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧
      g 0 = -turnTime (p.family R 1) 0*p.N/8 ∧ g 0 < 0 ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), rayReturn (p.family R 1) 0 r - r = r^3 * g r := by
  obtain ⟨g,hg,he,hd⟩ := (p.order R hδ hN).displacement (p.centered R hδ) (p.family_origin R 1)
  have hc : g 0 = -turnTime (p.family R 1) 0*p.N/8 := by
    rw [he]
    simp [order,chord]
    field_simp
    ring
  refine ⟨g,hg,hc,?_,hd⟩
  rw [hc]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (p.centered R hδ).Tpos) hN) (by norm_num)

end
end Chemical.Trace.Params
