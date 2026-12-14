import Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp

/-!
# Explicit Poincaré–Lyapunov polynomial for the two trace crossings

We use coordinates u=x−1, v=(1−c)u−k(y−1) where k=1 for (9)
and k=1+c for (10). At zero trace the exact equations have the form
  u' = v + a u² + b u v
  v' = δ(−u − r u² + w u v).
The polynomial below has Lie derivative −3N(δu²+v²)² plus a homogeneous quintic.
No return map or small-parameter approximation enters this computation.
-/
namespace Chemical.Trace
open QuadraticODE Set
noncomputable section

structure Params where
  δ : ℝ
  a : ℝ
  b : ℝ
  r : ℝ
  w : ℝ

namespace Params
variable (p : Params)

def U (z : Point) := p.a*z.1^2 + p.b*z.1*z.2
def V (z : Point) := p.δ * (-p.r*z.1^2 + p.w*z.1*z.2)
def field (z : Point) : Point := (z.2 + p.U z, -p.δ*z.1 + p.V z)
def N := p.a*p.b + 2*p.a*p.r + p.r*p.w*p.δ
def Q (z : Point) := p.δ*z.1^2 + z.2^2

def c30 := 8*p.δ^2*(p.r-p.b)
def c21 := 24*p.δ*p.a
def c03 := 8*(2*p.a+p.w*p.δ)
def c40 := -6*p.δ*(2*p.a^2+3*p.a*p.w*p.δ-p.b^2*p.δ+p.b*p.r*p.δ+p.w^2*p.δ^2)
def c31 := 3*p.δ*(-7*p.a*p.b+2*p.a*p.r+p.r*p.w*p.δ)
def c22 := -12*p.δ*p.w*(2*p.a+p.w*p.δ)
def c13 := -3*p.N

def H2 (z : Point) := 12*p.δ*p.Q z
def H3 (z : Point) := p.c30*z.1^3 + p.c21*z.1^2*z.2 + p.c03*z.2^3
def H4 (z : Point) := p.c40*z.1^4 + p.c31*z.1^3*z.2 + p.c22*z.1^2*z.2^2 + p.c13*z.1*z.2^3
def H (z : Point) := p.H2 z + p.H3 z + p.H4 z

def H4x (z : Point) :=
  4*p.c40*z.1^3 + 3*p.c31*z.1^2*z.2 + 2*p.c22*z.1*z.2^2 + p.c13*z.2^3
def H4y (z : Point) :=
  p.c31*z.1^3 + 2*p.c22*z.1^2*z.2 + 3*p.c13*z.1*z.2^2
def Hx (z : Point) := 24*p.δ^2*z.1 + 3*p.c30*z.1^2 + 2*p.c21*z.1*z.2 + p.H4x z
def Hy (z : Point) := 24*p.δ*z.2 + p.c21*z.1^2 + 3*p.c03*z.2^2 + p.H4y z
def fifth (z : Point) := p.H4x z * p.U z + p.H4y z * p.V z
def drift (z : Point) := -3*p.N*(p.Q z)^2 + p.fifth z

set_option maxHeartbeats 1200000 in
theorem identity (z : Point) :
    p.Hx z * (p.field z).1 + p.Hy z * (p.field z).2 =
      -3*p.N*(p.Q z)^2 + p.fifth z := by
  simp only [Hx,Hy,H4x,H4y,field,Q,fifth,U,V,c30,c21,c03,c40,c31,c22,c13,N]
  ring

set_option maxHeartbeats 650000 in
theorem deriv {x y : ℝ → ℝ} {t : ℝ} {u v : ℝ}
    (dx : HasDerivAt x u t) (dy : HasDerivAt y v t) :
    HasDerivAt (fun s => p.H (x s,y s)) (p.Hx (x t,y t)*u + p.Hy (x t,y t)*v) t := by
  have d₂ := (((dx.fun_pow 2).const_mul p.δ).fun_add (dy.fun_pow 2)).const_mul (12*p.δ)
  have d₃ := (((dx.fun_pow 3).const_mul p.c30).fun_add
    (((dx.fun_pow 2).const_mul p.c21).fun_mul dy)).fun_add ((dy.fun_pow 3).const_mul p.c03)
  have d₄ := ((((dx.fun_pow 4).const_mul p.c40).fun_add
    (((dx.fun_pow 3).const_mul p.c31).fun_mul dy)).fun_add
    (((dx.fun_pow 2).const_mul p.c22).fun_mul (dy.fun_pow 2))).fun_add
    ((dx.const_mul p.c13).fun_mul (dy.fun_pow 3))
  convert (d₂.fun_add d₃).fun_add d₄ using 1
  · rfl
  · simp only [Hx,Hy,H4x,H4y]
    ring

theorem drift_deriv {x y : ℝ → ℝ} {t : ℝ}
    (dx : HasDerivAt x (p.field (x t,y t)).1 t)
    (dy : HasDerivAt y (p.field (x t,y t)).2 t) :
    HasDerivAt (fun s => p.H (x s,y s)) (p.drift (x t,y t)) t := by
  rw [drift, ← p.identity]
  exact p.deriv dx dy

theorem rescale (t : ℝ) (z : Point) :
    p.H (t • z) = t^2 * (p.H2 z + t*p.H3 z + t^2*p.H4 z) ∧
    p.drift (t • z) = t^4 * (-3*p.N*(p.Q z)^2 + t*p.fifth z) := by
  simp only [H,H2,Q,H3,H4,drift,fifth,H4x,H4y,U,V,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor <;> ring


theorem positive_Q (hδ : 0 < p.δ) {z : Point} (hz : z ≠ 0) : 0 < p.Q z := by
  unfold Q
  by_cases hx : z.1 = 0
  · have hy : z.2 ≠ 0 := fun h => hz (Prod.ext hx h)
    exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero hy)
  exact add_pos_of_pos_of_nonneg (mul_pos hδ (sq_pos_of_ne_zero hx)) (sq_nonneg _)

/-- A uniform punctured neighbourhood of strict decrease. -/
theorem local_sign (hδ : 0 < p.δ) (hN : 0 < p.N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : Point, 0 < ‖z‖ → ‖z‖ < ε → 0 < p.H z ∧ p.drift z < 0 := by
  let h := fun u : ℝ × Point => p.H2 u.2 + u.1*p.H3 u.2 + u.1^2*p.H4 u.2
  let d := fun u : ℝ × Point => -3*p.N*(p.Q u.2)^2 + u.1*p.fifth u.2
  have hc : Continuous h := by unfold h H2 H3 H4 Q; fun_prop
  have dc : Continuous d := by unfold d Q fifth H4x H4y U V; fun_prop
  have op : IsOpen ({u | 0 < h u} ∩ {u | d u < 0}) :=
    (isOpen_lt continuous_const hc).inter (isOpen_lt dc continuous_const)
  have sub : ({0} : Set ℝ) ×ˢ (Metric.sphere (0 : Point) 1) ⊆
      ({u | 0 < h u} ∩ {u | d u < 0}) := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    have hn : z ≠ 0 := by rintro rfl; simp at hz
    have hq := p.positive_Q hδ hn
    have hp := mul_pos (mul_pos (by norm_num : (0:ℝ) < 12) hδ) hq
    have hd : -3*p.N*(p.Q z)^2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hN) (sq_pos_of_pos hq)
    change t = 0 at ht
    subst t
    simpa [h,d,H2] using And.intro hp hd
  obtain ⟨u,v,hu,_,h0,hs,hv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere 0 1) op sub
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hu 0 (h0 rfl)
  refine ⟨ε,hε,?_⟩
  intro z hz he
  let z₀ := ‖z‖⁻¹ • z
  have hz₀ : ‖z₀‖ = 1 := by
    unfold z₀
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),inv_mul_cancel₀ hz.ne']
  have hsu : ‖z‖ ∈ u := hb (by simpa [Metric.mem_ball] using he)
  have hsv : z₀ ∈ v := hs (by simpa [Metric.mem_sphere] using hz₀)
  have h₁ : 0 < h (‖z‖,z₀) := (hv (mk_mem_prod hsu hsv)).1
  have h₂ : d (‖z‖,z₀) < 0 := (hv (mk_mem_prod hsu hsv)).2
  have h₃ := p.rescale ‖z‖ z₀
  have heq : ‖z‖ • z₀ = z := smul_inv_smul₀ hz.ne' z
  rw [heq] at h₃
  rw [h₃.1,h₃.2]
  exact ⟨mul_pos (sq_pos_of_pos hz) h₁, mul_neg_of_pos_of_neg (pow_pos hz 4) h₂⟩

end Params
end
end Chemical.Trace
