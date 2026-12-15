import HHFoldGeometry
import HHFoldSpectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-!
# Nondegenerate fold test for the three-gate return map

State order m,n,h with h in slot two. P maps the three initial gates and
the applied current to the three gate values at the next section crossing.
The h component of the unit eigenvector is fixed at one.
-/
noncomputable section
open Set Filter Topology

namespace HHFold

abbrev Gates := Fin 3 → ℝ
abbrev Point := Gates × ℝ
abbrev Matrix3 := Fin 3 → Gates
abbrev DP := Point →L[ℝ] Gates

def π (i : Fin 3) : Gates →L[ℝ] ℝ := ContinuousLinearMap.proj i
def gates := ContinuousLinearMap.fst ℝ Gates ℝ
def current := ContinuousLinearMap.snd ℝ Gates ℝ
def unit (j : Fin 3) : Gates := Pi.single j 1

def vec (a b c : ℝ) : Gates := fun i => if i = 0 then a else if i = 1 then b else c

def cross (u v : Gates) : Gates :=
  vec (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)
def dot (u : Gates) : Gates →L[ℝ] ℝ := u 0 • π 0 + u 1 • π 1 + u 2 • π 2

theorem dot_apply (u w : Gates) : dot u w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := rfl

theorem volume (u v w : Gates) :
    dot (cross u v) w =
    (u 1 * v 2 - u 2 * v 1) * w 0 + (u 2 * v 0 - u 0 * v 2) * w 1 +
    (u 0 * v 1 - u 1 * v 0) * w 2 := rfl

theorem perp1 (u v : Gates) : dot (cross u v) u = 0 := by rw [volume]; ring
theorem perp2 (u v : Gates) : dot (cross u v) v = 0 := by rw [volume]; ring
theorem cycle (u v w : Gates) : dot (cross u v) w = dot (cross v w) u := by
  rw [volume, volume]; ring

def mat (A : DP) : Matrix3 := fun i j => (A (unit j, 0)) i
def tr (M : Matrix3) := M 0 0 + M 1 1 + M 2 2
def minors (M : Matrix3) :=
  (M 0 0 * M 1 1 - M 0 1 * M 1 0) +
  (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
  (M 1 1 * M 2 2 - M 1 2 * M 2 1)
def det (M : Matrix3) :=
    (M 1 0 * M 2 1 - M 2 0 * M 1 1) * M 0 2 +
    (M 2 0 * M 0 1 - M 0 0 * M 2 1) * M 1 2 +
    (M 0 0 * M 1 1 - M 1 0 * M 0 1) * M 2 2

def col (A : DP) (i : Fin 3) := A (unit i, 0) - unit i
def normal (A : DP) := cross (col A 0) (col A 1)
def parameter (A : DP) := A (0, 1)

theorem expand (A : DP) (x : Point) :
    A x - x.1 = x.1 0 • col A 0 + x.1 1 • col A 1 + x.1 2 • col A 2 +
      x.2 • parameter A := by
  have d : x.1 0 • unit 0 + x.1 1 • unit 1 + x.1 2 • unit 2 = x.1 := by
    ext i; fin_cases i <;> simp [unit]
  have h : x.1 0 • (unit 0, (0:ℝ)) + x.1 1 • (unit 1, (0:ℝ)) +
        x.1 2 • (unit 2, (0:ℝ)) + x.2 • ((0:Gates), (1:ℝ)) = x := by
    apply Prod.ext
    · simpa using d
    · simp
  apply_fun A at h
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul] at h
  unfold col parameter
  simp only [smul_sub]
  conv_lhs => rhs; rw [← d]
  rw [← h]
  abel

theorem eval_normal (A : DP) (x : Point) :
    dot (normal A) (A x - x.1) =
      x.1 2 * dot (normal A) (col A 2) + x.2 * dot (normal A) (parameter A) := by
  rw [expand]
  simp only [normal, map_add, map_smul, smul_eq_mul, perp1, perp2, mul_zero, zero_add]

theorem det1 (A : DP) :
    rp (tr (mat A)) (minors (mat A)) (det (mat A)) 1 =
      - dot (normal A) (col A 2) := by
  unfold normal
  rw [volume]
  simp only [rp,tr,minors,det,mat,col,Pi.sub_apply]
  simp [show ∀ i j, unit i j = if j = i then 1 else 0 by
    intro i j; simp [unit, Pi.single_apply]]
  ring

theorem central (A : DP) {v : Gates} (tangent : A (v,0) = v) (vh : v 2 = 1) :
    rp (tr (mat A)) (minors (mat A)) (det (mat A)) 1 = 0 ∧
    ∀ u : Point, dot (normal A) (A u - u.1) = dot (normal A) (parameter A) * u.2 := by
  have h := eval_normal A (v,0)
  simp [vh,tangent] at h
  constructor
  · rw [det1, ← h, neg_zero]
  · intro u
    rw [eval_normal, ← h, mul_zero, zero_add, mul_comm]

def border (A : DP) : Point →L[ℝ] Point :=
  (A - gates).prod ((π 2).comp gates)

theorem nonsingular (A : DP) {v : Gates} (tangent : A (v,0) = v) (vh : v 2 = 1)
    (transv : 0 < dot (normal A) (parameter A)) :
    ∃ B : Point ≃L[ℝ] Point, (B : Point →L[ℝ] Point) = border A := by
  have inj : (border A).toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    change (A u - u.1, u.1 2) = ((0:Gates), (0:ℝ)) at hu
    obtain ⟨hu1, hu2⟩ := Prod.mk.inj hu
    have lj := (central A tangent vh).2 u
    rw [hu1, map_zero] at lj
    have j0 := (mul_eq_zero.mp lj.symm).resolve_left transv.ne'
    rw [expand,hu2,j0,zero_smul,zero_smul,add_zero, add_zero] at hu1
    have eq0 := congrArg (dot (cross (col A 1) (parameter A))) hu1
    rw [map_zero, map_add, map_smul, map_smul, perp1, ← cycle, smul_eq_mul, smul_zero, add_zero] at eq0
    have eq1 := congrArg (dot (cross (parameter A) (col A 0))) hu1
    rw [map_zero, map_add, map_smul, map_smul, perp2, cycle, smul_zero, zero_add, smul_eq_mul] at eq1
    have h0 := (mul_eq_zero.mp eq0).resolve_right transv.ne'
    have h1 := (mul_eq_zero.mp eq1).resolve_right transv.ne'
    apply Prod.ext _ j0
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact hu2
  exact ⟨ContinuousLinearEquiv.ofBijective (border A) inj
    (LinearMap.ker_eq_bot_iff_range_eq_top.mp inj),rfl⟩

end HHFold
