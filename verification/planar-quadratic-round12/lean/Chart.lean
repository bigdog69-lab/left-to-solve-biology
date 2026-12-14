module

public import FourCycles.Shi

@[expose] public section

/-! # An inward affine chart for the modified Shi witness

The source uses coordinate order (y,x). The target uses (X,Y) with
Y = 1/25 - y and X = x - 1/10000 + 20Y. The small horizontal shift
makes the second normal component strictly positive even at the vertex.
-/

namespace Chemical
open FourCycles
noncomputable section

def chartK : ℝ := 1/25
def chartM : ℝ := 1/10000

/-- The exact coefficient list in the new coordinates with time reversed. -/
def chartField : FourCycles.Field :=
  let q₀ := chartM*(1+chartM-Shi.b*chartK) - Shi.ν*chartK*(chartK-1)
  let q₁ := 1+2*chartM-Shi.b*chartK
  let q₂ := -20*q₁ + Shi.b*chartM + Shi.ν*(2*chartK-1)
  let q₃ := 400-20*Shi.b-Shi.ν
  let p₀ := chartK*(chartK-1)+(Shi.ν+Shi.a*chartK)*chartM-10*chartM^2
  let p₁ := Shi.ν+Shi.a*chartK-20*chartM
  ⟨⟨30, Shi.a-400+20*(Shi.b-40), 3999-20*Shi.a+20*q₃,
      -p₁+20*q₁, 20*p₁+2*chartK-1+Shi.a*chartM+20*q₂, -p₀+20*q₀⟩,
   ⟨1, Shi.b-40, q₃, q₁, q₂, q₀⟩⟩

def chartMap : Plane ≃ₜ Plane where
  toFun z := (20*chartK-chartM + (-20)*z.1 + 1*z.2, chartK + (-1)*z.1)
  invFun z := (chartK-z.2, chartM+z.1-20*z.2)
  left_inv z := by apply Prod.ext <;> dsimp only <;> ring
  right_inv z := by apply Prod.ext <;> dsimp only <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem chartDerivative (z v : Plane) :
    fderiv ℝ chartMap z v = ((-20)*v.1 + 1*v.2, (-1)*v.1) := by
  have f := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have g := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have d := (((f.const_mul (-20)).const_add (20*chartK-chartM)).add (g.const_mul 1)).prodMk
    ((f.const_mul (-1)).const_add chartK)
  change fderiv ℝ (fun a : Plane => (20*chartK-chartM + (-20)*a.1 + 1*a.2, chartK + (-1)*a.1)) z v = _
  exact congrArg (fun l : Plane →L[ℝ] Plane => l v) d.fderiv

set_option maxHeartbeats 2000000 in
/-- Exact transport of the modified Shi field, including time orientation. -/
def chartConj : Conjugacy Shi.field chartField where
  map := chartMap
  scale := -1
  nz := by norm_num
  df := by
    change Differentiable ℝ (fun z : Plane => (20*chartK-chartM + (-20)*z.1 + 1*z.2, chartK + (-1)*z.1))
    fun_prop
  db := by
    change Differentiable ℝ (fun z : Plane => (chartK-z.2, chartM+z.1-20*z.2))
    fun_prop
  velocity z := by
    rw [chartDerivative, neg_one_smul, Shi.eval]
    change chartField.eval (20*chartK-chartM + (-20)*z.1 + 1*z.2, chartK + (-1)*z.1) = _
    apply Prod.ext <;> dsimp [chartField, FourCycles.Field.eval, Poly.eval, Shi.X, Shi.Y] <;> ring

theorem chartZero : 0 < (chartConj.map 0).1 ∧ 0 < (chartConj.map 0).2 := by
  change 0 < 20*chartK-chartM + (-20)*0 + 1*0 ∧ 0 < chartK + (-1)*0
  norm_num [chartK,chartM]

set_option maxHeartbeats 2000000 in
theorem chartStrict :
    0 < chartField.X.yy ∧ 0 < chartField.X.y ∧ 0 < chartField.X.c ∧
    0 < chartField.Y.xx ∧ 0 < chartField.Y.x ∧ 0 < chartField.Y.c := by
  norm_num [chartField, chartK, chartM, Shi.a, Shi.b, Shi.ν, Shi.δ, Shi.ε]

theorem chartKinetic :
    0 ≤ chartField.X.yy ∧ 0 ≤ chartField.X.y ∧ 0 < chartField.X.c ∧
    0 ≤ chartField.Y.xx ∧ 0 ≤ chartField.Y.x ∧ 0 < chartField.Y.c := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := chartStrict
  exact ⟨h₁.le,h₂.le,h₃,h₄.le,h₅.le,h₆⟩

end
end Chemical
