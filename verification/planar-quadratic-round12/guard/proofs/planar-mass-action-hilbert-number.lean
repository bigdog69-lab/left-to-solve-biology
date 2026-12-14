import Statements.«planar-mass-action-hilbert-number»

/- Polynomial identities for the three-reaction calculation, over rationals.
This file covers the algebra after clearing denominators. It does not
formalize the orbit arguments, the Bernstein certificate or the analytic
uniqueness theorem. No imports are needed with Lean 4.35. -/
namespace ThreeReaction

theorem caseNine (x c d e : Rat) :
    let p := 1 + c
    let A := p*x-c
    let M := e*x-(d+e)
    let U := -M*A-2*x*A+p*x^2
    let V := d*x^2*A+M*x^2
    let δ := p*d+e
    let τ := 1-c-d
    let C := 2*c+d+p*e
    let B := c*(d+e)
    V = δ*x^2*(x-1) ∧
    p*U = -(1+e)*A^2+δ*A+c^2 ∧
    U = -τ*x^2-C*x*(x-1)+B*(x-1) := by
  dsimp
  constructor
  · grind
  constructor <;> grind

theorem caseTen (x c d e : Rat) :
    let p := 1 + c
    let A := p*x
    let M := -e*x
    let U := -M*A-2*x*A+p*(x^2+c)
    let V := (d*x^2+e-d)*A+M*(x^2+c)
    let τ := 1-c-e
    V = (p*d-e)*x*(x^2-1) ∧
    U = p*((e-1)*x^2+c) ∧
    (e-1)*x^2+c = -c*(x^2-1)-τ*x^2 := by
  dsimp
  constructor
  · grind
  constructor <;> grind

theorem compare (u v τ C B : Rat) :
    let N := fun t : Rat => -τ*(1-t)-C*t*(1-t)+B*t*(1-t)^2
    u*N v+v*N (-u) = (u+v)*(-τ+u*v*(C-2*B+B*(v-u))) := by
  dsimp
  grind

theorem exceptional (c d u v m : Rat)
    (hh : d*m = d*(1-c*u+c*v)+2*c*(1-d))
    (ht : d*u*v*m = 1-c-d) :
    let τ := 1-c-d
    let C := 2*c+d
    let B := c*d
    let y := c*u
    let D := 1-c-2*y*v
    let N := (1-c)*(1-y+c*v)+2*c^2
    d*(m*D-N) = 0 ∧
    τ+u^2*(C-2*B-2*B*u) = (u+v)*u*d*(m-y) ∧
    τ+v^2*(C-2*B+2*B*v) = (u+v)*v*d*(m+c*v) := by
  dsimp
  constructor
  · grind
  constructor <;> grind

end ThreeReaction

namespace SingleNest

theorem chart (a b d e p q m u t X Y : Rat) :
    let x := u + X - t*Y
    let P := a*x^2 + d*x*Y + e*Y^2 + p*x + q*Y - q - e
    let Q := m - m*Y + b*x*Y
    let K := (2*a-b)*t-d
    P + t*Q = (a*u^2+p*u-q-e+t*m) + (2*a*u+p)*X +
      (q-t*(p+m)-K*u)*Y + a*X^2 - K*X*Y + ((a-b)*t^2-d*t+e)*Y^2 ∧
    Q = m + (b*u-m)*Y + b*X*Y - b*t*Y^2 := by
  dsimp
  constructor <;> grind

theorem sq (x : Rat) : 0 ≤ x^2 := by
  rcases Rat.nonneg_total x with h | h
  · exact Rat.pow_nonneg h
  · have h' : 0 ≤ (-x)^2 := Rat.pow_nonneg h
    have he : (-x)^2 = x^2 := by grind
    exact he ▸ h'

theorem sos (a L v z m : Rat) :
    L*(2*(1+v)*(a*(1+v)+1+m-2*z)-L) =
      (2*a*L-L^2-1)*(1+v)^2 + 2*L*m*(1+v) +
      2*L*(z-1-v)^2 + ((L-1)*v-1)^2 + 2*L*(L*v-z^2) := by
  grind

theorem positive (a L v z m : Rat) (ha : 1 < a) (hm : 0 < m)
    (hd : 0 < 2*a*L-L^2-1) (hf : z^2 < L*v) :
    0 < L ∧ 0 < v ∧ 0 < 2*(1+v)*(a*(1+v)+1+m-2*z)-L := by
  have h2 : (0 : Rat) < 2 := by decide
  have ha2 : 0 < 2*a := Rat.mul_pos h2 (by grind)
  have hL : 0 < L := (Rat.mul_pos_iff_of_pos_left ha2).mp (by
    have := sq L
    grind)
  have hv : 0 < v := (Rat.mul_pos_iff_of_pos_left hL).mp (by
    have := sq z
    grind)
  refine ⟨hL, hv, (Rat.mul_pos_iff_of_pos_left hL).mp ?_⟩
  rw [sos]
  have hL2 := Rat.mul_pos h2 hL
  have hp : 0 < 1+v := by grind
  have h1 := Rat.mul_nonneg (Rat.le_of_lt hd) (sq (1+v))
  have h3 := Rat.mul_pos (Rat.mul_pos hL2 hm) hp
  have h4 := Rat.mul_nonneg (Rat.le_of_lt hL2) (sq (z-1-v))
  have h5 := sq ((L-1)*v-1)
  have h6 := Rat.mul_pos hL2 (show 0 < L*v-z^2 by grind)
  grind

end SingleNest

namespace SingleNest

theorem normalized (a L v z m : Rat) (ha : 1 < a) (hm : 0 < m) :
    let d := 2*a-1-L
    let e := a-L/2
    let p := 2*z-d-m-2
    let q := p+m-L*v
    d^2 < 4*(a-1)*e → (p+d+m)^2 < 4*(-q-2*e) →
    0 < L ∧ 0 < v ∧ 0 < a*v^2-p*v-q-e+m ∧
    (∀ X Y : Rat,
     let x := -v + L*X - Y
     let P := a*x^2 + d*x*Y + e*Y^2 + p*x + q*Y - q - e
     let Q := m - m*Y + x*Y
     P + Q = (a*v^2-p*v-q-e+m) + L*((p-2*a*v)*X + a*L*X^2 - L*X*Y + Y^2/2) ∧
     Q = m - (v+m)*Y + L*X*Y - Y^2) := by
  intro d e p q hd hf
  have hd' : 4*(a-1)*e - d^2 = 2*a*L-L^2-1 := by unfold e d; grind
  have hf' : 4*(-q-2*e) - (p+d+m)^2 = 4*(L*v-z^2) := by unfold q p e d; grind
  have hp := positive a L v z m ha hm (by grind) (by grind)
  have hA : 2*(a*v^2-p*v-q-e+m) = 2*(1+v)*(a*(1+v)+1+m-2*z)-L := by
    unfold q p e d
    grind
  refine ⟨hp.1, hp.2.1, ?_, ?_⟩
  · have := hp.2.2
    grind
  · intro X Y
    dsimp
    unfold q p e d
    constructor <;> grind

end SingleNest

theorem Bio.planar_mass_action_hilbert_number.proof : type_of% @Bio.planar_mass_action_hilbert_number.statement := by
  exact ⟨ThreeReaction.caseNine, ThreeReaction.caseTen, ThreeReaction.compare,
    ThreeReaction.exceptional, SingleNest.chart, SingleNest.normalized⟩
