/-- Algebraic component of a three-reaction uniqueness argument and the
coordinate construction for a single nest. No periodic orbit count is formalized here. -/
theorem Bio.planar_mass_action_hilbert_number.statement :
    (∀ (x c d e : Rat),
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
    U = -τ*x^2-C*x*(x-1)+B*(x-1)) ∧
    (∀ (x c d e : Rat),
    let p := 1 + c
    let A := p*x
    let M := -e*x
    let U := -M*A-2*x*A+p*(x^2+c)
    let V := (d*x^2+e-d)*A+M*(x^2+c)
    let τ := 1-c-e
    V = (p*d-e)*x*(x^2-1) ∧
    U = p*((e-1)*x^2+c) ∧
    (e-1)*x^2+c = -c*(x^2-1)-τ*x^2) ∧
    (∀ (u v τ C B : Rat),
    let N := fun t : Rat => -τ*(1-t)-C*t*(1-t)+B*t*(1-t)^2
    u*N v+v*N (-u) = (u+v)*(-τ+u*v*(C-2*B+B*(v-u)))) ∧
    (∀ (c d u v m : Rat)
    (hh : d*m = d*(1-c*u+c*v)+2*c*(1-d))
    (ht : d*u*v*m = 1-c-d),
    let τ := 1-c-d
    let C := 2*c+d
    let B := c*d
    let y := c*u
    let D := 1-c-2*y*v
    let N := (1-c)*(1-y+c*v)+2*c^2
    d*(m*D-N) = 0 ∧
    τ+u^2*(C-2*B-2*B*u) = (u+v)*u*d*(m-y) ∧
    τ+v^2*(C-2*B+2*B*v) = (u+v)*v*d*(m+c*v)) ∧
    (∀ (a b d e p q m u t X Y : Rat),
    let x := u + X - t*Y
    let P := a*x^2 + d*x*Y + e*Y^2 + p*x + q*Y - q - e
    let Q := m - m*Y + b*x*Y
    let K := (2*a-b)*t-d
    P + t*Q = (a*u^2+p*u-q-e+t*m) + (2*a*u+p)*X +
      (q-t*(p+m)-K*u)*Y + a*X^2 - K*X*Y + ((a-b)*t^2-d*t+e)*Y^2 ∧
    Q = m + (b*u-m)*Y + b*X*Y - b*t*Y^2) ∧
    (∀ (a L v z m : Rat) (ha : 1 < a) (hm : 0 < m),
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
     Q = m - (v+m)*Y + L*X*Y - Y^2)) := by
  sorry
