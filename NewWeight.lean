import Chord
import SecondWeight

/-!
Pointwise sign and chord inequality for the moving shift in T.
The shift is fixed at the negative of the reference minimum.
-/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.NewWeight
open Chord

theorem shifted_bracket {c L m s w B D x : ℝ}
    (hc : 1/2 ≤ c) (hl : 0 < L) (hs : s = c + L) (hm : m ≤ 7*c)
    (hw : w < L*(m+1/8-L)) (hb : 0 ≤ B) (hd : 0 < D) (hg : w*B < 4*D)
    (hx : 0 < x) (hx' : x ≤ 1/2) :
    0 < D + (s - 3*x*w/(s+x))*B/2 := by
  have hs0 : 0 < s := by linarith only [hs,hc,hl]
  by_cases h : w ≤ 0
  · have h1 : 3*x*w/(s+x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) (by positivity)
    linarith only [hd,mul_nonneg (sub_nonneg.mpr (h1.trans hs0.le)) hb]
  have h1 : 3*x*w/(s+x) ≤ 3*w/(2*s+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hx' (mul_pos hs0 (lt_of_not_ge h)).le]
  linarith only [SecondWeight.high_bracket hc hl hs hm hw hb hd hg,
    mul_le_mul_of_nonneg_right h1 hb]

private def N (p d x r : ℝ) : ℝ :=
  let h := p-x*(1-x)
  p*d+((x+2)*(p*d+h*x)-x^3)*r+(p*d+h*x-x^2)*r^2

private theorem positive_N {p d x r : ℝ} (hx : 0 < x) (hx' : x < 1/2)
    (hp : x*(1-x) ≤ p) (hd : 1/2 ≤ d) (hr : 0 < r) (hu : r < d+9/8-x) :
    0 < N p d x r := by
  have ht : 0 < 1-x := by linarith only [hx']
  have hpx : 0 < p := (mul_pos hx ht).trans_le hp
  have h0 : x*(1-x)/2 ≤ p*d := by
    linarith only [hp,mul_le_mul_of_nonneg_left hd hpx.le]
  have h1 : x/4 ≤ p*d := by
    linarith only [h0,mul_lt_mul_of_pos_left hx' hx]
  have h2 : x*(1-x)/2 ≤ p*d+(p-x*(1-x))*x :=
    h0.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp) hx.le))
  have ha : 3*x/8 ≤ (x+2)*(p*d+(p-x*(1-x))*x)-x^3 := by
    have h : 0 < x*(1/2-x)*(3*x/2+5/4) := by
      have hx'' := sub_pos.mpr hx'
      positivity
    linarith only [h,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ x+2)]
  unfold N
  dsimp only
  by_cases hr' : r < 2
  · have hb : -x/4 ≤ p*d+(p-x*(1-x))*x-x^2 := by
      linarith only [h2,mul_lt_mul_of_pos_right hx' hx]
    have h : 0 < x*(2-r)*(1+2*r)/8 := by
      have h3 := sub_pos.mpr hr'
      positivity
    linarith only [h,h1,mul_le_mul_of_nonneg_right ha hr.le,
      mul_le_mul_of_nonneg_right hb (sq_nonneg r)]
  have hd' : 7/8+x < d := by linarith only [hu,le_of_not_gt hr']
  have h3 : x < (7/8+x)*(1-x) := by
    linarith only [hx',mul_lt_mul_of_pos_left hx' hx]
  have hb : 0 < p*d+(p-x*(1-x))*x-x^2 := by
    linarith only [mul_lt_mul_of_pos_left h3 hx, mul_lt_mul_of_pos_left hd' hpx,
      mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 7/8+x),
      mul_nonneg (sub_nonneg.mpr hp) hx.le]
  linarith only [h1,hx,mul_le_mul_of_nonneg_right ha hr.le,
    mul_nonneg hb.le (sq_nonneg r),mul_pos hx hr]

private theorem left_slope {x p d : ℝ}
    (hx : 0 < x) (hx' : x < 1/2) (hp : x*(1-x) ≤ p) (hp' : p ≤ 1/4)
    (hd : 1/2 ≤ d) :
    0 < (1-2*x)*(p*(d+1)-P p (-x))-x*P' p (-x) := by
  have ht : 0 < 1-x := by linarith only [hx']
  have hpx : 0 < p := (mul_pos hx ht).trans_le hp
  have h0 : x*(1-x)/2 ≤ p*d := by
    linarith only [hp,mul_le_mul_of_nonneg_left hd hpx.le]
  have h1 : x*(1-2*x) < 1-x := by linarith only [hx',sq_nonneg x]
  have h2 : 0 < 1-2*x := by linarith only [hx']
  unfold P P'
  linarith only [mul_le_mul_of_nonneg_right h0 h2.le,
    mul_le_mul_of_nonneg_right hp' (sq_nonneg x), mul_lt_mul_of_pos_right h1 (mul_pos hx h2)]

/-- t times an affine function of t minus j/t and the shifted cubic. -/
private def poly (a c j k x t : ℝ) : ℝ :=
  a*t^2 + c*t - j - k*t^3*(t-3*x)

private theorem between {a c j k x z t : ℝ} (hj : 0 < j) (hk : 0 < k)
    (hx : x < 1/2) (ht : 1 < t) (hz : t < z)
    (hl : 0 < poly a c j k x 1) (hr : poly a c j k x z = 0) :
    0 < poly a c j k x t := by
  have tz : 1 < z := ht.trans hz
  have pt : 0 < t := zero_lt_one.trans ht
  have pz : 0 < z := pt.trans hz
  have t1 := sub_pos.mpr ht
  have z1 := sub_pos.mpr tz
  have zt := sub_pos.mpr hz
  have hs : 0 < t+z+1-3*x := by linarith only [ht,hx,hz]
  have ident : z*(z-1)*poly a c j k x t =
      z*t*(z-t)*poly a c j k x 1+t*(t-1)*poly a c j k x z+
      (t-1)*(z-t)*(z-1)*(j+z*t*k*(t+z+1-3*x)) := by
    unfold poly
    ring
  apply pos_of_mul_pos_right _ (mul_pos pz z1).le
  rw [ident,hr,mul_zero,add_zero]
  positivity

/-- The signed chord deficit. -/
def deficit (p m x k K q : ℝ) : ℝ :=
  K*q - (1/(1+q+x)^2+k)*(P p q-p*m)

private def aux (p m x k K t : ℝ) : ℝ :=
  poly (K-1-k*(p-x+3*x^2)) (3*x-(p*m-P p (-x)))
    (p*(m+x)+x^2*(1+x)) k x t

private theorem endpoint {p m x r k K : ℝ} (hx : 0 < x)
    (hK : K*x = (1+k)*(p*m-P p (-x)))
    (hk : N p (m-1) x r = k*(intercept p (-x) r-p*m)*(1+x+r)^2) :
    aux p m x k K (1+x+r) = 0 := by
  have hv : x * aux p m x k K (1+x+r) = 0 := by
    unfold aux poly
    unfold P at hK ⊢
    unfold N intercept at hk
    dsimp only at hk
    linear_combination (1+x+r)^2 * hK + hk
  exact (mul_eq_zero.mp hv).resolve_left hx.ne'

private theorem deficit_eq {p m x k K q : ℝ} (ht : 0 < 1+q+x)
    (hK : K*x = (1+k)*(p*m-P p (-x))) :
    (1+q+x)^2 * deficit p m x k K q = (q+x)*aux p m x k K (1+q+x) := by
  unfold deficit aux poly
  unfold P at hK ⊢
  field_simp
  linear_combination -(1+q+x)^2*hK

private theorem left_aux {p m x k K : ℝ} (hx : 0 < x) (hx' : x < 1/2)
    (hp : x*(1-x) ≤ p) (hp' : p ≤ 1/4) (hm : 3/2 ≤ m)
    (hK : K*x = (1+k)*(p*m-P p (-x))) (hk : 0 < k) (hb : 0 < p*m-P p (-x)) :
    0 < aux p m x k K 1 := by
  have h := left_slope hx hx' hp hp' (show 1/2 ≤ m-1 by linarith only [hm])
  rw [sub_add_cancel] at h
  have hpos := mul_pos (by positivity : 0 < 1+k) h
  have hl := mul_pos (mul_pos hk hx) hb
  apply pos_of_mul_pos_right _ hx.le
  unfold aux poly
  unfold P' at hpos
  unfold P at hK hpos hl ⊢
  linarith only [hK,hpos,hl]

/-- A positive chord through the origin, lying strictly above
the shifted weighted cubic plus a positive multiple of the cubic.
The only upper bound is on the location r of the right turn. -/
theorem shifted_chord {p m b x r : ℝ} (hx : 0 < x) (hxb : x < b)
    (hb : b ≤ 1/2) (hp : p = b*(1-b)) (hm : 3/2 ≤ m)
    (hr : 0 < r) (hu : r < m+1/8-b) (hd : 0 < intercept p (-x) r - p*m) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ deficit p m x k K (-x) = 0 ∧ deficit p m x k K r = 0 ∧
      ∀ q, -x < q → q < r → 0 < deficit p m x k K q := by
  have hx' := hxb.trans_le hb
  have hpx : x*(1-x) ≤ p := by
    rw [hp]
    linarith only [mul_pos (sub_pos.mpr hxb) (show 0 < 1-b-x by linarith only [hx',hb])]
  have hp' : p ≤ 1/4 := by rw [hp]; linarith only [sq_nonneg (b-1/2)]
  have hp0 := (mul_pos hx (show 0 < 1-x by linarith only [hx'])).trans_le hpx
  have hn := positive_N hx hx' hpx (show 1/2 ≤ m-1 by linarith only [hm]) hr
    (by linarith only [hu,hxb])
  have hm0 : 0 < m := by linarith only [hm]
  have hB : 0 < p*m - P p (-x) := by
    have hd' : 0 < m-1 := by linarith only [hm]
    unfold P
    linarith only [mul_pos hp0 hd',mul_pos hx hp0,mul_nonneg hx.le (sq_nonneg (1-x))]
  let k := N p (m-1) x r / ((intercept p (-x) r - p*m)*(1+x+r)^2)
  let K := (1+k)*(p*m-P p (-x))/x
  have hz : 0 < 1+x+r := by positivity
  have hden := mul_pos hd (sq_pos_of_pos hz)
  have hk : 0 < k := div_pos hn hden
  have hK : 0 < K := div_pos (mul_pos (by positivity) hB) hx
  have hK' : K*x = (1+k)*(p*m-P p (-x)) := div_mul_cancel₀ _ hx.ne'
  have hk' : N p (m-1) x r = k*(intercept p (-x) r-p*m)*(1+x+r)^2 := by
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ hden.ne').symm
  have he := endpoint hx hK' hk'
  refine ⟨k,K,hk,hK,?_,?_,?_⟩
  · have ht : 0 < 1+-x+x := by linarith
    have hh := deficit_eq ht hK'
    rw [neg_add_cancel,zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sq_pos_of_pos ht).ne'
  · have ht : 0 < 1+r+x := by positivity
    have hh := deficit_eq ht hK'
    rw [show 1+r+x = 1+x+r by ring,he,mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sq_pos_of_pos hz).ne'
  intro q hl hu'
  have ht : 1 < 1+q+x := by linarith only [hl]
  have ht' := zero_lt_one.trans ht
  have hq : 0 < aux p m x k K (1+q+x) :=
    between (by positivity) hk hx' ht (by linarith only [hu'])
      (left_aux hx hx' hpx hp' hm hK' hk hB) he
  apply pos_of_mul_pos_right _ (sq_pos_of_pos ht').le
  rw [deficit_eq ht' hK']
  exact mul_pos (by linarith only [hl]) hq

#print axioms shifted_bracket
#print axioms shifted_chord
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.NewWeight
