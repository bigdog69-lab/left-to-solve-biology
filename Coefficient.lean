import Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The pointwise coefficient in L9 on the still undecided region after J and P.
The inequality for the time derivative of the Perron slope is an input.
All other estimates on the root, the denominators and the quartic are proved here.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Coefficient

def denom (d k s : ℝ) := s^2 + d*s + k

def numer (d k s : ℝ) := 3*d*s^2 + (8*k+d^2)*s + 3*d*k

def psi (d k x : ℝ) := 1 / denom d k (1+x)

def theta (d k x : ℝ) := (d*(1+x)+2*k) / denom d k (1+x)^2

private theorem quartic {s : ℝ} (hs : 7/8 ≤ s) :
    3*(s-7/8)*(s^2/2 + 5*s/2 + 1/6) < 2*s^4 := by
  let z := s-7/8
  have hz : 0 ≤ z := sub_nonneg.mpr hs
  have e : 2*s^4 - 3*(s-7/8)*(s^2/2 + 5*s/2 + 1/6) =
      2*z^4 + 11/2*z*(z-1/2)^2 + (2*z-1)^2 + (z-1/4)^2/2 +
        z^2/16 + 3*z/128 + 289/2048 := by
    unfold z
    ring
  rw [← sub_pos, e]
  positivity

theorem root_bounds {b p m d : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8)
    (hp : p = b*(1-b)) (hm : m ≤ 3) (hd : 0 < d)
    (he : (1+d)*(d^2+d+p) = p*m) :
    d < 4/25 ∧ d^2+d+p < 3/10 := by
  have hp0 : 0 < p := by rw [hp]; exact mul_pos hb (by linarith only [hb'])
  have hp1 : p ≤ 7/64 := by
    have h := mul_nonneg (sub_nonneg.mpr hb') (by linarith only [hb'] : 0 ≤ 7/8-b)
    linarith only [h, hp]
  have hd1 : d < 4/25 := by
    by_contra! h
    have h2 : (4/25)^2 ≤ d^2 := by nlinarith only [h]
    have h3 := mul_le_mul (add_le_add_right h (1:ℝ))
      (add_le_add_left (add_le_add h2 h) p) (by positivity) (by positivity)
    linarith only [he, h3, hp1, mul_le_mul_of_nonneg_left hm hp0.le]
  have h2 : d^2 ≤ (4/25)^2 := by nlinarith only [hd, hd1]
  exact ⟨hd1, by linarith only [h2, hd1, hp1]⟩

private theorem coeff_aux {s d k v : ℝ} (hs : 7/8 ≤ s)
    (hd : 0 < d) (hd' : d < 4/25) (hk : 0 < k) (hk' : k < 3/10)
    (hv : v < 3*(s-7/8)) :
    v*numer d k s < s*(2*s+d)*denom d k s := by
  have hs0 : 0 < s := by linarith only [hs]
  have hn : 0 < numer d k s := by unfold numer; positivity
  have hn' : numer d k s ≤ s^2/2 + 5*s/2 + 1/6 := by
    have h1 : 3*d ≤ 1/2 := by linarith only [hd']
    have h2 : 8*k+d^2 ≤ 5/2 := by nlinarith only [hd, hd', hk']
    have h3 : 3*d*k ≤ 1/6 := by
      linarith only [mul_le_mul hd'.le hk'.le hk.le (by norm_num)]
    unfold numer
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg s),
      mul_le_mul_of_nonneg_right h2 hs0.le, h3]
  calc
    v*numer d k s < 3*(s-7/8)*numer d k s := mul_lt_mul_of_pos_right hv hn
    _ ≤ 3*(s-7/8)*(s^2/2 + 5*s/2 + 1/6) :=
        mul_le_mul_of_nonneg_left hn' (by linarith only [hs])
    _ < 2*s^4 := quartic hs
    _ ≤ s*(2*s+d)*denom d k s := by
      unfold denom
      rw [← sub_nonneg]
      ring_nf
      positivity

/-- With v the time derivative of q, the L9 coefficient
(1+q)(-ψ'(q)) + v Θ'(q) is strictly positive. -/
theorem coefficient {b p m d k q v : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8)
    (hp : p = b*(1-b)) (hm : m ≤ 3) (hd : 0 < d)
    (he : (1+d)*(d^2+d+p) = p*m) (hk : k = d^2+d+p)
    (hq : -b < q) (hv : v < (b+q)*(m-b-q)) :
    0 < (1+q)*((2*(1+q)+d)/denom d k (1+q)^2) -
        v*(numer d k (1+q)/denom d k (1+q)^3) := by
  obtain ⟨hd', hk'⟩ := root_bounds hb hb' hp hm hd he
  rw [← hk] at hk'
  have hp0 : 0 < p := by rw [hp]; exact mul_pos hb (by linarith only [hb'])
  have hk0 : 0 < k := by rw [hk]; positivity
  have hs : 7/8 ≤ 1+q := by linarith only [hb', hq]
  have hv' : v < 3*((1+q)-7/8) := by
    have h1 : 0 ≤ b+q := by linarith only [hq]
    have h2 : m-b-q ≤ 3 := by linarith only [hm, hq]
    linarith only [hv, mul_le_mul_of_nonneg_left h2 h1, hb']
  have hden : 0 < denom d k (1+q) := by
    have h : 0 < 1+q := by linarith only [hs]
    unfold denom
    positivity
  have h := coeff_aux hs hd hd' hk0 hk' hv'
  field_simp
  linarith only [h]


private theorem denom_deriv (d k q : ℝ) :
    HasDerivAt (fun x => denom d k (1+x)) (2*(1+q)+d) q := by
  have hs : HasDerivAt (fun x : ℝ => 1+x) 1 q := (hasDerivAt_id' q).const_add 1
  apply (((hs.pow 2).add (hs.const_mul d)).add_const k).congr_deriv
  norm_num

theorem psi_deriv {d k q : ℝ} (h : 0 < denom d k (1+q)) :
    HasDerivAt (psi d k) (-((2*(1+q)+d)/denom d k (1+q)^2)) q := by
  apply ((hasDerivAt_const q (1 : ℝ)).div (denom_deriv d k q) h.ne').congr_deriv
  ring

theorem theta_eq {d k q : ℝ} (h : 0 < denom d k (1+q)) :
    theta d k q = (1+q)*deriv (psi d k) q + 2*psi d k q := by
  rw [(psi_deriv h).deriv]
  unfold theta psi
  field_simp
  unfold denom
  ring

theorem theta_deriv {d k q : ℝ} (h : 0 < denom d k (1+q)) :
    HasDerivAt (theta d k) (-(numer d k (1+q)/denom d k (1+q)^3)) q := by
  have hs : HasDerivAt (fun x : ℝ => 1+x) 1 q := (hasDerivAt_id' q).const_add 1
  apply (((hs.const_mul d).add_const (2*k)).div ((denom_deriv d k q).pow 2)
    (pow_ne_zero 2 h.ne')).congr_deriv
  have e : numer d k (1+q) = 2*(d*(1+q)+2*k)*(2*(1+q)+d)-d*denom d k (1+q) := by
    unfold numer denom
    ring
  rw [e]
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem weight_positive {b p m d k q v : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8)
    (hp : p = b*(1-b)) (hm : m ≤ 3) (hd : 0 < d)
    (he : (1+d)*(d^2+d+p) = p*m) (hk : k = d^2+d+p)
    (hq : -b < q) (hv : v < (b+q)*(m-b-q)) :
    0 < -(1+q)*deriv (psi d k) q + v*deriv (theta d k) q := by
  have hden : 0 < denom d k (1+q) := by
    have hp0 : 0 < p := by rw [hp]; exact mul_pos hb (by linarith only [hb'])
    have hs : 0 < 1+q := by linarith only [hb', hq]
    unfold denom
    rw [hk]
    positivity
  rw [(psi_deriv hden).deriv, (theta_deriv hden).deriv, neg_mul_neg, mul_neg, ← sub_eq_add_neg]
  exact coefficient hb hb' hp hm hd he hk hq hv

#print axioms psi_deriv
#print axioms theta_eq
#print axioms theta_deriv
#print axioms weight_positive
#print axioms root_bounds
#print axioms coefficient

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Coefficient
