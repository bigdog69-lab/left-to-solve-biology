import Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A trough coordinate for Wilhelm–Heinrich cycles. These conditional results
use the rate bounds, the positive solutions and the oriented shooting
variation from the analytical argument. They do not establish those inputs
or assert uniqueness of the cycle.
-/

noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Trough

def K (p q r U N : ℝ) : ℝ := U + (1+q)*(1+r) + N - p

/-- Decompose B(H,u) in terms of the Wronskian and the second-order residual. -/
theorem split_form {p q r U N G v a f H H₁ C : ℝ} (x y z : ℝ)
    (hf : p*f = (U-p)*v - (1+q)*a)
    (hH : H = G*((1+r)*v+a)) (hH₁ : H₁ = -G*(N*v+p*f))
    (hC : C = p*G*(1+r)*(v+f) + G*(p-N)*a) :
    H*z + (H-H₁)*y + C*x =
      G*K p q r U N*(v*y-a*x) + H*(z-q*y+U*x) := by
  rw [hH, hH₁, hC]
  unfold K
  linear_combination G * ((1+r)*x + y) * hf

/-- The trough substitution in the scaled concomitant J. -/
theorem eval_trough {p m mz a G H k U Wh Rh Wu Ru J R₀ : ℝ}
    (hH : H = G*a) (hRh : Rh = p*mz*R₀)
    (hWu : Wu = 3*m*Wh - mz*(-3*a))
    (hRu : Ru = 3*m*Rh - mz*(3*U+2*a))
    (hJ : J = G*k*Wu + H*Ru) :
    J = G*(3*m*k*Wh + 3*mz*a*(m*p*R₀ + k - U - 2*a/3)) := by
  rw [hJ, hH, hWu, hRu, hRh]
  ring

/-- On the strictly unstable part of the oriented curve, K3 forces J(0)>0.
Here E denotes the positive integral on the right of K3. -/
theorem positive_J {ρ mz E J : ℝ}
    (hρ : 1 < ρ) (hmz : mz < 0) (hE : 0 < E)
    (hK3 : (ρ⁻¹ - 1)*J = mz*E) : 0 < J := by
  have hfactor : ρ⁻¹ - 1 < 0 := sub_neg.mpr (inv_lt_one_of_one_lt₀ hρ)
  by_contra! hn
  exact (mul_neg_of_neg_of_pos hmz hE).not_ge
    (hK3 ▸ mul_nonneg_of_nonpos_of_nonpos hfactor.le hn)

/-- Both K and the full correction bracket are positive. The hypotheses
use c/b > 7 and m/c < 7 directly. At the trough a = b(m-Z) with Z > 0. -/
theorem bracket_pos {b c p m q r U N R₀ Z a : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbc : b+c = 1) (hp : p = b*c)
    (hratio : 7 < c/b) (hm : 1 < m) (hgain : m/c < 7)
    (hq : -b < q) (hr : -b < r) (hU : 0 < U) (hN : 0 < N)
    (hR : 0 < R₀) (hZ : 0 < Z) (ha : a = b*(m-Z)) :
    0 < K p q r U N ∧ 0 < m*p*R₀ + K p q r U N - U - 2*a/3 := by
  have hcb := (lt_div_iff₀ hb).mp hratio
  have hmc := (div_lt_iff₀ hc).mp hgain
  have hq' : c < 1+q := by linarith only [hbc, hq]
  have hr' : c < 1+r := by linarith only [hbc, hr]
  have hprod : c*c < (1+q)*(1+r) :=
    mul_lt_mul_of_pos_right hq' hc |>.trans
      (mul_lt_mul_of_pos_left hr' (hc.trans hq'))
  have hg : c*c-p < K p q r U N - U := by
    unfold K
    linarith only [hprod, hN]
  have hrate : 14*b/3 < c-b := by linarith only [hcb, hb]
  have hgap : 14/3*b*c < c*c-p := by
    rw [hp]
    linarith only [mul_lt_mul_of_pos_right hrate hc]
  have ham : a < 7*b*c := by
    rw [ha]
    linarith only [mul_lt_mul_of_pos_left hmc hb, mul_pos hb hZ]
  have hpos : 0 < m*p*R₀ := mul_pos (mul_pos (zero_lt_one.trans hm) (hp ▸ mul_pos hb hc)) hR
  have hbcpos := mul_pos hb hc
  constructor
  · linarith only [hg, hgap, hU, hbcpos]
  · linarith only [hpos, ham, hg, hgap]

/-- The signed trough formula forces W_h>0 and hence A_z = -h(0)>0. -/
theorem increasing_trough {b c p m q r U N R₀ Z a G H Wh Rh Wu Ru J mz h : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbc : b+c = 1) (hp : p = b*c)
    (hratio : 7 < c/b) (hm : 1 < m) (hgain : m/c < 7)
    (hq : -b < q) (hr : -b < r) (hU : 0 < U) (hN : 0 < N)
    (hR : 0 < R₀) (hZ : 0 < Z) (ha : a = b*(m-Z)) (ha' : 0 < a)
    (hG : 0 < G) (hH : H = G*a) (hmz : mz ≤ 0)
    (hWh : Wh = -a*h) (hRh : Rh = p*mz*R₀)
    (hWu : Wu = 3*m*Wh - mz*(-3*a)) (hRu : Ru = 3*m*Rh - mz*(3*U+2*a))
    (hJ : J = G*K p q r U N*Wu + H*Ru) (hJpos : 0 < J) :
    0 < Wh ∧ 0 < -h := by
  obtain ⟨hK, hbr⟩ := bracket_pos hb hc hbc hp hratio hm hgain hq hr hU hN hR hZ ha
  rw [eval_trough hH hRh hWu hRu hJ] at hJpos
  have hx := (mul_pos_iff_of_pos_left hG).mp hJpos
  have hc₀ := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 3) hmz) ha'.le) hbr.le
  have hmain : 0 < 3*m*K p q r U N*Wh := by linarith only [hx, hc₀]
  have hm' := zero_lt_one.trans hm
  have hW := (mul_pos_iff_of_pos_left (by positivity : 0 < 3*m*K p q r U N)).mp hmain
  refine ⟨hW, (mul_pos_iff_of_pos_left ha').mp ?_⟩
  rw [hWh] at hW
  simpa only [mul_neg, neg_mul] using hW

/-- At the trough v=0, W_g=-a*g, A_p=-g, and d=W/a. -/
theorem trough_shift {a W g d Ap s₀ : ℝ}
    (ha : 0 < a) (hW : 0 < W) (hd : d = W/a)
    (hAp : Ap = -g) (hs : s₀ = (-a*g)/W) :
    0 < d ∧ Ap/d = s₀ := by
  rw [hd, hAp, hs]
  exact ⟨div_pos hW ha, by field_simp⟩

/-- Coordinate change at a neutral cycle. The paths i and j vary I and p
separately in the (A,p) chart, with the point of interest at time zero.
The function f represents m_A. Along either path, m_I is the product of
f with the corresponding value of A_I, written di or dj. The first-order
chain rule for this product is a hypothesis. The two second-order rules
follow by differentiating it. -/
theorem second_derivatives
    {x : ℝ × ℝ} {i j : ℝ → ℝ × ℝ} {di dj : ℝ → ℝ}
    {f : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ}
    {d Ap s₀ mII mIp mAA mAp : ℝ}
    (hd : 0 < d) (hs : Ap/d = s₀)
    (hi : x = i 0) (hj : x = j 0)
    (hi' : HasDerivAt i (d, 0) 0) (hj' : HasDerivAt j (Ap, 1) 0)
    (hdi : di 0 = d) (hdj : dj 0 = d)
    (hdi' : DifferentiableAt ℝ di 0) (hdj' : DifferentiableAt ℝ dj 0)
    (hstat : f x * d = 0)
    (hf : HasFDerivAt f L x) (hL : ∀ z, L z = mAA*z.1 + mAp*z.2)
    (hII : HasDerivAt (fun t => f (i t) * di t) mII 0)
    (hIp : HasDerivAt (fun t => f (j t) * dj t) mIp 0) :
    mAA = mII/d^2 ∧ mAp = (mIp - s₀*mII)/d := by
  have h0 := (mul_eq_zero.mp hstat).resolve_right hd.ne'
  have eI := hII.unique ((hf.comp_hasDerivAt_of_eq 0 hi' hi).mul hdi'.hasDerivAt)
  have ep := hIp.unique ((hf.comp_hasDerivAt_of_eq 0 hj' hj).mul hdj'.hasDerivAt)
  simp only [hL, hdi, hdj, Function.comp_apply, ← hi, ← hj, h0, zero_mul,
    mul_zero, add_zero, mul_one] at eI ep
  rw [eI, ep, ← hs]
  constructor <;> field_simp
  ring

#print axioms split_form
#print axioms positive_J
#print axioms increasing_trough
#print axioms trough_shift
#print axioms second_derivatives

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.Trough
