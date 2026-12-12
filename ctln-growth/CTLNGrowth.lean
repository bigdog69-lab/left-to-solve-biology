import Mathlib

/- Stable CTLN support counts. Source dependencies in the accompanying README. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Graph -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace CTLN
abbrev V := Fin 22

def src : V → Fin 6 → V := ![
  ![3,4,5,7,12,19],
  ![3,4,8,9,13,16],
  ![0,3,6,12,16,19],
  ![4,5,8,12,17,18],
  ![7,9,13,14,16,21],
  ![1,2,6,8,15,20],
  ![3,9,10,11,16,19],
  ![5,10,11,12,14,19],
  ![2,10,11,15,16,20],
  ![2,5,7,10,13,19],
  ![3,4,11,12,15,19],
  ![0,2,14,16,20,21],
  ![1,6,8,9,13,15],
  ![2,5,10,16,17,18],
  ![0,5,12,17,18,19],
  ![1,2,6,9,17,18],
  ![5,9,12,14,17,20],
  ![1,5,10,11,18,19],
  ![0,2,6,7,9,21],
  ![1,8,13,15,16,20],
  ![2,3,4,9,12,17],
  ![0,5,7,12,14,19]]

def runAct {R : Type} [Add R] (x : V → R) (i : V) :=
  x (src i 0) + x (src i 1) + x (src i 2) + x (src i 3) + x (src i 4) + x (src i 5)

def act {R : Type} [Add R] (x : V → R) (i : V) :=
  match i.val with
  | 0 => x 3 + x 4 + x 5 + x 7 + x 12 + x 19
  | 1 => x 3 + x 4 + x 8 + x 9 + x 13 + x 16
  | 2 => x 0 + x 3 + x 6 + x 12 + x 16 + x 19
  | 3 => x 4 + x 5 + x 8 + x 12 + x 17 + x 18
  | 4 => x 7 + x 9 + x 13 + x 14 + x 16 + x 21
  | 5 => x 1 + x 2 + x 6 + x 8 + x 15 + x 20
  | 6 => x 3 + x 9 + x 10 + x 11 + x 16 + x 19
  | 7 => x 5 + x 10 + x 11 + x 12 + x 14 + x 19
  | 8 => x 2 + x 10 + x 11 + x 15 + x 16 + x 20
  | 9 => x 2 + x 5 + x 7 + x 10 + x 13 + x 19
  | 10 => x 3 + x 4 + x 11 + x 12 + x 15 + x 19
  | 11 => x 0 + x 2 + x 14 + x 16 + x 20 + x 21
  | 12 => x 1 + x 6 + x 8 + x 9 + x 13 + x 15
  | 13 => x 2 + x 5 + x 10 + x 16 + x 17 + x 18
  | 14 => x 0 + x 5 + x 12 + x 17 + x 18 + x 19
  | 15 => x 1 + x 2 + x 6 + x 9 + x 17 + x 18
  | 16 => x 5 + x 9 + x 12 + x 14 + x 17 + x 20
  | 17 => x 1 + x 5 + x 10 + x 11 + x 18 + x 19
  | 18 => x 0 + x 2 + x 6 + x 7 + x 9 + x 21
  | 19 => x 1 + x 8 + x 13 + x 15 + x 16 + x 20
  | 20 => x 2 + x 3 + x 4 + x 9 + x 12 + x 17
  | _ => x 0 + x 5 + x 7 + x 12 + x 14 + x 19

def hor {R : Type} [Semiring R] (x : V → R) : V → R :=
  let q1 := act x + (2 : R) • x
  let q2 := act q1 + (8 : R) • x
  let q3 := act q2 + (10 : R) • x
  let q4 := act q3 + (14 : R) • x
  let q5 := act q4 + (9 : R) • x
  let q6 := act q5 + (5 : R) • x
  act q6 + x

def unit (j : V) : V → ℕ := fun i => if i = j then 1 else 0

theorem act_eq {R : Type} [Add R] (x : V → R) (i : V) : act x i = runAct x i := by
  fin_cases i <;> rfl

theorem cert : ∀ i j : V, hor (unit j) i = hor (unit j) 0 := by decide +kernel

noncomputable def reprRow (x : V → ℂ) (u : V → ℂ) (w : V → V → ℕ) : Prop :=
  ∀ i, u i = ∑ j, (w j i : ℂ) * x j

theorem repr_step {x u w} (h : reprRow x u w) (d : ℕ) :
    reprRow x (act u + (d : ℂ) • x) (fun j => act (w j) + d • unit j) := by
  unfold reprRow at h
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, act_eq, runAct, h, Nat.cast_add,
    Nat.cast_mul, add_mul, Finset.sum_add_distrib]
  simp [unit]

theorem diag (x : V → ℂ) : reprRow x x unit := by
  intro i
  simp [unit]

theorem constant (x : V → ℂ) (i j : V) : hor x i = hor x j := by
  have h := repr_step (repr_step (repr_step (repr_step (repr_step
    (repr_step (repr_step (diag x) 2) 8) 10) 14) 9) 5) 1
  norm_num at h
  have hh : reprRow x (hor x) (fun a => hor (unit a)) := h
  rw [hh i, hh j]
  exact Finset.sum_congr rfl (fun a _ => by dsimp only; rw [cert i a, cert j a])


def small : Fin 6 → V := ![4,5,11,12,18,19]
theorem graph : (∀ i j, src i j ≠ i) ∧
    (∀ i a b, src i a = src i b → a = b) ∧
    (∀ i j, small i = small j → i = j) ∧
    (∀ i, (∀ a b, src i a ≠ small b) ↔ ∃ b, small b = i) := by decide +kernel

noncomputable def op : (V → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun := act
  map_add' x y := by ext1 i; simp only [act_eq, runAct, Pi.add_apply]; ring
  map_smul' a x := by ext1 i; simp [act_eq, runAct, mul_add]

theorem op_const (a : ℂ) (i : V) : op (fun _ => a) i = 6*a := by
  change act (fun _ => a) i = _
  rw [act_eq]
  unfold runAct
  ring


end CTLN

/- Hurwitz -/
namespace CTLNRouth

private def pair (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

private def good (u v : ℂ) : Prop := 0 ≤ pair u v ∧ (u = 0 → v ≠ 0)

private theorem step {z u v w : ℂ} (hz : 0 ≤ z.re) (h : good v w)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e : (a : ℂ) * u = (b : ℂ) * z * v + (c : ℂ) * w) : good u v := by
  constructor
  · apply nonneg_of_mul_nonneg_right _ ha
    have key : a * pair u v = b * z.re * (v.re ^ 2 + v.im ^ 2) + c * pair v w := by
      calc
        a * pair u v = pair ((a : ℂ) * u) v := by
          simp [pair, Complex.mul_re, Complex.mul_im]
          ring
        _ = _ := by rw [e]; simp [pair, Complex.mul_re, Complex.mul_im]; ring
    rw [key]
    exact add_nonneg (mul_nonneg (mul_nonneg hb.le hz)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) (mul_nonneg hc.le h.1)
  · intro hu hv
    have hcw : (c : ℂ) * w ≠ 0 := mul_ne_zero (by exact_mod_cast hc.ne') (h.2 hv)
    exact hcw (by simpa [hu, hv] using e.symm)

private theorem finish {u v : ℂ} (h : good u v) : u + v ≠ 0 := by
  intro he
  have hu : u = -v := eq_neg_of_add_eq_zero_left he
  have h0 := h.1
  simp only [hu, pair, Complex.neg_re, Complex.neg_im] at h0
  have hv : v = 0 := by
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;>
      nlinarith [sq_nonneg v.re, sq_nonneg v.im]
  exact h.2 (by simp [hu, hv]) hv

theorem standard (z : ℂ) (hz : 0 ≤ z.re) :
    z^7 + z^6 + 57 * z^5 + 35 * z^4 + 689 * z^3 + 246 * z^2 + 1924 * z + 202 ≠ 0 := by
  let p2 : ℂ := 627434 * z^2 + 2143927
  let p3 : ℂ := 63681 * z^3 + 465326 * z
  let p4 : ℂ := 327 * z^4 + 3690 * z^2 + 4444
  let p5 : ℂ := 22 * z^5 + 443 * z^3 + 1722 * z
  let p6 : ℂ := z^6 + 35 * z^4 + 246 * z^2 + 202
  let p7 : ℂ := z^7 + 57 * z^5 + 689 * z^3 + 1924 * z
  have h1 : good z 1 := ⟨by simpa [pair] using hz, fun _ => one_ne_zero⟩
  have h2 : good p2 z := by
    apply step hz h1 1 627434 2143927 (by norm_num) (by norm_num) (by norm_num)
    dsimp [p2]
    ring
  have h3 : good p3 p2 := by
    apply step hz h2 627434 63681 155433938197 (by norm_num) (by norm_num) (by norm_num)
    dsimp [p3, p2]
    ring
  have h4 : good p4 p3 := by
    apply step hz h3 21227 109 44 (by norm_num) (by norm_num) (by norm_num)
    dsimp [p4, p3, p2]
    ring
  have h5 : good p5 p4 := by
    apply step hz h4 327 22 1 (by norm_num) (by norm_num) (by norm_num)
    dsimp [p5, p4, p3]
    ring
  have h6 : good p6 p5 := by
    apply step hz h5 22 1 1 (by norm_num) (by norm_num) (by norm_num)
    dsimp [p6, p5, p4]
    ring
  have h7 : good p7 p6 := by
    apply step hz h6 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    dsimp [p7, p6, p5]
    ring
  convert finish h7 using 1
  dsimp [p7, p6]
  ring

theorem endpoint (z : ℂ) (hz : 0 ≤ z.re) :
    z^7 + 4 * z^6 + 6852 * z^5 + 12230 * z^4 + 9970094 * z^3 + 9566283 * z^2 + 3359357305 * z + 557495773 ≠ 0 := by
  let p2 : ℂ := 24709731617524657759 * z^2 + 24599555800257096202739
  let p3 : ℂ := 132375294979629 * z^3 + 175164347934174041 * z
  let p4 : ℂ := 32185284 * z^4 + 46838654793 * z^2 + 4230835421297
  let p5 : ℂ := 15178 * z^5 + 30314093 * z^3 + 12879933447 * z
  let p6 : ℂ := 4 * z^6 + 12230 * z^4 + 9566283 * z^2 + 557495773
  let p7 : ℂ := z^7 + 6852 * z^5 + 9970094 * z^3 + 3359357305 * z
  have h1 : good z 1 := ⟨by simpa [pair] using hz, fun _ => one_ne_zero⟩
  have h2 : good p2 z := by
    apply step hz h1 1 24709731617524657759 24599555800257096202739 (by norm_num) (by norm_num) (by norm_num)
    dsimp [p2]
    ring
  have h3 : good p3 p2 := by
    apply step hz h2 24709731617524657759 132375294979629 1071890570985273635448276702608030288 (by norm_num) (by norm_num) (by norm_num)
    dsimp [p3, p2]
    ring
  have h4 : good p4 p3 := by
    apply step hz h3 44125098326543 10728428 7589 (by norm_num) (by norm_num) (by norm_num)
    dsimp [p4, p3, p2]
    ring
  have h5 : good p5 p4 := by
    apply step hz h4 16092642 7589 1 (by norm_num) (by norm_num) (by norm_num)
    dsimp [p5, p4, p3]
    ring
  have h6 : good p6 p5 := by
    apply step hz h5 7589 2 1 (by norm_num) (by norm_num) (by norm_num)
    dsimp [p6, p5, p4]
    ring
  have h7 : good p7 p6 := by
    apply step hz h6 4 1 1 (by norm_num) (by norm_num) (by norm_num)
    dsimp [p7, p6, p5]
    ring
  convert finish h7 using 1
  dsimp [p7, p6]
  ring

/-- Factor of det(XI+N) for the 22-vertex missing-arc matrix. -/
def factor (x : ℂ) : ℂ :=
  x^7 - 2*x^6 + 8*x^5 - 10*x^4 + 14*x^3 - 9*x^2 + 5*x - 1

theorem root_bound (x : ℂ) (h : factor x = 0) : x.re < 10 / 33 := by
  by_contra! hx
  apply endpoint (33*x-10) (by simp [Complex.mul_re]; linarith)
  convert congrArg (fun y : ℂ => 33^7 * y) h using 1
  · dsimp [factor]
    ring
  · ring

theorem positive (t : ℝ) (ht : 0 < t) (ht' : t ≤ 33/10) (μ : ℂ)
    (hm : (-μ + 6) * (factor (-μ))^3 = 0) : 0 < (1 + (t : ℂ) * μ).re := by
  have hl : (-μ).re < 10 / 33 := by
    rcases mul_eq_zero.mp hm with he | he
    · have : -μ = -6 := eq_neg_of_add_eq_zero_left he
      rw [this]
      norm_num
    · exact root_bound _ (eq_zero_of_pow_eq_zero he)
  simp only [Complex.neg_re] at hl
  simp [Complex.mul_re]
  nlinarith [mul_lt_mul_of_pos_left hl ht]




end CTLNRouth

/- Horner -/
namespace CTLN

noncomputable def m22Horner (N : (Fin 22 → ℂ) → (Fin 22 → ℂ))
    (x : Fin 22 → ℂ) : Fin 22 → ℂ :=
  let q1 := N x + (2 : ℂ) • x
  let q2 := N q1 + (8 : ℂ) • x
  let q3 := N q2 + (10 : ℂ) • x
  let q4 := N q3 + (14 : ℂ) • x
  let q5 := N q4 + (9 : ℂ) • x
  let q6 := N q5 + (5 : ℂ) • x
  N q6 + x

/-- A degree-seven identity modulo constant vectors suffices for positive stability. -/
theorem m22_no_mode (N : (Fin 22 → ℂ) → (Fin 22 → ℂ))
    (hs : ∀ (a : ℂ) x, N (a • x) = a • N x)
    (hc : ∀ (a : ℂ) i, N (fun _ => a) i = 6 * a)
    (hconst : ∀ x i j, m22Horner N x i = m22Horner N x j)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 33 / 10)
    (z : ℂ) (hz : 0 ≤ z.re) (x : Fin 22 → ℂ)
    (hu : ∀ j, z * x j + (x j + (t : ℂ) * N x j) = 0) : ∀ j, x j = 0 := by
  let μ := -(1 + z) / (t : ℂ)
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hm : 1 + (t : ℂ) * μ = -z := by
    dsimp [μ]
    field_simp
    ring
  have he : N x = μ • x := by
    funext j
    change N x j = μ * x j
    dsimp [μ]
    field_simp
    linear_combination hu j
  have hne : (-μ + 6) * (CTLNRouth.factor (-μ))^3 ≠ 0 := by
    intro h
    have hp := CTLNRouth.positive t ht ht' μ h
    rw [hm, Complex.neg_re] at hp
    exact (neg_nonpos.mpr hz).not_gt hp
  have hf : -CTLNRouth.factor (-μ) ≠ 0 := by
    apply neg_ne_zero.mpr
    intro heq
    exact hne (by simp [heq])
  have h6 : -μ + 6 ≠ 0 := by
    intro heq
    exact hne (by rw [heq, zero_mul])
  have hp (i : Fin 22) : m22Horner N x i = -CTLNRouth.factor (-μ) * x i := by
    simp only [m22Horner, he, hs, ← add_smul, smul_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, CTLNRouth.factor]
    ring
  have hsame (i j : Fin 22) : x i = x j := by
    apply mul_left_cancel₀ hf
    rw [← hp i, ← hp j]
    exact hconst x i j
  intro j
  have hNj : N x j = 6 * x j := by
    have hconstant : x = fun _ => x j := funext fun k => hsame k j
    exact (congrArg (fun v => N v j) hconstant).trans (hc _ j)
  have hej : N x j = μ * x j := congrFun he j
  have hprod : (-μ + 6) * x j = 0 := by linear_combination hej - hNj
  exact (mul_eq_zero.mp hprod).resolve_left h6



end CTLN

/- Join -/
namespace CTLN

/-- No eigenmode in the closed right half-plane after all-to-all coupling.
The blocks of the scaled negative Jacobian act on the selected coordinates.
Each uncoupled block has a positive constant row sum and is positive stable. -/
theorem join_no_mode {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Fintype (T i)]
    (B : ∀ i, (T i → ℂ) →ₗ[ℂ] (T i → ℂ))
    (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hc : ∀ i j, B i (fun _ => (1 : ℂ)) j = (d i : ℂ))
    (hb : ∀ i (z : ℂ), 0 ≤ z.re → ∀ u : T i → ℂ,
      (∀ j, z * u j + B i u j = 0) → ∀ j, u j = 0)
    (s : ℝ) (hs : 0 ≤ s) (z : ℂ) (hz : 0 ≤ z.re)
    (u : ∀ i, T i → ℂ)
    (hu : ∀ i j, z * u i j + B i (u i) j + (s : ℂ) * (∑ a, ∑ b, u a b) = 0) :
    ∀ i j, u i j = 0 := by
  set S := ∑ a, ∑ b, u a b
  by_cases hS : S = 0
  · intro i
    apply hb i z hz (u i)
    intro j
    simpa [hS] using hu i j
  exfalso
  have hneg (i : ι) (j : T i) : (u i j / S).re ≤ 0 := by
    have hp : 0 < (z + (d i : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]
      exact add_pos_of_nonneg_of_pos hz (hd i)
    have hn : z + (d i : ℂ) ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hp
      exact lt_irrefl _ hp
    let w : T i → ℂ := (z + (d i : ℂ)) • u i + ((s : ℂ) * S) • (fun _ => (1 : ℂ))
    have hw : ∀ k, z * w k + B i w k = 0 := by
      intro k
      unfold w
      rw [map_add, map_smul, map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, hc]
      linear_combination (z + (d i : ℂ)) * hu i k
    have hh := hb i z hz w hw j
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hh
    have hq : u i j / S = -(s : ℂ) / (z + (d i : ℂ)) := by
      apply (div_eq_div_iff hS hn).mpr
      linear_combination hh
    rw [hq, Complex.div_re]
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      neg_zero, zero_mul, zero_div, add_zero]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hp.le) (Complex.normSq_nonneg _)
  have hsum : (∑ i, ∑ j, u i j / S) = 1 := by
    simp_rw [← Finset.sum_div]
    exact div_self hS
  have hnon : (∑ i, ∑ j, u i j / S).re ≤ 0 := by
    simp only [Complex.re_sum]
    exact Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => hneg i j
  rw [hsum, Complex.one_re] at hnon
  exact one_pos.not_ge hnon



end CTLN

/- Equilibrium -/
namespace CTLN

variable {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Fintype (T i)]

/-- Net input from active representatives. The mask R is 1 for a missing arc
and 0 for a present arc or the diagonal. The diagonal correction uses own = x i
for an active representative and own = 0 for an inactive neuron. -/
noncomputable def inputRow (θ ε δ : ℝ) (x : ι → ℝ) (own : ℝ) (R : ∀ i, T i → ℝ) : ℝ :=
  θ + (1-ε)*own + ∑ i, ∑ j, ((-1+ε) - (ε+δ)*R i j)*x i

/-- Uniform-block join. u i counts missing active inputs per active neuron in
block i. An unused clone misses its active representative in addition to those
inputs. An omitted group lacks at least one input from its active clique. -/
theorem join_equilibrium [DecidableEq ι]
    (θ ε δ : ℝ) (hθ : 0 < θ) (hε : 0 < ε) (he : ε < 1) (hδ : 0 < δ)
    (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧
    (∀ i (R : ∀ a, T a → ℝ),
      (∀ a, (∑ b, R a b) = if a = i then u i else 0) →
      inputRow θ ε δ x (x i) R = x i) ∧
    (∀ i (R : ∀ a, T a → ℝ),
      (∀ a, (∑ b, R a b) = if a = i then u i + 1 else 0) →
      inputRow θ ε δ x 0 R = -δ*x i ∧ inputRow θ ε δ x 0 R < 0) ∧
    (∀ (R : ∀ a, T a → ℝ), (∀ a b, 0 ≤ R a b) →
      (∃ i, u i = 0 ∧ 1 ≤ ∑ b, R i b) → inputRow θ ε δ x 0 R < 0) := by
  let L := fun i => ε + (ε+δ)*u i
  have hL (i : ι) : 0 < L i := add_pos_of_pos_of_nonneg hε
    (mul_nonneg (add_pos hε hδ).le (hu i))
  let V := ∑ a, ∑ _ : T a, 1 / L a
  have hV : 0 ≤ V := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun _ _ =>
    (one_div_pos.mpr (hL a)).le
  have hd : 0 < 1+(1-ε)*V := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (sub_pos.mpr he).le hV)
  let q := θ / (1+(1-ε)*V)
  have hq : 0 < q := div_pos hθ hd
  let x := fun i => (1 / L i)*q
  have hx (i : ι) : 0 < x i := mul_pos (one_div_pos.mpr (hL i)) hq
  have hbal (i : ι) : (ε+(ε+δ)*u i)*x i = q := by
    change L i * (1 / L i * q) = q
    rw [← mul_assoc, mul_one_div_cancel (hL i).ne', one_mul]
  have hsum : (∑ a, ∑ _ : T a, x a) = V*q := by
    simp only [x, V, Finset.sum_mul]
  have hdq : q * (1+(1-ε)*V) = θ := div_mul_cancel₀ _ hd.ne'
  have hrow (own : ℝ) (R : ∀ a, T a → ℝ) :
      inputRow θ ε δ x own R = q + (1-ε)*own - (ε+δ)*(∑ a, (∑ b, R a b)*x a) := by
    have hsplit (i : ι) (j : T i) : ((-1+ε)-(ε+δ)*R i j)*x i =
        (-1+ε)*x i - (ε+δ)*(R i j*x i) := by ring
    unfold inputRow
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum]
    linear_combination -hdq
  refine ⟨x,hx,?_,?_,?_⟩
  · intro i R hR
    rw [hrow]
    simp only [hR, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linear_combination -hbal i
  · intro i R hR
    have h : inputRow θ ε δ x 0 R = -δ*x i := by
      rw [hrow]
      simp only [hR, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      linear_combination -hbal i
    exact ⟨h, h.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hδ) (hx i))⟩
  · rintro R hr ⟨i,hi,hm⟩
    have hm' : x i ≤ ∑ a, (∑ b, R a b)*x a := by
      apply le_trans (show x i ≤ (∑ b, R i b)*x i from le_mul_of_one_le_left (hx i).le hm)
      exact Finset.single_le_sum (f := fun a => (∑ b, R a b)*x a) (fun a _ =>
        mul_nonneg (Finset.sum_nonneg (fun b _ => hr a b)) (hx a).le) (Finset.mem_univ i)
    have hb := hbal i
    rw [hi, mul_zero, add_zero] at hb
    rw [hrow]
    linarith only [hb, mul_le_mul_of_nonneg_left hm' (add_pos hε hδ).le, mul_pos hδ (hx i)]


end CTLN

/- counting -/
/- Exact cardinalities and inequalities for two block choices.
   This module is independent of the dynamical stability proof. -/
namespace CTLNGrowth

abbrev Choices (A F C j T : ℕ) :=
  (Fin A ⊕ Fin C) × (Fin j → Fin F ⊕ Fin C) × Fin T

def allClique {A F C j T : ℕ} (x : Choices A F C j T) : Prop :=
  x.1.isRight ∧ ∀ i, (x.2.1 i).isRight

theorem countAll (A F C j T : ℕ) :
    Fintype.card (Choices A F C j T) = (A+C)*(F+C)^j*T := by
  simp [Choices, mul_assoc]

def cliqueEquiv (A F C j T : ℕ) :
    {x : Choices A F C j T // allClique x} ≃ Fin C × (Fin j → Fin C) × Fin T where
  toFun x := (x.val.1.getRight x.property.1,
    fun i => (x.val.2.1 i).getRight (x.property.2 i), x.val.2.2)
  invFun x := ⟨(.inr x.1, fun i => .inr (x.2.1 i), x.2.2), by simp [allClique]⟩
  left_inv := by
    rintro ⟨⟨a,f,b⟩, h⟩
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · cases a <;> simp_all
    · funext i
      exact Sum.inr_getRight _ _
  right_inv := by intro x; rfl

theorem countNon (A F C j T : ℕ) [DecidablePred (@allClique A F C j T)] :
    Fintype.card {x : Choices A F C j T // ¬allClique x} + C^(j+1)*T =
      (A+C)*(F+C)^j*T := by
  have h := Fintype.card_congr (cliqueEquiv A F C j T)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at h
  rw [← countAll, pow_succ', mul_assoc, ← h, add_comm, ← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl allClique)


/-- Ternary choices, including a clique on the positions specified by e. -/
abbrev Mode (p q : ℕ) := (Fin p → Fin 3) ⊕ (Fin q → Fin 3)

def active {p q : ℕ} (e : Fin q ↪ Fin p) : Mode p q → Fin p → Fin 3 → Prop
  | .inl f, i, c => f i = c
  | .inr g, i, c => ∃ j, e j = i ∧ g j = c

theorem active_injective {p q : ℕ} (e : Fin q ↪ Fin p) (h : q < p) :
    Function.Injective (active e) := by
  have impossible (f : Fin p → Fin 3) (g : Fin q → Fin 3)
      (eqn : active e (.inl f) = active e (.inr g)) : False := by
    have hs : Function.Surjective e := by
      intro i
      have hf : active e (.inl f) i (f i) := rfl
      rw [eqn] at hf
      obtain ⟨j, hj, _⟩ := hf
      exact ⟨j,hj⟩
    have hcard := Fintype.card_le_of_surjective e hs
    simp only [Fintype.card_fin] at hcard
    omega
  intro x y he
  rcases x with f|g <;> rcases y with f'|g'
  · congr 1
    funext i
    have hu : active e (.inl f) i (f i) := rfl
    rw [he] at hu
    exact Eq.symm hu
  · exact (impossible f g' he).elim
  · exact (impossible f' g he.symm).elim
  · congr 1
    funext j
    have hu : active e (.inr g) (e j) (g j) := ⟨j,rfl,rfl⟩
    rw [he] at hu
    obtain ⟨l, hl, hd⟩ := hu
    obtain rfl := e.injective hl
    exact hd.symm

def pattern {p q k : ℕ} (e : Fin q ↪ Fin p) (x : Fin k → Mode p q) :=
  fun i => active e (x i)

theorem support_card {p q : ℕ} (k : ℕ) (e : Fin q ↪ Fin p) (h : q < p) :
    Nat.card (Set.range (pattern (k:=k) e)) = (3^p + 3^q)^k := by
  have hi : Function.Injective (pattern (k:=k) e) := by
    intro x y he
    funext i
    exact active_injective e h (congrFun he i)
  rw [Nat.card_range_of_injective hi]
  simp [Nat.card_eq_fintype_card, Mode]


/-- Cross-multiplied gain bounds, with the smaller first block of size A. -/
theorem bounds (A F C j T : ℕ) (ha : A ≤ F) :
    let M := A*F^j*T
    let S := (A+C)*(F+C)^j*T
    let R := C^(j+1)*T
    M*(F+C)^(j+1) ≤ S*F^(j+1) ∧
      M*(F+C)^(j+1) + R*F^(j+1) ≤ S*F^(j+1) + M*C^(j+1) := by
  dsimp
  have h₁ : A*((F+C)^j) ≤ F*((F+C)^j) := Nat.mul_le_mul_right _ ha
  have h₂ : A*((F+C)^j) + F*C^j ≤ F*((F+C)^j) + A*C^j := by
    have hp : C^j ≤ (F+C)^j := Nat.pow_le_pow_left (by omega) _
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ha
    rw [hd, add_mul, add_mul]
    have hd' := Nat.mul_le_mul_left d hp
    rw [hd] at hd'
    omega
  have q₁ := Nat.mul_le_mul_right (C * F^j * T) h₁
  have q₂ := Nat.mul_le_mul_right (C * F^j * T) h₂
  simp only [pow_succ]
  constructor
  · nlinarith only [q₁]
  · nlinarith only [q₂]

theorem strict (A F C j T : ℕ) (ha : 0 < A) (hf : 0 < F) (hc : 0 < C)
    (ht : 0 < T) (hj : 1 ≤ j) :
    A*F^j*T + C^(j+1)*T < (A+C)*(F+C)^j*T := by
  have h₁ : F^j < (F+C)^j := Nat.pow_lt_pow_left (by omega) (by omega)
  have h₂ : C^j ≤ (F+C)^j := Nat.pow_le_pow_left (by omega) _
  rw [pow_succ', ← add_mul, add_mul A C]
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₁ ha) (Nat.mul_le_mul_left C h₂)) ht


/-- At m positions the first block has b pairs outside its six clique positions.
    The j remaining blocks and r residual positions have only triples. -/
theorem allSizes (n : ℕ) (hn : 64 ≤ n) :
    let m := (n+2)/3
    let b := 3*m-n
    let k := m/22
    let j := k-1
    let r := m%22
    let A := 2^b*3^(22-b)
    let F := 3^22
    let C := 3^6
    let M := 2^b*3^(m-b)
    let S := (A+C)*(F+C)^j*3^r
    let R := C^k*3^r
    b ≤ 2 ∧ 2*b+3*(m-b) = n ∧ m = 22*k+r ∧ 1 ≤ k ∧
    M*(F+C)^k ≤ S*F^k ∧
    M*(F+C)^k + R*F^k ≤ S*F^k + M*C^k ∧
    (130 ≤ n → M < S-R) := by
  intro m b k j r A F C M S R
  have hb : b ≤ 2 := by omega
  have hk : k = j+1 := by omega
  have ha : A ≤ F := by
    unfold A F
    interval_cases b <;> decide
  have hm : M = A*F^j*3^r := by
    unfold M A F
    rw [show m-b = (22-b)+22*j+r by omega, pow_add, pow_add, pow_mul]
    ring
  have hs := bounds A F C j (3^r) ha
  refine ⟨hb, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · unfold S
    rw [hm, hk]
    exact hs.1
  · unfold S R
    rw [hm, hk]
    exact hs.2
  · intro h
    have hstrict := strict A F C j (3^r) (by unfold A; positivity)
      (by unfold F; positivity) (by unfold C; positivity) (by positivity) (by omega)
    unfold S R
    rw [hm, hk]
    omega








end CTLNGrowth

/- Rows -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace CTLN

def absent (v w : V) : Prop := ∃ b, src v b = w

instance (v w : V) : Decidable (absent v w) := by unfold absent; infer_instance

noncomputable def absent_re (v w : V) : ℝ := if absent v w then 1 else 0

theorem absent_nonneg (v w : V) : 0 ≤ absent_re v w := by
  unfold absent_re
  split <;> norm_num

theorem absent_diag (v : V) : absent_re v v = 0 := by
  exact if_neg (fun ⟨i,h⟩ => graph.1 v i h)

theorem absent_sum (v w : V) :
    absent_re v w = ∑ b, if src v b = w then (1:ℝ) else 0 := by
  by_cases h : absent v w
  · rw [absent_re, if_pos h]
    obtain ⟨b,rfl⟩ := h
    have hi : Function.Injective (src v) := fun _ _ h => graph.2.1 v _ _ h
    simp [hi.eq_iff]
  · rw [absent_re, if_neg h]
    exact (Finset.sum_eq_zero fun b _ => if_neg (fun hb => h ⟨b,hb⟩)).symm

theorem absent_op (v : V) (x : V → ℂ) :
    (∑ j, (absent_re v j : ℂ)*x j) = op x v := by
  change _ = act x v
  rw [act_eq]
  simp_rw [absent_sum, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [apply_ite Complex.ofReal, ite_mul]
  simp [runAct, Fin.sum_univ_succ, add_assoc]

theorem full_row (v : V) : (∑ j, absent_re v j) = 6 := by
  have h := (absent_op v (fun _ => 1)).trans (op_const 1 v)
  apply Complex.ofReal_injective
  simpa [Complex.ofReal_sum] using h

theorem small_zero (i j : Fin 6) : absent_re (small i) (small j) = 0 := by
  have h := (graph.2.2.2 (small i)).mpr ⟨i,rfl⟩
  exact if_neg (fun ⟨b,hb⟩ => h b j hb)

theorem small_row (i : Fin 6) : (∑ j, absent_re (small i) (small j)) = 0 := by
  simp [small_zero]

theorem small_omitted {v : V} (h : ¬∃ i, small i = v) :
    1 ≤ ∑ j, absent_re v (small j) := by
  have hk := mt (graph.2.2.2 v).mp h
  push Not at hk
  obtain ⟨b,j,hj⟩ := hk
  have h1 : absent_re v (small j) = 1 := if_pos ⟨b,hj⟩
  rw [← h1]
  exact Finset.single_le_sum (f := fun j => absent_re v (small j))
    (fun _ _ => absent_nonneg _ _) (Finset.mem_univ j)

theorem full_clone (v : V) :
    (∑ j, (absent_re v j + if j = v then (1:ℝ) else 0)) = 7 := by
  rw [Finset.sum_add_distrib, full_row]
  norm_num

theorem small_clone (i : Fin 6) :
    (∑ j, (absent_re (small i) (small j) + if j = i then (1:ℝ) else 0)) = 1 := by
  simp [small_zero]





end CTLN

/- Mixed -/
namespace CTLN

/-- A missing block size selects the full M22 action. An explicit size
selects the identity action on a clique, including a singleton. -/
noncomputable def mixedOp (t : ℝ) : (b : Option ℕ) →
    (Fin (b.getD 22) → ℂ) →ₗ[ℂ] (Fin (b.getD 22) → ℂ)
  | none => LinearMap.id + (t : ℂ) • op
  | some _ => LinearMap.id

noncomputable def mixedRow (t : ℝ) : Option ℕ → ℝ
  | none => 1 + t * 6
  | some _ => 1

theorem mixedRow_pos (t : ℝ) (ht : 0 < t) (b : Option ℕ) : 0 < mixedRow t b := by
  cases b <;> simp only [mixedRow] <;> positivity

theorem mixedOp_one (t : ℝ) (b : Option ℕ) (j : Fin (b.getD 22)) :
    mixedOp t b (fun _ => (1 : ℂ)) j = (mixedRow t b : ℂ) := by
  cases b with
  | none =>
    change 1 + (t : ℂ) * op (fun _ => 1) j = ((1 + t * 6 : ℝ) : ℂ)
    rw [op_const]
    push_cast
    ring
  | some n => exact Complex.ofReal_one.symm

theorem mixedOp_stable (t : ℝ) (ht : 0 < t) (ht' : t ≤ 33 / 10)
    (b : Option ℕ) (z : ℂ) (hz : 0 ≤ z.re) (x : Fin (b.getD 22) → ℂ)
    (hx : ∀ j, z * x j + mixedOp t b x j = 0) : ∀ j, x j = 0 := by
  cases b with
  | none =>
    exact m22_no_mode op (fun a y => map_smul op a y) op_const constant t ht ht' z hz x hx
  | some n =>
    have hn : z + 1 ≠ 0 := by
      intro h
      have hh := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
      linarith
    intro j
    have h : z * x j + x j = 0 := hx j
    exact (mul_eq_zero.mp (show (z + 1) * x j = 0 by rw [add_mul, one_mul, h])).resolve_left hn

/-- Every combination of full M22 blocks, clique blocks and singleton positions
excludes eigenvalues in the closed right half-plane for the joined Jacobian. -/
theorem mixed_no_mode {ι : Type} [Fintype ι] (t : ℝ) (ht : 0 < t) (ht' : t ≤ 33 / 10)
    (b : ι → Option ℕ) (s : ℝ) (hs : 0 ≤ s) (z : ℂ) (hz : 0 ≤ z.re)
    (u : ∀ i, Fin ((b i).getD 22) → ℂ)
    (hu : ∀ i j, z * u i j + mixedOp t (b i) (u i) j + (s : ℂ) * (∑ a, ∑ c, u a c) = 0) :
    ∀ i j, u i j = 0 := by
  exact join_no_mode (T := fun i => Fin ((b i).getD 22)) (fun i => mixedOp t (b i))
    (fun i => mixedRow t (b i)) (fun i => mixedRow_pos t ht (b i))
    (fun i => mixedOp_one t (b i)) (fun i => mixedOp_stable t ht ht' (b i)) s hs z hz u hu



end CTLN

namespace CTLN

/-- The same result for the active Jacobian in the original time variable. -/
theorem mixed_physical {ι : Type} [Fintype ι] (ε δ : ℝ) (he : 0 < ε) (he' : ε < 1)
    (hd : 0 < δ) (hr : δ / ε ≤ 23 / 10) (b : ι → Option ℕ) (z : ℂ) (hz : 0 ≤ z.re)
    (u : ∀ i, Fin ((b i).getD 22) → ℂ)
    (hu : ∀ i j, z * u i j + (ε : ℂ) * mixedOp (1 + δ / ε) (b i) (u i) j +
      (1 - (ε : ℂ)) * (∑ a, ∑ c, u a c) = 0) : ∀ i j, u i j = 0 := by
  have hs : 0 ≤ (1 - ε) / ε := div_nonneg (sub_nonneg.mpr he'.le) he.le
  have hε : (ε : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hz' : 0 ≤ (z / (ε : ℂ)).re := by
    rw [Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_div, add_zero]
    exact div_nonneg (mul_nonneg hz he.le) (Complex.normSq_nonneg _)
  apply mixed_no_mode (1 + δ / ε) (by positivity) (by linarith) b ((1 - ε) / ε) hs
    (z / (ε : ℂ)) hz' u
  intro i j
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  field_simp
  rw [show (ε + δ) / ε = 1 + δ / ε by rw [add_div, div_self he.ne']]
  linear_combination hu i j



end CTLN

/- Rate -/
namespace CTLNGrowth
open Filter Topology

/-- Generic lower bound on the exponential rate. Each family member can
encode J n independent choices of size B, up to at most D padding sites. -/
theorem rate {B L D : ℕ} (hB : 1 ≤ B) (hL : 0 < L) (J S : ℕ → ℕ)
    (hJ : ∀ᶠ n in atTop, n ≤ L * J n + D)
    (hl : ∀ᶠ n in atTop, B^(J n) ≤ S n)
    (hu : ∀ᶠ n in atTop, S n ≤ 2^n) :
    (B:ℝ)^(1/(L:ℝ)) ≤ liminf (fun n : ℕ => (S n:ℝ)^(1/(n:ℝ))) atTop := by
  have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hb' : (0:ℝ) < B := by linarith
  let U := fun n : ℕ => (B:ℝ)^((1 - D/(n:ℝ)) / L)
  let V := fun n : ℕ => (S n:ℝ)^(1/(n:ℝ))
  have ht : Tendsto U atTop (𝓝 ((B:ℝ)^(1/(L:ℝ)))) := by
    have h0 : Tendsto (fun n : ℕ => (D:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.const_div_atTop _
    have h1 := (tendsto_const_nhds (x := (1:ℝ))).sub h0
    rw [sub_zero] at h1
    exact tendsto_const_nhds.rpow (h1.div_const (L:ℝ)) (Or.inl hb'.ne')
  have uv : ∀ᶠ n in atTop, U n ≤ V n := by
    filter_upwards [hJ, hl, eventually_ge_atTop 1] with n hj hs hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hj' : (n:ℝ) ≤ L * (J n:ℝ) + D := by exact_mod_cast hj
    have hs' : (B:ℝ)^(J n) ≤ (S n:ℝ) := by exact_mod_cast hs
    have hx : (1 - D/(n:ℝ)) / L ≤ (J n:ℝ) * (1/(n:ℝ)) := by
      field_simp
      linarith
    apply (Real.rpow_le_rpow_of_exponent_le hb hx).trans
    rw [Real.rpow_natCast_mul hb'.le]
    exact Real.rpow_le_rpow (by positivity) hs' (by positivity)
  have v2 : ∀ᶠ n in atTop, V n ≤ 2 := by
    filter_upwards [hu, eventually_ge_atTop 1] with n hs hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hs' : (S n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast hs
    refine (Real.rpow_le_rpow (by positivity) hs' (show (0:ℝ) ≤ 1/(n:ℝ) by positivity)).trans ?_
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_one_div_cancel hn'.ne', Real.rpow_one]
  rw [← ht.liminf_eq]
  exact liminf_le_liminf uv ht.isBoundedUnder_ge
    (isBoundedUnder_of_eventually_le v2).isCoboundedUnder_ge

/-- Applied to any family of supported subsets satisfying the explicit count.
No assumption on an asymptotic upper bound is needed. -/
theorem support_rate (U : ∀ n : ℕ, Set (Set (Fin n)))
    (h : ∀ n : ℕ, 64 ≤ n →
      let m := (n+2)/3
      let b := 3*m-n
      let k := m/22
      let r := m%22
      (2^b*3^(22-b)+3^6)*(3^22+3^6)^(k-1)*3^r ≤ Nat.card (U n)) :
    (3:ℝ)^((1:ℝ)/3) < ((3:ℝ)^22+3^6)^((1:ℝ)/66) ∧
    ((3:ℝ)^22+3^6)^((1:ℝ)/66) ≤
      liminf (fun n : ℕ => (Nat.card (U n):ℝ)^(1/(n:ℝ))) atTop := by
  classical
  constructor
  · have he : (3:ℝ)^((1:ℝ)/3) = ((3:ℝ)^22)^((1:ℝ)/66) := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
    rw [he]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
  · let J := fun n : ℕ => ((n+2)/3)/22-1
    let S := fun n : ℕ => Nat.card (U n)
    have hj : ∀ᶠ n in atTop, n ≤ 66 * J n + 132 :=
      Eventually.of_forall fun n => by unfold J; omega
    have hl : ∀ᶠ n in atTop, (3^22+3^6)^(J n) ≤ S n := by
      filter_upwards [eventually_ge_atTop 64] with n hn
      apply le_trans _ (h n hn)
      exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hu : ∀ᶠ n in atTop, S n ≤ 2^n := by
      refine Eventually.of_forall fun n => ?_
      have hu' := Nat.card_le_card_of_injective (Subtype.val : U n → Set (Fin n)) Subtype.val_injective
      simpa [Nat.card_eq_fintype_card, S] using hu'
    have hr := rate (by norm_num) (by norm_num) J S hj hl hu
    push_cast at hr
    rw [show (3:ℝ)^22+3^6 = 31381060338 by norm_num]
    exact hr



end CTLNGrowth

/- Padding -/
namespace CTLN

/-- Any extra neuron lacking every active input is strictly inactive.
Only a single positive representative and its active equation are needed. -/
theorem pad_inactive {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Fintype (T i)]
    (θ ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (x : ι → ℝ) (hx : ∀ i, 0 < x i) (i : ι) (j : T i) (R : ∀ a, T a → ℝ)
    (hr : ∀ a b, R a b ≤ 1) (hd : R i j = 0)
    (ha : inputRow θ ε δ x (x i) R = x i) :
    inputRow θ ε δ x 0 (fun _ _ => 1 : ∀ a, T a → ℝ) < 0 := by
  let f := fun a b => (1-R a b) * x a
  have hf (a : ι) (b : T a) : 0 ≤ f a b :=
    mul_nonneg (sub_nonneg.mpr (hr a b)) (hx a).le
  have h : x i ≤ ∑ a, ∑ b, f a b := by
    have h1 : f i j = x i := by simp [f, hd]
    rw [← h1]
    apply le_trans (Finset.single_le_sum (f := f i) (fun b _ => hf i b) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun a => ∑ b, f a b)
      (fun a _ => Finset.sum_nonneg (fun b _ => hf a b)) (Finset.mem_univ i)
  have hs (a : ι) (b : T a) :
      ((-1+ε)-(ε+δ)*R a b)*x a = ((-1+ε)-(ε+δ)*1)*x a + (ε+δ)*f a b := by
    unfold f
    ring
  unfold inputRow at ha ⊢
  simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum] at ha
  simp only [← Finset.mul_sum]
  linarith only [ha, mul_le_mul_of_nonneg_left h (add_pos hε hδ).le, mul_pos hδ (hx i)]


end CTLN

namespace CTLNGrowth
open Filter Topology

/-- A monotone maximum over networks inherits the asymptotic advantage
from the exact estimate on multiples of 66 alone. -/
theorem padded_rate (S : ℕ → ℕ) (hmon : Monotone S) (hu : ∀ n, S n ≤ 2^n)
    (hl : ∀ k, 0 < k → (3^22+3^6)^k ≤ S (66*k)) :
    (3:ℝ)^((1:ℝ)/3) < ((3:ℝ)^22+3^6)^((1:ℝ)/66) ∧
    ((3:ℝ)^22+3^6)^((1:ℝ)/66) ≤ liminf (fun n : ℕ => (S n:ℝ)^(1/(n:ℝ))) atTop := by
  constructor
  · have he : (3:ℝ)^((1:ℝ)/3) = ((3:ℝ)^22)^((1:ℝ)/66) := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
    rw [he]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
  · have hj : ∀ᶠ n : ℕ in atTop, n ≤ 66 * (n/66) + 65 :=
      Eventually.of_forall fun n => by omega
    have hs : ∀ᶠ n in atTop, (3^22+3^6)^(n/66) ≤ S n := by
      filter_upwards [eventually_ge_atTop 66] with n hn
      exact (hl (n/66) (by omega)).trans (hmon (by omega))
    have hr := rate (by norm_num) (by norm_num) (fun n => n/66) S hj hs (Eventually.of_forall hu)
    push_cast at hr
    rw [show (3:ℝ)^22+3^6 = 31381060338 by norm_num]
    exact hr


end CTLNGrowth

/- Variable -/
namespace CTLNGrowth

/-- Sites for the split first block, remaining j blocks and r residual groups. -/
abbrev Site (b j r : ℕ) := (Fin b × Fin 2 ⊕ Fin (22-b) × Fin 3) ⊕
  (Fin j × Fin 22 × Fin 3) ⊕ (Fin r × Fin 3)

abbrev First (b : ℕ) :=
  ((Fin b → Fin 2) × (Fin (22-b) → Fin 3)) ⊕ (Fin 6 → Fin 3)

abbrev Codes (b j r : ℕ) := First b × (Fin j → Mode 22 6) × (Fin r → Fin 3)

def firstTriple {b : ℕ} : First b → Mode (22-b) 6
  | .inl f => .inl f.2
  | .inr g => .inr g

def firstPair {b : ℕ} : First b → Fin b → Fin 2 → Prop
  | .inl f, i, c => f.1 i = c
  | .inr _, _, _ => False

def selected {b j r : ℕ} (a : Fin 6 ↪ Fin (22-b)) (e : Fin 6 ↪ Fin 22)
    (x : Codes b j r) : Set (Site b j r)
  | .inl (.inl (i,c)) => firstPair x.1 i c
  | .inl (.inr (i,c)) => active a (firstTriple x.1) i c
  | .inr (.inl (i,v,c)) => active e (x.2.1 i) v c
  | .inr (.inr (i,c)) => x.2.2 i = c

theorem selected_injective {b j r : ℕ} (hb : b ≤ 2)
    (a : Fin 6 ↪ Fin (22-b)) (e : Fin 6 ↪ Fin 22) :
    Function.Injective (selected (j:=j) (r:=r) a e) := by
  rintro ⟨x,f,g⟩ ⟨y,u,v⟩ h
  have ht : firstTriple x = firstTriple y := by
    apply active_injective a (by omega)
    funext i c
    exact congrArg (fun U => Sum.inl (Sum.inr (i,c)) ∈ U) h
  have hp (i : Fin b) (c : Fin 2) : firstPair x i c = firstPair y i c :=
    congrArg (fun U => Sum.inl (Sum.inl (i,c)) ∈ U) h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change x = y
    cases x with
    | inl X =>
      cases y with
      | inl Y =>
        congr 1
        apply Prod.ext
        · funext i
          have h0 := hp i (Y.1 i)
          exact Eq.mpr h0 rfl
        · exact Sum.inl.inj ht
      | inr _ => cases ht
    | inr X =>
      cases y with
      | inl _ => cases ht
      | inr _ => exact congrArg Sum.inr (Sum.inr.inj ht)
  · funext i
    apply active_injective e (by decide)
    funext w c
    exact congrArg (fun U => Sum.inr (Sum.inl (i,w,c)) ∈ U) h
  · funext i
    have h0 := congrArg (fun U => Sum.inr (Sum.inr (i,v i)) ∈ U) h
    exact Eq.mpr h0 rfl

theorem selected_card {b j r : ℕ} (hb : b ≤ 2)
    (a : Fin 6 ↪ Fin (22-b)) (e : Fin 6 ↪ Fin 22) :
    Nat.card (Set.range (selected (j:=j) (r:=r) a e)) =
      (2^b*3^(22-b)+3^6)*(3^22+3^6)^j*3^r := by
  rw [Nat.card_range_of_injective (selected_injective hb a e)]
  simp [Nat.card_eq_fintype_card, Codes, First, Mode, mul_assoc]

theorem site_card (n : ℕ) (hn : 64 ≤ n) :
    let m := (n+2)/3
    let b := 3*m-n
    let j := m/22-1
    let r := m%22
    Fintype.card (Site b j r) = n := by
  intro m b j r
  simp only [Site, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega


/-- Relabel the abstract support coordinates by an arbitrary bijection. -/
def realize {n b j r : ℕ} (a : Fin 6 ↪ Fin (22-b)) (e : Fin 6 ↪ Fin 22)
    (σ : Site b j r ≃ Fin n) (x : Codes b j r) : Set (Fin n) :=
  {z | σ.symm z ∈ selected a e x}

theorem realize_card {n b j r : ℕ} (hb : b ≤ 2)
    (a : Fin 6 ↪ Fin (22-b)) (e : Fin 6 ↪ Fin 22) (σ : Site b j r ≃ Fin n) :
    Nat.card (Set.range (realize a e σ)) = (2^b*3^(22-b)+3^6)*(3^22+3^6)^j*3^r := by
  have hi : Function.Injective (realize a e σ) := by
    intro x y h
    apply selected_injective hb a e
    ext z
    have hx : σ z ∈ realize a e σ x ↔ σ z ∈ realize a e σ y := by rw [h]
    simpa [realize] using hx
  rw [Nat.card_range_of_injective hi]
  simp [Nat.card_eq_fintype_card, Codes, First, Mode, mul_assoc]

/-- Families on the actual label sets, padded by the empty family below n = 64.
The six-position clique is indexed inside the triple groups of the first block. -/
noncomputable def variableFamily (e : Fin 6 ↪ Fin 22) (n : ℕ) : Set (Set (Fin n)) :=
  if hn : 64 ≤ n then
    let m := (n+2)/3
    let b := 3*m-n
    let j := m/22-1
    let r := m%22
    let a : Fin 6 ↪ Fin (22-b) := Fin.castLEEmb (by omega)
    let σ : Site b j r ≃ Fin n := Fintype.equivFinOfCardEq (site_card n hn)
    Set.range (realize a e σ)
  else ∅

theorem variable_rate (e : Fin 6 ↪ Fin 22) :
    (3:ℝ)^((1:ℝ)/3) < ((3:ℝ)^22+3^6)^((1:ℝ)/66) ∧
    ((3:ℝ)^22+3^6)^((1:ℝ)/66) ≤ Filter.liminf
      (fun n : ℕ => (Nat.card (variableFamily e n):ℝ)^(1/(n:ℝ))) Filter.atTop := by
  apply support_rate
  intro n hn m b k r
  rw [variableFamily, dif_pos hn]
  exact (realize_card (by omega) _ e _).ge





end CTLNGrowth

/- Capacity -/
namespace CTLN
open CTLNGrowth
abbrev Local := Mode 22 6
def embed6 : Fin 6 ↪ V := ⟨small, fun i j => graph.2.2.1 i j⟩
abbrev side : Local → Option ℕ
  | .inl _ => none
  | .inr _ => some 6
abbrev Idx (l : Local) := Fin ((side l).getD 22)
def place : (l : Local) → Idx l → V
  | .inl _ => id
  | .inr _ => small
def color : (l : Local) → Idx l → Fin 3
  | .inl f => f
  | .inr g => g
def degree : Local → ℝ
  | .inl _ => 6
  | .inr _ => 0

/-- Missing arc between two neurons of one block. Distinct clones of the
same position do not connect. The diagonal mask is zero. -/
noncomputable def miss (v : V) (c : Fin 3) (w : V) (r : Fin 3) : ℝ :=
  absent_re v w + if w = v ∧ r ≠ c then 1 else 0

theorem local_sum (l : Local) (v : V) (c : Fin 3) :
    let A := active embed6 l v c
    let M := ∑ j : Idx l, miss v c (place l j) (color l j)
    (A → M = degree l) ∧
    (¬ A → M = degree l + 1 ∨ (degree l = 0 ∧ 1 ≤ M)) := by
  cases l with
  | inl f =>
    change (f v = c → (∑ j : V, miss v c j (f j)) = 6) ∧
      (¬ f v = c → (∑ j : V, miss v c j (f j)) = 6+1 ∨ _)
    constructor
    · intro he
      simp [miss, Finset.sum_add_distrib, full_row, ite_and, he]
    · intro he
      left
      simp [miss, Finset.sum_add_distrib, full_row, ite_and, he]
  | inr g =>
    change ((∃ j, small j = v ∧ g j = c) → (∑ j, miss v c (small j) (g j)) = 0) ∧
      (¬ (∃ j, small j = v ∧ g j = c) → (∑ j, miss v c (small j) (g j)) = 0+1 ∨
         (0:ℝ) = 0 ∧ 1 ≤ (∑ j, miss v c (small j) (g j)))
    have hi : Function.Injective small := fun i j => graph.2.2.1 i j
    constructor
    · rintro ⟨j,rfl,rfl⟩
      simp [miss, small_zero, hi.eq_iff, ite_and]
    · intro hn
      by_cases hb : ∃ j, small j = v
      · obtain ⟨j,rfl⟩ := hb
        have h : g j ≠ c := fun h => hn ⟨j,rfl,h⟩
        left
        simp [miss, small_zero, hi.eq_iff, ite_and, h]
      · right
        refine ⟨rfl,(small_omitted hb).trans ?_⟩
        exact Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (by split <;> norm_num)

theorem sum_place (l : Local) (j : Idx l) :
    (∑ b, absent_re (place l j) (place l b)) = degree l := by
  cases l with
  | inl _ => exact full_row j
  | inr _ => exact small_row j

theorem op_eq (l : Local) (t : ℝ) (x : Idx l → ℂ) (j : Idx l) :
    mixedOp t (side l) x j = x j + (t : ℂ) *
      ∑ b, (absent_re (place l j) (place l b) : ℂ) * x b := by
  cases l with
  | inl f =>
    change x j + (t:ℂ) * op x j = x j + (t:ℂ) * ∑ b : V, (absent_re j b : ℂ) * x b
    rw [absent_op]
  | inr g =>
    change x j = x j + (t:ℂ) * ∑ b : Fin 6, (absent_re (small j) (small b) : ℂ) * x b
    simp [small_zero]

/-- A support on k copies of the tripled 22-vertex graph. Its active
representatives are indexed by Fin (n i) in each block i. The equations
use the diagonal correction in inputRow. Cross-block arcs are all present.
For the spectrum the eigenvalue is in original time units. -/
def Stable {k : ℕ} (θ ε δ : ℝ) (S : Fin k → V → Fin 3 → Prop) : Prop :=
  ∃ (n : Fin k → ℕ) (p : ∀ i, Fin (n i) → V) (r : ∀ i, Fin (n i) → Fin 3),
    (∀ i, Function.Injective (p i)) ∧
    (∀ i v c, S i v c ↔ ∃ j, p i j = v ∧ r i j = c) ∧
    (∃ x : Fin k → ℝ, (∀ i, 0 < x i) ∧
      (0 < k → inputRow θ ε δ x 0 (fun _ _ => 1 : ∀ a, Fin (n a) → ℝ) < 0) ∧
      ∀ i v c, let R := fun a (b : Fin (n a)) =>
          if a = i then miss v c (p a b) (r a b) else 0
        (S i v c → inputRow θ ε δ x (x i) R = x i) ∧
        (¬ S i v c → inputRow θ ε δ x 0 R < 0)) ∧
    (∀ z : ℂ, 0 ≤ z.re → ∀ u : ∀ i, Fin (n i) → ℂ,
      (∀ i j, z * u i j + (ε : ℂ) * (u i j + ((1 + δ/ε : ℝ) : ℂ) *
        ∑ b, (absent_re (p i j) (p i b) : ℂ) * u i b) +
        (1 - (ε : ℂ)) * (∑ a, ∑ b, u a b) = 0) → ∀ i j, u i j = 0)

theorem realize_stable {k : ℕ} (θ ε δ : ℝ) (hθ : 0 < θ) (he : 0 < ε)
    (he' : ε < 1) (hd : 0 < δ) (hr : δ/ε ≤ 23/10) (f : Fin k → Local) :
    Stable θ ε δ (pattern embed6 f) := by
  refine ⟨fun i => (side (f i)).getD 22, fun i => place (f i), fun i => color (f i),
    ?_, ?_, ?_, ?_⟩
  · intro i
    change Function.Injective (place (f i))
    cases f i with
    | inl _ => exact Function.injective_id
    | inr _ => exact fun j l => graph.2.2.1 j l
  · intro i v c
    change active embed6 (f i) v c ↔ ∃ j, place (f i) j = v ∧ color (f i) j = c
    cases f i with
    | inl g =>
      change g v = c ↔ ∃ j : V, j = v ∧ g j = c
      exact ⟨fun h => ⟨v,rfl,h⟩,by rintro ⟨j,rfl,h⟩; exact h⟩
    | inr g => rfl
  · obtain ⟨x,hx,ha,hc,ho⟩ := join_equilibrium (T := fun i => Idx (f i))
      θ ε δ hθ he he' hd (fun i => degree (f i)) (by intro i; cases f i <;> simp [degree])
    refine ⟨x,hx,?_,?_⟩
    · intro hk
      let i : Fin k := ⟨0,hk⟩
      have hi : 0 < (side (f i)).getD 22 := by cases f i <;> simp [side]
      let j : Idx (f i) := ⟨0,hi⟩
      let v := place (f i) j
      let R := fun a (b : Idx (f a)) => if a = i then absent_re v (place (f a) b) else 0
      apply pad_inactive θ ε δ he hd x hx i j R
      · intro a b
        simp only [R,absent_re]
        split
        · split <;> norm_num
        · norm_num
      · simp [R, v, absent_diag]
      · apply ha
        intro a
        by_cases h : a = i
        · subst a
          simp only [R, if_true]
          change (∑ b, absent_re (place (f i) j) (place (f i) b)) = degree (f i)
          clear R v
          exact sum_place _ _
        · simp [R,h]
    intro i v c R
    have heq (a : Fin k) : (∑ b, R a b) =
        if a = i then ∑ b, miss v c (place (f i) b) (color (f i) b) else 0 := by
      by_cases h : a = i
      · subst a; simp [R]
      · simp [R,h]
    constructor
    · intro hs
      apply ha
      intro a
      rw [heq, (local_sum (f i) v c).1 hs]
    · intro hs
      rcases (local_sum (f i) v c).2 hs with h|⟨h0,h1⟩
      · exact (hc i R (fun a => by rw [heq,h])).2
      · apply ho R
        · intro a b
          dsimp [R]
          split
          · exact add_nonneg (absent_nonneg _ _) (by split <;> norm_num)
          · exact le_rfl
        · exact ⟨i,h0,by rw [heq,if_pos rfl]; exact h1⟩
  · intro z hz u hu
    apply mixed_physical ε δ he he' hd hr (fun i => side (f i)) z hz u
    intro i j
    rw [op_eq]
    exact hu i j

theorem capacity (k : ℕ) (θ ε δ : ℝ) (hθ : 0 < θ) (he : 0 < ε)
    (he' : ε < 1) (hd : 0 < δ) (hr : δ/ε ≤ 23/10) :
    ∃ supports : Set (Fin k → Fin 22 → Fin 3 → Prop),
      Nat.card supports = (3^22 + 3^6)^k ∧ ∀ S ∈ supports, Stable θ ε δ S := by
  refine ⟨Set.range (pattern (k:=k) embed6), support_card k embed6 (by decide), ?_⟩
  rintro _ ⟨f,rfl⟩
  exact realize_stable θ ε δ hθ he he' hd hr f
end CTLN

#print axioms CTLN.constant
#print axioms CTLN.m22_no_mode
#print axioms CTLN.join_equilibrium
#print axioms CTLNGrowth.allSizes
#print axioms CTLN.capacity

namespace CTLN
open CTLNGrowth Filter
abbrev Space (n : ℕ) := ((Fin (n/66) × V × Fin 3) ⊕ Fin (n%66))

def padded {n : ℕ} (S : Fin (n/66) → V → Fin 3 → Prop) : Set (Space n) :=
  { a | match a with
        | Sum.inl (i,v,c) => S i v c
        | Sum.inr _ => False }

def family (n : ℕ) : Set (Set (Space n)) :=
  (padded (n:=n)) '' Set.range (pattern (k:=n/66) embed6)

theorem family_card (n : ℕ) : Nat.card (family n) = (3^22+3^6)^(n/66) := by
  have hi : Function.Injective (padded (n:=n)) := by
    intro S T h
    funext i v c
    exact congrArg (fun U : Set (Space n) => U (.inl (i,v,c))) h
  unfold family
  exact (Nat.card_image_of_injective hi _).trans (support_card (n/66) embed6 (by decide))

/-- On n neurons, add n mod 66 neurons with no incoming arcs. Stable
includes their strictly negative common input for positive block count. -/
theorem growth (θ ε δ : ℝ) (hθ : 0 < θ) (he : 0 < ε) (he' : ε < 1)
    (hd : 0 < δ) (hr : δ/ε ≤ 23/10) :
    (∀ n, 66 ≤ n → Fintype.card (Space n) = n ∧
      ∀ U ∈ family n, ∃ S, U = padded S ∧ Stable θ ε δ S) ∧
    (3:ℝ)^((1:ℝ)/3) < ((3:ℝ)^22+3^6)^((1:ℝ)/66) ∧
    ((3:ℝ)^22+3^6)^((1:ℝ)/66) ≤ liminf
      (fun n : ℕ => (Nat.card (family n):ℝ)^(1/(n:ℝ))) atTop := by
  constructor
  · intro n hn
    constructor
    · simp only [Space, V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      omega
    · rintro U ⟨S,⟨f,rfl⟩,rfl⟩
      exact ⟨_,rfl,realize_stable θ ε δ hθ he he' hd hr f⟩
  · apply padded_rate
    · intro m n h
      dsimp only
      rw [family_card, family_card]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro n
      rw [family_card]
      have hp : 3^22+3^6 ≤ (2:ℕ)^66 := by decide
      exact (Nat.pow_le_pow_left hp (n/66)).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))
    · intro k _
      rw [family_card, Nat.mul_div_cancel_left _ (by decide : 0 < 66)]
#print axioms growth
end CTLN
