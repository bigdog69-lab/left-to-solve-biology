import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Left to Solve, CTLN target-free clique problem, part (b).
The graph and activity vector are due to jaykobdetar, PR #54.
This proof derives stability from an exact annihilating polynomial and
a complex half-plane argument. It also proves nondegeneracy on every
principal block. No external data or numerical eigensolver is needed. -/

namespace Nine

/-- Standard CTLN weights. N i j = 1 means j → i is missing. -/
noncomputable def weight (N : Fin 9 → Fin 9 → ℤ) (i j : Fin 9) : ℝ :=
  if i = j then 0 else if N i j = 1 then -1-(1/2) else -1+(1/4)

/-- Characteristic matrix zI − J with J = −I + W. -/
noncomputable def charMatrix (N : Fin 9 → Fin 9 → ℤ) (z : ℂ) :
    Matrix (Fin 9) (Fin 9) ℂ :=
  Matrix.of fun i j => (if i = j then z+1 else 0) - (weight N i j : ℂ)

/-- A nine-vertex example at ε = 1/4, δ = 1/2 and θ = 1.
All vertices are active, so there are no off-support inequalities.
A missing arc between distinct vertices rules out a clique. -/
def standardExample (N : Fin 9 → Fin 9 → ℤ) (x : Fin 9 → ℝ) : Prop :=
  (∀ i, N i i = 0) ∧
  (∀ i j, N i j = 0 ∨ N i j = 1) ∧
  (∃ i j, i ≠ j ∧ N i j = 1) ∧
  (∀ i, 0 < x i) ∧
  (∀ i, x i = max 0 (1 + ∑ j, weight N i j * x j)) ∧
  (∀ z : ℂ, (charMatrix N z).det = 0 → z.re < 0)

end Nine

namespace Nine

open Matrix

/-- The monic degree-nine polynomial evaluated at −A by Horner's rule. -/
noncomputable def horner (A : Matrix (Fin 9) (Fin 9) ℂ) : Matrix (Fin 9) (Fin 9) ℂ :=
  ((((((((-A + (36:ℂ) • 1) * (-A) + (90:ℂ) • 1) * (-A) + (678:ℂ) • 1) * (-A) +
    (1314:ℂ) • 1) * (-A) + (2988:ℂ) • 1) * (-A) + (4593:ℂ) • 1) * (-A) +
    (4113:ℂ) • 1) * (-A) + (3546:ℂ) • 1) * (-A) + (1729:ℂ) • 1

/-- The annihilating polynomial suffices to locate all characteristic roots.
Apply the matrix identity to a nonzero eigenvector of −A. -/
theorem annihilator (A : Matrix (Fin 9) (Fin 9) ℂ) (ha : horner A = 0) (z : ℂ)
    (hz : (z • (1 : Matrix (Fin 9) (Fin 9) ℂ) + A).det = 0) :
    z^9 + 36*z^8 + 90*z^7 + 678*z^6 + 1314*z^5 +
      2988*z^4 + 4593*z^3 + 4113*z^2 + 3546*z + 1729 = 0 := by
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [add_mulVec, smul_mulVec, one_mulVec] at he
  have hneg : (-A) *ᵥ v = z • v := by
    rw [neg_mulVec, eq_neg_of_add_eq_zero_left he]
  have h : horner A *ᵥ v = 0 := by rw [ha, zero_mulVec]
  simp only [horner, add_mulVec, ← mulVec_mulVec, hneg, mulVec_smul,
    smul_mulVec, one_mulVec, smul_smul, ← add_smul] at h
  have H := (smul_eq_zero.mp h).resolve_right hv
  convert H using 1
  ring

end Nine

namespace Nine

/- The nine-neuron witness from jaykobdetar, Left to Solve biology PR #54.
Bit j of row i records the missing input j → i, starting at zero. -/
def masks (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => 160 | 1 => 24 | 2 => 290 | 3 => 128 | 4 => 320
  | 5 => 130 | 6 => 10 | 7 => 272 | _ => 10

def graph (i j : Fin 9) : ℤ := (((masks i >>> j.val) % 2 : ℕ) : ℤ)

def numerator (i : Fin 9) : ℤ :=
  match i.val with
  | 0 => 232 | 1 => 88 | 2 => 400 | 3 => 280 | 4 => 124
  | 5 => 16 | 6 => 196 | 7 => 340 | _ => 196

noncomputable def activity (i : Fin 9) : ℝ := (numerator i : ℝ) / 1729

/-- Four times I − W. -/
def scaled : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j => if i = j then 4 else 3 + 3 * graph i j

theorem is_graph : (∀ i, graph i i = 0) ∧
    (∀ i j, graph i j = 0 ∨ graph i j = 1) := by decide +kernel

theorem missing : graph 0 5 = 1 := by decide +kernel

theorem on_support : ∀ i, 0 < numerator i := by decide +kernel

theorem scaled_rhs : ∀ i, (∑ j, scaled i j * numerator j) = 6916 := by decide +kernel

def intHorner (A : Matrix (Fin 9) (Fin 9) ℤ) : Matrix (Fin 9) (Fin 9) ℤ :=
  ((((((((-A + (36:ℤ) • 1) * (-A) + (90:ℤ) • 1) * (-A) + (678:ℤ) • 1) * (-A) +
    (1314:ℤ) • 1) * (-A) + (2988:ℤ) • 1) * (-A) + (4593:ℤ) • 1) * (-A) +
    (4113:ℤ) • 1) * (-A) + (3546:ℤ) • 1) * (-A) + (1729:ℤ) • 1

def atEntry (A : Matrix (Fin 9) (Fin 9) ℤ) (i j : Fin 9) : ℤ := A i j

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem certificate_entry : ∀ i j : Fin 9, atEntry (intHorner scaled) i j = 0 := by decide +kernel

theorem certificate : intHorner scaled = 0 := by
  ext i j
  exact certificate_entry i j

noncomputable def lifted : Matrix (Fin 9) (Fin 9) ℂ :=
  (Int.castRingHom ℂ).mapMatrix scaled

theorem lifted_cert : horner lifted = 0 := by
  have h := congrArg (Int.castRingHom ℂ).mapMatrix certificate
  simp only [intHorner, map_add, map_neg, map_mul, map_zsmul, map_one, map_zero] at h
  unfold horner lifted
  norm_cast

end Nine

namespace Nine

private theorem det_of_identity_mod_three {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hm : M.map (fun x => (x : ZMod 3)) = 1) :
    M.det ≠ 0 ∧ ∀ k : ι, (M.updateCol k (fun _ => 1)).det ≠ 0 := by
  have aux (n : ℤ) (h : (n : ZMod 3) = 1) : n ≠ 0 := by
    intro hn
    rw [hn, Int.cast_zero] at h
    exact zero_ne_one h
  constructor
  · apply aux
    rw [Int.cast_det, hm, Matrix.det_one]
  · intro k
    apply aux
    rw [Int.cast_det, Matrix.map_updateCol, hm]
    simpa [Function.comp_def, Matrix.one_apply] using
      Matrix.det_updateCol_sum (1 : Matrix ι ι (ZMod 3)) k (fun _ => 1)

/-- The integral scaling of every principal block has nonzero determinant,
including after replacement of any one column by the all-ones vector. -/
theorem global_nondegenerate (A : Matrix (Fin 9) (Fin 9) ℤ)
    (hA : ∀ i j, A i j % 3 = if i = j then 1 else 0) (s : Finset (Fin 9)) :
    (A.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det ≠ 0 ∧
    ∀ k : ↥s, ((A.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).updateCol k
      (fun _ => 1)).det ≠ 0 := by
  apply det_of_identity_mod_three
  ext i j : 2
  rw [Matrix.map_apply, Matrix.submatrix_apply, Matrix.one_apply,
    ← ZMod.intCast_mod (A i.val j.val) 3]
  change (↑(A i.val j.val % 3) : ZMod 3) = _
  rw [hA]
  simp

private theorem unscale {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ)
    (hm : M.det ≠ 0 ∧ ∀ k : ι, (M.updateCol k (fun _ => 1)).det ≠ 0)
    (B : Matrix ι ι ℝ) (hB : ∀ i j, (M i j : ℝ) = 4 * B i j) :
    B.det ≠ 0 ∧ ∀ k : ι, (B.updateCol k (fun _ => 1)).det ≠ 0 := by
  have eq : M.map (fun x => (x : ℝ)) = (4 : ℝ) • B := by
    ext i j : 2
    exact hB i j
  constructor
  · intro h
    apply hm.1
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_zero, Int.cast_det, eq, Matrix.det_smul, h, mul_zero]
  · intro k h
    apply hm.2 k
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_zero, Int.cast_det, Matrix.map_updateCol, eq, Matrix.det_updateCol_smul_left]
    simp only [Function.comp_def, Int.cast_one, h, mul_zero]

/-- Passing from the integral certificate to the real matrix I−W. -/
theorem real_nondegenerate (A : Matrix (Fin 9) (Fin 9) ℤ)
    (hA : ∀ i j, A i j % 3 = if i = j then 1 else 0)
    (B : Matrix (Fin 9) (Fin 9) ℝ) (hB : ∀ i j, (A i j : ℝ) = 4 * B i j)
    (s : Finset (Fin 9)) :
    (B.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det ≠ 0 ∧
    ∀ k : ↥s, ((B.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).updateCol k
      (fun _ => 1)).det ≠ 0 :=
  unscale _ (global_nondegenerate A hA s) _ (fun i j => hB i.val j.val)

end Nine

namespace Nine

/- Routh recurrence. The real inner product of two consecutive entries
is nonnegative on the closed right half-plane, and adjacent entries
cannot vanish simultaneously. Hence the sum of the final pair is nonzero. -/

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

/-- Strict stability certificate for the polynomial of the scaled
nine-neuron witness. All identities hold over the complex numbers. -/
theorem exclude (z : ℂ) (hz : 0 ≤ z.re) :
    z^9 + 36*z^8 + 90*z^7 + 678*z^6 + 1314*z^5 + 2988*z^4 + 4593*z^3 +
      4113*z^2 + 3546*z + 1729 ≠ 0 := by
  let p2 : ℂ := 482992679537475 * z^2 + 696868448800069
  let p3 : ℂ := 403047107461 * z^3 + 809361714099 * z
  let p4 : ℂ := 1076059948 * z^4 + 5001504357 * z^2 + 4098544359
  let p5 : ℂ := 7111413 * z^5 + 34527587 * z^3 + 30045984 * z
  let p6 : ℂ := 23610 * z^6 + 308466 * z^4 + 1000689 * z^2 + 738283
  let p7 : ℂ := 2562 * z^7 + 44316 * z^5 + 161235 * z^3 + 125927 * z
  let p8 : ℂ := 36 * z^8 + 678 * z^6 + 2988 * z^4 + 4113 * z^2 + 1729
  let p9 : ℂ := z^9 + 90 * z^7 + 1314 * z^5 + 4593 * z^3 + 3546 * z
  have h1 : good z 1 := ⟨by simpa [pair] using hz, fun _ => one_ne_zero⟩
  have h2 : good p2 z := by
    apply step hz h1 1 482992679537475 696868448800069
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p2]
    ring
  have h3 : good p3 p2 := by
    apply step hz h2 482992679537475 403047107461 110044970438017981759145216
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p3, p2]
    ring
  have h4 : good p4 p3 := by
    apply step hz h3 403047107461 1076059948 2370471
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p4, p3, p2]
    ring
  have h5 : good p5 p4 := by
    apply step hz h4 1076059948 7111413 3935
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p5, p4, p3]
    ring
  have h6 : good p6 p5 := by
    apply step hz h5 2370471 7870 427
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p6, p5, p4]
    ring
  have h7 : good p7 p6 := by
    apply step hz h6 3935 427 6
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p7, p6, p5]
    ring
  have h8 : good p8 p7 := by
    apply step hz h7 427 6 1
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p8, p7, p6]
    ring
  have h9 : good p9 p8 := by
    apply step hz h8 36 1 1
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [p9, p8, p7]
    ring
  convert finish h9 using 1
  dsimp [p9, p8]
  ring

end Nine

namespace Nine

/-- The real fixed-point matrix I − W. -/
noncomputable def systemMatrix : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - weight graph i j

theorem scaling (i j : Fin 9) : (scaled i j : ℝ) = 4 * systemMatrix i j := by
  by_cases hij : i = j
  · simp [scaled, systemMatrix, weight, hij]
  · rcases is_graph.2 i j with h | h <;> norm_num [scaled, systemMatrix, weight, hij, h]

theorem positive (i : Fin 9) : 0 < activity i := by
  exact div_pos (by exact_mod_cast on_support i) (by norm_num)

theorem equilibrium (i : Fin 9) :
    activity i = max 0 (1 + ∑ j, weight graph i j * activity j) := by
  have h : ∑ j, (scaled i j : ℝ) * (numerator j : ℝ) = 6916 := by
    exact_mod_cast scaled_rhs i
  have hx : activity i - ∑ j, weight graph i j * activity j = 1 := by
    simp only [scaling, systemMatrix, Matrix.of_apply, mul_assoc, ← Finset.mul_sum,
      sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h
    simp only [activity, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    rw [← sub_mul, ← div_eq_mul_inv]
    linarith
  have hr : 1 + ∑ j, weight graph i j * activity j = activity i := by linarith
  rw [hr, max_eq_right (positive i).le]

theorem lifted_eq (z : ℂ) :
    (4*z) • (1 : Matrix (Fin 9) (Fin 9) ℂ) + lifted =
    (4:ℂ) • charMatrix graph z := by
  ext i j : 2
  have h := congrArg (fun u : ℝ => (u : ℂ)) (scaling i j)
  simp only [systemMatrix, Matrix.of_apply, Complex.ofReal_intCast,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat] at h
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.smul_apply]
  change (4*z) * (if i = j then 1 else 0) + (scaled i j : ℂ) =
    4 * ((if i = j then z+1 else 0) - (weight graph i j : ℂ))
  rw [h]
  by_cases he : i = j <;> simp [he]
  ring

theorem stable (z : ℂ) (hz : (charMatrix graph z).det = 0) : z.re < 0 := by
  have h : ((4*z) • (1 : Matrix (Fin 9) (Fin 9) ℂ) + lifted).det = 0 := by
    rw [lifted_eq, Matrix.det_smul, hz, mul_zero]
  by_contra! hn
  apply exclude (4*z) _ (annihilator lifted lifted_cert (4*z) h)
  simp [Complex.mul_re]
  linarith

/-- A uniform certificate for every principal block and every
Cramer determinant at unit drive. This is stronger than the local
fixed-point conditions needed for the full-support witness. -/
theorem all_principal (s : Finset (Fin 9)) :
    (systemMatrix.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det ≠ 0 ∧
    ∀ k : ↥s, ((systemMatrix.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).updateCol k
      (fun _ => 1)).det ≠ 0 := by
  apply real_nondegenerate scaled _ systemMatrix scaling s
  intro i j
  by_cases h : i = j
  · norm_num [scaled, h]
  · rcases is_graph.2 i j with he | he <;> norm_num [scaled, h, he]

theorem standard_weights_legal :
    (0:ℝ) < 1/2 ∧ (0:ℝ) < 1/4 ∧ (1:ℝ)/4 < (1/2)/(1+1/2) := by norm_num

/-- Full-support counterexample at the standard parameters. -/
theorem witness : standardExample graph activity :=
  ⟨is_graph.1, is_graph.2, ⟨0, 5, by decide, missing⟩, positive, equilibrium, stable⟩

theorem part_b : ∃ (N : Fin 9 → Fin 9 → ℤ) (x : Fin 9 → ℝ), standardExample N x :=
  ⟨graph, activity, witness⟩

end Nine

#print axioms Nine.witness
#print axioms Nine.all_principal
#print axioms Nine.part_b
