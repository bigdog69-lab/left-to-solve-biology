import HHDyadicDot
import HHRateTail

/-!
# Validated integer arithmetic for the two elementary gate functions

The exponential uses argument reduction by powers of two and repeated
squaring. For the integral of the exponential, each coefficient uses the
same list of Taylor terms, with a different row of reciprocal weights.
The argument reduction depth and the finite term counts may be chosen by
an external search. Correctness requires only the indicated scalar bounds.
-/
namespace HHQ
open HHRate

/-- Integer centre of a rational argument at precision p, rounded down. -/
def floorArg (p : ℕ) (n d : ℤ) := (n * 2^p) / d

/-- The interval for an argument rounded down to the p-bit grid. -/
def arg (c : ℤ) : B := ⟨c,1⟩

def term (p : ℕ) (c : ℤ) : ℕ → B
  | 0 => ⟨2^p,0⟩
  | j+1 => ((term p c j).raw (arg c)).reduce (((j:ℤ)+1) * 2^p) 0

def B.widen (b : B) (r : ℤ) : B := ⟨b.c,b.r+r⟩

def expSmall (p N : ℕ) (c : ℤ) : B :=
  (B.accum (term p c) (N+1)).widen (term p c N).mag

def sqSteps (p : ℕ) (b : B) : ℕ → B
  | 0 => b
  | s+1 =>
    let v := sqSteps p b s
    (v.raw v).reduce (2^p) 0

def expQ (p N s : ℕ) (n d : ℤ) : B :=
  sqSteps p (expSmall p N (floorArg p n (d*2^s))) s

def ecoefQ (p N k : ℕ) (c : ℤ) : B :=
  let w := fun j : ℕ => arg ((2:ℤ)^p / ((j:ℤ)+k+1))
  let a := B.accum (fun j => (term p c j).raw (w j)) N
  let b := (a.reduce (2^p) 0).widen (2*(term p c N).mag)
  b.reduce (k.factorial:ℤ) 0

theorem floorArg_in (p : ℕ) (n : ℤ) {d : ℤ} (hd : 0 < d) :
    (arg (floorArg p n d)).In p ((n:ℝ) / d) := by
  let t := n * (2:ℤ)^p
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he : (n:ℝ) / d * 2^p = (t:ℝ) / d := by simp [t,div_mul_eq_mul_div]
  rw [B.In,he]
  change |(t:ℝ)/d - ↑(t/d)| ≤ ((1:ℤ):ℝ)
  rw [Int.cast_one,abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd').mpr (B.floor_down t hd)))]
  exact sub_le_iff_le_add'.mpr ((div_le_iff₀ hd').mpr (B.floor_up t hd).le)

variable {p : ℕ} {c : ℤ} {z : ℝ}

theorem term_in (h : (arg c).In p z) (j : ℕ) :
    (term p c j).In p (z^j / (j.factorial:ℝ)) := by
  induction j with
  | zero => simp [term,B.In,B.Near]
  | succ j ih =>
    have hd : (0:ℤ) < ((j:ℤ)+1) * 2^p := by positivity
    have hq := B.Near.reduce (ih.raw h) hd (le_refl 0) hd.le
    simp only [Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_one,
      Int.cast_pow,Int.cast_ofNat] at hq
    rw [term,Nat.factorial_succ,B.In]
    push_cast
    convert hq using 1
    rw [pow_succ,two_mul,pow_add]
    field_simp

theorem term_bound (h : (arg c).In p z) (j : ℕ) :
    |z|^j / (j.factorial:ℝ) * 2^p ≤ (term p c j).mag := by
  have k := B.Near.mag (term_in h j)
  simpa only [abs_mul, abs_div, abs_pow, abs_of_pos (show (0:ℝ)<2 by norm_num),
    abs_of_nonneg (Nat.cast_nonneg j.factorial : (0:ℝ) ≤ _)] using k

theorem B.In.widen {a : B} {x y : ℝ} {r : ℤ} (h : a.In p x)
    (hy : |y-x| * 2^p ≤ (r:ℝ)) : (a.widen r).In p y := by
  simp only [B.In,B.Near,B.widen,Int.cast_add]
  apply (abs_sub_le _ (x*2^p) _).trans
  rw [← sub_mul,abs_mul,abs_of_pos (show (0:ℝ)<2^p by positivity),add_comm]
  exact add_le_add h hy

theorem expSmall_in (h : (arg c).In p z) (N : ℕ) (hb : |z| ≤ 1/8) :
    (expSmall p N c).In p (Real.exp z) := by
  have a := B.accum_in (f:=term p c) (n:=N+1) (x:=fun j => z^j / (j.factorial:ℝ))
    (fun j _ => term_in h j)
  exact a.widen ((mul_le_mul_of_nonneg_right (exp_error_succ N z hb) (by positivity)).trans
    (term_bound h N))

theorem sqSteps_in {b : B} (h : b.In p (Real.exp z)) (s : ℕ) :
    (sqSteps p b s).In p (Real.exp (z*2^s)) := by
  induction s with
  | zero => simpa [sqSteps] using h
  | succ s ih =>
    have hd : (0:ℤ)<2^p := by positivity
    have k := B.Near.reduce (ih.raw ih) hd (le_refl 0) hd.le
    rw [Int.cast_pow, Int.cast_ofNat,two_mul, pow_add, ← mul_assoc,
      mul_div_cancel_right₀ _ (show (2:ℝ)^p ≠ 0 by positivity)] at k
    rw [sqSteps,pow_succ,←mul_assoc,mul_two,Real.exp_add]
    exact k

theorem expQ_in (p N s : ℕ) (n : ℤ) {d : ℤ}
    (hd : 0 < d) (hb : |n| * 8 ≤ d*2^s) :
    (expQ p N s n d).In p (Real.exp ((n:ℝ)/d)) := by
  have hd' : (0:ℤ) < d*2^s := by positivity
  have h : |(n:ℝ)/((d*2^s:ℤ):ℝ)| ≤ 1/8 := by
    have hd'' : (0:ℝ) < ((d*2^s:ℤ):ℝ) := by exact_mod_cast hd'
    rw [abs_div,abs_of_pos hd'',div_le_div_iff₀ hd'' (by norm_num),one_mul]
    exact_mod_cast hb
  have k := sqSteps_in (expSmall_in (floorArg_in p n hd') N h) s
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ←div_div,
    div_mul_cancel₀ _ (show (2:ℝ)^s ≠ 0 by positivity)] at k
  exact k

theorem ecoefQ_in (h : (arg c).In p z) (N k : ℕ) (hb : 2*|z| ≤ (N:ℝ)+1) :
    (ecoefQ p N k c).In p (ecoef k z) := by
  let w := fun j : ℕ => arg ((2:ℤ)^p / ((j:ℤ)+k+1))
  have hw (j : ℕ) : (w j).In p (1/((j:ℝ)+k+1)) := by
    simpa only [w,floorArg, one_mul,Int.cast_one,Int.cast_add,Int.cast_natCast]
      using (floorArg_in p 1 (by positivity : (0:ℤ)< (j:ℤ)+k+1))
  let t := fun j : ℕ => z^j / (j.factorial:ℝ) / ((j:ℝ)+k+1)
  let a := B.accum (fun j => (term p c j).raw (w j)) N
  have hs : a.In (2*p) (∑ j ∈ Finset.range N, t j) := by
    apply B.accum_in
    intro j _
    simpa only [t,mul_one_div] using (term_in h j).raw (hw j)
  have hd : (0:ℤ)<2^p := by positivity
  have k₁ := B.Near.reduce hs hd (le_refl 0) hd.le
  rw [Int.cast_pow, Int.cast_ofNat,two_mul,pow_add,← mul_assoc,
    mul_div_cancel_right₀ _ (show (2:ℝ)^p ≠ 0 by positivity)] at k₁
  let b := a.reduce (2^p) 0
  have h₁ : b.In p (∑ j ∈ Finset.range N, t j) := k₁
  have h₂ : (b.widen (2*(term p c N).mag)).In p (ecoef k z * k.factorial) := by
    apply h₁.widen
    have hk : (0:ℝ)< k.factorial := by positivity
    have e := ecoef_error k N z hb
    rw [← mul_div_cancel_right₀ (ecoef k z) hk.ne', ← sub_div, abs_div,abs_of_pos hk,
      div_le_div_iff_of_pos_right hk] at e
    rw [Int.cast_mul, Int.cast_ofNat]
    apply (mul_le_mul_of_nonneg_right e (by positivity)).trans
    rw [mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (term_bound h N) (by norm_num)
  have h₃ := B.Near.reduce h₂ (by positivity : (0:ℤ)<k.factorial) (le_refl 0) (by positivity)
  rw [Int.cast_natCast, mul_right_comm, mul_div_cancel_right₀ _ (by positivity)] at h₃
  exact h₃

#print axioms expQ_in
#print axioms ecoefQ_in
end HHQ
