import HHDyadicPiece

/-! Exact rational arguments in the Taylor series of exp. The positive and
negative parts use natural arithmetic, with a uniform two-unit error per
term after argument reduction. -/
namespace HHQ.Fast
open HHRate

abbrev Signed := ℕ × ℕ

def ball (q : Signed) : B := ⟨(q.1:ℤ) - q.2, 2⟩

def terms (p a b d : ℕ) : ℕ → Signed
  | 0 => (2^p,0)
  | j+1 =>
    let v := terms p a b d j
    ((a*v.1 + b*v.2)/((j+1)*d), (a*v.2 + b*v.1)/((j+1)*d))

def sums (f : ℕ → Signed) : ℕ → Signed
  | 0 => (0,0)
  | j+1 =>
    let v := sums f j
    (v.1 + (f j).1,v.2 + (f j).2)

def small (p N : ℕ) (n d : ℤ) : B :=
  let f := terms p n.toNat (-n).toNat d.toNat
  let q := sums f (N+1)
  B.widen ⟨(q.1:ℤ) - q.2, ↑(2*(N+1):ℕ)⟩ (ball (f N)).mag

def expQ (p N s : ℕ) (n d : ℤ) : B :=
  sqSteps p (small p N n (d*2^s)) s

private theorem floor_diff {a b d : ℕ} (hd : 0 < d) :
    |((a:ℝ)-b)/d - (↑(a/d) - (↑(b/d):ℝ))| ≤ 1 := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  have hd'' : (0:ℝ) < d := by exact_mod_cast hd
  have al := B.floor_down a hd'
  have au := B.floor_up a hd'
  have bl := B.floor_down b hd'
  have bu := B.floor_up b hd'
  rw [← Int.natCast_ediv] at al au bl bu
  simp only [Int.cast_natCast] at al au bl bu
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hd'',div_le_iff₀ hd'']
  constructor <;> linarith

private theorem step {p a b d j : ℕ} {x z : ℝ} {t : Signed}
    (hz : z = ((a:ℝ)-b)/d) (hd : 0 < d) (hb : |z| ≤ 1/8)
    (h : (ball t).In p x) :
    (ball ((a*t.1 + b*t.2)/((j+1)*d), (a*t.2 + b*t.1)/((j+1)*d))).In p
      (x*z/((j:ℝ)+1)) := by
  have l := floor_diff (a:=a*t.1 + b*t.2) (b:=a*t.2 + b*t.1)
    (show 0 < (j+1)*d by positivity)
  have h₁ : |x*2^p-((t.1:ℝ)-t.2)| ≤ 2 := by
    simpa only [B.In,B.Near,ball,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] using h
  have h₂ : (0:ℝ) < d := by exact_mod_cast hd
  have h₃ : 0 < (j:ℝ)+1 := by positivity
  have h₄ : |(x*2^p-((t.1:ℝ)-t.2))*z/((j:ℝ)+1)| ≤ 1 := by
    rw [abs_div,abs_mul,abs_of_pos h₃,div_le_iff₀ h₃]
    exact (mul_le_mul h₁ hb (abs_nonneg _) (by norm_num)).trans (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
  have eq : x*z/((j:ℝ)+1)*2^p =
      (x*2^p-((t.1:ℝ)-t.2))*z/((j:ℝ)+1) +
      (↑(a*t.1+b*t.2:ℕ)-↑(a*t.2+b*t.1:ℕ))/↑((j+1)*d:ℕ) := by
    rw [hz]
    push_cast
    field_simp
    ring
  simp only [B.In,B.Near,ball,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
  rw [eq,add_sub_assoc]
  exact (abs_add_le _ _).trans ((add_le_add h₄ l).trans (by norm_num))

private theorem terms_in {p a b d : ℕ} {z : ℝ}
    (hz : z = ((a:ℝ)-b)/d) (hd : 0 < d) (hb : |z| ≤ 1/8) (j : ℕ) :
    (ball (terms p a b d j)).In p (z^j / (j.factorial:ℝ)) := by
  induction j with
  | zero => simp [terms,B.In,B.Near,ball]
  | succ j ih =>
    rw [terms]
    convert step (j:=j) hz hd hb ih using 1
    rw [pow_succ,Nat.factorial_succ]
    push_cast
    field_simp

private theorem sums_eq (f : ℕ → Signed) (n : ℕ) :
    B.accum (fun j => ball (f j)) n =
      ⟨((sums f n).1:ℤ) - (sums f n).2, ↑(2*n:ℕ)⟩ := by
  induction n with
  | zero => simp [sums,B.accum,B.zero]
  | succ n ih =>
    rw [B.accum,ih,sums]
    simp only [B.add,ball,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,B.mk.injEq]
    constructor <;> ring

theorem small_in (p N : ℕ) (n : ℤ) {d : ℤ} (hd : 0 < d) (hb : |(n:ℝ)/d| ≤ 1/8) :
    (small p N n d).In p (Real.exp ((n:ℝ)/d)) := by
  have hz : (n:ℝ)/d = ((n.toNat:ℝ)-↑(-n).toNat)/↑d.toNat := by
    congr 1
    · exact_mod_cast (by omega : n = ↑n.toNat - ↑(-n).toNat)
    · exact_mod_cast (by omega : d = ↑d.toNat)
  have ht := terms_in (p:=p) hz (by omega) hb
  have h := B.accum_in (f:=fun j => ball (terms p n.toNat (-n).toNat d.toNat j)) (n:=N+1)
    (x:=fun j => ((n:ℝ)/d)^j / (j.factorial:ℝ)) (fun j _ => ht j)
  rw [sums_eq] at h
  apply h.widen
  have m := B.Near.mag (ht N)
  exact (mul_le_mul_of_nonneg_right (exp_error_succ N _ hb) (by positivity)).trans (by
    simpa only [abs_mul,abs_div,abs_pow,abs_of_pos (show (0:ℝ)<2 by norm_num),
      abs_of_nonneg (Nat.cast_nonneg N.factorial : (0:ℝ) ≤ _)] using m)

theorem expQ_in (p N s : ℕ) (n : ℤ) {d : ℤ} (hd : 0 < d) (hb : |n| * 8 ≤ d*2^s) :
    (expQ p N s n d).In p (Real.exp ((n:ℝ)/d)) := by
  have hd' : (0:ℤ) < d*2^s := by positivity
  have h : |(n:ℝ)/((d*2^s:ℤ):ℝ)| ≤ 1/8 := by
    have hd'' : (0:ℝ) < ((d*2^s:ℤ):ℝ) := by exact_mod_cast hd'
    rw [abs_div,abs_of_pos hd'',div_le_div_iff₀ hd'' (by norm_num),one_mul]
    exact_mod_cast hb
  have k := sqSteps_in (small_in p N n hd' h) s
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← div_div,
    div_mul_cancel₀ _ (show (2:ℝ)^s ≠ 0 by positivity)] at k
  exact k

#print axioms expQ_in
end HHQ.Fast
