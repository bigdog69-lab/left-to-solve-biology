import HHEncloseScale
import HHEncloseScaleExact

/-! All four directed-division inequalities are checked at all temporal
degrees at once. Each intermediate stays far below the first carry bit. -/
namespace HHQ.Pack
set_option exponentiation.threshold 512

def Lanes (n x : ℕ) (f : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ i < n, digit x i = f i ∧ f i < L

variable {n x y a b c d : ℕ} {f g : ℕ → ℕ}

theorem Lanes.input (h : ∀ i < n, digit x i < a) : Lanes n x (digit x) a :=
  fun i hi => ⟨rfl,h i hi⟩

theorem Lanes.const (ha : d < a) (hb : a ≤ base) :
    Lanes n (rep n d) (fun _ => d) a :=
  fun i hi => ⟨digit_rep (ha.trans_le hb) hi,ha⟩

theorem Lanes.sum (hx : Lanes n x f a) (hy : Lanes n y g b) (hl : a+b ≤ base) :
    Lanes n (x+y) (fun i => f i + g i) (a+b) := by
  intro i hi
  refine ⟨?_, Nat.add_lt_add (hx i hi).2 (hy i hi).2⟩
  rw [digit_add,(hx i hi).1,(hy i hi).1]
  intro j hj
  have jn := hj.trans_lt hi
  rw [(hx j jn).1,(hy j jn).1]
  exact (Nat.add_lt_add (hx j jn).2 (hy j jn).2).trans_le hl

theorem Lanes.times (hx : Lanes n x f a) (hd : d < b) (hl : a*b ≤ base) :
    Lanes n (x*d) (fun i => f i*d) (a*b) := by
  intro i hi
  refine ⟨?_, Nat.mul_lt_mul_of_lt_of_lt (hx i hi).2 hd⟩
  rw [digit_mul_const,(hx i hi).1]
  intro j hj
  have jn := hj.trans_lt hi
  rw [(hx j jn).1]
  exact (Nat.mul_lt_mul_of_lt_of_lt (hx j jn).2 hd).trans_le hl

theorem Lanes.deg (hx : Lanes n x f a) (hn : n < 64) (hl : a*64 ≤ base) :
    Lanes n (mulDegree n x) (fun i => f i*(i+1)) (a*64) := by
  intro i hi
  refine ⟨?_, Nat.mul_lt_mul_of_lt_of_lt (hx i hi).2 (by omega)⟩
  rw [digit_mulDegree hn hi,(hx i hi).1]
  intro j hj
  rw [(hx j hj).1]
  exact (Nat.mul_lt_mul_of_lt_of_lt (hx j hj).2 (by omega : j+1 < 64)).trans_le hl

theorem Lanes.cmp (hx : Lanes n x f a) (hy : Lanes n y g b)
    (ha : a ≤ 2^478) (hb : b ≤ 2^478)
    (he : leN n x y = true) (k : ℕ) (hk : k < n) : f k ≤ g k := by
  rw [← (hx k hk).1,← (hy k hk).1]
  apply leN_ok he _ k hk
  intro i hi
  rw [(hx i hi).1,(hy i hi).1]
  exact ⟨(hx i hi).2.trans_le ha,(hy i hi).2.trans_le hb⟩

theorem scaleCheck_ok {n step den : ℕ} {x y : Pack} (hn : n < 64)
    (hstep : 0 < step ∧ step < 2^64) (hd : 0 < den ∧ den < 2^64)
    (hx : Light x n) (hy : Light y n)
    (he : scaleCheck n step den x y = true) (k : ℕ) (hk : k<n) :
    (x.atB k).scale step (((k:ℤ)+1)*den) = y.atB k := by
  let z := flag n x.pos x.neg x.rad
  have s (i : ℕ) (hi : i < n) : digit x.pos i < 2^477 ∧ digit x.neg i < 2^477 ∧
      digit x.rad i < 2^477 := by
    have h := hx i hi
    omega
  have zf (i : ℕ) (hi : i < n) : digit z i = if digit x.pos i = digit x.neg i ∧
      digit x.rad i = 0 then 0 else 1 := digit_flag s hi
  have zp (i : ℕ) (hi : i < n) : digit z i < 2 := by rw [zf i hi]; split <;> decide
  have ha := Lanes.input (n:=n) (x:=x.pos) (a:=2^300) (fun i hi => (hx i hi).1)
  have hb := Lanes.input (n:=n) (x:=x.neg) (a:=2^300) (fun i hi => (hx i hi).2.1)
  have hc := Lanes.input (n:=n) (x:=x.rad) (a:=2^300) (fun i hi => (hx i hi).2.2)
  have ya := Lanes.input (n:=n) (x:=y.pos) (a:=2^300) (fun i hi => (hy i hi).1)
  have yb := Lanes.input (n:=n) (x:=y.neg) (a:=2^300) (fun i hi => (hy i hi).2.1)
  have yc := Lanes.input (n:=n) (x:=y.rad) (a:=2^300) (fun i hi => (hy i hi).2.2)
  have d := (Lanes.const (n:=n) hd.2 (by unfold base; decide +kernel)).deg hn
    (by unfold base; decide +kernel)
  have one := Lanes.const (n:=n) (by decide : 1 < 2) (by unfold base; decide +kernel)
  have t := (((Lanes.input zp).deg hn (by unfold base; decide +kernel))).times
    (by omega : 2*den < 2^65) (by unfold base; decide +kernel)
  have a := (ha.times hstep.2 (by unfold base; decide +kernel)).sum
    ((yb.deg hn (by unfold base; decide +kernel)).times hd.2 (by unfold base; decide +kernel))
    (by unfold base; decide +kernel)
  have b := (hb.times hstep.2 (by unfold base; decide +kernel)).sum
    ((ya.deg hn (by unfold base; decide +kernel)).times hd.2 (by unfold base; decide +kernel))
    (by unfold base; decide +kernel)
  have c := (hc.times hstep.2 (by unfold base; decide +kernel)).sum t (by unfold base; decide +kernel)
  have r := (yc.deg hn (by unfold base; decide +kernel)).times hd.2 (by unfold base; decide +kernel)
  simp only [scaleCheck,Bool.and_eq_true] at he
  have h₁ := b.cmp a (by decide +kernel) (by decide +kernel) he.1.1.1 k hk
  have h₂ := (a.sum one (by unfold base; decide +kernel)).cmp
    (b.sum d (by unfold base; decide +kernel)) (by decide +kernel) (by decide +kernel) he.1.1.2 k hk
  have h₃ := r.cmp c (by decide +kernel) (by decide +kernel) he.1.2 k hk
  have h₄ := (c.sum one (by unfold base; decide +kernel)).cmp
    (r.sum d (by unfold base; decide +kernel)) (by decide +kernel) (by decide +kernel) he.2 k hk
  have de : (((k+1)*den:ℕ):ℤ) = ((k:ℤ)+1)*den := by push_cast; rfl
  rw [←de]
  apply scaled_exact hstep.1 (Nat.mul_pos (by omega) hd.1) (zf k hk)
  · simpa only [mul_assoc] using h₁
  · simpa only [mul_assoc,mul_comm den (k+1)] using h₂
  · simpa only [mul_assoc,mul_left_comm (k+1) 2] using h₃
  · simpa only [mul_assoc,mul_left_comm (k+1) 2,mul_comm den (k+1)] using h₄

#print axioms scaleCheck_ok
end HHQ.Pack
