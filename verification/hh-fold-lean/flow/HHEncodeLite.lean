import HHEncodeFactor

/-! Division by sixteen on signed canonical packets. The positive
part is floored and the negative part rounded upward. Radii widen only
for nonzero balls. The low scalar digit then cancels exactly. -/
namespace HHQ.Pack
open HHTrial
set_option exponentiation.threshold 512

def sixteenth (n : ℕ) (q : Pack) : Pack :=
  ⟨right n q.pos 4, right n (q.neg + rep n 15) 4, radii n 4 q⟩

def Vec.scale16 (n : ℕ) (x : Vec) : Vec :=
  let q := sixteenth n x.val
  ⟨q,x.ok && small n q⟩

def Vec.dropLow (x : Vec) : Vec :=
  let clear := fun z : ℕ => z / base * base
  ⟨⟨clear x.val.pos,clear x.val.neg,clear x.val.rad⟩,x.ok⟩

def Vec.raised (n p : ℕ) (z : Vec) : ℕ → Vec
  | 0 => z
  | i+1 => mul n p z (raised n p z i)

def Vec.atDelta (n p : ℕ) (r : Series) (z : Vec) : Vec :=
  let q := raised n p z
  let a := fun j => r (j+1)
  let v := vdot n p a (fun i => (q i).val) (n-1)
  ⟨(weight (r 0)).plus v, fits (r 0) && check a (n-1) &&
    (List.range (n-1)).all (fun i => (q i).ok) && small n v⟩

def Vec4.fast (N p : ℕ) (r : Series) (u : Vec4) : Vec4 :=
  let z := (Vec.scale16 N ⟨u.val.1.1,u.ok⟩).dropLow
  let e := Vec.scale16 N ⟨u.val.1.2,u.ok⟩
  let b := Vec.scale16 N ⟨u.val.2.1,u.ok⟩
  let w := Vec.scale16 N ⟨u.val.2.2,u.ok⟩
  let f := Vec.atDelta N p r z
  let g := Vec.atDelta N p (D.dr r) z
  let h := Vec.atDelta N p (D.dr (D.dr r)) z
  join f (Vec.mul N p g e) (Vec.mul N p g b)
    (Vec.add N (Vec.mul N p g w) (Vec.mul N p (Vec.mul N p h b) e))

private theorem centers (a : B) :
    a.c.toNat / 16 = (a.scale 1 16).c.toNat ∧
    ((-a.c).toNat + 15) / 16 = (-(a.scale 1 16).c).toNat := by
  simp only [B.scale,B.reduce,B.zero,mul_one,abs_one,add_zero,Bool.and_eq_true,beq_iff_eq]
  split <;> simp only <;> omega

private theorem equalRad (a : B) : (a.rnd 4).r = (a.scale 1 16).r := by
  norm_num [B.scale,B.rnd,B.reduce]
  split <;> rfl

theorem Vec.scale16_is {n : ℕ} {x : Vec} {f : Series} (hx : x.Is f n) :
    (scale16 n x).Is (fun i => (f i).scale 1 16) n := by
  intro h k hk
  simp only [scale16,Bool.and_eq_true] at h
  have b := hx h.1
  obtain ⟨hp,hn,_⟩ := b k hk
  have bound' : bound < 2^477 := by decide +kernel
  have ht (i : ℕ) (hi : i < n) := (b i hi).2.2.2
  have hl (i : ℕ) (hi : i < n) :
      digit x.val.pos i < 2^477 ∧ digit x.val.neg i < 2^477 ∧ digit x.val.rad i < 2^477 :=
    ⟨(ht i hi).1.trans_lt bound',(ht i hi).2.1.trans_lt bound',(ht i hi).2.2.trans_lt bound'⟩
  have ad : digit (x.val.neg + rep n 15) k = digit x.val.neg k + 15 := by
    rw [digit_add,digit_rep (by decide : 15 < base) hk]
    intro i hi
    rw [digit_rep (by decide : 15 < base) (hi.trans_lt hk)]
    exact (Nat.add_le_add_right (ht i (hi.trans_lt hk)).2.1 15).trans_lt (by decide +kernel)
  refine ⟨?_,?_,?_,small_ok h.2 k hk⟩
  · simp only [scale16,sixteenth,digit_right (by decide : 4 ≤ 480) hk,hp]
    exact (centers _).1
  · simp only [scale16,sixteenth,digit_right (by decide : 4 ≤ 480) hk,ad,hn]
    exact (centers _).2
  · simp only [scale16,sixteenth,digit_radii (by decide : 4 ≤ 192) hl hk,is_atB b hk,equalRad]

private theorem clear_digit (z k : ℕ) :
    digit (z/base*base) k = if k = 0 then 0 else digit z k := by
  cases k with
  | zero => simp [digit_zero]
  | succ k =>
    rw [digit_succ,digit_succ z,Nat.mul_div_cancel _ (by unfold base; positivity)]
    simp

theorem Vec.dropLow_is {n : ℕ} {x : Vec} {f : Series} (hx : x.Is f n) :
    x.dropLow.Is (fun i => if i = 0 then B.zero else f i) n := by
  intro h k hk
  by_cases e : k = 0
  · simp [dropLow,clear_digit,e,B.zero]
  · simpa only [dropLow,clear_digit,e,↓reduceIte] using hx h k hk

theorem Vec.raised_is {n p : ℕ} {z : Vec} {u : Series}
    (hp : p ≤ 192) (hn : n ≤ 1024) (hz : z.Is (delta u) n) (i : ℕ) :
    (raised n p z i).Is (powers p u i) n := by
  induction i with
  | zero => exact hz
  | succ i ih =>
    rw [raised,powers_shift]
    exact mul_is hp hn hz ih

theorem Vec.atDelta_is {n p : ℕ} {z : Vec} {u : Series}
    (hp : p ≤ 192) (hn : n < 1024) (r : Series) (hz : z.Is (delta u) n) :
    (atDelta n p r z).Is (HHTrial.rate p r u) n := by
  intro h
  simp only [atDelta,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  have e := is_vdot (n:=n) (p:=p) (m:=n-1) (q:=fun i => (raised n p z i).val)
    (r:=fun j => r (j+1)) (z:=powers p u) hp (by omega) h.1.1.2
    (fun i hi => raised_is hp hn.le hz i (h.1.2 i hi)) h.2
  have s := is_prepend (f:=allDots (n-1) p r u) h.1.1.1 e (allDots_zero _ _ _ _)
  intro k hk
  have t := s k hk
  dsimp only at t
  rw [allDots_eq p r u (show k ≤ n-1 by omega)] at t
  exact t

theorem Vec4.fast_is {N p : ℕ} {u : Vec4} {U : ℕ → D}
    (hp : p ≤ 192) (hn : N < 1024) (r : Series) (hu : u.Is U N) :
    (fast N p r u).Is (D.factored p r U) N := by
  have z : (Vec.scale16 N ⟨u.val.1.1,u.ok⟩).dropLow.Is
      (delta (fun i => (U i).1.1)) N := by
    apply Vec.dropLow_is (f:=fun i => ((U i).1.1).scale 1 16)
    exact Vec.scale16_is (f:=fun i => (U i).1.1) (fun e => (hu e).1)
  have e : (Vec.scale16 N ⟨u.val.1.2,u.ok⟩).Is (fun i => (D.delta U i).1.2) N := by
    have a := Vec.scale16_is (n:=N) (x:=⟨u.val.1.2,u.ok⟩)
      (f:=fun i => (U i).1.2) (fun e => (hu e).2.1)
    convert a using 2
    unfold D.delta; dsimp only; split <;> rfl
  have b : (Vec.scale16 N ⟨u.val.2.1,u.ok⟩).Is (fun i => (D.delta U i).2.1) N := by
    have a := Vec.scale16_is (n:=N) (x:=⟨u.val.2.1,u.ok⟩)
      (f:=fun i => (U i).2.1) (fun e => (hu e).2.2.1)
    convert a using 2
    unfold D.delta; dsimp only; split <;> rfl
  have w : (Vec.scale16 N ⟨u.val.2.2,u.ok⟩).Is (fun i => (D.delta U i).2.2) N := by
    have a := Vec.scale16_is (n:=N) (x:=⟨u.val.2.2,u.ok⟩)
      (f:=fun i => (U i).2.2) (fun e => (hu e).2.2.2)
    convert a using 2
    unfold D.delta; dsimp only; split <;> rfl
  have f := Vec.atDelta_is hp hn r z
  have g := Vec.atDelta_is hp hn (D.dr r) z
  have h := Vec.atDelta_is hp hn (D.dr (D.dr r)) z
  exact join_is f (Vec.mul_is hp hn.le g e) (Vec.mul_is hp hn.le g b)
    (Vec.add_is (Vec.mul_is hp hn.le g w) (Vec.mul_is hp hn.le (Vec.mul_is hp hn.le h b) e))

#print axioms Vec4.fast_is
end HHQ.Pack
