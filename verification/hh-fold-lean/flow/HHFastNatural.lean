import HHFastNat

/-! Correctness of the natural-number recurrence. The centers are rounded
down after a single division. In the subtraction branch clipping the
center to zero preserves the bound by positivity of the exact moment. -/
namespace HHQ.NBall
open HHRate

variable {p : ℕ} {x y : ℝ} {e q : NBall}

theorem clipped {a b r : ℕ} (h : |x - ((a:ℝ)-b)| ≤ (r:ℝ)) (hx : 0 ≤ x) :
    |x - ((a-b:ℕ):ℝ)| ≤ (r:ℝ) := by
  rcases le_total b a with l|l
  · rwa [Nat.cast_sub l]
  · rw [Nat.sub_eq_zero_of_le l,Nat.cast_zero,sub_zero,abs_of_nonneg hx]
    have hb : (a:ℝ) ≤ b := by exact_mod_cast l
    linarith [(abs_le.mp h).2]

theorem reduce {a b r d : ℕ} (h : |x - ((a:ℝ)-b)| ≤ (r:ℝ)) (hx : 0 ≤ x) (hd : 0 < d) :
    (NBall.mk ((a-b)/d) (r/d+2)).box.Near (x/d) := by
  have z := clipped h hx
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  have hd'' : (0:ℝ) < d := by exact_mod_cast hd
  have l := B.floor_down (↑(a-b:ℕ)) hd'
  have u := B.floor_up (↑(a-b:ℕ)) hd'
  have w := B.floor_up (↑r) hd'
  rw [← Int.natCast_ediv] at l u w
  simp only [Int.cast_natCast] at l u w
  simp only [B.Near,box,Int.cast_natCast,Nat.cast_add,Nat.cast_ofNat,abs_le,le_sub_iff_add_le,
    sub_le_iff_le_add, le_div_iff₀ hd'', div_le_iff₀ hd'']
  obtain ⟨zl,zu⟩ := abs_le.mp z
  simp only [Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
  constructor <;> linarith

theorem clip_in {a : B} (h : a.In p x) (hx : 0 ≤ x) : (clip a).box.In p x := by
  have hr := h.radius
  have hr' : (0:ℤ) ≤ a.r := by exact_mod_cast hr
  simp only [B.In,B.Near,clip,box,Int.toNat_of_nonneg hr']
  by_cases ha : (0:ℤ) ≤ a.c
  · rw [Int.toNat_of_nonneg ha]
    exact h
  · have ht : a.c.toNat = 0 := by omega
    have ht' : (a.c:ℝ) < 0 := by exact_mod_cast lt_of_not_ge ha
    rw [ht,Nat.cast_zero,Int.cast_zero,sub_zero,abs_of_nonneg (by positivity)]
    linarith [(abs_le.mp h).2]

theorem advance_in {a b d j : ℕ} (he : e.box.In p x) (hq : q.box.In p y)
    (hd : 0 < d) (hj : 0 < j) (hz : 0 ≤ x - (((a:ℝ)-b)/d)*y) :
    (advance e a b d j q).box.In p ((x-(((a:ℝ)-b)/d)*y)/j) := by
  have ad : (0:ℝ) < d := by exact_mod_cast hd
  have aj : (0:ℝ) < j := by exact_mod_cast hj
  have eq : (x-(((a:ℝ)-b)/d)*y)/j * 2^p =
      ((d:ℝ)*(x-(((a:ℝ)-b)/d)*y)*2^p)/↑(j*d:ℕ) := by
    push_cast
    field_simp
  rw [B.In,eq]
  apply reduce _ (by positivity) (mul_pos hj hd)
  simp only [B.In,B.Near,box,Int.cast_natCast,abs_le] at he hq
  have l := (mul_le_mul_of_nonneg_left he.1 ad.le)
  have u := (mul_le_mul_of_nonneg_left he.2 ad.le)
  have al := mul_le_mul_of_nonneg_left hq.1 (Nat.cast_nonneg (α:=ℝ) a)
  have au := mul_le_mul_of_nonneg_left hq.2 (Nat.cast_nonneg (α:=ℝ) a)
  have bl := mul_le_mul_of_nonneg_left hq.1 (Nat.cast_nonneg (α:=ℝ) b)
  have bu := mul_le_mul_of_nonneg_left hq.2 (Nat.cast_nonneg (α:=ℝ) b)
  rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ ad.ne']
  push_cast
  rw [abs_le]
  constructor <;> linarith only [l,u,al,au,bl,bu]

theorem reverse_in {a b d : ℕ} {u : ℝ} (he : e.box.In p (Real.exp u))
    (hd : 0 < d) (hz : u = ((a:ℝ)-b)/d) (N i : ℕ) (hi : i ≤ N) :
    (reverse p e a b d N i).box.In p (radMoment (N-i) u) := by
  induction i with
  | zero =>
    rw [reverse,Nat.sub_zero]
    have h := (B.in_iff.mp he).2
    simp only [box,B.hi,Int.cast_add,Int.cast_natCast] at h
    obtain ⟨lo,up⟩ := radMoment_bounds N u
    simp only [box,B.In,B.Near,Int.cast_natCast,Int.cast_zero,Nat.cast_zero,sub_zero,
      abs_of_nonneg (show 0 ≤ radMoment N u * 2^p by positivity)]
    rw [Nat.cast_max,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add]
    apply (mul_le_mul_of_nonneg_right up (show 0 ≤ (2:ℝ)^p by positivity)).trans
    rw [max_mul_of_nonneg _ _ (by positivity),one_mul]
    exact max_le_max le_rfl h
  | succ i ih =>
    have j : 0 < N-i := by omega
    have hl : 0 ≤ Real.exp u - (((a:ℝ)-b)/d) * radMoment (N-i) u := by
      have l := (radMoment_bounds (N-(i+1)) u).1
      rw [radMoment_step,show N-(i+1)+1=N-i by omega] at l
      rw [← hz]
      rw [le_div_iff₀ (by positivity),zero_mul] at l
      exact l
    rw [reverse,radMoment_step,show N-(i+1)+1=N-i by omega,
      show ((N-(i+1):ℕ):ℝ)+1 = ↑(N-i:ℕ) by exact_mod_cast (by omega : N-(i+1)+1 = N-i)]
    have h := advance_in he (ih (by omega)) hd j hl
    rw [← hz] at h
    exact h

theorem divide_in {x : ℝ} {a : NBall} {d : ℕ} (h : a.box.In p x)
    (hx : 0 ≤ x) (hd : 0 < d) : (NBall.mk (a.c/d) (a.r/d+2)).box.In p (x/d) := by
  have h' : |x*2^p - ((a.c:ℝ) - ↑(0:ℕ))| ≤ a.r := by
    simpa [B.In,B.Near,box] using h
  rw [B.In,div_mul_eq_mul_div]
  simpa using reduce h' (by positivity) hd

theorem moment_in {q : B} {n : ℤ} {d : ℕ} (hd : 0 < d) (he : q.In p (Real.exp (n/d)))
    (N k : ℕ) (hk : k ≤ N) : (moment p q n d N k).box.In p (ecoef k (n/d)) := by
  have h : (n:ℝ)/d = ((n.toNat:ℝ)-↑(-n).toNat)/d := by
    congr 1
    exact_mod_cast (by omega : n = ↑n.toNat - ↑(-n).toNat)
  have hm := reverse_in (clip_in he (Real.exp_pos _).le) hd h N (N-k) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hk] at hm
  rw [ecoef_radMoment]
  exact divide_in hm (radMoment_bounds k _).1 (by positivity)

end HHQ.NBall

namespace HHQ.Piece
open HHRate
variable {w : Piece} {p : ℕ} {a v : ℤ} {u : ℝ}

private theorem ecoNat_in (h : |a*2^p-v| * 8 ≤ 10 * 2^p * 2^w.expS) (k : ℕ) :
    (w.ecoNat p a v k).In (p+64) (ecoef k ((↑(a*2^p-v:ℤ):ℝ)/↑(10*2^p:ℤ))) := by
  have hd : (0:ℤ)<10*2^p := by positivity
  unfold ecoNat
  split
  · rename_i hk
    have deq : (↑(10*2^p:ℤ):ℝ) = ↑(10*2^p:ℕ) := by push_cast; rfl
    rw [deq]
    apply NBall.moment_in (by positivity) _ _ _ hk
    rw [← deq]
    exact Fast.expQ_in _ _ _ _ hd h
  · exact momentQ_in (floorArg_in _ _ hd) (expQ_in _ _ _ _ hd h) _ _ (le_max_left _ _)

private theorem cover (h : w.ok p a 10) (hu : (w.lo:ℝ) ≤ u*2^p ∧ u*2^p ≤ w.hi) (k : ℕ) :
    (B.enclose (w.ecoNat p a w.hi k) (w.ecoNat p a w.lo k) 64).In p
      (ecoef k (((a:ℝ)-u)/10)) := by
  have hp : (0:ℝ) < 2^p := by positivity
  apply B.enclose_in (ecoNat_in (w:=w) h.2 k) (ecoNat_in (w:=w) h.1 k)
  all_goals
    apply ecoef_mono
    push_cast
    rw [mul_comm (10:ℝ), ← div_div,div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<10)]
  · rw [div_le_iff₀ hp]
    linarith [hu.2]
  · rw [le_div_iff₀ hp]
    linarith [hu.1]

theorem Valid.enNat (h : w.Valid p) (hu : (w.lo:ℝ) ≤ u*2^p ∧ u*2^p ≤ w.hi) (k : ℕ) :
    (w.enNat p k).In p (ecoef k ((10-u)/10)) := by
  simpa only [Piece.enNat,Int.cast_ofNat] using cover h.1 hu k

theorem Valid.emNat (h : w.Valid p) (hu : (w.lo:ℝ) ≤ u*2^p ∧ u*2^p ≤ w.hi) (k : ℕ) :
    (w.emNat p k).In p (ecoef k ((25-u)/10)) := by
  simpa only [Piece.emNat,Int.cast_ofNat] using cover h.2.1 hu k

variable {d : ℤ}

private theorem limitsNat (hd : 0 < d) (hu : (w.lo:ℝ) ≤ u*2^p ∧ u*2^p ≤ w.hi) :
    (↑(a*2^p-w.hi:ℤ):ℝ)/↑(d*2^p:ℤ) ≤ ((a:ℝ)-u)/d ∧
    ((a:ℝ)-u)/d ≤ (↑(a*2^p-w.lo:ℤ):ℝ)/↑(d*2^p:ℤ) := by
  have hp : (0:ℝ) < 2^p := by positivity
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  push_cast
  rw [mul_comm (d:ℝ), ← div_div, ← div_div,div_le_div_iff_of_pos_right hd',
    div_le_div_iff_of_pos_right hd',div_le_iff₀ hp,le_div_iff₀ hp]
  constructor <;> linarith [hu.1,hu.2]

theorem ok.exNat_in (h : w.ok p a d) (hd : 0 < d)
    (hu : (w.lo:ℝ) ≤ u*2^p ∧ u*2^p ≤ w.hi) :
    (w.exNat p a d).In p (Real.exp (((a:ℝ)-u)/d)) := by
  have h' := limitsNat (a:=a) hd hu
  have hd' : (0:ℤ)<d*2^p := by positivity
  exact B.enclose_in (Fast.expQ_in _ _ _ _ hd' h.2) (Fast.expQ_in _ _ _ _ hd' h.1)
    (Real.exp_le_exp.mpr h'.1) (Real.exp_le_exp.mpr h'.2)

namespace Valid
variable (h : w.Valid p) (hu : (w.lo:ℝ) ≤ u*2^p ∧ u*2^p ≤ w.hi)
include h hu

theorem xhNat : (w.xhNat p).In p (Real.exp ((30-u)/10)) := by
  simpa only [Piece.xhNat,Int.cast_ofNat] using h.2.2.1.exNat_in (by decide) hu

theorem bnNat : (w.bnNat p).In p (Real.exp (-u/80)) := by
  simpa only [Piece.bnNat,Int.cast_ofNat,Int.cast_zero,zero_sub] using h.2.2.2.1.exNat_in (by decide) hu

theorem bmNat : (w.bmNat p).In p (Real.exp (-u/18)) := by
  simpa only [Piece.bmNat,Int.cast_ofNat,Int.cast_zero,zero_sub] using h.2.2.2.2.1.exNat_in (by decide) hu

theorem ahNat : (w.ahNat p).In p (Real.exp (-u/20)) := by
  simpa only [Piece.ahNat,Int.cast_ofNat,Int.cast_zero,zero_sub] using h.2.2.2.2.2.exNat_in (by decide) hu

end Valid
#print axioms Valid.xhNat
#print axioms Valid.enNat
#print axioms Valid.emNat
end HHQ.Piece
