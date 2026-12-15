import HHDyadicRate
import HHDyadicRebox
import HHRateMoment

/-!
# A shared table for all orders of the exponential moments

Reverse the integration-by-parts recurrence. At the top index we use a
rough enclosure. Descending multiplies its effect by a product with
factorial denominator. All these roundings are enclosed in integer balls.
-/
namespace HHQ
open HHRate

def reverseMoment (p : ℕ) (z e : B) (N : ℕ) : ℕ → B
  | 0 => B.lohi 0 (max (2^p) e.hi)
  | i+1 =>
    let y := reverseMoment p z e N i
    (e.sub (z.mul y p)).reduce ((N:ℤ)-i) 0

def momentQ (p : ℕ) (z e : B) (N k : ℕ) : B :=
  (reverseMoment p z e N (N-k)).reduce (k.factorial:ℤ) 0

variable {p : ℕ} {z e : B} {u : ℝ}

theorem B.In.divInt {d : ℤ} (h : z.In p u) (hd : 0 < d) :
    (z.reduce d 0).In p (u / (d:ℝ)) := by
  rw [B.In,div_mul_eq_mul_div]
  exact B.Near.reduce h hd le_rfl hd.le

theorem reverseMoment_in (h : z.In p u) (he : e.In p (Real.exp u))
    (N i : ℕ) (hi : i ≤ N) :
    (reverseMoment p z e N i).In p (radMoment (N-i) u) := by
  induction i with
  | zero =>
    rw [reverseMoment,Nat.sub_zero]
    obtain ⟨hl,hu⟩ := radMoment_bounds N u
    apply B.Near.lohi
    · simp only [Int.cast_zero]
      exact mul_nonneg hl (by positivity)
    · rw [Int.cast_max,Int.cast_pow,Int.cast_ofNat]
      apply (mul_le_mul_of_nonneg_right hu (by positivity)).trans
      rw [max_mul_of_nonneg _ _ (by positivity),one_mul]
      exact max_le_max le_rfl (B.in_iff.mp he).2
  | succ i ih =>
    have a := he.sub (h.mul (ih (by omega)))
    have b := a.divInt (by omega : (0:ℤ) < (N:ℤ)-i)
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at b
    rw [reverseMoment,radMoment_step]
    rw [Nat.cast_sub hi,Nat.cast_succ,show N-(i+1)+1=N-i by omega,
      show (N:ℝ) - (↑i+1)+1=N-i by ring]
    exact b

theorem momentQ_in (h : z.In p u) (he : e.In p (Real.exp u))
    (N k : ℕ) (hk : k ≤ N) : (momentQ p z e N k).In p (ecoef k u) := by
  have a := (reverseMoment_in h he N (N-k) (Nat.sub_le _ _)).divInt
    (by positivity : (0:ℤ) < k.factorial)
  rw [Nat.sub_sub_self hk,Int.cast_natCast] at a
  rw [ecoef_radMoment]
  exact a

#print axioms momentQ_in
end HHQ
