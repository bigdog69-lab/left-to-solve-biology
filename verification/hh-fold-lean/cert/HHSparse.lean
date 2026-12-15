import HHRawBase
import HHShooting
import Mathlib.Tactic.Ring

/-!
A sparse column is given in integral ball coordinates. The decoder allows
repeated indices. The proof uses only that the sum of the enclosed basis
terms equals the column, so no distinct-index or ordering convention can
silently drop a contribution.
-/
noncomputable section
namespace HHRaw
open HHBound (V I Linear e)

def coefficient (r : Nat) (j : I) : ℝ := (rp r j.val : ℝ) - rn r j.val

def rowMap (r : Nat) : V →L[ℝ] ℝ :=
  ∑ j : I, coefficient r j • (ContinuousLinearMap.proj j : V →L[ℝ] ℝ)

theorem row_e (r : Nat) (j : I) : rowMap r (e j) = coefficient r j := by
  simp [rowMap,sum_apply, e, Pi.single_apply]

inductive Covers : V → Sparse → Prop
  | zero : Covers 0 []
  | cons {a : Nat} {u : ℝ} {x : V} {col : Sparse}
    (hi : idx a < 383)
    (hb : |u - ((cp a : ℝ) - cn a)| ≤ rad a)
    (ht : Covers x col) : Covers (u • e ⟨idx a,hi⟩ + x) (a::col)

theorem enclosure {x : V} {col : Sparse} (r : Nat) (h : Covers x col) :
    |rowMap r x - (((dot r col).1 : ℝ) - (dot r col).2.1)| ≤ (dot r col).2.2 := by
  induction h with
  | zero => simp [dot]
  | @cons a u x col hi hb ht ih =>
    have hh : |(rp r (idx a) : ℝ) - rn r (idx a)| ≤
        (rn r (idx a) : ℝ) + rp r (idx a) := by
      rw [abs_le]
      constructor <;> linarith only [Nat.cast_nonneg (α:=ℝ) (rn r (idx a)),
          Nat.cast_nonneg (α:=ℝ) (rp r (idx a))]
    have p := mul_le_mul hh hb (abs_nonneg _) ((abs_nonneg _).trans hh)
    rw [← abs_mul] at p
    have j := (abs_add_le _ _).trans (add_le_add p ih)
    rw [map_add,map_smul, row_e]
    simp only [dot,Nat.cast_add,Nat.cast_mul,coefficient,smul_eq_mul]
    convert! j using 2
    all_goals first | rfl | ring

theorem check_sound {t : Nat × Nat × Nat} {d u : Nat} {x : ℝ}
    (h : |x - ((t.1 : ℝ) - t.2.1)| ≤ t.2.2) (c : check t d u = true) :
    |(d : ℝ) - x| ≤ u := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at c
  have a := (Nat.cast_le (α:=ℝ)).mpr c.1
  have b := (Nat.cast_le (α:=ℝ)).mpr c.2
  simp only [Nat.cast_add] at a b
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem matrixEntry {r i g : Nat} {cols : List Sparse}
    (h : matrixCheck r i g cols = true) (j : Nat) (hj : j < cols.length) :
    check (dot r cols[j]) (if i = j+1 then 2^256 else 0)
      (HHBound.entry j g * 2^192) = true := by
  induction cols generalizing i g j with
  | nil => simp at hj
  | cons x xs ih =>
    rw [matrixCheck,Bool.and_eq_true] at h
    cases j with
    | zero => exact h.1
    | succ k =>
      have d : (i-1 = k+1) ↔ i=k+1+1 := by omega
      have t := ih h.2 k (by simpa using hj)
      simp only [d] at t
      exact t

end HHRaw
