import HHArcResidual
import HHFoldMixed
/-!
Checks that the packed local sensitivities used to transport the
critical jet are already present among the sparse columns. The initial
voltage input is fixed and the final voltage output is fixed, so their
corresponding entries are set to zero.
-/
namespace HHRaw
open HHBound (I V e)
open HHShooting HHJet
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

def pick (i : Nat) : Sparse → Ball
  | [] => (0,0,0)
  | a::s => if i = idx a then plus (cp a, cn a, rad a) (pick i s) else pick i s

def src (k j : Nat) : Nat :=
  if j = 4 then 3 else if k = 0 then j-1 else 7+8*(k-1)+j

def dst (k i q : Nat) : Nat :=
  if k = 47 then 375+i+3*q else 8*k+i+4*q

def pull (k i j q : Nat) : Ball :=
  if k = 0 ∧ j = 0 ∨ k = 47 ∧ i = 0 then (0,0,0)
  else pick (dst k i q) (cells[src k j]?.getD [])

def panelCheck (k i : Nat) : Bool :=
  ((List.range 5).all fun j => decide (pull k i j 0 = atB (localB k) (i*6+j))) &&
  ((List.range 4).all fun j => decide (pull k i j 1 = atB (hessB k) (i*6+j)))

theorem checks : (List.range 48).all (fun k => (List.range 4).all (panelCheck k)) = true := by
  decide +kernel

noncomputable section

theorem pick_correct (i : I) (s : Sparse) :
    ((pick i.val s).1:ℝ) - (pick i.val s).2.1 = mid i s ∧
    ((pick i.val s).2.2:ℝ) = width i s := by
  induction s with
  | nil => simp [pick,mid,width]
  | cons a s ih =>
    by_cases h : i.val = idx a
    · simp only [pick,if_pos h,plus,Nat.cast_add,mid,width]
      constructor <;> linarith [ih.1,ih.2]
    · simpa only [pick,if_neg h,mid,width,zero_add] using ih

def DerivBox (A : Arcs) (z : V) : Prop :=
  ∀ j i, |(2:ℝ)^128 * predictor A z (e j) i - mid i (column j)| ≤ width i (column j)

theorem data_cell {A : Arcs} {z : V} (h : DerivBox A z) (j i : I) :
    holds (predictor A z (e j) i) (pick i.val (cells[j.val]?.getD [])) := by
  have hj : j.val < cells.length := by rw [cells_size]; exact j.isLt
  rw [List.getElem?_eq_getElem hj]
  change holds (predictor A z (e j) i) (pick i.val (column j))
  simp only [holds,encl,O,Nat.cast_pow,Nat.cast_ofNat,(pick_correct i (column j)).1,
    (pick_correct i (column j)).2]
  rw [mul_comm]
  exact h j i

theorem comparisons {k i : Nat} (hk : k < 48) (hi : i < 4) :
    (∀ j < 5, pull k i j 0 = atB (localB k) (i*6+j)) ∧
    (∀ j < 4, pull k i j 1 = atB (hessB k) (i*6+j)) := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp checks k (List.mem_range.mpr hk))
    i (List.mem_range.mpr hi)
  simpa only [panelCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] using test

#print axioms HHRaw.comparisons
end
end HHRaw
