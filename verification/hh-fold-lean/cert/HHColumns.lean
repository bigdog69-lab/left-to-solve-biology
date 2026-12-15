import HHRawFold
import HHFoldMicrosteps
/-!
Pointwise real inequalities suffice for the compressed input columns. Empty
cells require the corresponding derivative to vanish. Repeated coefficients
would add as intervals. The decomposition below proves soundness without
relying on a no-duplicates invariant of the generator.
-/
noncomputable section
namespace HHRaw
open Metric HHShooting
open HHBound (I V radius e)

def mid (i : I) : Sparse → ℝ
  | [] => 0
  | a::s => (if i.val = idx a then (cp a:ℝ) - cn a else 0) + mid i s

def width (i : I) : Sparse → ℝ
  | [] => 0
  | a::s => (if i.val = idx a then (rad a:ℝ) else 0) + width i s

theorem width_nonneg (i : I) (s : Sparse) : 0 ≤ width i s := by
  induction s with
  | nil => exact le_rfl
  | cons a s ih =>
    rw [width]
    exact add_nonneg (by split <;> simp) ih

private theorem decompose {x a b c d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : |x - (a+c)| ≤ b+d) : ∃ y, |y-a| ≤ b ∧ |(x-y)-c| ≤ d := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  refine ⟨max (a-b) (x-c-d),?_,?_⟩
  · rw [abs_le,max_def]
    split <;> constructor <;> linarith
  · rw [abs_le,max_def]
    split <;> constructor <;> linarith

def indexOK (s : Sparse) := s.all fun a => decide (idx a < 383)

def InColumn (x : V) (s : Sparse) : Prop := ∀ i, |x i - mid i s| ≤ width i s

theorem from_column {s : Sparse} (valid : indexOK s = true) {x : V}
    (h : InColumn x s) : Covers x s := by
  induction s generalizing x with
  | nil =>
    have eq : x = 0 := by
      funext i
      simpa [mid,width] using h i
    rw [eq]
    exact Covers.zero
  | cons a s ih =>
    simp only [indexOK,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at valid
    let k : I := ⟨idx a, valid.1⟩
    have he : k.val = idx a := rfl
    have hk := h k
    rw [mid,width,if_pos he,if_pos he] at hk
    obtain ⟨u,hu,hw⟩ := decompose (by exact Nat.cast_nonneg _) (width_nonneg _ _) hk
    let t : V := x - u • e k
    have ht : InColumn t s := by
      intro i
      by_cases eq : i = k
      · subst i
        simpa [t,e] using hw
      · have heq : i.val ≠ idx a := fun h' => eq (Fin.ext (h'.trans he.symm))
        have hi := h i
        rw [mid,width,if_neg heq,if_neg heq,zero_add,zero_add] at hi
        simpa [t,e,Pi.single_eq_of_ne eq] using hi
    have t0 := ih valid.2 ht
    have hp : Covers (u • e k + t) (a :: s) := Covers.cons valid.1 hu t0
    simpa only [t,add_sub_cancel] using hp

set_option maxRecDepth 8192 in
theorem valid_f0 : indexOK f0 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem valid_cells : cells.all indexOK = true := by decide +kernel

theorem valid_column (j : I) : indexOK (column j) = true :=
  List.all_eq_true.mp valid_cells (column j) (List.get_mem ..)

/-- Flow-level obligations. All inequalities are with respect to the raw
dyadic endpoints computed before preconditioning. At every solution of
the validated equations a physical neighborhood need only be supplied in
the form of admissible individual step tubes. -/
structure Inputs (A : Arcs) : Prop where
  smooth : ∀ z ∈ closedBall trial radius, ArcSmooth A z
  center : ∀ i, |(2:ℝ)^192 * residual A trial i - mid i f0| ≤ width i f0
  derivative : ∀ z ∈ closedBall trial radius, ∀ j i,
    |(2:ℝ)^128 * fderiv ℝ (residual A) z (e j) i - mid i (column j)| ≤
      width i (column j)
  spectrum : ∀ z ∈ closedBall trial radius, residual A z = 0 →
    HHFold.Enclosed (returnMap A) (start z) (tangent z)
  tubes : ∀ z ∈ closedBall trial radius, residual A z = 0 → NodeSteps A z

theorem translate {A : Arcs} (h : Inputs A) : RawBounds A :=
  ⟨h.smooth,from_column valid_f0 h.center,
   fun z hz j => from_column (valid_column j) (h.derivative z hz j),
   h.spectrum,fun z hz root => physical_from_steps (h.smooth z hz) root (h.tubes z hz root)⟩

#print axioms HHRaw.translate
end HHRaw
