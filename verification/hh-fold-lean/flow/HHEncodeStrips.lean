import HHEncodeInput
import HHEncodeCenter

/-!
# Decoding an entire packed state and its variational columns

The precision selects the two-column center calculation or the four-
column mixed calculation. At the center the other two columns are zero.
-/
namespace HHBatch
open HHQ HHQ.Pack HHMixed

structure Wide where
  u : ℕ → ℕ
  m : ℕ → ℕ
  n : ℕ → ℕ
  h : ℕ → ℕ

namespace Wide

def strip (w : Wide) : Strip :=
  ⟨fun j => unpackB 240 (w.u j),fun j => unpackB 240 (w.m j),
   fun j => unpackB 240 (w.n j),fun j => unpackB 240 (w.h j)⟩

def tbl (w : Wide) (P j : ℕ) : Table :=
  if P = 192 then w.strip.center else w.strip.mixed j

def column (s : ℕ → ℕ) (N P j : ℕ) : Vec4 :=
  if P = 192 then
    Vec4.join (Vec.strip N (s 0)) (Vec.strip N (s 1)) Vec.blank Vec.blank
  else
    Vec4.join (Vec.strip N (s 0)) (Vec.strip N (s (2+j)))
      (Vec.strip N (s 1)) (Vec.strip N (s (7+j)))

def cols (w : Wide) (N P j : ℕ) : Vec4 × Vec4 × Vec4 × Vec4 :=
  (column w.u N P j,column w.m N P j,column w.n N P j,column w.h N P j)

private theorem column_is (s : ℕ → ℕ) (N P j : ℕ) :
    let a := fun i => unpackB 240 (s i)
    (column s N P j).Is (if P = 192 then two a else four j a) N := by
  dsimp only [column]
  by_cases h : P = 192
  · rw [if_pos h,if_pos h]
    exact Vec4.join_is (Vec.strip_is N (s 0)) (Vec.strip_is N (s 1))
      (Vec.blank_is N) (Vec.blank_is N)
  · rw [if_neg h,if_neg h]
    exact Vec4.join_is (Vec.strip_is N (s 0)) (Vec.strip_is N (s (2+j)))
      (Vec.strip_is N (s 1)) (Vec.strip_is N (s (7+j)))

theorem cols_is (w : Wide) (N P j : ℕ) :
    let z := w.cols N P j
    let A := w.tbl P j
    z.1.Is A.u N ∧ z.2.1.Is A.m N ∧ z.2.2.1.Is A.n N ∧ z.2.2.2.Is A.h N := by
  have u := column_is w.u N P j
  have m := column_is w.m N P j
  have n := column_is w.n N P j
  have h := column_is w.h N P j
  by_cases e : P = 192 <;>
    simp only [tbl,e,if_pos] at u m n h ⊢ <;>
    exact ⟨u,m,n,h⟩

#print axioms cols_is
end Wide
end HHBatch
