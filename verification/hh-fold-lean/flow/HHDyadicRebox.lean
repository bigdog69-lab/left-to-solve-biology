import HHDyadic

/-! Conversion of outward interval bounds between precision levels. -/
namespace HHQ.B

def hull (a b : B) : B := lohi (min a.lo b.lo) (max a.hi b.hi)

variable {a b : B} {x : ℝ} {p : ℕ}

theorem In.hull_left (h : a.In p x) (b : B) : (a.hull b).In p x := by
  obtain ⟨l,u⟩ := in_iff.mp h
  exact Near.lohi (le_trans (Int.cast_le.mpr (min_le_left _ _)) l)
    (u.trans (Int.cast_le.mpr (le_max_left _ _)))

theorem In.hull_right (h : b.In p x) (a : B) : (a.hull b).In p x := by
  obtain ⟨l,u⟩ := in_iff.mp h
  exact Near.lohi (le_trans (Int.cast_le.mpr (min_le_right _ _)) l)
    (u.trans (Int.cast_le.mpr (le_max_right _ _)))

def enclose (l u : B) (q : ℕ) : B :=
  lohi (l.lo / 2^q) (-((-u.hi) / 2^q))

theorem enclose_in {l u : B} {q : ℕ} {y z : ℝ} (hl : l.In (p+q) x)
    (hu : u.In (p+q) y) (lo : x ≤ z) (hi : z ≤ y) :
    (enclose l u q).In p z := by
  have pos : (0:ℤ) < 2^q := by positivity
  have pos' : (0:ℝ) < 2^q := by positivity
  have f₁ := floor_down l.lo pos
  have f₂ := floor_down (-u.hi) pos
  rw [Int.cast_pow,Int.cast_ofNat] at f₁ f₂
  apply Near.lohi
  · apply le_of_mul_le_mul_right _ pos'
    rw [mul_assoc,←pow_add]
    exact (f₁.trans (in_iff.mp hl).1).trans (mul_le_mul_of_nonneg_right lo (by positivity))
  · apply le_of_mul_le_mul_right _ pos'
    rw [mul_assoc,←pow_add,Int.cast_neg,neg_mul]
    rw [Int.cast_neg] at f₂
    exact le_trans (le_trans (mul_le_mul_of_nonneg_right hi (by positivity)) (in_iff.mp hu).2)
      (le_neg.mpr f₂)

theorem In.contains (h : a.In p x) (l : b.lo ≤ a.lo) (u : a.hi ≤ b.hi) : b.In p x := by
  obtain ⟨hl,hu⟩ := in_iff.mp h
  exact in_iff.mpr ⟨le_trans (Int.cast_le.mpr l) hl, hu.trans (Int.cast_le.mpr u)⟩

#print axioms enclose_in
end HHQ.B
