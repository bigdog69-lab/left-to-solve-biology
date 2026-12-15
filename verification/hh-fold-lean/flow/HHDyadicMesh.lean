import HHDyadic
import HHMeshSigns

/-! Link the integer balls to the 128-bit physical trajectory boxes. -/
namespace HHQ.B
theorem in_iff_mesh (b : B) (x : ℝ) :
    b.In 128 x ↔ HHMesh.Band.In ⟨b.lo,b.hi⟩ x := by
  simp only [in_iff, HHMesh.Band.In, HHMesh.unit, Int.cast_pow, Int.cast_ofNat]

theorem in_of_mesh {b : HHMesh.Band} {x : ℝ} (h : b.In x) :
    (lohi b.lo b.hi).In 128 x := by
  simp only [HHMesh.Band.In, HHMesh.unit, Int.cast_pow, Int.cast_ofNat] at h
  exact Near.lohi h.1 h.2

theorem mesh_of_in {a : B} {b : HHMesh.Band} {x : ℝ} (h : a.In 128 x)
    (hl : b.lo ≤ a.lo) (hu : a.hi ≤ b.hi) : b.In x := by
  obtain ⟨l,u⟩ := (in_iff_mesh a x).mp h
  exact ⟨le_trans (by exact_mod_cast hl) l, le_trans u (by exact_mod_cast hu)⟩

theorem mesh_enclose {a : B} {b : HHMesh.Band} {x : ℝ} {p : ℕ} (h : a.In p x)
    (hl : b.lo * 2^p ≤ a.lo * HHMesh.unit)
    (hu : a.hi * HHMesh.unit ≤ b.hi * 2^p) : b.In x := by
  obtain ⟨l,u⟩ := in_iff.mp h
  have hp : (0:ℝ) < 2^p := by positivity
  have hs : (0:ℝ) ≤ HHMesh.unit := by unfold HHMesh.unit; positivity
  constructor <;> apply le_of_mul_le_mul_right _ hp
  · rw [mul_right_comm x]
    exact le_trans (by exact_mod_cast hl) (mul_le_mul_of_nonneg_right l hs)
  · rw [mul_right_comm x]
    exact le_trans (mul_le_mul_of_nonneg_right u hs) (by exact_mod_cast hu)

#print axioms mesh_enclose
end HHQ.B
