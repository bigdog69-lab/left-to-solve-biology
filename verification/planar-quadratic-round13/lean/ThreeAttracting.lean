import ThreeScale

/-! Strictly negative trace integral on positive periodic solutions. -/
namespace Chemical.Three

def Attracting (F : FourCycles.Field) : Prop :=
  ∀ (z : ℝ → FourCycles.Plane) (T : ℝ), 0 < T → F.Solution z →
  Function.Periodic z T → (∀ t, Pos (z t)) → (∃ s t, z s ≠ z t) →
  (∀ t ∈ Set.Ioo 0 T, z t ≠ z 0) →
  (∫ t in 0..T, F.trace (z t)) < 0

end Chemical.Three
