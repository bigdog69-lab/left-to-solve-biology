import Fast

/-! State of the filters with the input switched off over the gap. -/
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain

structure Gap (a h s t : ℝ) (u v w : Path) where
  W : Path
  N : Path
  D : Path
  left : W s = w s
  n0 : N s = w s + v s/a
  dN : ∀ x, HasDerivAt N (-h*W x) x
  dW : ∀ x, HasDerivAt W (D x) x
  mono : AntitoneOn (fun x => Real.exp (h*x)*D x) (Set.Icc s t)
  lower : ∀ x ∈ Set.Icc s t, W x ≤ w x
  right : N t ≤ 36/1000
  finish : (∀ x ∈ Set.Icc s t, u x ≤ (12/1000)*a*h) → w t < 5/100

end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.HighGain
