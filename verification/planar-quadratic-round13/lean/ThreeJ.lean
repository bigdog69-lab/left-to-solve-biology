import ThreeArcs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Correcting the trace primitive for the Liénard clock

The physical trace differs from the reduced divergence by the logarithmic
derivative of the strictly positive clock. This term integrates to zero
from one horizontal minimum to the next.
-/
namespace Chemical.Three
open FourCycles

theorem TwoArcs.jExists {F : FourCycles.Field} {L : Loop F} (d : TwoArcs L)
    {A m : ℝ → ℝ} (ha : ∀ t, HasDerivAt A ((F.trace (L.z t) + A t * m t) * A t) t)
    (hp : ∀ t, 0 < A t) (he : A d.a = A d.c) :
    ∃ J, (∀ t, HasDerivAt J (A t * (-m t)) t) ∧
      J d.c - J d.a = ∫ t in d.a..d.c, F.trace (L.z t) := by
  have hc : Continuous (fun s => F.trace (L.z s)) := by
    have := L.continuous
    unfold FourCycles.Field.trace Poly.dx Poly.dy
    fun_prop
  refine ⟨fun t => (∫ s in d.a..t, F.trace (L.z s)) - Real.log (A t), ?_, ?_⟩
  · intro t
    have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable d.a t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    convert hd.fun_sub ((ha t).log (hp t).ne') using 1
    rw [mul_div_cancel_right₀ _ (hp t).ne']
    ring
  · simp only [he,intervalIntegral.integral_same]
    ring

end Chemical.Three
