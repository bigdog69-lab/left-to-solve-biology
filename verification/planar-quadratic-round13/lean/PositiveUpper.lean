import PositiveOrbit
import FiniteStrip

/-!
Conditional on the external Liénard criterion, the two normalized systems
have at most one isolated periodic orbit in the positive quadrant.
-/

namespace Chemical.Positive
open QuadraticODE Set Matching Trace

/-- Scalar tests on arbitrarily large substrips imply at most one limit cycle
on the full strip. This is the only external dynamical input below. -/
def Zegeling : Prop := ∀ (r : ℝ) (f g : ℝ → ℝ),
  Ready r f g → (stripCycles r f g).encard ≤ 1

theorem Nine.embedding {c d e : ℝ} (h : Nine c d e) :
    (positiveCycles (sys9 c d e)).encard ≤ (stripCycles (c/(1+c)) (f9 c d e) (g9 c d e)).encard := by
  have hc := h.hc
  unfold sys9
  apply injectCycles (by positivity) le_rfl
  · intro x hx
    have hp := (h.stripPos hx).2
    unfold newF damp f9
    field_simp
    ring
  · intro x _
    unfold newG restore g9 restoring
    congr 1
    ring

theorem Ten.embedding {c d e : ℝ} (h : Ten c d e) :
    (positiveCycles (sys10 c d e)).encard ≤ (stripCycles 0 (f10 c e) (g10 c d e)).encard := by
  have hc := h.hc
  conv_rhs => rw [← zero_div (1+c : ℝ)]
  unfold sys10
  apply injectCycles (by positivity) hc.le
  · intro x hx
    rw [zero_div] at hx
    unfold newF damp f10
    rw [sub_zero]
    field_simp
    ring
  · intro x hx
    rw [zero_div] at hx
    unfold newG restore g10
    rw [sub_zero]
    field_simp
    ring

theorem Nine.upper {c d e : ℝ} (h : Nine c d e) (hz : Zegeling) :
    (positiveCycles (sys9 c d e)).encard ≤ 1 := h.embedding.trans (hz _ _ _ h.ready)

theorem Ten.upper {c d e : ℝ} (h : Ten c d e) (hz : Zegeling) :
    (positiveCycles (sys10 c d e)).encard ≤ 1 := h.embedding.trans (hz _ _ _ h.ready)

#print axioms Nine.upper
#print axioms Ten.upper
end Chemical.Positive
