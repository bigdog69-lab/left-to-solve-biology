import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Standalone statement of the positive entropy result

This file imports only Mathlib. Coordinates are voltage displacement u in
mV followed by (m,n,h). Time is in ms. The constant current density J is in
µA/cm². The membrane capacitance is 1 µF/cm² and the temperature is 6.3 °C.
The two activation rates have their continuous values at zero argument.
The entropy is Mathlib's topological cover entropy, with natural logs.
-/

noncomputable section
namespace HH12

def quotient (x : ℝ) : ℝ := if x = 0 then 1 else x / (Real.exp x - 1)

def equations (J : ℝ) (z : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let u := z.1
  let m := z.2.1
  let n := z.2.2.1
  let h := z.2.2.2
  (J + 120*m^3*h*(115-u) - 36*n^4*(u+12) + (3/10)*(10613/1000-u),
   quotient ((25-u)/10)*(1-m) - 4*Real.exp (-u/18)*m,
   quotient ((10-u)/10)/10*(1-n) - Real.exp (-u/80)*n/8,
   (7/100)*Real.exp (-u/20)*(1-h) - h/(1+Real.exp ((30-u)/10)))

/-- A compact nonempty invariant set carrying a complete, regular flow
of the original equations. Entropy is measured on the set itself.
The lower bound is linear in the length of the sampling period. -/
def PositiveEntropy (J : ℝ) : Prop :=
  ∃ K : Set (ℝ × ℝ × ℝ × ℝ), K.Nonempty ∧ IsCompact K ∧
    (∀ z ∈ K, (-20 < z.1 ∧ z.1 < 130) ∧ (0 < z.2.1 ∧ z.2.1 < 1) ∧
      (0 < z.2.2.1 ∧ z.2.2.1 < 1) ∧ (0 < z.2.2.2 ∧ z.2.2.2 < 1)) ∧
    ∃ F : ℝ → K → K, Continuous (Function.uncurry F) ∧
      (∀ x, F 0 x = x) ∧ (∀ s t x, F (s+t) x = F t (F s x)) ∧
      (∀ x t, HasDerivAt (fun u => (F u x).val) (equations J (F t x).val) t ∧
        equations J (F t x).val ≠ 0) ∧
      (∀ x : K, ∀ y : ℝ → ℝ × ℝ × ℝ × ℝ, y 0 = x.val →
        (∀ t, HasDerivAt y (equations J (y t)) t) → ∀ t, y t = (F t x).val) ∧
      ∀ τ : ℝ, 0 < τ →
        0 < ((τ/16 * Real.log (1097561494232327/10^15) : ℝ) : EReal) ∧
        ((τ/16 * Real.log (1097561494232327/10^15) : ℝ) : EReal) ≤
          Dynamics.coverEntropy (F τ) Set.univ ∧
        Dynamics.coverEntropy (F τ) Set.univ = (τ : EReal) * Dynamics.coverEntropy (F 1) Set.univ

def RobustPositiveEntropy : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧
    ∀ J : ℝ, |J - 78575827403/10^10| ≤ δ → PositiveEntropy J

end HH12

/-- Proposed biology statement for review. The separately checked proof is
    HH12.positive_entropy in RoundTwelve.lean. -/
theorem Bio.hodgkin_huxley_positive_entropy.statement : HH12.RobustPositiveEntropy := by sorry
