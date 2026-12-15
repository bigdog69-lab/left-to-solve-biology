import HHMixedTransfer
import HHMixedFirstInput
import HHMixedFirstInput2
import HHMixedFirstInput3
import HHMixedFirstInput4
import HHMixedFirstWide
import HHMixedFirstWide2
import HHMixedFirstWide3
import HHMixedFirstWide4

/-!
# All four mixed enclosures used on the first microstep

The voltage direction is omitted at the initial section. The three
gate directions and the current direction have been checked separately.
-/
noncomputable section
namespace HHMixed.First
open HHJoint HHVar HHBundle

theorem verified {J : ℝ} (h : |J - HHShooting.trial 3| ≤ HHWindow.width)
    {j : ℕ} (hj : j < 5) (hne : j ≠ 0) :
    StepCert 128 (mixedField J (HHRaw.drive 0 j).1) quadRead (front ∘ quadRows 0 j) := by
  have pos : 1 ≤ j := by omega
  apply transfer j hj h
  · interval_cases j
    · exact check_input1
    · exact check_input2
    · exact check_input3
    · exact check_input4
  · interval_cases j
    · exact check_wide1
    · exact check_wide2
    · exact check_wide3
    · exact check_wide4

#print axioms verified
end HHMixed.First
