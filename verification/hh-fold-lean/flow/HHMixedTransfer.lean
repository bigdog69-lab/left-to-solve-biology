import HHMixedFirst
import HHMixedEval
import HHTrialFirst
import HHRateStart
import HHIO

/-!
# Closed mixed-step certificates

The order of the two tangent columns is the one used by the shooting
map. The mixed term uses the variation column first in the second
derivative of a gate rate. Its outward rounding is order-dependent.
-/
noncomputable section
namespace HHMixed.First
open HHQ HHJoint HHVar HHBundle HHMesh HHFold

private theorem current_ok (j : ℕ) (hj : j < 5) {J : ℝ}
    (h : |J - HHShooting.trial 3| ≤ HHWindow.width) :
    Covers (current j) 128 ((J,(HHRaw.drive 0 j).1),(0,0)) := by
  have h1 : (⟨2^128,0⟩:B).In 128 1 := by norm_num [B.In,B.Near]
  have h2 : (⟨0,2⟩:B).In 128 0 := by norm_num [B.In,B.Near]
  interval_cases j
  all_goals
    refine ⟨HHTrial.current_mem h,?_,h2,B.In.zero 128⟩
    first | exact B.In.zero 128 | exact h1

private theorem input_ok (j : ℕ) : (input j).Rates 128 24 HHTrial.startRates := by
  intro x hx i k hk
  have h : (initial 0).In x.1.1 := by
    rw [←HHTrial.init_eq,←HHTrial.format_in]
    exact ⟨hx.1.1,hx.2.1.1,hx.2.2.1.1,hx.2.2.2.1⟩
  rw [HHTrial.init_sec h]
  exact HHTrial.startRates_in i k hk

private theorem tube_ok (j : ℕ) : (tube j).Rates 128 25 HHTrial.wideRates27 := by
  intro x hx i k hk
  exact HHTrial.wideRates27_in i k hk hx.1.1

def aligned (j : ℕ) (i : Column) : Bool :=
  (input j).test (tube j) 128 i (front (quadRows 0 j i))

set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
private theorem compatibility (j : ℕ) (hj : j < 5) (i : Column) :
    aligned j i = true := by
  have all : ((List.range 5).all fun a => [false,true].all fun b =>
      [false,true].all fun c => aligned a (b,c)) = true := by decide +kernel
  obtain ⟨b,c⟩ := i
  have h := List.all_eq_true.mp all j (List.mem_range.mpr hj)
  have t := List.all_eq_true.mp h b (by cases b <;> simp)
  exact List.all_eq_true.mp t c (by cases c <;> simp)

private theorem sync (j : ℕ) (hj : j < 5) (i : Column) :
    (front (quadRows 0 j i)).time 128 = (467:ℝ)/16384 := by
  have h : (front (quadRows 0 j i)).ticks = 467 := by
    rcases i with ⟨(_|_),(_|_)⟩ <;> interval_cases j <;> rfl
  rw [Raw.time,h]
  norm_num

def CheckInput (j : ℕ) : Prop :=
  ((List.range 24).all ((input j).passesF 128 467 16384 (current j) HHTrial.startRates)) = true

def CheckTube (j : ℕ) : Prop :=
  ((List.range 25).all ((tube j).passesF 128 467 16384 (current j) HHTrial.wideRates27)) = true

theorem transfer (j : ℕ) (hj : j < 5) {J : ℝ}
    (h : |J - HHShooting.trial 3| ≤ HHWindow.width)
    (a : CheckInput j) (b : CheckTube j) :
    StepCert 128 (mixedField J (HHRaw.drive 0 j).1) quadRead (front ∘ quadRows 0 j) := by
  have c := current_ok j hj h
  have A := tracks_of_fast (hn:=467) (by decide : 0 < 16384) (by decide : 24 ≤ 25) c (input_ok j)
    (fun k hk => List.all_eq_true.mp a k (List.mem_range.mpr hk))
  have R := tracks_of_fast (hn:=467) (by decide : 0 < 16384) (by decide : 25 ≤ 25) c (tube_ok j)
    (fun k hk => List.all_eq_true.mp b k (List.mem_range.mpr hk))
  exact mixed_step A R (sync j hj) (compatibility j hj)

#print axioms transfer
end HHMixed.First
