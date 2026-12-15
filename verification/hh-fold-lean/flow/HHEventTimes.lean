import HHEventBracket
import HHBundleFinal

/-!
# Physical arrival-time intervals and fixed-time jet bounds

There are two meshes. The derivative mesh uses the last step in full,
and the high-precision center mesh uses its second half. Evaluating the
two bounding times separately gives strict signs in each mesh. On the
resulting narrow interval a Horner evaluation encloses each component
of the state, first variation and mixed second variation.
-/
noncomputable section
namespace HHArrival
open HHQ HHMesh HHJet HHShooting Set

set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

def ending (P c : ℕ) := (HHBundle.last P 47 c).coeffs P

theorem signC : signTest 192 (ending 192 0) timeC := by decide +kernel

theorem signD : signTest 128 (ending 128 0) timeD := by decide +kernel

variable {T : ℝ} {γ : ℝ → Phase}

theorem bracketC (mono : StrictMonoOn (fun t => (γ t).1) (Icc lower upper))
    (ht : T ∈ Ioo lower upper) (h20 : (γ T).1 = 20)
    (data : ∀ r ∈ Icc (0:ℝ) 1, Bounded 192 (ending 192 0) r (γ (clock 192 r))) :
    ∃ r ∈ Icc (0:ℝ) 1, T = clock 192 r ∧ timeC.In 192 r :=
  bracket signC mono ht h20 data

theorem bracketD (mono : StrictMonoOn (fun t => (γ t).1) (Icc lower upper))
    (ht : T ∈ Ioo lower upper) (h20 : (γ T).1 = 20)
    (data : ∀ r ∈ Icc (0:ℝ) 1, Bounded 128 (ending 128 0) r (γ (clock 128 r))) :
    ∃ r ∈ Icc (0:ℝ) 1, T = clock 128 r ∧ timeD.In 128 r :=
  bracket signD mono ht h20 data

def endTest (P n : ℕ) (s : B) (target : ℕ → Panel) : Bool :=
  (List.range n).all fun c => (List.range 4).all fun i =>
    decide (target c i = if c = 0 ∧ i = 0 then ⟨20 * 2^P,0⟩ else horner P i s (ending P c))

theorem evalC : endTest 192 2 timeC endC = true := by decide +kernel

theorem evalD : endTest 128 12 timeD endD = true := by decide +kernel

theorem end_eval {P n c : ℕ} {s : B} {target : ℕ → Panel} {r : ℝ} {y : Phase}
    (ok : endTest P n s target = true) (hc : c < n) (hr : s.In P r)
    (hy : Bounded P (ending P c) r y) (sec : c = 0 → y.1 = 20) :
    Includes P (target c) y := by
  intro i hi
  have test := List.all_eq_true.mp (List.all_eq_true.mp ok c (List.mem_range.mpr hc))
    i (List.mem_range.mpr hi)
  rw [of_decide_eq_true test]
  split
  · rename_i h
    rw [h.2]
    change B.In ⟨20 * 2^P,0⟩ P y.1
    simp [B.In,B.Near,sec h.1]
  · exact horner_eval hr hy hi

theorem endC_eval {c : ℕ} {r : ℝ} {y : Phase}
    (hc : c < 2) (hr : timeC.In 192 r)
    (hy : Bounded 192 (ending 192 c) r y) (sec : c = 0 → y.1 = 20) :
    Includes 192 (endC c) y := end_eval evalC hc hr hy sec

theorem endD_eval {c : ℕ} {r : ℝ} {y : Phase}
    (hc : c < 12) (hr : timeD.In 128 r)
    (hy : Bounded 128 (ending 128 c) r y) (sec : c = 0 → y.1 = 20) :
    Includes 128 (endD c) y := end_eval evalD hc hr hy sec

#print axioms bracketC
#print axioms bracketD
#print axioms endC_eval
#print axioms endD_eval
end HHArrival
