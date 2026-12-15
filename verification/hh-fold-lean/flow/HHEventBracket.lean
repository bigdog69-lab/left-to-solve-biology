import HHEventPoly
import HHMesh

/-!
# A narrow crossing bracket from two strict signs

To enclose the normalized arrival time we evaluate the voltage
polynomial at the exact two dyadic ends. No Newton tolerance or
convergence assumption is needed.
-/
noncomputable section
namespace HHArrival
open HHQ HHMesh HHJet HHShooting Set

def stepSize (P : ℕ) : ℝ :=
  if P = 192 then endBox.time / 2 else endBox.time

def base (P : ℕ) : ℝ :=
  if P = 192 then lower + endBox.time / 2 else lower

def clock (P : ℕ) (s : ℝ) : ℝ := base P + stepSize P * s

theorem step_pos (P : ℕ) : 0 < stepSize P := by
  have q := Box.pos checked_end.1
  unfold stepSize; split <;> positivity

theorem clock_mem {P : ℕ} {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    clock P s ∈ Icc lower upper := by
  have q := step_pos P
  have a := mul_nonneg q.le hs.1
  have b := mul_le_of_le_one_right q.le hs.2
  have h := Box.pos checked_end.1
  unfold clock base stepSize upper at *
  split_ifs at * <;> constructor <;> linarith

def signTest (P : ℕ) (b : List Box) (s : B) : Prop :=
  0 ≤ s.lo ∧ s.lo ≤ s.hi ∧ s.hi ≤ 2^P ∧
    (horner P 0 ⟨s.lo,0⟩ b).hi < 20 * 2^P ∧
    20 * 2^P < (horner P 0 ⟨s.hi,0⟩ b).lo

instance (P : ℕ) (b : List Box) (s : B) : Decidable (signTest P b s) := by
  unfold signTest;infer_instance

theorem bracket {P : ℕ} {b : List Box} {s : B}
    (ok : signTest P b s) {T : ℝ} {γ : ℝ → Phase}
    (mono : StrictMonoOn (fun t => (γ t).1) (Icc lower upper))
    (ht : T ∈ Ioo lower upper) (h20 : (γ T).1 = 20)
    (data : ∀ r ∈ Icc (0:ℝ) 1, Bounded P b r (γ (clock P r))) :
    ∃ r ∈ Icc (0:ℝ) 1, T = clock P r ∧ s.In P r := by
  obtain ⟨l0,lu,u1,testL,testU⟩ := ok
  let a := (s.lo:ℝ)/2^P
  let c := (s.hi:ℝ)/2^P
  have pd : 0 < (2:ℝ)^P := by positivity
  have az : 0 ≤ a := div_nonneg (by exact_mod_cast l0) pd.le
  have ac : a ≤ c := (div_le_div_iff_of_pos_right pd).mpr (by exact_mod_cast lu)
  have co : c ≤ 1 := (div_le_one pd).mpr (by exact_mod_cast u1)
  have ia : a ∈ Icc (0:ℝ) 1 := ⟨az, ac.trans co⟩
  have ic : c ∈ Icc (0:ℝ) 1 := ⟨az.trans ac, co⟩
  have aa : B.In ⟨s.lo,0⟩ P a := by simp [B.In,B.Near,a]
  have cc : B.In ⟨s.hi,0⟩ P c := by simp [B.In,B.Near,c]
  have vl := (B.in_iff.mp (horner_eval aa (data a ia) (i:=0) (by decide))).2
  have vu := (B.in_iff.mp (horner_eval cc (data c ic) (i:=0) (by decide))).1
  have lt : (γ (clock P a)).1 < 20 := lt_of_mul_lt_mul_right
    (vl.trans_lt (by exact_mod_cast testL)) pd.le
  have gt : 20 < (γ (clock P c)).1 := lt_of_mul_lt_mul_right
    (lt_of_lt_of_le (by exact_mod_cast testU) vu) pd.le
  have ti := Ioo_subset_Icc_self ht
  have at' : clock P a < T := lt_of_not_ge fun contra =>
    lt.not_ge (h20 ▸ mono.monotoneOn ti (clock_mem ia) contra)
  have tc : T < clock P c := lt_of_not_ge fun contra =>
    gt.not_ge (h20 ▸ mono.monotoneOn (clock_mem ic) ti contra)
  let r := (T - base P) / stepSize P
  have ar : a ≤ r := (le_div_iff₀ (step_pos P)).mpr (by unfold clock at at'; nlinarith)
  have rc : r ≤ c := (div_le_iff₀ (step_pos P)).mpr (by unfold clock at tc; nlinarith)
  refine ⟨r,⟨az.trans ar,rc.trans co⟩,?_,?_⟩
  · rw [clock,show r = _ from rfl,mul_div_cancel₀ _ (step_pos P).ne',add_sub_cancel]
  · exact B.in_iff.mpr ⟨(div_le_iff₀ pd).mp ar, (le_div_iff₀ pd).mp rc⟩

#print axioms bracket
end HHArrival
