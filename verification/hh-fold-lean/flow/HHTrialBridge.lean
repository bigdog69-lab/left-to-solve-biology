import HHTrialChecked
import HHTrialSound
import HHDyadicMesh
import HHRateState
import HHMeshInput
import HHActual

/-! Match the first microstep to the canonical shooting window. -/
noncomputable section
namespace HHTrial
open HHQ HHFold HHMesh

def bandOf (b : B) : Band := ⟨b.lo,b.hi⟩
def formatRow (u m n h : Series) (k : ℕ) : Box :=
  ⟨0,bandOf (u k),bandOf (m k),bandOf (n k),bandOf (h k)⟩

theorem format_in (u m n h : Series) (k : ℕ) (x : Phase) :
    Contains 128 u m n h k x ↔ (formatRow u m n h k).In x := by
  simp only [Contains, B.in_iff_mesh,formatRow,Box.In,bandOf]

def w : Box := (prefixBoxes 0).headD (rowField 0)
def n0 : ℕ := (packets 0).headD 0
def next : Box := entry (packets 0).tail (output 0)

theorem wlen : w.len = 467 := by rfl
theorem wtime : w.time = (467:ℝ)/16384 := by
  rw [Box.time,wlen]
  norm_num

theorem init_eq : formatRow firstu firstm firstn firsth 0 = initial 0 := by rfl
theorem w_eq : formatRow wideu widem widen wideh 0 = {w with len:=0} := by rfl

private theorem eq_table : ∀ j : Fin 25,
    formatRow firstu firstm firstn firsth j = Box.row (table n0) j := by
  intro j
  fin_cases j <;> rfl

theorem last_eq : formatRow wideu widem widen wideh 25 = Box.row (table n0) 25 := by rfl

theorem init_sec {x : Phase} (h : (initial 0).In x) : x.1 = 20 := by
  have l : (initial 0).u.lo = 20 * HHMesh.unit := by rfl
  have u : (initial 0).u.hi = 20 * HHMesh.unit := by rfl
  obtain ⟨a,b⟩ := h.1
  rw [l] at a
  rw [u] at b
  norm_num [HHMesh.unit] at a b
  linarith

theorem current_mem {J : ℝ} (h : |J - HHShooting.trial 3| ≤ HHWindow.width) :
    current.In 128 J := by
  rw [HHShooting.trial_3] at h
  simp only [HHWindow.width] at h
  unfold current B.In B.Near
  push_cast
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h]

def InputRates : Prop :=
  ∀ i : Fin 6, ∀ j < 24, (firstRates i j).In 128 (16^j * HHRate.rate (HHRate.rows i) j 20)
def RemainderRates : Prop :=
  ∀ i : Fin 6, ∀ j < 25, ∀ u, (wideu 0).In 128 u →
    (wideRates i j).In 128 (16^j * HHRate.rate (HHRate.rows i) j u)

theorem certificate (r : InputRates) (s : RemainderRates)
    {J : ℝ} (hj : |J - HHShooting.trial 3| ≤ HHWindow.width) {x : Phase}
    (hx : (initial 0).In x) : w.Cert (table n0) J x := by
  have bj := current_mem hj
  constructor
  · intro k hk
    have a := (format_in _ _ _ _ 0 x).mpr (init_eq.symm ▸ hx :
      (formatRow firstu firstm firstn firsth 0).In x)
    have hi := init_sec hx
    have cov := passes_sound (by decide : 0 < 16384) bj a
      (rs:=firstRates) (N:=24) (fun i j h => by rw [hi];exact r i j h)
      (HHRate.state_succ _ _ x) initial_check k hk
    rw [← show formatRow firstu firstm firstn firsth k = Box.row (table n0) k
      from eq_table ⟨k,by omega⟩,wtime]
    push_cast at cov
    exact (format_in _ _ _ _ k _).mp cov
  · intro y hy
    have b : (formatRow wideu widem widen wideh 0).In y := by rw [w_eq];exact hy
    have a := (format_in _ _ _ _ 0 y).mpr b
    have cov := passes_sound (by decide : 0 < 16384) bj a
      (rs:=wideRates) (N:=25) (fun i j h => s i j h _ a.1)
      (HHRate.state_succ _ _ y) wide_check 25 le_rfl
    rw [←last_eq,wtime]
    push_cast at cov
    exact (format_in _ _ _ _ 25 _).mp cov

theorem checked : w.check next (table n0) = true := by decide +kernel

theorem solve (r : InputRates) (s : RemainderRates)
    {J : ℝ} (hj : |J - HHShooting.trial 3| ≤ HHWindow.width) {x : Phase}
    (hx : (initial 0).In x) :
    ∃ γ, γ 0 = x ∧ Step J w.time γ ∧ (∀ t ∈ Set.Icc (0:ℝ) w.time, w.In (γ t)) ∧
      next.In (γ w.time) :=
  Box.step (by rw [wlen]; decide) (certificate r s hj hx) checked

#print axioms solve
end HHTrial
