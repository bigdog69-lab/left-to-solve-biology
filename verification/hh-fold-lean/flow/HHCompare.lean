import HHMeshInput
import HHJetOutput

/-! Conversion between dyadic interval tables and the numerical tests used
by the shooting proof, including the displacement of the destination node. -/
noncomputable section
open HHShooting HHMesh HHJet HHRaw HHBound HHActual
namespace HHMatch

def channel (b : HHMesh.Box) (i : ℕ) : Band :=
  if i = 0 then b.u else if i = 1 then b.m else if i = 2 then b.n else b.h

theorem in_channel {P : ℕ} {x : Phase} {b : HHMesh.Box} (h : b.InP P x)
    {i : ℕ} (hi : i < 4) : (channel b i).InP P (row i x) := by
  interval_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

def scaled (x : Phase) (f : ℕ → ℤ) : Prop :=
  x.1 * (2:ℝ)^192 = (f 0:ℝ) ∧ ∀ i : Fin 3, x.2 i * (2:ℝ)^192 = (f (i.val+1):ℝ)

theorem scaled_row {f : ℕ → ℤ} {x : Phase} (h : scaled x f)
    {i : ℕ} (hi : i < 4) : row i x * (2:ℝ)^192 = (f i:ℝ) := by
  interval_cases i
  · exact h.1
  · exact h.2 0
  · exact h.2 1
  · exact h.2 2

def shift (k q : ℕ) : ℕ → ℤ := if q = 0 then initNum (k+1) else tanNum (k+1)

theorem scaled_dest {k : ℕ} (hk : k < 47) (q : ℕ) :
    scaled (destination k q) (shift k q) := by
  unfold destination shift
  simp only [if_neg hk.ne]
  split
  · exact start_scaled (by omega)
  · exact tan_scaled (by omega)

def covered (b : Band) (n : ℤ) (c : Ball) : Bool :=
  decide (n + c.1 - c.2.1 - c.2.2 ≤ b.lo ∧ b.hi ≤ n + c.1 - c.2.1 + c.2.2)

theorem covered_encl {b : Band} {n : ℤ} {a : Ball} {P : ℕ} {x : ℝ} (h : b.InP P x)
    (hc : covered b n a = true) : encl (x * 2^P - n) a := by
  rw [covered,decide_eq_true_iff] at hc
  have l : (n:ℝ) + a.1 - a.2.1 - a.2.2 ≤ b.lo := by exact_mod_cast hc.1
  have r : (b.hi:ℝ) ≤ (n:ℝ) + a.1 - a.2.1 + a.2.2 := by exact_mod_cast hc.2
  rw [encl,abs_le]
  constructor <;> linarith only [l,r,h.1,h.2]

theorem center_ok {k i q : ℕ} {x : Phase} {b : HHMesh.Box} (hk : k < 47) (hi : i < 4)
    (h : b.InP 192 x)
    (hc : covered (channel b i) (shift k q i) (pick (dst k i q) f0) = true) :
    encl ((2:ℝ)^192 * (row i x - row i (destination k q))) (pick (dst k i q) f0) := by
  rw [mul_comm,sub_mul,scaled_row (scaled_dest hk q) hi]
  exact covered_encl (in_channel h hi) hc

theorem column_ok {i : ℕ} {x : Phase} {b : HHMesh.Box} {a : Ball} (hi : i < 4)
    (h : b.InP 128 x) (hc : covered (channel b i) 0 a = true) : holds (row i x) a := by
  have h' := covered_encl (in_channel h hi) hc
  simpa only [holds,O,Nat.cast_pow,Nat.cast_ofNat,Int.cast_zero,sub_zero] using h'

def tight (b : HHMesh.Box) (f : ℕ → ℤ) : Bool :=
  (List.range 4).all (fun i => decide ((channel b i).lo ≤ f i ∧ f i ≤ (channel b i).hi))

theorem tight_in {x : Phase} {f : ℕ → ℤ} {b : HHMesh.Box}
    (h : tight b f = true) (hs : scaled x f) : b.InP 192 x := by
  have c (i : ℕ) (hi : i < 4) : (channel b i).InP 192 (row i x) := by
    have u := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    rw [Band.InP,scaled_row hs hi]
    exact_mod_cast of_decide_eq_true u
  exact ⟨c 0 (by decide),c 1 (by decide),c 2 (by decide),c 3 (by decide)⟩

theorem convert {x : Phase} {b : HHMesh.Box} (h : b.In x) : b.InP 128 x := by
  simpa only [HHMesh.Box.In,HHMesh.Box.InP,Band.In,Band.InP,HHMesh.unit,Int.cast_pow,
    Int.cast_ofNat] using h

def basis (j i : ℕ) : ℤ := if j = i then 2^192 else 0

theorem basis_ok {k j : ℕ} (hj : j < 5) (ok : ¬(k = 0 ∧ j = 0)) :
    scaled (drive k j).2 (basis j) := by
  by_cases e : k = 0
  · subst k
    have h : 0 < j := by omega
    constructor
    · interval_cases j <;> norm_num [drive,axis,basis]
    · intro i
      interval_cases j <;> fin_cases i <;>
        norm_num [drive,axis,basis,HHFold.unit,Pi.single_apply]
  · constructor
    · interval_cases j <;> norm_num [drive,axis,basis,e]
    · intro i
      interval_cases j <;> fin_cases i <;>
        norm_num [drive,axis,basis,HHFold.unit,Pi.single_apply,e]

theorem from_exact {f : ℕ → ℤ} {x : Phase} {b : HHMesh.Box} (hs : scaled x f)
    (h : b.fits f 0 0 = true) : b.InP 128 x := by
  exact convert (HHMesh.Box.fits_sound h hs (by simp) (by simp))

theorem tan_in {k : ℕ} (hk : k < 48) {z : V} (hz : z ∈ Metric.closedBall trial radius)
    {b : HHMesh.Box} (ok : b.fits (tanNum k) (err k) (2^76) = true) :
    b.InP 128 (variation z k) := by
  have a (i : ℕ) :
      |HHShooting.read z i - HHShooting.read trial i| * 2^192 ≤ ((2^76:ℤ):ℝ) := by
    unfold HHShooting.read
    split
    · rename_i hi
      have h := (dist_le_pi_dist z trial ⟨i,hi⟩).trans (Metric.mem_closedBall.mp hz)
      rw [Real.dist_eq,radius] at h
      push_cast
      linarith only [h]
    · simp
  apply convert
  apply HHMesh.Box.fits_sound ok (tan_scaled hk)
  · cases k with
    | zero => simp [variation,err]
    | succ k => exact a _
  · intro i
    cases k <;> exact a _

#print axioms HHMatch.center_ok
#print axioms HHMatch.tan_in
end HHMatch
