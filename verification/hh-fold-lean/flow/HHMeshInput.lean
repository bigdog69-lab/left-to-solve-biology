import HHMeshChain
import HHWindow

/-!
# Exact inclusion of the trial neighborhood in the initial intervals

The numerical trial list has 192 fractional bits. All interval comparisons
happen after multiplying by the exact power of two. At node zero the
voltage coordinate is fixed on the section.
-/
noncomputable section
open Metric Set HHShooting
namespace HHMesh

def initNum (k i : ℕ) : ℤ :=
  if k = 0 ∧ i = 0 then 20 * 2^192
  else (trialNums[if k = 0 then i-1 else 7+8*(k-1)+i]?).getD 0

def tanNum (k i : ℕ) : ℤ :=
  if k = 0 ∧ i = 0 then 0
  else (trialNums[if k = 0 then i+3 else 11+8*(k-1)+i]?).getD 0

set_option maxRecDepth 4096 in
theorem scaled_read (i : ℕ) (hi : i < 383) :
    HHShooting.read trial i * (2:ℝ)^192 = ((trialNums[i]?).getD 0 : ℤ) := by
  have h : i < trialNums.length := trial_length.symm ▸ hi
  unfold HHShooting.read
  rw [dif_pos hi,List.getElem?_eq_getElem h]
  unfold trial
  rw [div_mul_cancel₀ _ (by norm_num)]
  rfl

theorem start_scaled {k : ℕ} (hk : k < 48) :
    (state trial k).1 * (2:ℝ)^192 = (initNum k 0 : ℝ) ∧
    ∀ i : Fin 3, (state trial k).2 i * (2:ℝ)^192 = (initNum k (i.val+1) : ℝ) := by
  cases k with
  | zero =>
    refine ⟨by norm_num [state,initNum], fun i => ?_⟩
    exact scaled_read i.val (by omega)
  | succ k =>
    refine ⟨scaled_read _ (by omega), fun i => ?_⟩
    rw [state,initNum,if_neg (by simp),if_neg (by simp)]
    change HHShooting.read trial (8 + 8 * k + i.val) * _ = _
    rw [scaled_read _ (by omega)]
    simp only [Nat.add_sub_cancel,show 7+8*k+(i.val+1)=8+8*k+i.val by omega]

theorem tan_scaled {k : ℕ} (hk : k < 48) :
    (variation trial k).1 * (2:ℝ)^192 = (tanNum k 0 : ℝ) ∧
    ∀ i : Fin 3, (variation trial k).2 i * (2:ℝ)^192 = (tanNum k (i.val+1) : ℝ) := by
  cases k with
  | zero =>
    refine ⟨by norm_num [variation,tanNum], fun i => ?_⟩
    change HHShooting.read trial (4+i.val) * _ = _
    rw [scaled_read _ (by omega),tanNum,if_neg (by simp),if_pos rfl]
    rw [show i.val+1+3=4+i.val by omega]
  | succ k =>
    refine ⟨scaled_read _ (by omega), fun i => ?_⟩
    rw [variation,tanNum,if_neg (by simp),if_neg (by simp)]
    change HHShooting.read trial (12 + 8 * k + i.val) * _ = _
    rw [scaled_read _ (by omega)]
    simp only [Nat.add_sub_cancel,show 11+8*k+(i.val+1)=12+8*k+i.val by omega]

def Band.fits (b : Band) (n r : ℤ) : Bool :=
  decide (b.lo * 2^64 ≤ n-r ∧ n+r ≤ b.hi * 2^64)

def Box.fits (b : Box) (f : ℕ → ℤ) (r s : ℤ) : Bool :=
  b.u.fits (f 0) r && b.m.fits (f 1) s && b.n.fits (f 2) s && b.h.fits (f 3) s

def err (k : ℕ) : ℤ := if k = 0 then 0 else 2^76

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem inputs_checked : ∀ k : Fin 48, (initial k).fits (initNum k) (err k) (2^76) = true := by
  decide +kernel

theorem Band.fits_sound {b : Band} {x y : ℝ} {r n : ℤ} (ok : b.fits n r = true)
    (e : y * 2^192 = (n:ℝ)) (d : |x-y| * 2^192 ≤ (r:ℝ)) : b.In x := by
  rw [Band.fits,decide_eq_true_iff] at ok
  have l : (b.lo:ℝ) * 2^64 ≤ (n:ℝ)-r := by exact_mod_cast ok.1
  have u : (n:ℝ)+r ≤ (b.hi:ℝ) * 2^64 := by exact_mod_cast ok.2
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^192),← abs_mul,abs_le] at d
  unfold Band.In unit
  push_cast
  constructor <;> linarith only [d,l,u,e]

theorem Box.fits_sound {b : Box} {x y : Phase} {r s : ℤ} {f : ℕ → ℤ}
    (ok : b.fits f r s = true)
    (e : y.1 * 2^192 = (f 0:ℝ) ∧ ∀ i : Fin 3, y.2 i * 2^192 = (f (i.val+1) : ℝ))
    (d : |x.1-y.1| * 2^192 ≤ (r:ℝ))
    (g : ∀ i : Fin 3, |x.2 i-y.2 i| * 2^192 ≤ (s:ℝ)) : b.In x := by
  simp only [Box.fits,Bool.and_eq_true] at ok
  exact ⟨Band.fits_sound ok.1.1.1 e.1 d,Band.fits_sound ok.1.1.2 (e.2 0) (g 0),
    Band.fits_sound ok.1.2 (e.2 1) (g 1),Band.fits_sound ok.2 (e.2 2) (g 2)⟩

theorem initial_from_check {k : ℕ} {p : HHWindow.Input} {b : Box} (hk : k < 48)
    (hp : p ∈ HHWindow.window k) (hs : k = 0 → p.2.1 = 20)
    (ok : b.fits (initNum k) (err k) (2^76) = true) : b.In p.2 := by
  apply Box.fits_sound ok (start_scaled hk)
  all_goals
    change dist p (trial 3,state trial k) ≤ HHWindow.width at hp
    rw [Prod.dist_eq,max_le_iff,Prod.dist_eq,max_le_iff] at hp
  · by_cases h : k = 0
    · subst k; simp [hs rfl,state,err]
    have d : dist p.2.1 (state trial k).1 ≤ HHWindow.width := hp.2.1
    rw [Real.dist_eq,HHWindow.width] at d
    rw [err,if_neg h]
    push_cast
    linarith only [d]
  · intro i
    have d : dist (p.2.2 i) ((state trial k).2 i) ≤ HHWindow.width :=
      (dist_le_pi_dist _ _ i).trans hp.2.2
    rw [Real.dist_eq,HHWindow.width] at d
    push_cast
    linarith only [d]

theorem input {k : ℕ} {p : HHWindow.Input} (hk : k < 48)
    (hp : p ∈ HHWindow.window k) (hs : k = 0 → p.2.1 = 20) :
    (initial k).In p.2 :=
  initial_from_check hk hp hs (inputs_checked ⟨k,hk⟩)

#print axioms HHMesh.input
end HHMesh
