import HHEventDefs

/-!
# Uniform neighborhoods for all shooting nodes

The closed ball used to solve the shooting equations is inside these larger
open neighborhoods. The latter include all directions of the initial voltage,
even at the node where the actual shooting equation sets that voltage to 20.
-/
noncomputable section
open Metric Set Filter Topology
namespace HHWindow
open HHShooting
open HHBound (I V radius)

abbrev Input := ℝ × Phase

def center (k : ℕ) : Input := (trial 3,state trial k)
def width : ℝ := 1/2^116
def window (k : ℕ) := closedBall (center k) width

private theorem read_dist (z : V) (hz : z ∈ closedBall trial radius) (j : ℕ) :
    dist (read z j) (read trial j) ≤ radius := by
  unfold HHShooting.read
  split
  · exact (dist_le_pi_dist _ _ _).trans hz
  · simp [radius]

theorem node_dist {z : V} (hz : z ∈ closedBall trial radius) (k : ℕ) :
    dist (z 3, state z k) (center k) ≤ radius := by
  have nonneg : 0 ≤ radius := by norm_num [radius]
  rw [center, Prod.dist_eq, max_le_iff]
  refine ⟨(dist_le_pi_dist _ _ _).trans hz, ?_⟩
  cases k with
  | zero =>
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨le_trans (le_of_eq (dist_self _)) nonneg,
      (dist_pi_le_iff nonneg).mpr (fun i => read_dist z hz i.val)⟩
  | succ k =>
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨read_dist z hz _,(dist_pi_le_iff nonneg).mpr (fun i => read_dist z hz _)⟩

theorem near {z : V} (hz : z ∈ closedBall trial radius) (k : ℕ) :
    ∀ᶠ p : Input in 𝓝 (z 3, state z k), p ∈ window k :=
  closedBall_mem_nhds_of_mem (mem_ball.mpr ((node_dist hz k).trans_lt
    (by norm_num [width,radius] : radius < width)))

private def num (i : ℕ) : ℤ := (trialNums[i]?).getD 0
private def vNum (k : ℕ) : ℤ :=
  if k = 0 then 20 * 2^192 else num (7+8*(k-1))
private def gNum (k i : ℕ) : ℤ :=
  if k = 0 then num i else num (8+8*(k-1)+i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem check :
    ∀ k : Fin 48,
    (-19:ℤ)*2^192 ≤ vNum k ∧ vNum k ≤ 149*2^192 ∧
    ∀ i : Fin 3, 2^192 ≤ 100*gNum k i ∧ 100*gNum k i ≤ 99*2^192 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem coord (i : ℕ) (hi : i < 383) :
    read trial i = (num i : ℝ) / 2^192 := by
  have h : i < trialNums.length := trial_length.symm ▸ hi
  unfold HHShooting.read num
  rw [dif_pos hi,List.getElem?_eq_getElem h]
  rfl

private theorem vEq (k : ℕ) (hk : k < 48) :
    (state trial k).1 = (vNum k : ℝ) / 2^192 := by
  cases k with
  | zero => norm_num [state,vNum]
  | succ k => exact coord _ (by omega)

private theorem gEq (k : ℕ) (hk : k < 48) (i : Fin 3) :
    (state trial k).2 i = (gNum k i : ℝ) / 2^192 := by
  cases k with
  | zero => exact coord _ (by omega)
  | succ k => exact coord _ (by omega)

theorem current {k : ℕ} {p : Input} (hp : p ∈ window k) : p.1 ∈ Icc (6:ℝ) 7 := by
  change dist p (trial 3, state trial k) ≤ width at hp
  rw [Prod.dist_eq, max_le_iff] at hp
  have H : |p.1 - trial 3| ≤ width := Real.dist_eq _ _ ▸ hp.1
  rw [trial_3] at H
  unfold width at H
  constructor <;> linarith only [abs_le.mp H]

theorem physical {k : ℕ} (hk : k < 48) {p : Input} (hp : p ∈ window k) :
    (-20 ≤ p.2.1 ∧ p.2.1 ≤ 150) ∧ ∀ i : Fin 3, 0 ≤ p.2.2 i ∧ p.2.2 i ≤ 1 := by
  obtain ⟨a,b,c⟩ := check ⟨k,hk⟩
  change dist p (trial 3, state trial k) ≤ width at hp
  rw [Prod.dist_eq,max_le_iff,Prod.dist_eq,max_le_iff] at hp
  constructor
  · have lo : (-19:ℝ)*2^192 ≤ (vNum k : ℝ) := by exact_mod_cast a
    have hi : (vNum k : ℝ) ≤ 149*2^192 := by exact_mod_cast b
    have h : dist p.2.1 (state trial k).1 ≤ width := hp.2.1
    rw [Real.dist_eq,vEq k hk] at h
    unfold width at h
    constructor <;> linarith only [lo,hi,abs_le.mp h]
  · intro i
    have lo : (2:ℝ)^192 ≤ 100*(gNum k i : ℝ) := by exact_mod_cast (c i).1
    have hi : 100*(gNum k i : ℝ) ≤ 99*2^192 := by exact_mod_cast (c i).2
    have h : dist (p.2.2 i) ((state trial k).2 i) ≤ width :=
      (dist_le_pi_dist _ _ i).trans hp.2.2
    rw [Real.dist_eq,gEq k hk i] at h
    unfold width at h
    constructor <;> linarith only [lo,hi,abs_le.mp h]

#print axioms HHWindow.physical
#print axioms HHWindow.near
end HHWindow
