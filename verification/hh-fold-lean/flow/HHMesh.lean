import HHMeshData

/-!
# Enclosure of each physical arc implies all first-return checks

The last arc ends at the unique upward crossing on the final mesh interval.
No derivative sign or prior assertion that an event occurs is required.
-/
noncomputable section
open Set HHFold
open HHShooting (FixedSegment ArrivalSegment)
namespace HHMesh

def ticks (k : ℕ) : ℝ := span (prefixBoxes k)
def lower : ℝ := ticks 47
def upper : ℝ := lower + endBox.time
def duration (k : ℕ) : ℝ := if k = 47 then upper else ticks k

theorem ticks_pos {k : ℕ} (hk : k < 48) : 0 < ticks k :=
  span_pos (checked_at hk)

theorem lower_nonneg : 0 ≤ lower := (ticks_pos (k:=47) (by decide)).le

theorem upper_pos : 0 < upper :=
  add_pos_of_nonneg_of_pos lower_nonneg (Box.pos checked_end.1)

theorem duration_pos {k : ℕ} (hk : k < 48) : 0 < duration k := by
  unfold duration
  split
  · exact upper_pos
  · exact ticks_pos hk

def Bounds (k : ℕ) (γ : ℝ → Phase) : Prop :=
  Enclosed γ 0 (prefixBoxes k) ∧ (k = 47 →
  (∀ s ∈ Icc (0:ℝ) endBox.time, endBox.In (γ (lower+s))) ∧
  before.In (γ lower).1 ∧ after.In (γ upper).1)

def Track (k : ℕ) (p : ℝ × Phase) : Prop :=
  ∃ γ : ℝ → Phase, Step p.1 (duration k) γ ∧ γ 0 = p.2 ∧ Bounds k γ

theorem fixedSegment {k : ℕ} {p : ℝ × Phase} (hk : k < 47) (h : Track k p) :
    ∃ y, FixedSegment p (ticks k) y := by
  obtain ⟨γ,s,g,_⟩ := h
  rw [duration, if_neg hk.ne] at s
  exact ⟨_,γ,s,g,rfl⟩

theorem fixed {k : ℕ} {p : ℝ × Phase} (hk : k < 47) (h : Track k p)
    (hj : p.1 ∈ Icc (6:ℝ) 7) (hs : k = 0 → p.2.1 = 20) :
    ∃ y, FixedSegment p (ticks k) y ∧ Run p.1 p.2 y False := by
  obtain ⟨γ,s,g,b⟩ := h
  rw [duration, if_neg hk.ne] at s
  refine ⟨_,⟨γ,s,g,rfl⟩,?_⟩
  have r := clear_run s hj (L:=0) le_rfl
    (show 0 + span (prefixBoxes k) ≤ ticks k by rw [zero_add]; exact le_rfl)
    (checked_at (by omega : k < 48)) b.1 (by rw [g];exact hs)
  rw [zero_add,g] at r
  exact r

theorem arrival {p : ℝ × Phase} (h : Track 47 p) (hj : p.1 ∈ Icc (6:ℝ) 7) :
    ∃ y, ArrivalSegment p lower upper y ∧ Run p.1 p.2 y True := by
  obtain ⟨γ,s,g,b⟩ := h
  rw [duration,if_pos rfl] at s
  have pos := Box.pos checked_end.1
  have hle : lower ≤ upper := le_add_of_nonneg_right pos.le
  have r := clear_run s hj (L:=0) le_rfl
    (show 0 + span (prefixBoxes 47) ≤ upper by rw [zero_add]; exact hle)
    (checked_at (by decide : 47 < 48)) b.1 (by simp)
  rw [zero_add,g] at r
  obtain ⟨last,low,high⟩ := b.2 rfl
  have sh := s.shift lower_nonneg pos (show lower + endBox.time ≤ upper from le_rfl)
  have inc : Step.RisingTube p.1 endBox.time (fun t => γ (lower+t)) :=
    fun t ht => lt_trans (by norm_num) (up_speed hj.1 (last t ht) checked_end.2.1)
  have lo : (γ (lower+0)).1 < 20 := by
    rw [add_zero]; exact Band.lt20 checked_end.2.2.1 low
  have hi : 20 < (γ (lower+endBox.time)).1 := Band.gt20 checked_end.2.2.2 high
  obtain ⟨t,⟨ht,⟨sec,_⟩,_⟩,_⟩ := sh.arrival inc lo hi
  have fr := Run.finish sh inc ht sec
  rw [add_zero] at fr
  refine ⟨γ (lower+t),⟨γ,s,g,?_,lower+t,?_,sec,rfl⟩,r.cons fr⟩
  · intro u hu
    have tu : u-lower ∈ Icc (0:ℝ) endBox.time :=
      ⟨sub_nonneg.mpr hu.1,sub_le_iff_le_add'.mpr hu.2⟩
    have up := inc _ tu
    simpa only [add_sub_cancel] using up
  · exact ⟨lt_add_of_pos_right _ ht.1, add_lt_add_right ht.2 _⟩

#print axioms HHMesh.fixed
#print axioms HHMesh.arrival

end HHMesh
