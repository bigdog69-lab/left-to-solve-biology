import HHSupport
import HHReuse
import HHSelectTan

/-!
# Assemble the 383 by 383 matrix from the local differential cells

All 1,902 local boxes concern the derivative of a single elementary
flight in one state or current direction. For q = 1 the mixed second
derivative also uses the tangent stored at that node. This proof takes
care of the other 144,787 cells, including signs, zeros, copies and the
normalization equation.
-/
noncomputable section
namespace HHRaw
open HHShooting HHJet
open HHBound (I V e)

def FlightBoxes (A : Arcs) (z : V) : Prop :=
  ∀ k < 48, ∀ i < 4, ∀ j < 5, ∀ q < 2, ¬(k = 0 ∧ j = 0) → ¬(k = 47 ∧ i = 0) →
    holds (row i (elem A z k j q)) (pull k i j q)

private theorem project_e (b : I) (n : Nat) :
    HHShooting.read (e b) n = if b.val = n then 1 else 0 := by
  unfold HHShooting.read
  split
  · simp [e,Pi.single_apply,Fin.ext_iff,eq_comm]
  · exact (if_neg (by omega : b.val ≠ n)).symm

private theorem coord_zero (j : Nat) : coord 0 j = 0 := by
  unfold coord
  split_ifs <;> rfl

private theorem gate_zero (j : Nat) : gate 0 j = 0 := by
  unfold gate
  split <;> rfl

private theorem coord_state (d : V) (k i : Nat) (hi : i < 4) :
    coord (state d (k+1)) i = HHShooting.read d (7+8*k+i) := by
  interval_cases i
  · rfl
  · change HHShooting.read d (8+8*k+0) = _
    congr 1
    omega
  · change HHShooting.read d (8+8*k+1) = _
    congr 1
    omega
  · change HHShooting.read d (8+8*k+2) = _
    congr 1
    omega

private theorem coord_var (d : V) (k i : Nat) (hi : i < 4) :
    coord (variation d (k+1)) i = HHShooting.read d (11+8*k+i) := by
  interval_cases i
  · rfl
  · change HHShooting.read d (12+8*k+0) = _
    congr 1
    omega
  · change HHShooting.read d (12+8*k+1) = _
    congr 1
    omega
  · change HHShooting.read d (12+8*k+2) = _
    congr 1
    omega

theorem predictor_off (A : Arcs) (z : V) {a b : I}
    (ha : a.val < 382) (hb : ¬active (stepOf a.val) b.val) :
    predictor A z (e b) a = -(if b.val = link a.val then 1 else 0) := by
  have hk : stepOf a.val < 48 := by unfold stepOf; split <;> omega
  obtain ⟨hd,hv⟩ := inactive (b:=b) hk hb
  have ds : dAdvance A z (e b) (stepOf a.val) = 0 := by
    simp only [dAdvance,hd,map_zero]
  have dv : dPropagate A z (e b) (stepOf a.val) = 0 := by
    have he : ((0:ℝ),variation (e b) (stepOf a.val)) = (0:ℝ × Phase) := by rw [hv]; rfl
    simp only [dPropagate,hd,he,map_zero,zero_apply,add_zero]
  unfold stepOf at ds dv
  unfold predictor link
  by_cases small : a.val < 376
  · simp only [if_pos small] at ds dv ⊢
    by_cases lo : a.val % 8 < 4
    · have eq : 7 + 8*(a.val/8) + a.val%8 = 7+a.val := by omega
      simp only [if_pos lo,ds,coord_zero,coord_state _ _ _ lo,project_e,eq,zero_sub]
    · have hi : a.val % 8 - 4 < 4 := by omega
      have eq : 11 + 8*(a.val/8) + (a.val%8-4) = 7+a.val := by omega
      simp only [if_neg lo,dv,coord_zero,coord_var _ _ _ hi,project_e,eq,zero_sub]
  · simp only [if_neg small] at ds dv ⊢
    by_cases lo : a.val < 379
    · have hi : a.val - 376 < 3 := by omega
      rw [if_pos lo,if_pos lo,ds]
      change gate 0 _ - _ = _
      rw [gate_zero,zero_sub]
      simp only [gate,dif_pos hi,start,project_e]
    · have hi : a.val - 379 < 3 := by omega
      rw [if_neg lo,if_pos ha,if_neg lo,if_pos ha,dv]
      change gate 0 _ - _ = _
      rw [gate_zero,zero_sub]
      simp only [gate,dif_pos hi,tangent,project_e]

theorem cover_indices {a : I} (ha : a.val < 382) :
    ∃ k i q, k < 48 ∧ i < 4 ∧ q < 2 ∧ ¬(k = 47 ∧ i = 0) ∧ a.val = dst k i q ∧
      stepOf a.val = k := by
  by_cases h : a.val < 376
  · refine ⟨a.val/8,a.val%4,(a.val%8)/4,by omega,by omega,by omega,by omega,?_,?_⟩
    · unfold dst
      split <;> omega
    · exact if_pos h
  · by_cases g : a.val < 379
    · exact ⟨47,a.val-375,0,by decide,by omega,by decide,by omega,
        by simp only [dst,if_true]; omega,if_neg h⟩
    · exact ⟨47,a.val-378,1,by decide,by omega,by decide,by omega,
        by simp only [dst,if_true]; omega,if_neg h⟩

theorem assembled {A : Arcs} {z : V} (f : FlightBoxes A z) (a b : I) :
    holds (predictor A z (e b) a) (pick a.val (slice b.val)) := by
  by_cases ha : a.val < 382
  · by_cases hb : active (stepOf a.val) b.val
    · obtain ⟨k,i,q,hk,hi,hq,he,hd,hk'⟩ := cover_indices ha
      rw [hk'] at hb
      rcases active_cases hb with ⟨j,hj,hg,hs⟩ | ⟨j,hj,hg,hs⟩
      · obtain ⟨hx,hv,ls,lv,hl⟩ := select (b:=b) hk hj hg hs
        change (e b 3,stateDir (e b) k) = drive k j at hx
        rw [selectOut A z (e b) hk hi hq he hd ls lv hl]
        have ez : ((0:ℝ),variation (e b) k) = (0:ℝ × Phase) := by rw [hv]; rfl
        have term := f k hk i hi j hj q hq hg he
        rw [pull,if_neg (not_or.mpr ⟨hg,he⟩)] at term
        simp only [dAdvance,dPropagate,hx,ez,map_zero,add_zero,hd,hs]
        exact term
      · obtain ⟨hx,hv,ls,lv,hl⟩ := selectTan (b:=b) hk hj hg hs
        rw [selectOut A z (e b) hk hi hq he hd ls lv hl]
        have ht := source_copy hk hi hj hg he
        rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl
        · simp only [hd,hs,ht.1,if_true,dAdvance,hx,map_zero]
          simp [holds,encl]
        · simp only [hd,hs,ht.2,one_ne_zero,if_false,dPropagate,hx,hv,
            map_zero,zero_apply,zero_add]
          have term := f k hk i hi j (by omega) 0 (by decide) hg he
          simp only [elem,if_true,drive,if_neg (by omega : j ≠ 4)] at term
          exact term
    · rw [inactive_entry ha b hb,predictor_off A z ha hb]
      split <;> simp [holds,encl]
  · have eq : a = 382 := Fin.ext (show a.val = 382 by omega)
    subst a
    change holds (HHShooting.read (e b) 6) (pick 382 (slice b.val))
    rw [project_e,(info b).2.1]
    split <;> simp [holds,encl]

theorem assemble {A : Arcs} {z : V} (f : FlightBoxes A z) : DerivBox A z := by
  intro b a
  have h := assembled f a b
  have hb : b.val < cells.length := by rw [cells_size]; exact b.isLt
  rw [slice,List.getElem?_eq_getElem hb] at h
  change holds (predictor A z (e b) a) (pick a.val (column b)) at h
  simp only [holds,encl,O,Nat.cast_pow,Nat.cast_ofNat,(pick_correct a (column b)).1,
    (pick_correct a (column b)).2] at h
  rw [mul_comm]
  exact h

#print axioms HHRaw.assemble
end HHRaw
