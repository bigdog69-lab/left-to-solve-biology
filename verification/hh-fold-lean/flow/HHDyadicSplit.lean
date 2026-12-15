import HHDyadicSplitDefs

/-!
## Validation of the factored gate-rate substitution

The scalar powers start with degree one, so the first derivative and
the second derivative need only one and two extra input coefficients.
No power of an interval with nonzero radius is identified with zero.
The constant displacement cancels against the actual base voltage.
-/
namespace HHQ.Covers
open HHAlg HHTrial
variable {p k : ℕ} {u : ℕ → D} {U : ℕ → W} {r : Series} {R : ℕ → ℝ}

theorem dr_in (hr : ∀ i ≤ k+1, (r i).In p (R i)) :
    ∀ i ≤ k, (D.dr r i).In p (dr R i) := by
  intro i hi
  unfold dr D.dr
  rw [mul_comm]
  simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using
    times_in (hr (i+1) (by omega)) (i+1)

theorem prod_in {f g : Series} {F G : ℕ → ℝ} (hf : ∀ i ≤ k, (f i).In p (F i))
    (hg : ∀ i ≤ k, (g i).In p (G i)) :
    ∀ i ≤ k, (prod p f g i).In p (HHRate.prod F G i) :=
  fun _ hi => B.conv_in (fun j hj => hf j (hj.trans hi)) (fun j hj => hg j (hj.trans hi))

private theorem spw_one (z : ℕ → ℝ) (k : ℕ) : spw z 1 k = z k := by
  rw [spw,HHRate.prod,Finset.sum_eq_single k]
  · simp [spw]
  · intro i hi ne
    have h : k-i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [spw,h]
  · simp

private theorem lower_zero {z : ℕ → ℝ} (hz : z 0 = 0) {i k : ℕ} (h : k < i) :
    spw z i k = 0 := by
  induction i generalizing k with
  | zero => omega
  | succ i ih =>
    rw [spw,HHRate.prod]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases e : j = 0
    · rw [e,hz,zero_mul]
    · have := Finset.mem_range.mp hj
      rw [ih (k:=k-j) (by omega),mul_zero]

private theorem power_in {z : ℕ → ℝ} {v : Series} (hz : z 0 = 0)
    (hv : ∀ j ≤ k, (HHTrial.delta v j).In p (z j)) (i : ℕ) :
    (HHTrial.powers p v i k).In p (spw z (i+1) k) := by
  induction i generalizing k with
  | zero =>
    rw [HHTrial.powers,spw_one]
    exact hv _ le_rfl
  | succ i ih =>
    simp only [HHTrial.powers]
    by_cases h : k < i+2
    · rw [if_pos h,lower_zero hz h]; exact B.In.zero _
    · rw [if_neg h,spw]
      exact prod_in (f:=HHTrial.delta v) (g:=HHTrial.powers p v i) hv
        (fun j hj => ih (k:=j) (fun l hl => hv l (hl.trans hj))) k le_rfl

theorem sev_in {z : ℕ → ℝ} {v : Series} (hz : z 0 = 0)
    (hv : ∀ j ≤ k, (HHTrial.delta v j).In p (z j))
    (hr : ∀ i ≤ k, (r i).In p (R i)) :
    ∀ j ≤ k, (rate p r v j).In p (sev R z j) := by
  intro j hj
  by_cases h : j = 0
  · subst j
    simpa [rate,sev,spw] using hr 0 (Nat.zero_le _)
  rw [rate, if_neg h, sev, Finset.sum_range_succ']
  rw [show spw z 0 j = 0 by simp [spw,h],mul_zero,add_zero]
  exact B.dot_in (fun i hi => hr (i+1) (by omega))
    (fun i _ => power_in hz (fun l hl => hv l (hl.trans hj)) i)

theorem factored (hr : ∀ i ≤ k+2, (r i).In p (R i))
    (hu : ∀ i ≤ k, Covers (u i) p (U i)) :
    Covers (D.factored p r u k) p (HHAlg.factored R U k) := by
  let z := fun i => (HHAlg.delta U i).1.1
  let v := fun i => (u i).1.1
  have hz : z 0 = 0 := by simp [z,HHAlg.delta,HHAlg.scalar]
  have hd (j : ℕ) (hj : j ≤ k) : Covers (D.delta u j) p (HHAlg.delta U j) := delta (hu j hj)
  have hv (j : ℕ) (hj : j ≤ k) : (HHTrial.delta v j).In p (z j) := by
    have h := (hd j hj).1
    unfold HHTrial.delta
    by_cases e : j = 0
    · rw [if_pos e,e,hz]; exact B.In.zero _
    · rw [if_neg e]; simp only [D.delta,if_neg e] at h; exact h
  have he (j : ℕ) (hj : j ≤ k) := (hd j hj).2.1
  have hn (j : ℕ) (hj : j ≤ k) := (hd j hj).2.2.1
  have hw (j : ℕ) (hj : j ≤ k) := (hd j hj).2.2.2
  have hf := sev_in hz hv (r:=r) (R:=R) (fun i hi => hr i (by omega))
  have hg := sev_in hz hv (r:=D.dr r) (R:=dr R) (dr_in (fun i hi => hr i (by omega)))
  have hh := sev_in hz hv (r:=D.dr (D.dr r)) (R:=dr (dr R)) (dr_in (dr_in hr))
  exact ⟨hf k le_rfl,prod_in hg he k le_rfl,prod_in hg hn k le_rfl,
    (prod_in hg hw k le_rfl).add (prod_in (prod_in hh hn) he k le_rfl)⟩

#print axioms factored
end HHQ.Covers
