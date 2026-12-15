import HHEventBracket
import HHJetLists
import HHSchedule

/-! Both terminal meshes evaluate the physical trajectory on a common
clock. The coefficients in an event test are the final coefficients of
the same checked list used in the integration. -/
noncomputable section
namespace HHArrival
open HHMesh HHVar HHBundle HHShooting Set
open scoped ContDiff

private theorem final_stamp {P : ℕ} {xs : List Raw} (ok : checkList P 47 xs = true) :
    (back xs).time P = stepSize P := by
  simp only [checkList, Bool.and_eq_true, beq_iff_eq] at ok
  have h := congrArg List.getLast? ok.1.1
  have last : (schedule P 47).getLast? = some endBox.len := by
    unfold schedule
    dsimp only [if_true]
    split <;> rfl
  rw [last,List.getLast?_map] at h
  have val : (back xs).ticks = endBox.len := by
    unfold back
    cases hh : xs.getLast? with
    | none => simp [hh] at h
    | some a => simpa [hh] using h
  rw [Raw.time,val,stepSize,Box.time]
  split <;> norm_num
  ring

private theorem clock_eq (P : ℕ) : upper - stepSize P = base P := by
  unfold upper stepSize base
  split <;> ring

variable {P : ℕ} {ι E : Type} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → E}
    {L : ι → E →L[ℝ] Phase} {xs : ι → List Raw} {γ : ℝ → E}

theorem bounded_at_time (c : ι) (ok : ∀ i, checkList P 47 (xs i) = true)
    (cert : CertList P G L xs) (smooth : ContDiff ℝ ∞ G)
    (init : Starts P L (front ∘ xs) (γ 0))
    (run : ∀ t ∈ Icc 0 upper, HasDerivAt γ (G (γ t)) t) :
    ∀ r ∈ Icc (0:ℝ) 1, ∀ i, Bounded P ((back (xs i)).coeffs P) r (L i (γ (clock P r))) := by
  intro r hr i
  have rr : ∀ t ∈ Icc 0 (clock P r), HasDerivAt γ (G (γ t)) t :=
    fun t ht => run t ⟨ht.1,ht.2.trans (clock_mem hr).2⟩
  have span : ((xs c).map (fun a => a.time P)).sum = upper := span_of_check (ok c)
  have lo : upper - (back (xs c)).time P ≤ clock P r := by
    rw [final_stamp (ok c),clock_eq,clock]
    exact le_add_of_nonneg_right (mul_nonneg (step_pos P).le hr.1)
  have h := (bounded_of_terminal c ok cert smooth span init rr lo (clock_mem hr).2).2 i
  dsimp only [Function.comp_apply] at h
  rw [final_stamp (ok c),clock_eq,clock,add_sub_cancel_left,
      mul_div_cancel_left₀ _ (step_pos P).ne'] at h
  exact h

#print axioms bounded_at_time
end HHArrival
