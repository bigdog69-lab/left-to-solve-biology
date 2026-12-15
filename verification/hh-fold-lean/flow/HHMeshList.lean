import HHMeshSigns

/-! Place the steps of an arc in succession on the same physical clock. -/
noncomputable section
open Set HHFold
namespace HHMesh

def span (bs : List Box) : ℝ := (bs.map Box.time).sum

def check (k : ℕ) : List Box → Bool
  | [] => false
  | b :: bs => decide (b.ordinary (k=0)) && bs.all (fun a => decide (a.ordinary False))

def Enclosed (γ : ℝ → Phase) (L : ℝ) : List Box → Prop
  | [] => True
  | b :: bs => (∀ t ∈ Icc (0:ℝ) b.time, b.In (γ (L+t))) ∧ Enclosed γ (L+b.time) bs

theorem Box.pos {b : Box} (l : 0 < b.len) : 0 < b.time := by
  unfold Box.time
  positivity

private theorem spanNN (bs : List Box) : 0 ≤ span bs := by
  induction bs with
  | nil => simp [span]
  | cons b bs ih =>
    rw [show span (b::bs) = b.time + span bs by simp [span]]
    exact add_nonneg (by unfold Box.time; positivity) ih

theorem span_pos {bs : List Box} {k : ℕ} (ok : check k bs = true) : 0 < span bs := by
  cases bs with
  | nil => simp [check] at ok
  | cons b bs =>
    rw [check, Bool.and_eq_true, decide_eq_true_iff] at ok
    rw [show span (b::bs) = b.time + span bs by simp [span]]
    exact add_pos_of_pos_of_nonneg (Box.pos ok.1.1) (spanNN bs)

theorem clear_run {J U : ℝ} {γ : ℝ → Phase}
    (traj : Step J U γ) (j : J ∈ Icc (6:ℝ) 7)
    {bs : List Box} {k : ℕ} {L : ℝ}
    (hl : 0 ≤ L) (he : L + span bs ≤ U) (ok : check k bs = true)
    (enc : Enclosed γ L bs) (first : k = 0 → (γ L).1 = 20) :
    Run J (γ L) (γ (L + span bs)) False := by
  induction bs generalizing L k with
  | nil => simp [check] at ok
  | cons b bs ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_iff] at ok
    have sl : span (b::bs) = b.time + span bs := by simp [span]
    rw [sl, ← add_assoc] at he ⊢
    rw [Enclosed] at enc
    have pos := Box.pos ok.1.1
    have stop := (le_add_of_nonneg_right (spanNN bs)).trans he
    have sh := traj.shift hl pos stop
    have c : Step.Clear J b.time (fun t => γ (L+t)) :=
      clear j ok.1 enc.1 (by simpa using first)
    have curr : Run J (γ L) (γ (L+b.time)) False := by
      simpa only [add_zero] using Run.single sh c
    cases bs with
    | nil => simpa [span] using curr
    | cons d ds =>
      rw [List.all_cons, Bool.and_eq_true, decide_eq_true_iff] at ok
      have rest : check 1 (d::ds) = true := by
        rw [check, Bool.and_eq_true, decide_eq_true_iff]
        exact ⟨by simpa using ok.2.1,ok.2.2⟩
      exact curr.cons (ih (add_nonneg hl pos.le) he rest enc.2 (by simp))

end HHMesh
