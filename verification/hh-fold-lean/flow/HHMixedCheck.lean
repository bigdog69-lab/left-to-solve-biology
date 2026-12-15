import HHMixedTable
import HHEnclosePhysical

/-!
# Verification of a mixed Taylor coefficient table by induction

The first output is tested against the base point. All subsequent rows
are determined by the four Taylor recurrences, using rate enclosures at
the initial voltage. This applies separately to each endpoint table and
to each remainder table on a full tube.
-/

namespace HHMixed
open HHVar HHQ HHAlg

abbrev Rates := Fin 6 → ℕ → B
abbrev Evaluator := ℕ → (ℕ → B) → (ℕ → D) → ℕ → D

def EvalSound (ev : Evaluator) : Prop :=
  ∀ {p k : ℕ} {r : ℕ → B} {u : ℕ → D} {R : ℕ → ℝ} {U : ℕ → W},
    (∀ i ≤ k+2, (r i).In p (R i)) → (∀ i ≤ k, Covers (u i) p (U i)) →
    Covers (ev p r u k) p (evaluate R U k)

def Table.Rates (A : Table) (P N : ℕ) (rs : HHMixed.Rates) : Prop :=
  ∀ x, A.Hit P 0 x → ∀ i : Fin 6, ∀ k < N+2,
    (rs i k).In P (16^k * HHRate.rate (HHRate.rows i) k x.1.1.1)

def Table.passes (A : Table) (ev : Evaluator) (p hn den : ℕ) (j : D) (rs : HHMixed.Rates)
    (k : ℕ) : Bool :=
  let v := fun i => ev p (rs i) A.u
  decide (D.nextU p hn den j A.u A.m A.n A.h k = A.u (k+1) ∧
    D.nextGate p hn den A.m (v 2) (v 3) k = A.m (k+1) ∧
    D.nextGate p hn den A.n (v 0) (v 1) k = A.n (k+1) ∧
    D.nextGate p hn den A.h (v 4) (v 5) k = A.h (k+1))

theorem tracks_of_passes {A : Table} {ev : Evaluator} {p hn den N : ℕ} {j : D}
    {rs : Rates} {J a : ℝ} (good : EvalSound ev) (hd : 0 < den)
    (hj : Covers j p ((J,a),(0,0))) (hr : A.Rates p N rs)
    (checked : ∀ k < N, A.passes ev p hn den j rs k = true) :
    A.Tracks p N ((hn:ℝ)/den) J a := by
  intro x hx k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simpa [state] using hx
    | succ k =>
      have ok := checked k hk
      simp only [Table.passes,decide_eq_true_eq] at ok
      have f : ∀ i ≤ k, A.Hit p i (state ((hn:ℝ)/den) J a x i) :=
        fun i hi => ih i (by omega) (by omega)
      have u := fun i hi => (f i hi).1
      have m := fun i hi => (f i hi).2.1
      have n := fun i hi => (f i hi).2.2.1
      have h := fun i hi => (f i hi).2.2.2
      have r (j : Fin 6) (i : ℕ) (hi : i ≤ k) :
          Covers (ev p (rs j) A.u i) p (scaled j ((hn:ℝ)/den) J a x i) :=
        good (fun l hl => hr _ hx j l (by omega)) (fun l hl => u l (hl.trans hi))
      have eq := state_succ ((hn:ℝ)/den) J a x k
      dsimp only at eq
      unfold Table.Hit
      rw [←ok.1,←ok.2.1,←ok.2.2.1,←ok.2.2.2,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]
      exact ⟨Covers.nextU hd hj u m n h,Covers.nextGate hd m (r 2) (r 3),
        Covers.nextGate hd n (r 0) (r 1),Covers.nextGate hd h (r 4) (r 5)⟩

#print axioms tracks_of_passes
end HHMixed
