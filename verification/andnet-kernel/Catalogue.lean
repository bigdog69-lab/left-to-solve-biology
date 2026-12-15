import Problem
import SixCases
namespace Bio.AndNet
open AndNetSinks
variable {V : Type} {P N : V → V → Prop} {x : V → Prop}
    {i j k : V} {s : Bool} {l : List V}

theorem literal (a : Active P N x i j) : P i j ∨ N i j := by
  classical
  by_cases p : P i j
  · exact Or.inl p
  refine Or.inr ?_
  apply Classical.byContradiction
  intro n
  apply a
  have pos : ∀ y, P y j → (Toggle x i y ↔ x y) := by
    intro y hy
    have ne : y ≠ i := fun he => p (he ▸ hy)
    simp [Toggle, ne]
  have neg : ∀ y, N y j → (Toggle x i y ↔ x y) := by
    intro y hy
    have ne : y ≠ i := fun he => n (he ▸ hy)
    simp [Toggle, ne]
  exact ⟨fun h => ⟨fun y hy => (pos y hy).mpr (h.1 y hy),
    fun y hy a' => h.2 y hy ((neg y hy).mp a')⟩,
    fun h => ⟨fun y hy => (pos y hy).mp (h.1 y hy),
    fun y hy a' => h.2 y hy ((neg y hy).mpr a')⟩⟩

theorem sign_match (a : Active P N x i j) :
    (P i j → (x i ↔ On P N x j)) ∧ (N i j → ¬ (x i ↔ On P N x j)) := by
  classical
  have h : ¬ On P N x j → On P N (Toggle x i) j := by
    intro z
    apply Classical.byContradiction
    intro w
    exact a ⟨fun r => False.elim (z r), fun r => False.elim (w r)⟩
  constructor
  · intro p
    refine ⟨fun hi => ?_, fun r => r.1 i p⟩
    apply Classical.byContradiction
    intro z
    have u := (h z).1 i p
    simp [Toggle,hi] at u
  · intro n e
    have z : ¬ On P N x j := fun u => u.2 i n (e.mpr u)
    have ne : ¬ x i := fun hi => z (e.mp hi)
    exact (h z).2 i n (Or.inl ⟨rfl,ne⟩)

theorem arrow_iff : arrow (update P N) x i j s ↔ Edge P N x i j s := by
  change (Active P N x i j ∧ (if s then ¬ (x i ↔ On P N x j)
    else (x i ↔ On P N x j))) ↔ _
  unfold Edge
  apply and_congr_right
  intro a
  obtain ⟨p,n⟩ := sign_match a
  cases s
  · exact ⟨fun v => (literal a).resolve_right (fun h => n h v), p⟩
  · exact ⟨fun v => (literal a).resolve_left (fun h => v (p h)), n⟩

theorem walk_iff : Walk (update P N) x i j l s ↔ Trace P N x i j l s := by
  constructor
  · intro w
    induction w with
    | nil => exact .nil _
    | step e _ ih => exact .step (arrow_iff.mp e) ih
  · intro w
    induction w with
    | nil => exact .nil _
    | step e _ ih => exact .step (arrow_iff.mpr e) ih

theorem example_iff {n : Nat} :
    ExampleIn n ↔ ∃ P N : Fin n → Fin n → Prop, AndNetSinks.Disjoint P N ∧
      NoSimpleNegativeCycle P N ∧ ∀ x, ¬ Fixed P N x := by
  constructor
  · rintro ⟨P,N,d,f,h⟩
    exact ⟨P,N,d,fun x i l hl e => h x i l hl (walk_iff.mpr e),f⟩
  · rintro ⟨P,N,d,h,f⟩
    exact ⟨P,N,d,f,fun x i l hl w => h x i l hl (walk_iff.mp w)⟩

theorem translate {b : Nat} (h :
    (∀ (n : Nat) (P N : Fin n → Fin n → Prop), AndNetSinks.Disjoint P N →
      NoSimpleNegativeCycle P N → (∀ x, ¬ Fixed P N x) → b ≤ n) ∧
    (∃ P N : Fin 12 → Fin 12 → Prop,
      AndNetSinks.Disjoint P N ∧ NoSimpleNegativeCycle P N ∧ ∀ x, ¬ Fixed P N x)) :
    ExampleIn 12 ∧ ∀ n, ExampleIn n → b ≤ n := by
  refine ⟨example_iff.mpr h.2, ?_⟩
  intro n hn
  obtain ⟨P,N,d,c,f⟩ := example_iff.mp hn
  exact h.1 n P N d c f

theorem translate_exact (h : Eleven.MinimumTwelve) : Minimum 12 := translate h
end Bio.AndNet
#print axioms Bio.AndNet.translate_exact
