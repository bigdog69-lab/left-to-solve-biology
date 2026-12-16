import Heights

/-!
Lower bounds on fresh burns from a height bound. Here C is the set
of vertices available to the fire. Only the stated bound on exposed
guards is required. The rounding lemmas are from round two.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
namespace Growth
private theorem sign_count (J : Finset Dir) :
    (∑ i ∈ J, if i.2 = false then 1 else 0) ≤ (3 : ℕ) := by
  rw [← Finset.sum_filter]
  simp
  refine le_trans (b := (Finset.univ : Finset (Fin 3)).card) ?_ (by simp)
  refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
  intro i hi j hj e
  exact Prod.ext e ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)

private theorem unround (J : Finset Dir) (height : Dir → ℕ) :
    ∑ i ∈ J, height i ≤ 2 * (∑ i ∈ J, b i (height i)) + 3 := by
  have l : ∑ i ∈ J, height i ≤ ∑ i ∈ J,
      (b i (height i) + b i (height i) + if i.2 = false then 1 else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    unfold b
    cases h : i.2 <;> simp <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at l
  have := sign_count J
  omega


theorem fresh (C : Finset V) (n : ℕ)
    (budget : (guards C n).card ≤ n+1) (speed : 4*n < totalH C n) :
    n+1 ≤ (burn C (n+1) \ burn C n).card := by
  let J := (Finset.univ : Finset Dir)
  have pr := projection (expands C) J (fun _ => n) n (fun _ _ => le_rfl)
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))] at pr
  rotate_left
  ·
    intro k _ nk
    simp [due,bulk,Ne.symm nk]
  have h : due C J (fun _ => n) n ≤ (burn C (n+1) \ burn C n).card := by
    unfold due
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨m,e⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_sdiff.mpr ⟨m, ?_⟩
    intro prior
    have up := max_le prior i
    omega
  have co : 3 ≤ (J.biUnion start).card := Order.start_three
    (Or.inr ⟨true, fun _ => Finset.mem_univ _⟩)
  have bd := unround J (H C n)
  change 4*n < ∑ i ∈ J, H C n i at speed
  omega

#print axioms fresh
end Growth
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
