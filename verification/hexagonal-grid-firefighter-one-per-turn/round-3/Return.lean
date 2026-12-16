import Heights

/-!
The exact first-return reduction for the proposed honeycomb game.
A containment forces a first return with exactly three advancing directions.
The implication at the end keeps exclusion of that return explicit.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
variable {C : Finset V} {d : V → ℕ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private theorem two_starts :
    ∀ i j : Dir, i ≠ j → 2 ≤ (({i,j} : Finset Dir).biUnion start).card := by
  decide

theorem first_five (s : Best C d) : 5 ≤ totalH C 1 := by
  let J := Finset.univ.filter fun i => ¬(U C 0 i).Nonempty
  have small : J.card ≤ 1 := by
    by_contra! many
    obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp many
    have sub : ({i,j} : Finset Dir) ⊆ J := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|h
      · exact hi
      · rw [Finset.mem_singleton.mp h]
        exact hj
    have bd := stopped s.toClock s.budget {i,j} (fun _ => 0) 0
      (fun _ _ => le_rfl) (fun k hk => (Finset.mem_filter.mp (sub hk)).2)
    have := two_starts i j ne
    omega
  have both : (Finset.univ.filter fun i => (U C 0 i).Nonempty).card + J.card = 6 := by
    have z := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Dir)
      (fun i => (U C 0 i).Nonempty) (fun _ => (1 : ℕ))
    simpa [J,Dir,Fintype.card_prod] using z
  rw [show 1 = 0 + 1 by rfl, totalH_step]
  omega

structure FirstLow (C : Finset V) (n : ℕ) : Prop where
  pos : 1 ≤ n
  before : ∀ u, 0 < u → u ≤ n → 4*u < totalH C u
  prev : totalH C n = 4*n+1
  equal : totalH C (n+1) = 4*(n+1)
  three : (Finset.univ.filter fun i => (U C n i).Nonempty).card = 3

theorem first_return (s : Best C d) : ∃ n, FirstLow C n := by
  classical
  have ex : ∃ m, 0 < m ∧ totalH C m ≤ 4*m := by
    let K := (boundary C).card
    refine ⟨K+1, by omega, ?_⟩
    have := totalH_limit s (K+1)
    unfold K at *
    omega
  have low := Nat.find_spec ex
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero low.1.ne'
  have prior (u : ℕ) (hu : 0 < u) (le : u ≤ n) : 4*u < totalH C u := by
    by_contra! bad
    have := Nat.find_min' ex (show 0 < u ∧ totalH C u ≤ 4*u from ⟨hu,bad⟩)
    omega
  rw [hn] at low
  change 0 < n+1 ∧ totalH C (n+1) ≤ 4*(n+1) at low
  have pos : 1 ≤ n := by
    have := first_five s
    by_contra! hn
    have en : n = 0 := by omega
    rw [en] at low
    change 0 < 1 ∧ totalH C 1 ≤ 4*1 at low
    omega
  have hp := prior n pos le_rfl
  have step := totalH_step C n
  have speed : 3 ≤ totalH C (n+1) - totalH C n := by
    by_contra! slow
    have bud := totalH_budget s n (by omega)
    rcases (show totalH C (n+1) - totalH C n = 0 ∨
       totalH C (n+1) - totalH C n = 1 ∨
       totalH C (n+1) - totalH C n = 2 by omega) with h|h|h <;>
      rw [h] at bud <;> omega
  exact ⟨n,pos,prior,by omega,by omega,by omega⟩

theorem game_of_no_first_return
    (exclude : ∀ (C : Finset V) (d : V → ℕ), Best C d → ∀ n, ¬ FirstLow C n) :
    ¬ ∃ strat : ℕ → Finset V → Finset V → V, ∃ t : ℕ, Contained (play strat t) := by
  rintro ⟨f,t,h⟩
  obtain ⟨C,d,s,_⟩ := finite_reduction h
  obtain ⟨n,z⟩ := first_return s
  exact exclude C d s n z

#print axioms first_five
#print axioms first_return
#print axioms game_of_no_first_return
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
