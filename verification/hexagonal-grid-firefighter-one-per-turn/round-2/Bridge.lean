import Heights

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
namespace Speed

theorem spare_adj (i j : Dir) (h : Adj i j) :
    ∃ k l : Dir, Adj i k ∧ Adj j l ∧ k ≠ l ∧ k ∉ ({i,j} : Finset Dir) ∧
      l ∉ ({i,j} : Finset Dir) := by
  obtain ⟨m,mi,mj⟩ := (show ∀ a b : Fin 3, ∃ m, m ≠ a ∧ m ≠ b by decide) i.1 j.1
  have out (s : Bool) : (m,s) ∉ ({i,j} : Finset Dir) := by
    intro h
    rcases Finset.mem_insert.mp h with e|e
    · exact mi (congrArg Prod.fst e)
    · exact mj (congrArg Prod.fst (Finset.mem_singleton.mp e))
  exact ⟨(m,j.2),(m,i.2),⟨mi.symm,h.2⟩,⟨mj.symm,h.2.symm⟩,
    fun e => h.2.symm (Prod.mk.inj e).2,out _,out _⟩

private theorem spare_far (i j : Dir) (h : ¬Adj i j) :
    ∃ k l : Dir, Adj i k ∧ Adj i l ∧ k ≠ l ∧ k ∉ ({i,j} : Finset Dir) ∧
      l ∉ ({i,j} : Finset Dir) := by
  unfold Adj at *
  revert i j
  decide

variable {C : Finset V} {n : ℕ} {J : Finset Dir}

def Q (C : Finset V) (n : ℕ) (J : Finset Dir) :=
  ∑ i ∈ J, b i (H C (n+1) i)

private theorem two_costs (C : Finset V) (n : ℕ) {k l : Dir} (kl : k ≠ l)
    (hk : k ∈ J) (hl : l ∈ J) :
    H C (n+1) k + H C (n+1) l ≤ 2 * Q C n J +
      (if k.2 then 0 else 1) + (if l.2 then 0 else 1) := by
  have sub : ({k,l} : Finset Dir) ⊆ J := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact hk
    · exact (Finset.mem_singleton.mp h).symm ▸ hl
  have low : (∑ i ∈ ({k,l} : Finset Dir), b i (H C (n+1) i)) ≤ Q C n J :=
    Finset.sum_le_sum_of_subset sub
  rw [Finset.sum_pair kl] at low
  unfold b at low
  cases ek : k.2 <;> cases el : l.2 <;> simp [ek,el] at low ⊢ <;> omega

private theorem rising (i j k : Dir) (ui : (U C n i).Nonempty) :
    2 * (H C (n+1) i : ℤ) - H C (n+1) j - H C (n+1) k - (if i.2 then 2 else 4) ≤
      charge C n i j k := by
  rw [charge, if_pos ui, riseCharge]
  have pos (l) : 0 ≤ Front.miss (H C (n+1)) ((n+1)%2) l := by
    unfold Front.miss
    split <;> omega
  have := pos j
  have := pos k
  omega

theorem stationary (h : ∀ i ∈ J, ¬(U C n i).Nonempty) :
    Packet C (fun _ => n) n J (2 * (Q C n J : ℤ)) := by
  apply Packet.together (t := n) le_rfl (fun _ _ => rfl)
  have eq : J.biUnion (U C n) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    exact h _ hi ⟨_,hx⟩
  have same : Q C n J = ∑ i ∈ J, b i (H C n i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [H_move,if_neg (h i hi),Nat.add_zero]
  simp [eq,same]

private theorem no_geo_pair {d : V → ℕ} (s : Best C d) (i j : Dir)
    (ui : (U C n i).Nonempty) (uj : (U C n j).Nonempty)
    (hi : H C (n+1) i = n+1) (hj : Adj i j → H C (n+1) j = n+1)
    (size : 4 ≤ J.card) (out : ∀ k, k ∈ J ↔ k ∉ ({i,j} : Finset Dir))
    (idle : ∀ i ∈ J, ¬(U C n i).Nonempty) : False := by
  have charge_cap {A : Finset Dir} {z : ℤ} (p : Packet C (fun _ => n) n A z)
      (sub : A ⊆ ({i,j} : Finset Dir)) : 6 + 2 * (Q C n J : ℤ) + z ≤ 2 * (↑(n+1 : ℕ) : ℤ) := by
    have disj : Disjoint J A := Finset.disjoint_left.mpr fun k hk ha => (out k).mp hk (sub ha)
    have cap := ((stationary idle).join p disj).budget_three s.toClock s.budget
      (fun _ _ => le_rfl) (Or.inl (size.trans (Finset.card_le_card Finset.subset_union_left)))
    omega
  by_cases near : Adj i j
  · obtain ⟨k,l,ik,jl,kl,hk,hl⟩ := spare_adj i j near
    have cost := two_costs C n kl ((out _).mpr hk) ((out _).mpr hl)
    have := hj near
    have jk : j ≠ k := fun e => hk (by simp [e])
    have il : i ≠ l := fun e => hl (by simp [e])
    have cap := charge_cap (Packet.pair C (fun _ => n) le_rfl i j k l rfl rfl
      near ik jl jk il ui uj) (Finset.Subset.refl _)
    have p := rising i j k ui
    have q := rising j i l uj
    have pair := (show ∀ a b c d : Bool, a ≠ b → a ≠ c → b ≠ d →
        (if a then (2:ℤ) else 4) + (if b then 2 else 4) = 6 ∧
        (if c then (0:ℕ) else 1) + (if d then 0 else 1) = 1 by decide)
        _ _ _ _ near.2 ik.2 jl.2
    omega
  · obtain ⟨k,l,ik,il,kl,hk,hl⟩ := spare_far i j near
    have cost := two_costs C n kl ((out _).mpr hk) ((out _).mpr hl)
    have cap := charge_cap (Packet.one C (fun _ => n) n i k l le_rfl ik il kl)
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    have p := rising i k l ui
    have pair := (show ∀ a c d : Bool, a ≠ c → a ≠ d →
        (if a then (2:ℤ) else 4) + ↑(if c then (0:ℕ) else 1) +
        ↑(if d then (0:ℕ) else 1) = 4 by decide) _ _ _ ik.2 il.2
    omega

private def loss (i : Dir) := if i.2 = false then 1 else 0

private theorem slack (C : Finset V) (n : ℕ) {i j : Dir} (ne : i ≠ j)
    (eq : J = Finset.univ \ ({i,j} : Finset Dir)) :
    (∑ i ∈ J, H C (n+1) i) + loss i + loss j ≤ 2 * Q C n J + 3 := by
  have three : (∑ i, loss i) ≤ 3 := by unfold loss; decide
  have l : (∑ l ∈ J, loss l) + (∑ l ∈ ({i,j} : Finset Dir), loss l) = ∑ i, loss i := by
    rw [eq]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  rw [Finset.sum_pair ne] at l
  let p (i : Dir) := b i (H C (n+1) i)
  have ub : (∑ i ∈ J, H C (n+1) i) ≤ ∑ i ∈ J, (p i + p i + loss i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    unfold p loss b
    cases i.2 <;> simp <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at ub
  change _ ≤ 2 * (∑ i ∈ J, p i) + 3
  omega

/-- Two advancing fronts cannot both be at unobstructed distance. -/
theorem two_slow {d : V → ℕ} (s : Best C d) (n : ℕ)
    (speed : totalH C (n+1) - totalH C n = 2) :
    totalH C (n+1) + 6 ≤ 4*(n+1) := by
  by_contra! high
  rw [totalH_step,Nat.add_sub_cancel_left] at speed
  obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp speed
  let J := Finset.univ \ ({i,j} : Finset Dir)
  have size : 4 ≤ J.card := by
    unfold J
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_pair ne]
    simp [Dir,Fintype.card_prod]
  have out (k) : k ∈ J ↔ k ∉ ({i,j} : Finset Dir) := by simp [J]
  have active (l) : (U C n l).Nonempty ↔ l ∈ ({i,j} : Finset Dir) := by rw [←eq]; simp
  have idle (k) (hk : k ∈ J) : ¬(U C n k).Nonempty := fun e => (out k).mp hk ((active k).mp e)
  have pay := (stationary idle).budget_three s.toClock s.budget (fun _ _ => le_rfl) (Or.inl size)
  have h := slack C n (J := J) ne rfl
  have sum : (∑ l ∈ J, H C (n+1) l) + (∑ l ∈ ({i,j} : Finset Dir), H C (n+1) l) =
      totalH C (n+1) := Finset.sum_sdiff (Finset.subset_univ _)
  rw [Finset.sum_pair ne] at sum
  have cap (l : Dir) (r : ℕ) : H C r l ≤ r := by
    induction r with
    | zero => exact (H_zero C l).le
    | succ r ih => exact (H_le C r l).trans (Nat.succ_le_succ ih)
  have ui := (active i).mpr (by simp)
  have uj := (active j).mpr (by simp)
  have pi := active_parity (wave_legal C n Finset.univ) i ui
  have pj := active_parity (wave_legal C n Finset.univ) j uj
  have := cap i (n+1)
  have := cap j (n+1)
  have adjloss (a : Adj i j) : loss i + loss j = 1 := by
    unfold loss
    exact (show ∀ x y : Bool, x ≠ y →
      (if x = false then 1 else 0) + (if y = false then 1 else 0) = 1 by decide) _ _ a.2
  by_cases hi : H C (n+1) i = n+1
  · exact no_geo_pair s i j ui uj hi (fun a => by have := adjloss a; omega) size out idle
  · have out' (k) : k ∈ J ↔ k ∉ ({j,i} : Finset Dir) := by
      rw [out]
      simp [or_comm]
    exact no_geo_pair s j i uj ui (by omega) (fun a => by have := adjloss a.symm; omega)
      size out' idle

end Speed
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
variable {C : Finset V} {d : V → ℕ}

/-- The stronger restriction on a step of size two lets the total height
keep slope at least three up through time a+4. -/
theorem drive (s : Best C d) (u a : ℕ) (start : 3*u+a ≤ totalH C u) :
    ∃ v ≥ a+4, 3*v+a ≤ totalH C v := by
  by_cases done : a+4 ≤ u
  · exact ⟨u,done,start⟩
  have run (n : ℕ) (lo : u ≤ n) (hi : n ≤ a+4) : 3*n+a ≤ totalH C n := by
    induction n, lo using Nat.le_induction with
    | base => exact start
    | succ n _ ih =>
      have p := ih (by omega)
      have mn := totalH_mono C n
      by_contra! low
      have tr := totalH_budget s n (by omega)
      rcases (show totalH C (n+1) - totalH C n = 0 ∨
          totalH C (n+1) - totalH C n = 1 ∨
          totalH C (n+1) - totalH C n = 2 by omega) with z|o|w
      · rw [z] at tr
        omega
      · rw [o] at tr
        omega
      · have := Speed.two_slow s n w
        omega
  exact ⟨a+4,le_rfl,run _ (by omega) le_rfl⟩

/-- A sum of heights at independently chosen stalls, allowing at most
three rounding losses, one for each negative direction. -/
theorem shift_cost (s : Best C d) (t : Dir → ℕ) (miss : ∀ i, ¬(U C (t i) i).Nonempty)
    (J : Finset Dir) (size : 4 ≤ J.card) (n : ℕ) (bytime : ∀ i ∈ J, t i ≤ n) :
    (∑ i ∈ J, H C (t i) i) + 3 ≤ 2 * (n+1) := by
  have pay := stopped s.toClock s.budget J t n bytime (fun i _ => miss i)
  have cover := Order.start_three (Or.inl size)
  let loss (i : Dir) := if i.2 = false then 1 else 0
  have three : (∑ i, loss i) ≤ 3 := by unfold loss; decide
  have l : (∑ i ∈ J, loss i) ≤ 3 := (Finset.sum_le_sum_of_subset
    (Finset.subset_univ J)).trans three
  let p (i : Dir) := b i (H C (t i) i)
  have ub : (∑ i ∈ J, H C (t i) i) ≤ ∑ i ∈ J, (p i + p i + loss i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    unfold p loss b
    cases i.2 <;> simp <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at ub
  unfold p at ub
  omega

/-- Choose the first stall of each direction after time u, then apply
the projection inequality to all six directions and to the first five.
While awaiting the last two stalls, their combined growth is exact. -/
theorem two_latest (s : Best C d) (u a : ℕ) (start : 3*u+a ≤ totalH C u) :
    ∃ n i, ¬(U C n i).Nonempty ∧ 2*u+2*a+2 ≤ H C n i := by
  choose t after hit miss using next_stall s.toClock u
  let X (k : Dir) := H C (t k) k
  have size : (Finset.univ : Finset Dir).card = 6 := by simp [Dir,Fintype.card_prod]
  obtain ⟨i,hi,mxi⟩ := Finset.univ.exists_max_image t Finset.univ_nonempty
  let A := Finset.univ.erase i
  have card : A.card = 5 := by unfold A; rw [Finset.card_erase_of_mem hi,size]
  obtain ⟨j,hj,mxj⟩ := A.exists_max_image t (Finset.card_pos.mp (by omega))
  have all : (∑ k, X k) + 3 ≤ 2*(t i+1) :=
    shift_cost s t miss Finset.univ (by omega) _ mxi
  have five : (∑ k ∈ A, X k) + 3 ≤ 2*(t j+1) :=
    shift_cost s t miss A (by omega) _ mxj
  have h₁ : (∑ k ∈ A, X k) + X i = ∑ k, X k := Finset.sum_erase_add _ _ hi
  have h₂ := Finset.sum_erase_add A X hj
  have h₃ : (∑ k ∈ A, H C u k) + H C u i = totalH C u := Finset.sum_erase_add _ _ hi
  have h₄ := Finset.sum_erase_add A (H C u) hj
  have stay : (∑ k ∈ A.erase j, H C u k) ≤ ∑ k ∈ A.erase j, X k :=
    Finset.sum_le_sum fun k _ => Finset.sup_mono (burn_mono C (after k))
  have x : X i + u = H C u i + t i := hit i
  have y : X j + u = H C u j + t j := hit j
  refine ⟨t i,i,miss i,?_⟩
  change 2*u+2*a+2 ≤ X i
  omega

theorem fast_stall (s : Best C d) (u a : ℕ) (start : 3*u+a ≤ totalH C u) :
    ∃ n i, ¬(U C n i).Nonempty ∧ 4*a+10 ≤ H C n i := by
  obtain ⟨v,late,h⟩ := drive s u a start
  obtain ⟨n,i,miss,hi⟩ := two_latest s v a h
  exact ⟨n,i,miss,by omega⟩

theorem fast_bound (s : Best C d) (u a c : ℕ) (start : 3*u+a ≤ totalH C u)
    (guard : ∀ y ∈ boundary C, radial y + c ≤ (boundary C).card) :
    4*a+11+c ≤ (boundary C).card := by
  obtain ⟨n,i,miss,hi⟩ := fast_stall s u a start
  obtain ⟨g,hg,hg'⟩ := geo_at_stall s n i miss
  have := guard _ hg
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
variable {C : Finset V} {d : V → ℕ}

namespace Surplus
/-- Stop each direction at its own next stall after the observation. -/
theorem sum_bound (s : Best C d) (m : ℕ) :
    3 + (∑ i, b i (H C m i)) ≤ (boundary C).card := by
  choose t after hit miss using next_stall s.toClock m
  have obs := stopped s.toClock s.budget Finset.univ t (Finset.univ.sup t)
    (fun i hi => Finset.le_sup hi) (fun i _ => miss i)
  have cover := Order.start_three (J := Finset.univ) (Or.inr ⟨true,fun _ => Finset.mem_univ _⟩)
  have mono : ∑ i, b i (H C m i) ≤ ∑ i, b i (H C (t i) i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := hit i
    have := after i
    unfold b
    omega
  omega

private theorem coords {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (x : V) :
    axis i x + axis j x + axis k x = x.2.2.val := by
  have permutations :
      (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=2 ∧ k=1) ∨
      (i=1 ∧ j=0 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨
      (i=2 ∧ j=0 ∧ k=1) ∨ (i=2 ∧ j=1 ∧ k=0) := by
    revert i j k
    decide
  rcases permutations with h|h|h|h|h|h <;>
    rcases h with ⟨rfl,rfl,rfl⟩ <;> simp [axis] <;> omega

/-- Three consecutive signed coordinate costs cover the central height. -/
theorem near (C : Finset V) (m : ℕ) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (p : Bool) :
    H C m (i,p) ≤ b (i,p) (H C m (i,p)) +
      b (j,!p) (H C m (j,!p)) + b (k,!p) (H C m (k,!p)) := by
  apply Finset.sup_le
  intro x hx
  have a := max_le hx (i,p)
  have l := max_le hx (j,!p)
  have r := max_le hx (k,!p)
  have eq := coords ij ik jk x
  cases p <;> simp [ht,b,Wedge.proj] at a l r ⊢ <;> omega

private theorem by_time (C : Finset V) (m : ℕ) (i : Dir) : H C m i ≤ m := by
  induction m with
  | zero => exact (H_zero C i).le
  | succ n ih => exact (H_le C n i).trans (Nat.succ_le_succ ih)

/-- At most two of the complementary three directions round down. -/
theorem far (u a m : ℕ) (hm : u ≤ m) (start : 3*u+a ≤ totalH C u)
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (p : Bool) :
    (a-1)/2 ≤ b (i,!p) (H C m (i,!p)) +
      b (j,p) (H C m (j,p)) + b (k,p) (H C m (k,p)) := by
  have all : (Finset.univ : Finset Dir) =
      {(i,true),(j,true),(k,true),(i,false),(j,false),(k,false)} := by
    ext ⟨l,q⟩
    cases q <;> simp <;> omega
  unfold totalH at start
  rw [all] at start
  simp [ij,ik,jk] at start
  have h₁ := by_time C u (i,p)
  have h₂ := by_time C u (j,!p)
  have h₃ := by_time C u (k,!p)
  have g₁ : H C u (i,!p) ≤ H C m (i,!p) := Finset.sup_mono (burn_mono C hm)
  have g₂ : H C u (j,p) ≤ H C m (j,p) := Finset.sup_mono (burn_mono C hm)
  have g₃ : H C u (k,p) ≤ H C m (k,p) := Finset.sup_mono (burn_mono C hm)
  cases p <;> simp [b] at h₁ h₂ h₃ g₁ g₂ g₃ ⊢ <;> omega
end Surplus

/-- At any observation time, the height surplus enforces a uniform
    additive gap between every height and the final number of guards. -/
theorem height_surplus (s : Best C d) (u a : ℕ) (start : 3*u+a ≤ totalH C u)
    (n : ℕ) (i : Dir) : H C n i + 3 + (a-1)/2 ≤ (boundary C).card := by
  obtain ⟨i,p⟩ := i
  obtain ⟨j,k,ij,ik,jk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k :=
    (show ∀ l : Fin 3, ∃ j k : Fin 3, l ≠ j ∧ l ≠ k ∧ j ≠ k by decide) i
  have all : (Finset.univ : Finset Dir) =
      {(i,true),(j,true),(k,true),(i,false),(j,false),(k,false)} := by
    ext ⟨l,q⟩
    cases q <;> simp <;> omega
  let m := max n u
  have total := Surplus.sum_bound s m
  rw [all] at total
  simp [ij,ik,jk] at total
  have left := Surplus.near C m ij ik jk p
  have right := Surplus.far u a m (le_max_right n u) start ij ik jk p
  have mono : H C n (i,p) ≤ H C m (i,p) := Finset.sup_mono (burn_mono C (le_max_left n u))
  cases p <;> simp only [Bool.not_true,Bool.not_false] at left right <;> omega

theorem surplus_bound (s : Best C d) (u a : ℕ) (start : 3*u+a ≤ totalH C u) :
    min (4*a+9+(a-1)/2) (5*a+9) ≤ (boundary C).card := by
  obtain ⟨n,⟨i,p⟩,⟨j,q⟩,ne,_,hi,hj,alt⟩ := moving_pair s u a start
  rcases alt with boost | ⟨hp,hq⟩
  · have := height_surplus s u a start n (i,p)
    omega
  · change p = true at hp
    change q = true at hq
    subst p q
    have ij : i ≠ j := by rintro rfl; contradiction
    have := Twin.positive_pair s n a ij hi hj
    omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
namespace Speed
namespace Far

private theorem spare_far (i j : Dir) (h : ¬Adj i j) :
    ∃ k l : Dir, Adj i k ∧ Adj i l ∧ k ≠ l ∧ k ∉ ({i,j} : Finset Dir) ∧
      l ∉ ({i,j} : Finset Dir) := by
  unfold Adj at *
  revert i j
  decide

variable {C : Finset V} {n : ℕ} {J : Finset Dir}

def Q (C : Finset V) (n : ℕ) (J : Finset Dir) :=
  ∑ i ∈ J, b i (H C (n+1) i)

private theorem rising (i j k : Dir) (ui : (U C n i).Nonempty) :
    2 * (H C (n+1) i : ℤ) - H C (n+1) j - H C (n+1) k - (if i.2 then 2 else 4) ≤
      charge C n i j k := by
  rw [charge, if_pos ui, riseCharge]
  have pos (l) : 0 ≤ Front.miss (H C (n+1)) ((n+1)%2) l := by
    unfold Front.miss
    split <;> omega
  have := pos j
  have := pos k
  omega

theorem stationary (h : ∀ i ∈ J, ¬(U C n i).Nonempty) :
    Packet C (fun _ => n) n J (2 * (Q C n J : ℤ)) := by
  apply Packet.together (t := n) le_rfl (fun _ _ => rfl)
  have eq : J.biUnion (U C n) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    exact h _ hi ⟨_,hx⟩
  have same : Q C n J = ∑ i ∈ J, b i (H C n i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [H_move,if_neg (h i hi),Nat.add_zero]
  simp [eq,same]

private def loss (i : Dir) := if i.2 = false then 1 else 0

private theorem slack (C : Finset V) (n : ℕ) {i j : Dir} (ne : i ≠ j)
    (eq : J = Finset.univ \ ({i,j} : Finset Dir)) :
    (∑ i ∈ J, H C (n+1) i) + loss i + loss j ≤ 2 * Q C n J + 3 := by
  have three : (∑ i, loss i) ≤ 3 := by unfold loss; decide
  have l : (∑ l ∈ J, loss l) + (∑ l ∈ ({i,j} : Finset Dir), loss l) = ∑ i, loss i := by
    rw [eq]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  rw [Finset.sum_pair ne] at l
  let p (i : Dir) := b i (H C (n+1) i)
  have ub : (∑ i ∈ J, H C (n+1) i) ≤ ∑ i ∈ J, (p i + p i + loss i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    unfold p loss b
    cases i.2 <;> simp <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at ub
  change _ ≤ 2 * (∑ i ∈ J, p i) + 3
  omega


private theorem common (i j k l : Dir) (ne : i ≠ j) (kl : k ≠ l)
    (ik : Adj i k) (il : Adj i l) (jk : Adj j k) (jl : Adj j l) : False := by
  have bits : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y := by decide
  have idx : k.1 ≠ l.1 := fun h =>
    kl (Prod.ext h (bits _ _ _ ik.2.symm il.2.symm))
  have coord := (show ∀ a b x y : Fin 3, x ≠ y → a ≠ x → a ≠ y →
    b ≠ x → b ≠ y → a = b by decide) _ _ _ _ idx ik.1 il.1 jk.1 jl.1
  exact ne (Prod.ext coord (bits _ _ _ ik.2 jk.2))

private theorem neighbor_budget (C : Finset V) (n : ℕ) (i j k l m r : Dir)
    (ne : i ≠ j) (kl : k ≠ l) (mr : m ≠ r)
    (ik : Adj i k) (il : Adj i l) (jm : Adj j m) (jr : Adj j r)
    (hk : k ∈ J) (hl : l ∈ J) (hm : m ∈ J) (hr : r ∈ J)
    (idle : ∀ a ∈ J, ¬(U C n a).Nonempty) :
    H C (n+1) k + H C (n+1) l + H C (n+1) m + H C (n+1) r ≤
    (∑ a ∈ J, H C (n+1) a) + n := by
  have cap (a : Dir) (ha : a ∈ J) : H C (n+1) a ≤ n := by
    rw [H_move, if_neg (idle a ha), Nat.add_zero]
    suffices ∀ t, H C t a ≤ t from this n
    intro t
    induction t with
    | zero => exact (H_zero C a).le
    | succ t ih => exact (H_le C t a).trans (Nat.succ_le_succ ih)
  have triple (a : Dir) (ha : a ∈ J) (ak : a ≠ k) (al : a ≠ l) :
      H C (n+1) a + (H C (n+1) k + H C (n+1) l) ≤ ∑ d ∈ J, H C (n+1) d := by
    have sub : ({a,k,l} : Finset Dir) ⊆ J := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl
      · exact ha
      · exact hk
      · exact hl
    have h : (∑ d ∈ ({a,k,l} : Finset Dir), H C (n+1) d) ≤ ∑ d ∈ J, H C (n+1) d :=
      Finset.sum_le_sum_of_subset sub
    rwa [Finset.sum_insert (by simp [ak,al]), Finset.sum_pair kl] at h
  by_cases left : m = k ∨ m = l
  · by_cases right : r = k ∨ r = l
    · rcases left with rfl|rfl <;> rcases right with rfl|rfl
      · exact (mr rfl).elim
      · exact (common _ _ _ _ ne kl ik il jm jr).elim
      · exact (common _ _ _ _ ne kl ik il jr jm).elim
      · exact (mr rfl).elim
    have := triple r hr (fun e => right (.inl e)) (fun e => right (.inr e))
    have := cap m hm
    omega
  · have := triple m hm (fun e => left (.inl e)) (fun e => left (.inr e))
    have := cap r hr
    omega

end Far

/-- When exactly two nonadjacent directions rise, three different
    stationary neighbors enter the joint projection charge. -/
theorem nonadjacent {C : Finset V} {d : V → ℕ} (s : Best C d) (n : ℕ)
    (i j : Dir) (ne : i ≠ j)
    (eq : (Finset.univ.filter fun k => (U C n k).Nonempty) = {i,j})
    (far : ¬Adj i j) : 2 * totalH C (n+1) + 4 ≤ 7*(n+1) := by
  let J := Finset.univ \ ({i,j} : Finset Dir)
  have size : 4 ≤ J.card := by
    unfold J
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_pair ne]
    simp [Dir,Fintype.card_prod]
  have out (k) : k ∈ J ↔ k ∉ ({i,j} : Finset Dir) := by simp [J]
  have active (l) : (U C n l).Nonempty ↔ l ∈ ({i,j} : Finset Dir) := by rw [←eq]; simp
  have idle (k) (hk : k ∈ J) : ¬(U C n k).Nonempty := fun e => (out k).mp hk ((active k).mp e)
  have pay := (Far.stationary idle).budget_three s.toClock s.budget (fun _ _ => le_rfl) (Or.inl size)
  have h := Far.slack C n (J := J) ne rfl
  have sum : (∑ l ∈ J, H C (n+1) l) + (∑ l ∈ ({i,j} : Finset Dir), H C (n+1) l) =
      totalH C (n+1) := Finset.sum_sdiff (Finset.subset_univ _)
  rw [Finset.sum_pair ne] at sum

  have ui := (active i).mpr (by simp)
  have uj := (active j).mpr (by simp)
  obtain ⟨k,l,ik,il,kl,hk,hl⟩ := Far.spare_far i j far
  obtain ⟨m,r,jm,jr,mr,hm,hr⟩ := Far.spare_far j i (fun x => far x.symm)
  have out' (a) : a ∈ J ↔ a ∉ ({j,i} : Finset Dir) := by
    rw [out]
    simp [or_comm]
  have bound := Far.neighbor_budget C n i j k l m r ne kl mr ik il jm jr
    ((out k).mpr hk) ((out l).mpr hl) ((out' m).mpr hm) ((out' r).mpr hr) idle
  have joint := (Packet.one C (fun _ => n) n i k l le_rfl ik il kl).join
    (Packet.one C (fun _ => n) n j m r le_rfl jm jr mr) (by simp [ne])
  have dis : Disjoint J (({i} : Finset Dir) ∪ {j}) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (out x).mp hx (by simpa using hx')
  have all := ((Far.stationary idle).join joint dis).budget_three s.toClock s.budget
    (fun _ _ => le_rfl) (Or.inl (size.trans (Finset.card_le_card Finset.subset_union_left)))
  have ri := Far.rising i k l ui
  have rj := Far.rising j m r uj
  have cost (x : Dir) : (if x.2 then (2 : ℤ) else 4) = 2 + 2 * (Far.loss x : ℤ) := by
    unfold Far.loss
    cases x.2 <;> decide
  rw [cost] at ri rj
  change 6 + (2 * (Far.Q C n J : ℤ) + (charge C n i k l + charge C n j m r)) ≤ _ at all
  omega
end Speed
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
namespace Delayed
variable {C : Finset V} {d : V → ℕ} {n : ℕ} {i j k l : Dir}

/-- Two neighbors of opposite signs cannot both contribute a net
rounding loss once the two active parity corrections are included. -/
private theorem mixed (h : Dir → ℕ) (p : ℕ) (sign : k.2 ≠ l.2) :
    (h k : ℤ) + h l ≤ 2 * (b k (h k) : ℤ) + 2 * (b l (h l) : ℤ) +
      miss h p k + miss h p l := by
  unfold miss b
  cases ek : k.2 <;> cases el : l.2 <;> simp [ek,el] at sign ⊢ <;>
    split <;> split <;> omega

private def loss (i : Dir) := if i.2 then 0 else 1

private theorem ones (h : i.2 ≠ j.2) : loss i + loss j = 1 := by
  unfold loss
  cases ei : i.2 <;> cases ej : j.2 <;> simp [ei,ej] at h ⊢

private theorem rounding (h : Dir → ℕ) (p : ℕ) (ij : i.2 ≠ j.2) (kl : k.2 ≠ l.2)
    (J : Finset Dir) (eq : J = Finset.univ \ {i,j}) (hk : k ∈ J) (hl : l ∈ J) :
    ((∑ x ∈ J, h x : ℕ) : ℤ) ≤ 2 * ((∑ x ∈ J, b x (h x) : ℕ) : ℤ) +
      1 + miss h p k + miss h p l := by
  let R := J \ ({k,l} : Finset Dir)
  let z (x : Dir) := b x (h x)
  have sub : ({k,l} : Finset Dir) ⊆ J := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hk
    · exact (Finset.mem_singleton.mp hx).symm ▸ hl
  have split (f : Dir → ℕ) : (∑ x ∈ R, f x) + (f k + f l) = ∑ x ∈ J, f x := by
    rw [← Finset.sum_pair (show k ≠ l from fun e => kl (congrArg Prod.snd e))]
    exact Finset.sum_sdiff sub
  have rem : ∑ x ∈ R, loss x = 1 := by
    have a : (∑ x ∈ J, loss x) + (loss i + loss j) = ∑ x, loss x := by
      rw [eq,← Finset.sum_pair (show i ≠ j from fun e => ij (congrArg Prod.snd e))]
      exact Finset.sum_sdiff (Finset.subset_univ _)
    have b := split loss
    have := ones ij
    have := ones kl
    have : (∑ x, loss x) = 3 := by decide
    omega
  have ub : (∑ x ∈ R, h x) ≤ ∑ x ∈ R, (z x + z x + loss x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    unfold z b loss
    cases x.2 <;> simp <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,rem] at ub
  have h₁ := split h
  have h₂ := split z
  unfold z at ub h₂
  have := mixed h p kl
  omega

private theorem bytime (C : Finset V) (m : ℕ) (k : Dir) : H C m k ≤ m := by
  induction m with
  | zero => exact (H_zero C k).le
  | succ m ih => exact (H_le C m k).trans (Nat.succ_le_succ ih)

private theorem corner (s : Best C d) (ij : Adj i j)
    (active : ∀ x, (U C n x).Nonempty ↔ x = i ∨ x = j) :
    ∃ k l, k ≠ l ∧ k ∉ ({i,j} : Finset Dir) ∧ l ∉ ({i,j} : Finset Dir) ∧
      totalH C (n+1) + 1 ≤ 2*(n+1) + H C (n+1) k + H C (n+1) l := by
  obtain ⟨k,l,ik,jl,kl,hk,hl⟩ := Speed.spare_adj i j ij
  have ne : i ≠ j := fun e => ij.2 (congrArg Prod.snd e)
  have jk : j ≠ k := fun e => hk (by simp [e])
  have il : i ≠ l := fun e => hl (by simp [e])
  have ui := (active i).mpr (Or.inl rfl)
  have uj := (active j).mpr (Or.inr rfl)
  let J := Finset.univ \ ({i,j} : Finset Dir)
  have size : 4 ≤ J.card := by
    unfold J
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_pair ne]
    simp [Dir,Fintype.card_prod]
  have out (x) : x ∈ J ↔ x ∉ ({i,j} : Finset Dir) := by simp [J]
  have idle (x) (hx : x ∈ J) : ¬(U C n x).Nonempty := by
    rw [active]
    simpa using (out x).mp hx
  have disj : Disjoint J ({i,j} : Finset Dir) := Finset.disjoint_left.mpr fun x hx => (out x).mp hx
  have pp := Packet.pair C (fun _ => n) le_rfl i j k l rfl rfl ij ik jl jk il ui uj
  have cost := ((Speed.stationary idle).join pp disj).budget_three s.toClock s.budget
    (fun _ _ => le_rfl) (Or.inl (size.trans (Finset.card_le_card Finset.subset_union_left)))
  have pair := (show ∀ a b c d : Bool, a ≠ b → a ≠ c → b ≠ d →
      (if a then (2:ℤ) else 4) + (if b then 2 else 4) = 6 ∧ c ≠ d by decide)
      _ _ _ _ ij.2 ik.2 jl.2
  have rr := rounding (H C (n+1)) ((n+1)%2) ij.2 pair.2 J rfl ((out _).mpr hk) ((out _).mpr hl)
  have sum : (∑ x ∈ J, H C (n+1) x) + (H C (n+1) i + H C (n+1) j) = totalH C (n+1) := by
    rw [← Finset.sum_pair ne]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  have pos (x : Dir) : 0 ≤ miss (H C (n+1)) ((n+1)%2) x := by
    unfold miss
    split <;> omega
  have := pos i
  have := pos j
  rw [charge,if_pos ui,charge,if_pos uj] at cost
  unfold riseCharge Speed.Q at cost
  refine ⟨k,l,kl,hk,hl,?_⟩
  omega

/-- A pair advancing on every turn after m cannot have started its
joint run too early, even if the two heights already have lags. -/
private theorem run_start (s : Best C d) (ij : Adj i j)
    (active : ∀ x, (U C n x).Nonempty ↔ x = i ∨ x = j)
    (a m : ℕ) (hi : m ≤ n) (high : 3*m+a ≤ totalH C m)
    (mi : H C m i + (n+1) = H C (n+1) i + m)
    (mj : H C m j + (n+1) = H C (n+1) j + m) : a+1 ≤ m := by
  obtain ⟨k,l,kl,hk,hl,row⟩ := corner s ij active
  have ne : i ≠ j := fun e => ij.2 (congrArg Prod.snd e)
  let J := Finset.univ \ ({i,j} : Finset Dir)
  let R := J \ ({k,l} : Finset Dir)
  have sub : ({k,l} : Finset Dir) ⊆ J := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hk
    · exact (Finset.mem_singleton.mp hx).symm ▸ hl
  have split (z : ℕ) : (∑ x ∈ R, H C z x) + (H C z k + H C z l) +
      (H C z i + H C z j) = totalH C z := by
    rw [← Finset.sum_pair kl,← Finset.sum_pair ne]
    unfold R
    rw [Finset.sum_sdiff sub]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  have rise : (∑ x ∈ R, H C m x) ≤ ∑ x ∈ R, H C (n+1) x :=
    Finset.sum_le_sum fun x _ => Finset.sup_mono (burn_mono C (by omega))
  have := split m
  have := split (n+1)
  have := bytime C m k
  have := bytime C m l
  omega

private theorem step_back (s : Best C d) (ne : i ≠ j)
    (active : ∀ x, (U C n x).Nonempty ↔ x = i ∨ x = j)
    (a m : ℕ) (lo : a+1 ≤ m) (hi : m ≤ n) (high : 3*n+a ≤ totalH C n)
    (mi : H C m i + (n+1) = H C (n+1) i + m)
    (stall : ¬(U C (m-1) i).Nonempty) : 2*a+3 ≤ n+1 := by
  let J := Finset.univ.erase j
  have mem : i ∈ J := Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩
  have sz : 4 ≤ J.card := by
    unfold J
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Dir,Fintype.card_prod]
  obtain ⟨r,_,_,stop⟩ := next_stall s.toClock n j
  let t (x : Dir) := if x = i then m-1 else if x = j then r else n
  have miss (x : Dir) : ¬(U C (t x) x).Nonempty := by
    by_cases xi : x = i
    · subst x
      simpa [t] using stall
    by_cases xj : x = j
    · subst x
      simpa [t,xi] using stop
    rw [show t x = n by simp [t,xi,xj],active]
    exact fun e => e.elim xi xj
  have bytime (x : Dir) (hx : x ∈ J) : t x ≤ n := by
    have xj := (Finset.mem_erase.mp hx).1
    simp only [t,if_neg xj]
    split <;> omega
  have pay := shift_cost s t miss J sz n bytime
  have rest : (∑ x ∈ J.erase i, H C (t x) x) = ∑ x ∈ J.erase i, H C (n+1) x := by
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨xi,hx⟩ := Finset.mem_erase.mp hx
    have xj := (Finset.mem_erase.mp hx).1
    have no : ¬(U C n x).Nonempty := fun h => ((active x).mp h).elim xi xj
    rw [show t x = n by simp [t,xi,xj],H_move,if_neg no,Nat.add_zero]
  have split := Finset.sum_erase_add J (fun x => H C (t x) x) mem
  rw [rest,show t i = m-1 by simp [t]] at split
  have eq : H C m i = H C (m-1) i := by
    have h := H_move C (m-1) i
    rwa [Nat.sub_add_cancel (show 1 ≤ m by omega),if_neg stall,Nat.add_zero] at h
  have := Finset.sum_erase_add J (H C (n+1)) mem
  have full : (∑ x ∈ J, H C (n+1) x) + H C (n+1) j = totalH C (n+1) :=
    Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)
  have rate : totalH C (n+1) = totalH C n + 2 := by
    have pair : (Finset.univ.filter fun x => (U C n x).Nonempty) = {i,j} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,active,Finset.mem_insert,
        Finset.mem_singleton]
    rw [totalH_step,pair,Finset.card_pair ne]
  have cap := Delayed.bytime C (n+1) j
  omega

end Delayed

/-- At the first turn with two adjacent advances, the last break in
their joint run and the subsequent four stalls impose separate constraints. -/
theorem adjacent_delay {C : Finset V} {d : V → ℕ} (s : Best C d) (u a n : ℕ)
    (early : u ≤ a) (pre : u ≤ n)
    (high : ∀ m, u ≤ m → m ≤ n → 3*m+a ≤ totalH C m)
    (i j : Dir) (adj : Adj i j)
    (active : ∀ k, (U C n k).Nonempty ↔ k = i ∨ k = j) : 2*a+3 ≤ n+1 := by
  classical
  let runs (m : ℕ) := u ≤ m ∧ m ≤ n ∧
    H C m i + (n+1) = H C (n+1) i + m ∧ H C m j + (n+1) = H C (n+1) j + m
  have exists_run : ∃ m, runs m := by
    refine ⟨n,pre,le_rfl,?_⟩
    rw [H_move C n i,if_pos ((active i).mpr (Or.inl rfl)),
        H_move C n j,if_pos ((active j).mpr (Or.inr rfl))]
    omega
  let m := Nat.find exists_run
  obtain ⟨hu,hn,mi,mj⟩ := (show runs m from Nat.find_spec exists_run)
  have lo := Delayed.run_start s adj active a m hn (high m hu hn) mi mj
  have ne : i ≠ j := fun e => adj.2 (congrArg Prod.snd e)
  by_cases stop : ¬(U C (m-1) i).Nonempty
  · exact Delayed.step_back s ne active a m lo hn (high _ pre le_rfl) mi stop
  have stop' : ¬(U C (m-1) j).Nonempty := by
    intro h
    have p := H_move C (m-1) i
    have q := H_move C (m-1) j
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega),if_pos (not_not.mp stop)] at p
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega),if_pos h] at q
    apply Nat.find_min exists_run (show m-1 < m by omega)
    unfold runs
    omega
  have active' (k : Dir) : (U C n k).Nonempty ↔ k = j ∨ k = i := (active k).trans or_comm
  exact Delayed.step_back s ne.symm active' a m lo hn (high _ pre le_rfl) mj stop'

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

/-- If six frontier heights sum to at least 3u+a at some turn u, any optimal
enclosure must have at least this many distinct guards. -/
theorem surplus_to_guards {C : Finset V} {d : V → ℕ} (s : Best C d) (a : ℕ)
    (seen : ∃ u, 3*u+a ≤ totalH C u) :
    4*a+13+(a-1)/2 ≤ (boundary C).card := by
  obtain ⟨u,h⟩ := seen
  obtain ⟨n,i,_,hi⟩ := fast_stall s u a h
  have := height_surplus s u a h n i
  omega

/-- The finite premise of the computation. This is a proposition, not an axiom.
The external histories in the companion program are not invoked by Lean. -/
def ReachesSurplus (a : ℕ) :=
  ∀ (C : Finset V) (d : V → ℕ), Best C d → ∃ u, 3*u+a ≤ totalH C u

theorem cutoff_of_surplus (a : ℕ) (given : ReachesSurplus a) (f : TacticFn) (t : ℕ)
    (ht : t < 4*a+13+(a-1)/2) : ¬ Contained (play f t) := by
  intro done
  obtain ⟨C,d,s,k,_⟩ := finite_reduction done
  exact ht.not_ge ((surplus_to_guards s a (given C d s)).trans k)

/-- A finite containment by turn 200 would defeat the surplus-42 test. -/
theorem conditional200 (h : ReachesSurplus 42) (f : TacticFn) (t : ℕ) (ht : t ≤ 200) :
    ¬ Contained (play f t) := cutoff_of_surplus 42 h f t (by omega)

theorem conditional335 (h : ReachesSurplus 72) (f : TacticFn) (t : ℕ) (ht : t ≤ 335) :
    ¬ Contained (play f t) := cutoff_of_surplus 72 h f t (by omega)

theorem conditional371 (h : ReachesSurplus 80) (f : TacticFn) (t : ℕ) (ht : t ≤ 371) :
    ¬ Contained (play f t) := cutoff_of_surplus 80 h f t (by omega)

/-- Sufficient condition for the unlimited game. The hypothesis is open. -/
theorem unlimited_of_surplus (h : ∀ a, ReachesSurplus a) :
    ¬ ∃ strat : ℕ → Finset V → Finset V → V, ∃ t : ℕ, Contained (play strat t) := by
  rintro ⟨f,t,done⟩
  exact cutoff_of_surplus t (h t) f t (by omega) done

#print axioms Speed.two_slow
#print axioms fast_stall
#print axioms height_surplus
#print axioms surplus_to_guards
#print axioms cutoff_of_surplus
#print axioms conditional200
#print axioms conditional335
#print axioms conditional371
#print axioms unlimited_of_surplus

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
variable {C : Finset V} {d : V → ℕ}

/-- For an early observation, a first drop below three advances cannot
occur before turn 2a+2. Adjacent and separated active pairs need different
arguments. -/
theorem sustain (s : Best C d) (u a : ℕ)
    (early : u ≤ a) (seed : 3*u+a ≤ totalH C u) :
    3*(2*a+1)+a ≤ totalH C (2*a+1) := by
  have run (n : ℕ) (lo : u ≤ n) (hi : n ≤ 2*a+1) : 3*n+a ≤ totalH C n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases start : n = u
      · rwa [start]
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      change 3*(m+1)+a ≤ totalH C (m+1)
      have prev (l : ℕ) (hl : u ≤ l) (hm : l ≤ m) : 3*l+a ≤ totalH C l :=
        ih l (by omega) hl (by omega)
      have p := prev m (by omega) le_rfl
      have mn := totalH_mono C m
      by_contra! low
      have tr := totalH_budget s m (by omega)
      rcases (show totalH C (m+1) - totalH C m = 0 ∨
          totalH C (m+1) - totalH C m = 1 ∨
          totalH C (m+1) - totalH C m = 2 by omega) with z|o|w
      · rw [z] at tr
        omega
      · rw [o] at tr
        omega
      · have speed := w
        rw [totalH_step,Nat.add_sub_cancel_left] at speed
        obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp speed
        have act (k : Dir) : (U C m k).Nonempty ↔ k = i ∨ k = j := by
          have h := Finset.ext_iff.mp eq k
          simpa using h
        by_cases near : Adj i j
        · have := adjacent_delay s u a m early (by omega) prev i j near act
          omega
        · have := Speed.nonadjacent s m i j ne eq near
          omega
  exact run _ (by omega) le_rfl

/-- The complete formal implication from a bounded, early growth test
to the size of a hypothetical optimal enclosure. -/
theorem early_guards (s : Best C d) (a : ℕ)
    (seen : ∃ u ≤ a, 3*u+a ≤ totalH C u) :
    6*a+7+(a-1)/2 ≤ (boundary C).card := by
  obtain ⟨u,hu,seed⟩ := seen
  have h := sustain s u a hu seed
  obtain ⟨n,i,_,hi⟩ := two_latest s (2*a+1) a h
  have := height_surplus s u a seed n i
  omega

def EarlySurplus (a : ℕ) :=
  ∀ (C : Finset V) (d : V → ℕ), Best C d → ∃ u ≤ a, 3*u+a ≤ totalH C u

theorem cutoff_of_early (a : ℕ) (given : EarlySurplus a) (f : TacticFn) (t : ℕ)
    (ht : t < 6*a+7+(a-1)/2) : ¬ Contained (play f t) := by
  intro done
  obtain ⟨C,d,s,k,_⟩ := finite_reduction done
  exact ht.not_ge ((early_guards s a (given C d s)).trans k)

/-- These three implications keep their finite search premises explicit. -/
theorem early200 (h : EarlySurplus 30) (f : TacticFn) (t : ℕ) (ht : t ≤ 200) :
    ¬ Contained (play f t) := cutoff_of_early 30 h f t (by omega)

theorem early473 (h : EarlySurplus 72) (f : TacticFn) (t : ℕ) (ht : t ≤ 473) :
    ¬ Contained (play f t) := cutoff_of_early 72 h f t (by omega)

theorem early525 (h : EarlySurplus 80) (f : TacticFn) (t : ℕ) (ht : t ≤ 525) :
    ¬ Contained (play f t) := cutoff_of_early 80 h f t (by omega)

#print axioms sustain
#print axioms early_guards
#print axioms early200
#print axioms early473
#print axioms early525

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
