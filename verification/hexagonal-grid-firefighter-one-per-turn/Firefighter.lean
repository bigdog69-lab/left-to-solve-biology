import Statements.«hexagonal-grid-firefighter-one-per-turn»

/-!
# Necessary conditions for one firefighter on the honeycomb

This is a partial result for the proposed game in lefttosolve-bio PR 81.
The principal theorem is `obstruction_iff`. It does not settle the conjecture.
The finite 200-turn calculation in the accompanying note is separate.

The deadline formulation and local normalization build on thatoneguy006's desk
notes 1722, 1732 and 1734 and TheBeems' PR 346. The width and interval arguments
build on npnelson's desk notes 4283 and 4653. See the accompanying README.
Developed with OpenAI Codex (gpt-6) for bigdog69-lab.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn

abbrev origin : V := (0, 0, 0)

def boundary (C : Finset V) : Finset V := C.biUnion nbrs \ C

/-- An upper bound on first arrival, including first exposure at each guard. -/
structure Clock (C : Finset V) (d : V → ℕ) : Prop where
  mem : origin ∈ C
  zero : d origin = 0
  step : ∀ x ∈ C, ∀ y ∈ nbrs x, d y ≤ d x + 1

/-- The calendar only counts guards that have come due. -/
def Fits (C : Finset V) (d : V → ℕ) : Prop :=
  ∀ t : ℕ, ((boundary C).filter fun y => d y ≤ t).card ≤ t

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn

abbrev TacticFn := ℕ → Finset V → Finset V → V

private theorem running (f : TacticFn) (t : ℕ) :
    (play f t).1 ⊆ (play f (t+1)).1 ∧
    (play f t).2 ⊆ (play f (t+1)).2 ∧
    (play f (t+1)).2.card ≤ (play f t).2.card + 1 := by
  rw [play]
  unfold step
  dsimp only
  split
  · exact ⟨Finset.subset_union_left, Finset.Subset.refl _, Nat.le_succ _⟩
  · exact ⟨Finset.subset_union_left, Finset.subset_insert _ _, Finset.card_insert_le _ _⟩

private theorem growing (f : TacticFn) :
    Monotone (fun t => (play f t).1) ∧ Monotone (fun t => (play f t).2) :=
  ⟨monotone_nat_of_le_succ fun t => (running f t).1,
   monotone_nat_of_le_succ fun t => (running f t).2.1⟩

private theorem valid (f : TacticFn) (t : ℕ) :
    (play f t).2.card ≤ t ∧ Disjoint (play f t).1 (play f t).2 := by
  induction t with
  | zero => simp [play]
  | succ t ih =>
    refine ⟨le_trans (running f t).2.2 (Nat.succ_le_succ ih.1), ?_⟩
    rw [play]
    unfold step
    dsimp only
    have h := ih.2
    split <;> simp_all [Finset.disjoint_left] <;> grind

private theorem spreads (f : TacticFn) {t : ℕ} {x y : V}
    (hx : x ∈ (play f t).1) (hy : y ∈ nbrs x) :
    y ∈ (play f (t+1)).1 ∪ (play f (t+1)).2 := by
  rw [play]
  unfold step
  dsimp only
  have h : y ∈ (play f t).1.biUnion nbrs := Finset.mem_biUnion.mpr ⟨x,hx,hy⟩
  simp only [Finset.mem_union,Finset.mem_sdiff,h]
  tauto

theorem to_clock {f : TacticFn} {N : ℕ} (done : Contained (play f N)) :
    ∃ (C : Finset V) (d : V → ℕ), Clock C d ∧ Fits C d ∧
      (boundary C).card ≤ N := by
  classical
  let C := (play f N).1
  let P := (play f N).2
  have bd (y : V) (hy : y ∈ boundary C) : y ∈ P := by
    obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x,hx,hxy⟩ := Finset.mem_biUnion.mp h
    exact (done x hx y hxy).resolve_left hn
  let seen (x : V) (t : ℕ) := x ∈ (play f t).1 ∪ (play f t).2
  let d (x : V) := sInf {t | seen x t}
  have early (x : V) (t : ℕ) (ht : seen x t) : d x ≤ t := Nat.sInf_le ht
  have spec (x : V) (hx : x ∈ C ∪ P) : seen x (d x) :=
    Nat.sInf_mem (show {i | seen x i}.Nonempty from ⟨N,hx⟩)
  have inside (x : V) (hx : x ∈ C) : x ∈ (play f (d x)).1 := by
    have h : x ∈ C ∪ P := Finset.mem_union_left _ hx
    refine (Finset.mem_union.mp (spec x h)).resolve_right fun hp => ?_
    exact Finset.disjoint_left.mp (valid f N).2 hx ((growing f).2 (early x N h) hp)
  have h0 : origin ∈ (play f 0).1 := by simp [play,origin]
  refine ⟨C,d,⟨(growing f).1 (Nat.zero_le N) h0, Nat.eq_zero_of_le_zero
    (early origin 0 (Finset.mem_union_left _ h0)), fun x hx y hy =>
      early _ _ (spreads f (inside x hx) hy)⟩, ?_,
      (Finset.card_le_card (show boundary C ⊆ P from fun {x} h => bd x h)).trans
        (valid f N).1⟩
  intro t
  refine le_trans (Finset.card_le_card ?_) (valid f t).1
  intro y hy
  obtain ⟨h,hle⟩ := Finset.mem_filter.mp hy
  have h' : y ∈ C ∪ P := Finset.mem_union_right _ (bd y h)
  apply (growing f).2 hle
  exact (Finset.mem_union.mp (spec y h')).resolve_left fun hb =>
    (Finset.mem_sdiff.mp h).2 ((growing f).1 (early y N h') hb)

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn

/-- Earliest deadline first, with fixed lexicographic tie breaking. -/
private theorem slots {C : Finset V} {d : V → ℕ} (hf : Fits C d) :
    ∃ a : ℕ → V, ∀ y ∈ boundary C, ∃ t < d y, a t = y := by
  classical
  let key (y : V) : ℕ ×ₗ (ℤ ×ₗ ℤ ×ₗ Fin 2) :=
    toLex (d y, toLex (y.1, toLex (y.2.1,y.2.2)))
  have inj : Function.Injective key := by
    rintro ⟨x,y,z⟩ ⟨a,b,c⟩ e
    simp [key] at e
    simpa using e.2
  let pre (y : V) := (boundary C).filter fun x => key x < key y
  let rank (y : V) := (pre y).card
  have less {x y : V} (hx : x ∈ boundary C) (hxy : key x < key y) :
      rank x < rank y := by
    apply Finset.card_lt_card
    refine ⟨fun z hz => ?_, fun h => ?_⟩
    · obtain ⟨h,hz⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨h,lt_trans hz hxy⟩
    · exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hx,hxy⟩))).2
  have one : Set.InjOn rank (boundary C : Set V) := by
    intro x hx y hy he
    rcases lt_trichotomy (key x) (key y) with l | e | r
    · exact ((less hx l).ne he).elim
    · exact inj e
    · exact ((less hy r).ne he.symm).elim
  refine ⟨Function.invFunOn rank (boundary C : Set V), fun y hy => ⟨rank y, ?_, ?_⟩⟩
  · refine lt_of_lt_of_le (Finset.card_lt_card ?_) (hf (d y))
    refine ⟨fun z hz => ?_, fun sub => ?_⟩
    · obtain ⟨hz,hlt⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨hz,?_⟩
      exact (Prod.Lex.lt_iff.mp hlt).elim (fun h => h.le) (fun h => h.1.le)
    · exact lt_irrefl _ (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hy,le_rfl⟩))).2
  · have e := Function.invFunOn_pos
      (show ∃ a ∈ (boundary C : Set V), rank a = rank y from ⟨y,hy,rfl⟩)
    exact one e.1 hy e.2

private theorem stabilize {f : TacticFn} {C : Finset V}
    (h : ∀ t, (play f t).1 ⊆ C) :
    ∃ t ≤ C.card, Contained (play f t) := by
  by_contra! bad
  have grow : ∀ n ≤ C.card, n + 1 ≤ (play f n).1.card := by
    intro n
    induction n with
    | zero => simp [play]
    | succ n ih =>
      intro hn
      have old := ih (by omega)
      by_cases hstop : Contained (play f (n+1))
      · exact (bad _ hn hstop).elim
      unfold Contained at hstop
      push Not at hstop
      obtain ⟨x,hx,y,hy,hb,hp⟩ := hstop
      have new : x ∉ (play f n).1 := by
        intro hprev
        have he : y ∈ (play f (n+1)).1 ∪ (play f (n+1)).2 := by
          rw [play]
          unfold step
          dsimp only
          have hmem := Finset.mem_biUnion.mpr
            (show ∃ u ∈ (play f n).1, y ∈ nbrs u from ⟨x,hprev,hy⟩)
          simp only [Finset.mem_union,Finset.mem_sdiff,hmem]
          tauto
        exact (Finset.mem_union.mp he).elim hb hp
      have inc : (play f n).1 ⊂ (play f (n+1)).1 := by
        refine ⟨?_, fun hsub => new (hsub hx)⟩
        rw [play]
        exact Finset.subset_union_left
      exact lt_of_le_of_lt old (Finset.card_lt_card inc)
  have hlt := le_trans (grow C.card le_rfl) (Finset.card_le_card (h C.card))
  omega

/-- A clock certificate gives a legal calendar. Repeated or infected choices
after the necessary placements are harmless under the stated game rules. -/
theorem of_clock {C : Finset V} {d : V → ℕ} (s : Clock C d) (hf : Fits C d) :
    ∃ f : TacticFn, ∃ t ≤ C.card, Contained (play f t) := by
  obtain ⟨a,ha⟩ := slots hf
  let f : TacticFn := fun t _ _ => a t
  suffices safe : ∀ t : ℕ,
      (∀ x ∈ (play f t).1, x ∈ C ∧ d x ≤ t) ∧
      (∀ y ∈ boundary C, ∀ i < t, a i = y → y ∈ (play f t).2) from
    ⟨f, stabilize (fun t _ hx => ((safe t).1 _ hx).1)⟩
  intro t
  induction t with
  | zero =>
    simpa [play,origin] using And.intro s.mem (Nat.le_of_eq s.zero)
  | succ t ih =>
    have protectedNow : ∀ y ∈ boundary C, ∀ i < t+1, a i = y →
        y ∈ (play f (t+1)).2 := by
      intro y hy i hi he
      rw [play]
      unfold step
      dsimp only
      change y ∈ if a t ∈ (play f t).1 then (play f t).2 else insert (a t) (play f t).2
      by_cases e : i = t
      · subst i
        have hn : y ∉ (play f t).1 := fun h => (Finset.mem_sdiff.mp hy).2 ((ih.1 y h).1)
        simp [he,hn]
      · have prev := ih.2 y hy i (by omega) he
        split <;> simp [prev]
    refine ⟨?_,protectedNow⟩
    intro y hy
    have bystep : y ∈ (play f t).1 ∪ (((play f t).1.biUnion nbrs) \
        (play f (t+1)).2) := by
      rw [play] at hy ⊢
      exact hy
    rcases Finset.mem_union.mp bystep with hb | hnew
    · exact ⟨(ih.1 _ hb).1,Nat.le_succ_of_le (ih.1 _ hb).2⟩
    obtain ⟨hn,hp⟩ := Finset.mem_sdiff.mp hnew
    obtain ⟨x,hx,hyx⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨hxc,hxd⟩ := ih.1 _ hx
    have hdy := (s.step x hxc y hyx).trans (Nat.succ_le_succ hxd)
    refine ⟨?_,hdy⟩
    by_contra hnC
    have b : y ∈ boundary C :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hxc,hyx⟩,hnC⟩
    obtain ⟨i,hi,he⟩ := ha y b
    exact hp (protectedNow y b i (lt_of_lt_of_le hi hdy) he)

theorem calendar_iff :
    (∃ f : TacticFn, ∃ t : ℕ, Contained (play f t)) ↔
    ∃ (C : Finset V) (d : V → ℕ), Clock C d ∧ Fits C d := by
  constructor
  · rintro ⟨f,t,h⟩
    obtain ⟨C,d,c,w,_⟩ := to_clock h
    exact ⟨C,d,c,w⟩
  · rintro ⟨C,d,c,w⟩
    obtain ⟨f,t,_,h⟩ := of_clock c w
    exact ⟨f,t,h⟩

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn

private def levelHeight (v : V) : ℤ :=
  2 * (v.1 + v.2.1) + (if v.2.2 = 0 then 0 else 1)

/-- The largest height on an occupied coordinate level has an outward neighbor. -/
private theorem level_projection (C : Finset V) (f : V → ℤ)
    (up : ∀ v : V, ∃ w ∈ nbrs v, f w = f v ∧ levelHeight v < levelHeight w) :
    C.image f ⊆ (boundary C).image f := by
  intro a ha
  obtain ⟨z, hz, ez⟩ := Finset.mem_image.mp ha
  let L := C.filter (fun v => f v = a)
  have hL : L.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, ez⟩⟩
  obtain ⟨v, hv, hmax⟩ := L.exists_max_image levelHeight hL
  obtain ⟨w, hw, ew, lt⟩ := up v
  obtain ⟨hvc, ev⟩ := Finset.mem_filter.mp hv
  have e : f w = a := ew.trans ev
  refine Finset.mem_image.mpr ⟨w, Finset.mem_sdiff.mpr
    ⟨Finset.mem_biUnion.mpr ⟨v, hvc, hw⟩, ?_⟩, e⟩
  exact fun hwc => lt.not_ge (hmax w (Finset.mem_filter.mpr ⟨hwc, e⟩))

/-- Every occupied row and column is represented among the boundary sites.
There are only two vertices for each pair of coordinates. -/
theorem size_bound (C : Finset V) :
    C.card ≤ (boundary C).card * (boundary C).card * 2 := by
  let f : V → ℤ := fun v => v.1
  let g : V → ℤ := fun v => v.2.1
  have h₁ : C.image f ⊆ (boundary C).image f := by
    apply level_projection
    rintro ⟨i,j,e⟩
    by_cases h : e = 0
    · exact ⟨(i,j,1), by simp [nbrs,h], rfl, by simp [levelHeight,h]⟩
    · exact ⟨(i,j+1,0), by simp [nbrs,h], rfl, by simp [levelHeight,h]; omega⟩
  have h₂ : C.image g ⊆ (boundary C).image g := by
    apply level_projection
    rintro ⟨i,j,e⟩
    by_cases h : e = 0
    · exact ⟨(i,j,1), by simp [nbrs,h], rfl, by simp [levelHeight,h]⟩
    · exact ⟨(i+1,j,0), by simp [nbrs,h], rfl, by simp [levelHeight,h]; omega⟩
  have sub : C ⊆ (boundary C).image f ×ˢ ((boundary C).image g ×ˢ
      (Finset.univ : Finset (Fin 2))) := by
    intro v hv
    exact Finset.mem_product.mpr ⟨h₁ (Finset.mem_image_of_mem f hv),
      Finset.mem_product.mpr ⟨h₂ (Finset.mem_image_of_mem g hv), Finset.mem_univ _⟩⟩
  have card := Finset.card_le_card sub
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      ← Nat.mul_assoc] at card
  exact card.trans (Nat.mul_le_mul_right 2 (Nat.mul_le_mul Finset.card_image_le Finset.card_image_le))

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn

/-- A late guard can be discarded by cutting the occupied set at an unused
clock value. Labels on the remaining set and its boundary need no change. -/
theorem late_cut {C : Finset V} {d : V → ℕ} (s : Clock C d) (f : Fits C d)
    {y : V} (hy : y ∈ boundary C) (late : C.card + 1 < d y) :
    ∃ D : Finset V, Clock D d ∧ Fits D d ∧ (boundary D).card < (boundary C).card := by
  have missing : ¬ Finset.range (C.card + 1) ⊆ C.image d := by
    intro h
    have h' := (Finset.card_le_card h).trans Finset.card_image_le
    rw [Finset.card_range] at h'
    omega
  obtain ⟨n, hn, hgap⟩ := Finset.not_subset.mp missing
  have hn' := Finset.mem_range.mp hn
  have hzero : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro he
    exact hgap (Finset.mem_image.mpr ⟨origin, s.mem, s.zero.trans he.symm⟩)
  let D := C.filter fun x => d x < n
  have hD : Clock D d :=
    ⟨Finset.mem_filter.mpr ⟨s.mem, s.zero.trans_lt hzero⟩, s.zero,
     fun x hx => s.step x (Finset.mem_filter.mp hx).1⟩
  have hsub : boundary D ⊆ (boundary C).erase y := by
    intro z hz
    obtain ⟨hnear, hnD⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.mp hnear
    obtain ⟨hC, hlt⟩ := Finset.mem_filter.mp hx
    have hz' := s.step x hC z hzx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨x, hC, hzx⟩, ?_⟩⟩
    · intro e
      subst z
      omega
    · intro hzc
      have hne : d z ≠ n := fun he => hgap (Finset.mem_image.mpr ⟨z, hzc, he⟩)
      exact hnD (Finset.mem_filter.mpr ⟨hzc, by omega⟩)
  refine ⟨D, hD, ?_, (Finset.card_le_card hsub).trans_lt
    (Finset.card_erase_lt_of_mem hy)⟩
  intro t
  exact (Finset.card_le_card (Finset.filter_subset_filter _
    (hsub.trans (Finset.erase_subset _ _)))).trans (f t)

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn

private theorem surgery_degree (y : V) : (nbrs y).card ≤ 3 := by
  have aux (a b c : V) : ({a,b,c} : Finset V).card ≤ 3 := by
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    simp
  unfold nbrs
  split <;> apply aux

private theorem surgery_budget {A B R : Finset V} {f d : V → ℕ} {y : V}
    (hy : y ∈ B) (hr : R.card ≤ 1)
    (hs : ∀ w ∈ A, w ∉ R → w ∈ B ∧ w ≠ y ∧ f w = d w)
    (hl : ∀ w ∈ R, f w = d y + 1) :
    A.card ≤ B.card ∧
    (∀ t : ℕ, (A.filter fun w => f w ≤ t).card ≤ (B.filter fun w => d w ≤ t).card) ∧
    (A.filter fun w => f w ≤ d y).card < (B.filter fun w => d w ≤ d y).card := by
  have all : A ⊆ B.erase y ∪ R := by
    intro w hw
    by_cases hm : w ∈ R
    · exact Finset.mem_union_right _ hm
    · obtain ⟨hB, hn, _⟩ := hs w hw hm
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hn, hB⟩)
  have low (t : ℕ) (ht : t ≤ d y) :
      (A.filter fun w => f w ≤ t) ⊆ (B.filter fun w => d w ≤ t).erase y := by
    intro w hw
    obtain ⟨ha, hw⟩ := Finset.mem_filter.mp hw
    have hm : w ∉ R := by
      intro hm
      rw [hl w hm] at hw
      omega
    obtain ⟨hB, hn, he⟩ := hs w ha hm
    exact Finset.mem_erase.mpr ⟨hn, Finset.mem_filter.mpr ⟨hB, he ▸ hw⟩⟩
  have pay (M : Finset V) (hm : y ∈ M) : (M.erase y ∪ R).card ≤ M.card := by
    apply (Finset.card_union_le _ _).trans
    rw [Finset.card_erase_of_mem hm]
    have hp := Finset.card_pos.mpr ⟨y, hm⟩
    omega
  refine ⟨(Finset.card_le_card all).trans (pay B hy), ?_, ?_⟩
  · intro t
    rcases le_total t (d y) with ht | ht
    · exact Finset.card_le_card ((low t ht).trans (Finset.erase_subset _ _))
    · refine le_trans (Finset.card_le_card ?_) (pay _ (Finset.mem_filter.mpr ⟨hy, ht⟩))
      intro w hw
      obtain ⟨ha, hw⟩ := Finset.mem_filter.mp hw
      by_cases hm : w ∈ R
      · exact Finset.mem_union_right _ hm
      · obtain ⟨hB, hn, he⟩ := hs w ha hm
        exact Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hn, Finset.mem_filter.mpr ⟨hB, he ▸ hw⟩⟩)
  · exact (Finset.card_le_card (low _ le_rfl)).trans_lt
      (Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hy, le_rfl⟩))

/-- Admit an exposed guard with two neighbors already covered through the next
turn. Only the third neighbor can impose a replacement obligation. -/
theorem clock_surgery {C : Finset V} {d : V → ℕ} (h : Clock C d)
    {y x z : V} (hy : y ∈ boundary C) (hx : x ∈ nbrs y) (hz : z ∈ nbrs y)
    (hne : x ≠ z) (hc : x ∈ C ∪ boundary C) (hc' : z ∈ C ∪ boundary C)
    (hd : d x ≤ d y + 1) (hd' : d z ≤ d y + 1) :
    ∃ (D : Finset V) (f : V → ℕ), Clock D f ∧
      (boundary D).card ≤ (boundary C).card ∧
      (∀ t : ℕ, ((boundary D).filter fun w => f w ≤ t).card ≤
        ((boundary C).filter fun w => d w ≤ t).card) ∧
      ((boundary D).filter fun w => f w ≤ d y).card <
        ((boundary C).filter fun w => d w ≤ d y).card := by
  let R := (nbrs y).filter fun w => ¬(w ∈ C ∪ boundary C ∧ d w ≤ d y + 1)
  let D := insert y C \ R
  let f : V → ℕ := fun w => if w ∈ R then d y + 1 else d w
  have nr (w : V) (ha : w ∈ C ∪ boundary C) (hdw : d w ≤ d y + 1) : w ∉ R :=
    fun hw => (Finset.mem_filter.mp hw).2 ⟨ha, hdw⟩
  have nr0 := nr origin (Finset.mem_union_left _ h.mem) (by rw [h.zero]; omega)
  have nry := nr y (Finset.mem_union_right _ hy) (by omega)
  have hyD : y ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, nry⟩
  have hr : R.card ≤ 1 := by
    have hs : R ⊆ ((nbrs y).erase x).erase z := by
      intro w hw
      have hzx : w ≠ x := fun e => nr x hc hd (e ▸ hw)
      have hzz : w ≠ z := fun e => nr z hc' hd' (e ▸ hw)
      exact Finset.mem_erase.mpr ⟨hzz, Finset.mem_erase.mpr
        ⟨hzx, (Finset.mem_filter.mp hw).1⟩⟩
    apply (Finset.card_le_card hs).trans
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hz⟩),
      Finset.card_erase_of_mem hx]
    have := surgery_degree y
    omega
  have covered (u : V) (hu : u ∈ C) (v : V) (hv : v ∈ nbrs u) :
      v ∈ C ∪ boundary C := by
    by_cases hm : v ∈ C
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, hv⟩, hm⟩)
  have neigh (v : V) (hv : v ∈ nbrs y) (hn : v ∉ R) :
      v ∈ C ∪ boundary C ∧ d v ≤ d y + 1 := by
    by_contra he
    exact hn (Finset.mem_filter.mpr ⟨hv, he⟩)
  refine ⟨D, f, ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem h.mem, nr0⟩,
    by simpa [f, nr0] using h.zero, ?_⟩, surgery_budget hy hr ?_ ?_⟩
  · intro u hu v hv
    obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hu
    simp only [f, if_neg hn]
    rcases Finset.mem_insert.mp hu with rfl | hC
    · split
      · exact le_rfl
      · rename_i hn'
        exact (neigh v hv hn').2
    · have hstep := h.step u hC v hv
      split
      · rename_i hm
        have hh : ¬ d v ≤ d y + 1 := fun he => nr v (covered u hC v hv) he hm
        omega
      · exact hstep
  · intro w hw hn
    obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp ha
    have hnc : w ∉ C :=
      fun hw' => hb (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hw', hn⟩)
    have hny : w ≠ y := fun e => hb (e.symm ▸ hyD)
    refine ⟨?_, hny, if_neg hn⟩
    rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hu).1 with e | hu'
    · subst u
      exact (Finset.mem_union.mp (neigh w hwu hn).1).resolve_left hnc
    · exact (Finset.mem_union.mp (covered u hu' w hwu)).resolve_left hnc
  · intro w hw
    exact if_pos hw

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn

def dueCount (C : Finset V) (d : V → ℕ) (t : ℕ) :=
  ((boundary C).filter fun w => d w ≤ t).card

def penalty (k : ℕ) (C : Finset V) (d : V → ℕ) :=
  ∑ t ∈ Finset.range (k*k*2+2), dueCount C d t

/-- Minimization only needs two natural numbers. Unreachable components and
arbitrarily large clock labels initially cause no finiteness issue. -/
structure Best (C : Finset V) (d : V → ℕ) : Prop extends Clock C d where
  budget : Fits C d
  first : ∀ D e, Clock D e → Fits D e → (boundary C).card ≤ (boundary D).card
  second : ∀ D e, Clock D e → Fits D e → (boundary D).card = (boundary C).card →
    penalty (boundary C).card C d ≤ penalty (boundary C).card D e

theorem choose_best {A : Finset V} {f : V → ℕ} (s : Clock A f) (w : Fits A f) :
    ∃ C d, Best C d := by
  classical
  let P (k : ℕ) := ∃ C d, Clock C d ∧ Fits C d ∧ (boundary C).card = k
  have ex : ∃ k, P k := ⟨_,A,f,s,w,rfl⟩
  let k := Nat.find ex
  let Q (n : ℕ) := ∃ C d, Clock C d ∧ Fits C d ∧ (boundary C).card = k ∧ penalty k C d = n
  have ex' : ∃ n, Q n := by
    obtain ⟨C,d,c,u,e⟩ := Nat.find_spec ex
    exact ⟨_,C,d,c,u,e,rfl⟩
  obtain ⟨C,d,c,u,e,l⟩ := Nat.find_spec ex'
  refine ⟨C,d,⟨c,u,?_,?_⟩⟩
  · intro D a h g
    rw [e]
    exact Nat.find_min' ex ⟨D,a,h,g,rfl⟩
  · intro D a h g j
    rw [e,l]
    exact Nat.find_min' ex' ⟨D,a,h,g,j.trans e,rfl⟩

theorem Best.early {C : Finset V} {d : V → ℕ} (s : Best C d)
    {y : V} (hy : y ∈ boundary C) : d y < (boundary C).card*(boundary C).card*2+2 := by
  by_contra! h
  have hc := size_bound C
  obtain ⟨D,a,b,hlt⟩ := late_cut s.toClock s.budget hy (by omega)
  exact (s.first D d a b).not_gt hlt

theorem Best.no_improvement {C : Finset V} {d : V → ℕ} (s : Best C d)
    {D : Finset V} {e : V → ℕ} (w : Clock D e)
    (k : (boundary D).card ≤ (boundary C).card)
    (comp : ∀ t, dueCount D e t ≤ dueCount C d t)
    {y : V} (hy : y ∈ boundary C) (lt : dueCount D e (d y) < dueCount C d (d y)) :
    False := by
  have u : Fits D e := fun t => (comp t).trans (s.budget t)
  have eq := le_antisymm k (s.first D e w u)
  apply (s.second D e w u eq).not_gt
  exact Finset.sum_lt_sum (fun i _ => comp i)
    ⟨d y,Finset.mem_range.mpr (s.early hy),lt⟩

theorem Best.one_contact {C : Finset V} {d : V → ℕ} (s : Best C d) :
    ∀ y ∈ boundary C, ∀ x ∈ C ∪ boundary C, ∀ z ∈ C ∪ boundary C,
    x ∈ nbrs y → z ∈ nbrs y → d x ≤ d y + 1 → d z ≤ d y + 1 → x = z := by
  intro y hy x hx z hz hxy hzy hle hle'
  by_contra ne
  obtain ⟨D,e,w,k,comp,lt⟩ := clock_surgery s.toClock hy hxy hzy ne hx hz hle hle'
  exact s.no_improvement w k comp hy lt

theorem Best.rigid {C : Finset V} {d : V → ℕ} (s : Best C d)
    {e : V → ℕ} (w : Clock C e) (h : ∀ x, d x ≤ e x) :
    ∀ y ∈ boundary C, e y = d y := by
  have cmp (t : ℕ) : ((boundary C).filter fun x => e x ≤ t) ⊆
      ((boundary C).filter fun x => d x ≤ t) := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h₁,(h x).trans h₂⟩
  intro y hy
  apply le_antisymm _ (h y)
  by_contra hg
  exact s.no_improvement w le_rfl (fun t => Finset.card_le_card (cmp t)) hy
    (Finset.card_lt_card ⟨cmp _,fun sub =>
      hg (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hy,le_rfl⟩))).2⟩)

/-- A path out of the origin reaching the stated clock value at every step.
The last vertex may be a guard. -/
inductive Tight (C : Finset V) (d : V → ℕ) : V → Prop where
  | start : Tight C d origin
  | go {x y : V} : Tight C d x → x ∈ C → y ∈ nbrs x → d y = d x + 1 → Tight C d y

/-- Every optimized guard deadline is attained by an actual tight path. -/
theorem Best.attained {C : Finset V} {d : V → ℕ} (s : Best C d) :
    ∀ y ∈ boundary C, Tight C d y := by
  classical
  let e := fun x => if Tight C d x then d x else d x + 1
  have w : Clock C e := by
    refine ⟨s.mem,by simp [e,Tight.start,s.zero],?_⟩
    intro x hx y hy
    have l := s.step x hx y hy
    dsimp only [e]
    split <;> split <;> first | omega | skip
    rename_i hn ht
    by_contra bad
    exact False.elim (hn (Tight.go ht hx hy (by omega)))
  have ge (x : V) : d x ≤ e x := by unfold e; split <;> omega
  intro y hy
  have eq := s.rigid w ge y hy
  by_contra hn
  simp [e,hn] at eq

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn

namespace TwoSite

def ht (k : Fin 3) (p : V) : ℤ :=
  if k = 0 then 2*p.1 + p.2.2.val else if k = 1 then 2*p.2.1 + p.2.2.val
  else -2*(p.1+p.2.1) - p.2.2.val

theorem inc (k : Fin 3) {x y : V} (h : y ∈ nbrs x) : ht k y ≤ ht k x + 1 := by
  obtain ⟨u,v,j⟩ := x
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;> simp [nbrs] at h <;>
    rcases h with rfl | rfl | rfl <;> rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl | rfl | rfl <;> simp [ht] <;> omega

variable {C : Finset V} {d : V → ℕ}

def UniqueContact (C : Finset V) (d : V → ℕ) : Prop :=
  ∀ g ∈ boundary C, ∀ x ∈ C ∪ boundary C, ∀ z ∈ C ∪ boundary C,
    x ∈ nbrs g → z ∈ nbrs g → d x ≤ d g + 1 → d z ≤ d g + 1 → x = z

def Hot (C : Finset V) (d : V → ℕ) (n : ℕ) (x : V) : Prop :=
  x ∈ C ∧ d x ≤ n

theorem near {x y : V} (hx : x ∈ C) (hy : y ∈ nbrs x) :
    y ∈ C ∨ y ∈ boundary C := by
  by_cases hC : y ∈ C
  · exact Or.inl hC
  exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hx,hy⟩, hC⟩)

end TwoSite

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open TwoSite

def AllHeight (C : Finset V) (d : V → ℕ) : Prop :=
  ∀ v ∈ boundary C, ∀ k : Fin 3, |ht k v| ≤ (d v : ℤ)

namespace TwoFan

/-- The three edge colors are involutions. -/
def e (p : V) (i : Fin 3) : V :=
  let z : ℤ := if p.2.2 = 0 then -1 else 1
  (p.1 + (if i = 0 then z else 0), p.2.1 + (if i = 1 then z else 0),
    if p.2.2 = 0 then 1 else 0)

theorem edge (p : V) (i : Fin 3) : e p i ∈ nbrs p := by
  obtain ⟨x,y,c⟩ := p
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;>
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl <;> simp [e,nbrs,sub_eq_add_neg]

theorem back (p : V) (i : Fin 3) : e (e p i) i = p := by
  obtain ⟨x,y,c⟩ := p
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;> simp [e] <;> split_ifs <;> simp

theorem rev (p : V) (i : Fin 3) : p ∈ nbrs (e p i) := by
  simpa only [back] using edge (e p i) i

/-- Opposite half-hexagons have a common endpoint. -/
theorem hex (p : V) (i j k : Fin 3) :
    e (e (e p i) k) j = e (e (e p j) k) i := by
  obtain ⟨x,y,c⟩ := p
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;> simp [e] <;> constructor <;> omega

def tilt (x : V) (i : Fin 3) := if x.2.2 = 0 then ht i x else -ht i x

theorem tilt_abs (x : V) (i : Fin 3) : |tilt x i| = |ht i x| := by
  unfold tilt
  split <;> simp

theorem move (x : V) (i j : Fin 3) :
    tilt (e x i) j = -tilt x j + (if i = j then 1 else -1) := by
  obtain ⟨a,b,c⟩ := x
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;>
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl <;>
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl <;>
        simp [tilt,ht,e] <;> omega

theorem ne {i j : Fin 3} (x : V) (h : i ≠ j) : e x i ≠ e x j := by
  intro he
  have v := congrArg (fun y => tilt y j) he
  simp only [move, if_neg h, if_true] at v
  omega

theorem sym {x y : V} (hy : y ∈ nbrs x) : x ∈ nbrs y := by
  obtain ⟨u,v,j⟩ := x
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;> simp [nbrs] at hy <;>
    rcases hy with rfl | rfl | rfl <;> simp [nbrs]

theorem unit {x y : V} (hy : y ∈ nbrs x) (i : Fin 3) :
    |ht i y| ≤ |ht i x| + 1 := by
  have h := inc i hy
  have j := inc i (sym hy)
  rw [abs_eq_max_neg, abs_eq_max_neg]
  omega

end TwoFan

theorem lift_all {C : Finset V} {d : V → ℕ} (s : Clock C d) :
    ∃ d' : V → ℕ, Clock C d' ∧ (∀ x, d x ≤ d' x) ∧ AllHeight C d' := by
  let u : V → ℕ := fun x => max (d x) (max |ht 0 x|.toNat
    (max |ht 1 x|.toNat |ht 2 x|.toNat))
  refine ⟨u, ⟨s.mem, ?_, ?_⟩, fun x => le_max_left _ _, ?_⟩
  · dsimp only [u]
    rw [s.zero]
    simp [ht]
  · intro x hx y hy
    have h₀ := s.step x hx y hy
    have h₁ := TwoFan.unit hy 0
    have h₂ := TwoFan.unit hy 1
    have h₃ := TwoFan.unit hy 2
    dsimp only [u]
    omega
  · intro v _ k
    dsimp only [u]
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl | rfl | rfl <;> omega

namespace TwoFan
variable {C : Finset V} {d : V → ℕ}

def Aligned (C : Finset V) (d : V → ℕ) (g h : V) : Prop :=
  ∃ (m : V) (i j k : Fin 3), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    g = e m i ∧ h = e m j ∧ e g k ∈ C ∧ e h k ∈ C ∧
    d (e g k) + 1 = d g ∧ d (e h k) + 1 = d h

def Pair (C : Finset V) (d : V → ℕ) : Prop :=
  ∃ u ∈ boundary C, ∃ v ∈ boundary C, u ≠ v ∧ d u = d v ∧
    (∃ w, w ∈ nbrs u ∧ w ∈ nbrs v) ∧ Aligned C d u v ∧
    ∃ k : Fin 3, |ht k u| = (d u : ℤ) ∧ |ht k v| = (d v : ℤ)

theorem aim (s : Clock C d) (hb : AllHeight C d)
    {x y : V} {n : ℕ} {k : Fin 3} (hx : Hot C d n x) (hy : y ∈ nbrs x)
    (hh : |tilt y k| = (n:ℤ)+1) : Hot C d (n+1) y ∨ (y ∈ boundary C ∧ d y = n+1) := by
  have hhi := (s.step x hx.1 y hy).trans (Nat.succ_le_succ hx.2)
  rcases near hx.1 hy with h | h
  · exact Or.inl ⟨h,hhi⟩
  · have hlo := hb y h k
    rw [tilt_abs] at hh
    exact Or.inr ⟨h, by omega⟩

/-- Two adjacent targets on the same outer level must both burn if
they have a common successor and there is no offending pair. -/
theorem linked (s : Clock C d) (hb : AllHeight C d) (hn : UniqueContact C d)
    (nc : ¬ Pair C d) {x z l r w : V} {n : ℕ} {k : Fin 3}
    (hx : Hot C d n x) (hz : Hot C d n z)
    (hl : l ∈ nbrs x) (hr : r ∈ nbrs z)
    (hwl : w ∈ nbrs l) (hwr : w ∈ nbrs r)
    (colors : ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
       l = e w i ∧ r = e w j ∧ x = e l k ∧ z = e r k)
    (hxl : x ≠ w) (hzr : z ≠ w) (hne : l ≠ r)
    (h₁ : |tilt l k| = (n:ℤ)+1) (h₂ : |tilt r k| = (n:ℤ)+1) :
    Hot C d (n+1) l ∧ Hot C d (n+1) r := by
  rcases aim s hb hx hl h₁ with hL | ⟨hL,dL⟩ <;>
    rcases aim s hb hz hr h₂ with hR | ⟨hR,dR⟩
  · exact ⟨hL,hR⟩
  · have hi := s.step _ hL.1 _ hwl
    have hj := hL.2
    exact False.elim (hzr (hn r hR z (Finset.mem_union_left _ hz.1)
      w (Finset.mem_union.mpr (near hL.1 hwl)) (sym hr) hwr (hz.2.trans (by omega)) (by omega)))
  · have hi := s.step _ hR.1 _ hwr
    have hj := hR.2
    exact False.elim (hxl (hn l hL x (Finset.mem_union_left _ hx.1)
      w (Finset.mem_union.mpr (near hR.1 hwr)) (sym hl) hwl (hx.2.trans (by omega)) (by omega)))
  · rw [tilt_abs] at h₁ h₂
    obtain ⟨i,j,hij,hik,hjk,el,er,ex,ez⟩ := colors
    have pa : Aligned C d l r := by
      refine ⟨w,i,j,k,hij,hik,hjk,el,er,?_,?_,?_,?_⟩
      · rw [← ex]; exact hx.1
      · rw [← ez]; exact hz.1
      · rw [← ex]
        have low := s.step x hx.1 l hl
        have hi := hx.2
        omega
      · rw [← ez]
        have low := s.step z hz.1 r hr
        have hi := hz.2
        omega
    exact False.elim (nc ⟨_,hL,_,hR,hne,dL.trans dR.symm,⟨_,hwl,hwr⟩,pa,k,
      by omega, by omega⟩)

theorem distinct {i j : Fin 3} (x : V) (h : i ≠ j) : x ≠ e (e x i) j := by
  exact fun eq => ne (e x i) h ((back x i).trans eq)

def Band (C : Finset V) (d : V → ℕ) (n : ℕ) : Prop :=
  ∃ (x : V) (i j k : Fin 3), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    tilt x i = -(n:ℤ) ∧ tilt x j = (n:ℤ) ∧
    Hot C d n x ∧ Hot C d n (e (e x k) i) ∧ Hot C d n (e (e x j) k)

/-- Two sectors sharing a ray. On each turn, the side that splits supplies
a forced site and the other side supplies an inseparable pair. -/
theorem advance_band (s : Clock C d) (hb : AllHeight C d) (hn : UniqueContact C d)
    (nc : ¬ Pair C d) {n : ℕ} (p : Band C d n) : Band C d (n+1) := by
  obtain ⟨x,i,j,k,hij,hik,hjk,hi,hj,hx,hy,hz⟩ := p
  have hp : tilt (e x i) i = (n:ℤ)+1 := by rw [move,if_pos rfl,hi]; omega
  have hq : tilt (e x i) j = -((n:ℤ)+1) := by rw [move,if_neg hij,hj]; omega
  have hr : tilt (e (e (e x i) k) j) i = (n:ℤ)+1 := by
    rw [move,if_neg hij.symm,move,if_neg hik.symm,hp]; omega
  have hw : tilt (e x k) j = -((n:ℤ)+1) := by rw [move,if_neg hjk.symm,hj]; omega
  have h₁ : e (e (e x i) k) j ∈ nbrs (e (e x j) k) := by rw [hex]; exact edge _ _
  have h₂ : e (e x j) k ≠ e (e x i) k := by
    intro h
    have g := congrArg (fun z => e z k) h
    exact ne x hij.symm (by simpa only [back] using g)
  have h₃ : e x i ≠ e (e (e x i) k) j := distinct _ hjk.symm
  obtain ⟨hL,hR⟩ := linked s hb hn nc (k := i) hx hz (edge x i) h₁
    (edge (e x i) k) (rev (e (e x i) k) j) 
    ⟨k,j,hjk.symm,hik.symm,hij.symm,(back _ _).symm,rfl,(back _ _).symm,
      by rw [hex x i j k,back]⟩
    (distinct x hik) h₂ h₃
    (by rw [hp,abs_eq_max_neg]; omega) (by rw [hr,abs_eq_max_neg]; omega)
  refine ⟨e x i,j,i,k,hij.symm,hjk,hik,by omega,by omega,hL,hR,?_⟩
  rw [back]
  rcases aim s hb (k := j) hx (edge x k) (by rw [hw,abs_eq_max_neg]; omega) with h | ⟨h,hd⟩
  · exact h
  · exact False.elim (distinct x hik.symm (hn _ h _ (Finset.mem_union_left _ hx.1)
      _ (Finset.mem_union_left _ hy.1) (rev x k) (edge _ i)
      (hx.2.trans (by omega)) (hy.2.trans (by omega))))

theorem zero (i : Fin 3) : tilt origin i = 0 := by
  simp [tilt,ht]

theorem seed_link (s : Clock C d) (hb : AllHeight C d) (hn : UniqueContact C d)
    (nc : ¬ Pair C d) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : Hot C d 1 (e origin i)) (hk : Hot C d 1 (e origin k)) :
    Hot C d 2 (e (e origin i) j) ∧ Hot C d 2 (e (e origin k) j) := by
  have h₁ : e (e (e origin i) j) k ∈ nbrs (e (e origin k) j) := by rw [hex]; exact edge _ _
  have h₂ : e origin k ≠ e (e (e origin i) j) k := by
    rw [hex]
    exact distinct _ hij.symm
  have h₃ : e (e origin i) j ≠ e (e origin k) j := by
    intro h
    have g := congrArg (fun z => e z j) h
    exact ne origin hik (by simpa only [back] using g)
  exact linked s hb hn nc (k := j) hi hk (edge _ j) (edge _ j) (edge _ k) h₁
    ⟨k,i,hik.symm,hjk.symm,hij,(back _ _).symm,
      by rw [hex origin i k j,back],(back _ _).symm,(back _ _).symm⟩
    (distinct _ hjk) h₂ h₃
    (by rw [move,if_pos rfl,move,if_neg hij,zero,abs_eq_max_neg]; omega)
    (by rw [move,if_pos rfl,move,if_neg hjk.symm,zero,abs_eq_max_neg]; omega)

theorem seed (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hl : Hot C d 2 (e (e origin i) j)) (hr : Hot C d 2 (e (e origin k) j))
    (hp : Hot C d 2 (e (e origin i) k)) : Band C d 2 := by
  refine ⟨e (e origin i) j,i,j,k,hij,hik,hjk,?_,?_,hl,?_,?_⟩
  · rw [move,if_neg hij.symm,move,if_pos rfl,zero]; omega
  · rw [move,if_pos rfl,move,if_neg hij,zero]; omega
  · rw [hex origin i k j, back]
    exact hr
  · rw [back]; exact hp

/-- The first two turns always seed at least one pair of sectors. -/
theorem first_band (s : Clock C d) (fit : Fits C d) (hb : AllHeight C d)
    (hn : UniqueContact C d) (nc : ¬ Pair C d) : Band C d 2 := by
  have d₁ (i : Fin 3) : d (e origin i) ≤ 1 := by
    simpa only [s.zero] using s.step _ s.mem _ (edge origin i)
  by_cases hall : ∀ j, e origin j ∈ C
  · have on (i) : Hot C d 1 (e origin i) := ⟨hall i,d₁ i⟩
    have h := seed_link s hb hn nc (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) (on _) (on _)
    have h' := seed_link s hb hn nc (i := 0) (j := 2) (k := 1)
      (by decide) (by decide) (by decide) (on _) (on _)
    exact seed 0 1 2 (by decide) (by decide) (by decide) h.1 h.2 h'.1
  obtain ⟨j,hj⟩ := not_forall.mp hall
  have hjb := (near s.mem (edge origin j)).resolve_left hj
  obtain ⟨i,k,hij,hik,hjk⟩ :
      ∃ i k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  have on (l : Fin 3) (h : l ≠ j) : Hot C d 1 (e origin l) := by
    refine ⟨?_,d₁ l⟩
    rcases near s.mem (edge origin l) with hl | hl
    · exact hl
    · have sub : ({e origin l, e origin j} : Finset V) ⊆
          (boundary C).filter (fun y => d y ≤ 1) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | h'
        · exact Finset.mem_filter.mpr ⟨hl,d₁ _⟩
        · rw [Finset.mem_singleton.mp h']
          exact Finset.mem_filter.mpr ⟨hjb,d₁ _⟩
      have hcard := (Finset.card_le_card sub).trans (fit 1)
      rw [Finset.card_pair (ne origin h)] at hcard
      omega
  have hi := on i hij
  have hk := on k hjk.symm
  obtain ⟨hl,hr⟩ := seed_link s hb hn nc hij hik hjk hi hk
  have fwd {l r : Fin 3} (h₁ : l ≠ r) (h₂ : Hot C d 1 (e origin l)) :
      Hot C d 2 (e (e origin l) r) ∨
        e (e origin l) r ∈ boundary C ∧ d (e (e origin l) r) = 2 :=
    aim s hb (k := r) h₂ (edge _ r)
      (by rw [move,if_pos rfl,move,if_neg h₁,zero,abs_eq_max_neg]; omega)
  rcases fwd hik hi with hp | ⟨hlb,hdl⟩
  · exact seed i j k hij hik hjk hl hr hp
  rcases fwd hik.symm hk with hp | ⟨hrb,hdr⟩
  · exact seed k j i hjk.symm hik.symm hij.symm hr hl hp
  have diff : e (e origin i) k ≠ e (e origin k) i := by
    intro h
    have h' := congrArg (fun x => tilt x i) h
    simp only [move,if_neg hik.symm,if_true,zero] at h'
    omega
  have sep : e origin j ∉ ({e (e origin i) k, e (e origin k) i} : Finset V) := by
    have h := d₁ j
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (h' | h') <;> rw [h'] at h <;> omega
  have sub : ({e origin j,e (e origin i) k,e (e origin k) i} : Finset V) ⊆
      (boundary C).filter (fun y => d y ≤ 2) := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with h' | h' | h' <;> rw [h']
    · exact Finset.mem_filter.mpr ⟨hjb,(d₁ j).trans (by decide)⟩
    · exact Finset.mem_filter.mpr ⟨hlb,hdl.le⟩
    · exact Finset.mem_filter.mpr ⟨hrb,hdr.le⟩
  have hcard := (Finset.card_le_card sub).trans (fit 2)
  rw [Finset.card_insert_of_notMem sep,Finset.card_pair diff] at hcard
  omega
end TwoFan

open TwoFan in
theorem pair_collision {C : Finset V} {d : V → ℕ} (s : Clock C d) (h : Fits C d)
    (hb : AllHeight C d) (hn : TwoSite.UniqueContact C d) :
    ∃ u ∈ boundary C, ∃ v ∈ boundary C, u ≠ v ∧ d u = d v ∧
      (∃ w, w ∈ nbrs u ∧ w ∈ nbrs v) ∧ Aligned C d u v ∧
      ∃ k : Fin 3, |TwoSite.ht k u| = (d u : ℤ) ∧ |TwoSite.ht k v| = (d v : ℤ) := by
  by_contra nc
  have every (n : ℕ) : Band C d (2+n) := by
    induction n with
    | zero => exact first_band s h hb hn nc
    | succ n ih => exact advance_band s hb hn nc ih
  let H (x : V) := max |ht 0 x| (max |ht 1 x| |ht 2 x|)
  obtain ⟨p,_,hmax⟩ := C.exists_max_image H ⟨origin,s.mem⟩
  obtain ⟨x,_,j,_,_,_,_,_,hj,hx,_,_⟩ := every (H p).toNat
  have hw : |tilt x j| ≤ H p := by
    rw [tilt_abs]
    apply le_trans _ (hmax x hx.1)
    unfold H
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl <;> omega
  rw [hj,abs_eq_max_neg] at hw
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn

/-- Constant-coordinate lines in the sum-zero and sum-one realization. -/
def axis (i : Fin 3) (x : V) : ℤ :=
  if i = 0 then -x.1 else if i = 1 then -x.2.1 else x.1 + x.2.1 + x.2.2.val

/-- Orient each family by increasing the difference of the other two
coordinates, cycling in the same sense in all three families. -/
def along (i : Fin 3) (x : V) : ℤ :=
  if i = 0 then -x.1 - 2*x.2.1 - x.2.2.val else
  if i = 1 then 2*x.1 + x.2.1 + x.2.2.val else x.2.1 - x.1

def nextSite (i : Fin 3) (x : V) : V :=
  if x.2.2 = 0 then
    if i = 0 then (x.1,x.2.1-1,1) else
    if i = 1 then (x.1,x.2.1,1) else (x.1-1,x.2.1,1)
  else
    if i = 0 then (x.1,x.2.1,0) else
    if i = 1 then (x.1+1,x.2.1,0) else (x.1,x.2.1+1,0)

theorem nextSite_spec (i : Fin 3) (x : V) :
    nextSite i x ∈ nbrs x ∧ axis i (nextSite i x) = axis i x ∧
    along i (nextSite i x) = along i x + 1 := by
  obtain ⟨a,b,p⟩ := x
  have hp : p = 0 ∨ p = 1 := by omega
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hp with rfl | rfl <;> rcases hi with rfl | rfl | rfl <;>
    simp [nbrs,nextSite,axis,along] <;> omega

set_option maxHeartbeats 800000 in
/-- At most one positively oriented extremal exit can use a given guard,
even when the guard touches the burn two or three times. -/
private theorem same_exit {i j : Fin 3} {x y : V} (e : nextSite i x = nextSite j y) :
    i = j ∨ (axis i y = axis i x ∧ along i x < along i y) ∨
      (axis j x = axis j y ∧ along j y < along j x) := by
  obtain ⟨a,b,p⟩ := x
  obtain ⟨c,d,q⟩ := y
  have hp : p = 0 ∨ p = 1 := by omega
  have hq : q = 0 ∨ q = 1 := by omega
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp [nextSite,axis,along] at e ⊢ <;> omega

private theorem extreme_exit (C : Finset V) (i : Fin 3) (z : ℤ)
    (hz : z ∈ C.image (axis i)) :
    ∃ x ∈ C, axis i x = z ∧ (∀ y ∈ C, axis i y = z → along i y ≤ along i x) ∧
      nextSite i x ∈ boundary C := by
  obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hz
  let S := C.filter (fun x => axis i x = z)
  have hs : S.Nonempty := ⟨y,Finset.mem_filter.mpr ⟨hy,eq⟩⟩
  obtain ⟨x,hx,hmax⟩ := S.exists_max_image (along i) hs
  obtain ⟨hc,he⟩ := Finset.mem_filter.mp hx
  obtain ⟨hn,ha,hl⟩ := nextSite_spec i x
  refine ⟨x,hc,he,fun y hy h => hmax y (Finset.mem_filter.mpr ⟨hy,h⟩),?_⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hc,hn⟩, ?_⟩
  intro hm
  have hh := hmax _ (Finset.mem_filter.mpr ⟨hm, ha.trans he⟩)
  omega

/-- All the occupied coordinate levels of the three axes taken together
can be assigned to distinct boundary sites. No connectivity assumption is needed. -/
theorem width_bound (C : Finset V) :
    (∑ i : Fin 3, (C.image (axis i)).card) ≤ (boundary C).card := by
  classical
  let levels : Finset (Σ _ : Fin 3, ℤ) := Finset.univ.sigma (fun i => C.image (axis i))
  have hcount : levels.card = ∑ i : Fin 3, (C.image (axis i)).card :=
    Finset.card_sigma _ _
  rw [← hcount]
  have choose_exit (a : ↥levels) := extreme_exit C a.val.1 a.val.2
    (Finset.mem_sigma.mp a.property).2
  choose w hw ha hm hb using choose_exit
  refine Finset.card_le_card_of_injective
    (f := fun a : ↥levels => (⟨nextSite a.val.1 (w a), hb a⟩ : ↥(boundary C))) ?_
  intro a b he
  have eq : nextSite a.val.1 (w a) = nextSite b.val.1 (w b) := congrArg Subtype.val he
  rcases same_exit eq with h | ⟨h,hlt⟩ | ⟨h,hlt⟩
  · obtain ⟨⟨i,u⟩,hi⟩ := a
    obtain ⟨⟨j,v⟩,hj⟩ := b
    change i = j at h
    subst j
    have eu := ha ⟨⟨i,u⟩,hi⟩
    have ev := ha ⟨⟨i,v⟩,hj⟩
    have e := congrArg (axis i) eq
    simp only [fun (x : V) => (nextSite_spec i x).2.1] at e
    exact Subtype.ext (congrArg (Sigma.mk i) (eu.symm.trans (e.trans ev)))
  · exact False.elim (hlt.not_ge (hm a (w b) (hw b) (h.trans (ha a))))
  · exact False.elim (hlt.not_ge (hm b (w a) (hw a) (h.trans (ha b))))

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open TwoSite TwoFan

namespace Wedge
theorem proj (x : V) (i : Fin 3) : ht i x = -2 * axis i x + x.2.2.val := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl <;>
    (simp [axis,ht]; try omega)

theorem edge_axis (x : V) (i j : Fin 3) :
    axis i (e x j) = axis i x + (if j = i then if x.2.2 = 0 then 1 else -1 else 0) := by
  obtain ⟨a,b,c⟩ := x
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;>
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl <;>
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl <;>
        simp [axis,e] <;> omega

variable {C : Finset V} {d : V → ℕ}
/-- At a saturated deadline, the forbidden exit uses the only new slot. -/
theorem full (s : Clock C d) (h : Fits C d) (hb : AllHeight C d)
    {t : ℕ} {x : V} {k a : Fin 3}
    (old : ((boundary C).filter fun z => d z ≤ t).card = t)
    (hx : Hot C d t x) (h₁ : |ht k (e x a)| = (t:ℤ) + 1) (hw : e x a ∉ C) :
    ((boundary C).filter fun z => d z ≤ t+1).card = t+1 ∧
    ∀ y, Hot C d t y → ∀ b, |ht k (e y b)| = (t:ℤ)+1 → e y b ≠ e x a → Hot C d (t+1) (e y b) := by
  have hg := (near hx.1 (edge x a)).resolve_left hw
  have hg₁ := s.step _ hx.1 _ (edge x a)
  have hg₂ := hb _ hg k
  have hh := hx.2
  let S := (boundary C).filter fun z => d z ≤ t
  let T := (boundary C).filter fun z => d z ≤ t+1
  have eq : insert (e x a) S = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_filter.mpr ⟨hg,by omega⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,Nat.le_succ_of_le (Finset.mem_filter.mp hz).2⟩
    · have hni : e x a ∉ S := fun he => by have := (Finset.mem_filter.mp he).2; omega
      rw [Finset.card_insert_of_notMem hni]
      exact (h (t+1)).trans (by unfold S; omega)
  constructor
  · change T.card = _
    have hni : e x a ∉ S := fun he => by have := (Finset.mem_filter.mp he).2; omega
    rw [← eq,Finset.card_insert_of_notMem hni, show S.card = t from old]
  · intro y hy b ht' ne'
    have hd := (s.step _ hy.1 _ (edge y b)).trans (Nat.succ_le_succ hy.2)
    refine ⟨?_,hd⟩
    rcases near hy.1 (edge y b) with he | he
    · exact he
    have hmem : e y b ∈ T := Finset.mem_filter.mpr ⟨he,hd⟩
    rw [← eq] at hmem
    have hu := (Finset.mem_filter.mp ((Finset.mem_insert.mp hmem).resolve_left ne')).2
    have hl := hb _ he k
    omega

end Wedge
open Wedge in
theorem no_wedge {C : Finset V} {d : V → ℕ} (s : Clock C d) (h : Fits C d)
    {i j : Fin 3} (hij : i ≠ j) (hi : ∀ x ∈ C, axis i x ≠ 1)
    (hj : ∀ x ∈ C, axis j x ≠ -1) : False := by
  obtain ⟨k,hik,hjk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    by_cases h : i≠0 ∧ j≠0
    · exact ⟨0,h⟩
    by_cases h' : i≠1 ∧ j≠1
    · exact ⟨1,h'⟩
    exact ⟨2,by omega⟩
  obtain ⟨f,s',le,hb⟩ := lift_all s
  have fit : Fits C f := by
    intro t
    apply le_trans _ (h t)
    apply Finset.card_le_card
    intro z hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(le z).trans (Finset.mem_filter.mp hz).2⟩
  have ray (t : ℕ) :
      ((boundary C).filter fun z => f z ≤ t).card = t ∧
      ∃ x y, Hot C f t x ∧ Hot C f t y ∧ axis i x = 0 ∧ axis j y = 0 ∧
        ht k x = (t:ℤ) ∧ ht k y = -(t:ℤ) := by
    induction t with
    | zero =>
      have h0 (l) : axis l origin = 0 := by simp [axis]
      have hh : Hot C f 0 origin := ⟨s'.mem,s'.zero.le⟩
      exact ⟨Nat.eq_zero_of_le_zero (fit 0),origin,origin,hh,hh,h0 i,h0 j,
        by rw [proj,h0]; simp,by rw [proj,h0]; simp⟩
    | succ t ih =>
      obtain ⟨hcard,x,y,hx,hy,ax,ay,h₁,h₂⟩ := ih
      have p : x.2.2 = y.2.2 := by rw [proj] at h₁ h₂; omega
      rcases (show x.2.2 = 0 ∨ x.2.2 = 1 by omega) with px | px
      · have py := p.symm.trans px
        have gx : ht k (e x i) = (t:ℤ)+1 := by
          rw [proj,edge_axis, if_neg hik, e, px]
          rw [proj,px] at h₁
          simp at *; omega
        have lx : ht k (e x j) = (t:ℤ)+1 := by
          rw [proj,edge_axis, if_neg hjk, e, px]
          rw [proj,px] at h₁
          simp at *; omega
        have ly : ht k (e y k) = -((t:ℤ)+1) := by
          rw [proj,edge_axis, if_pos rfl, e, py]
          rw [proj,py] at h₂
          simp at *; omega
        have imp : e x i ∉ C := fun he => hi _ he (by rw [edge_axis,ax,if_pos rfl,px]; simp)
        obtain ⟨card,hf⟩ := full s' fit hb (k:=k) hcard hx (by rw [gx,abs_eq_max_neg];omega) imp
        refine ⟨card,e x j,e y k,hf _ hx _ (by rw [lx,abs_eq_max_neg];omega) (ne x hij.symm),
          hf _ hy _ (by rw [ly,abs_eq_max_neg];omega) ?_,?_,?_,by omega,by omega⟩
        · intro he; rw [he] at ly; omega
        · rw [edge_axis,if_neg hij.symm,ax]; simp
        · rw [edge_axis,if_neg hjk.symm,ay]; simp
      · have py := p.symm.trans px
        have gy : ht k (e y j) = -((t:ℤ)+1) := by
          rw [proj,edge_axis, if_neg hjk, e, py]
          rw [proj,py] at h₂
          simp at *; omega
        have ly : ht k (e y i) = -((t:ℤ)+1) := by
          rw [proj,edge_axis, if_neg hik, e, py]
          rw [proj,py] at h₂
          simp at *; omega
        have lx : ht k (e x k) = (t:ℤ)+1 := by
          rw [proj,edge_axis, if_pos rfl, e, px]
          rw [proj,px] at h₁
          simp at *; omega
        have imp : e y j ∉ C := fun he => hj _ he (by rw [edge_axis,ay,if_pos rfl,py]; simp)
        obtain ⟨card,hf⟩ := full s' fit hb (k:=k) hcard hy (by rw [gy,abs_eq_max_neg];omega) imp
        refine ⟨card,e x k,e y i,hf _ hx _ (by rw [lx,abs_eq_max_neg];omega) ?_,
          hf _ hy _ (by rw [ly,abs_eq_max_neg];omega) (ne y hij),?_,?_,by omega,by omega⟩
        · intro he; rw [he] at lx; omega
        · rw [edge_axis,if_neg hik.symm,ax]; simp
        · rw [edge_axis,if_neg hij,ay]; simp
  obtain ⟨p,_,hmax⟩ := C.exists_max_image (ht k) ⟨origin,s.mem⟩
  obtain ⟨_,x,_,hx,_,_,_,htx,_⟩ := ray ((ht k p).toNat+1)
  have := hmax _ hx.1
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn

/-- The ambient hex-grid distance formula. -/
def radial (x : V) : ℕ :=
  (axis 0 x).natAbs + (axis 1 x).natAbs + (axis 2 x).natAbs

private theorem edge_axis (i : Fin 3) {x y : V} (e : y ∈ nbrs x) :
    (axis i y - axis i x).natAbs ≤ 1 := by
  obtain ⟨a,b,p⟩ := x
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    simp [nbrs] at e <;> rcases e with rfl | rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    simp [axis] <;> omega

theorem radial_step {x y : V} (e : y ∈ nbrs x) :
    radial y ≤ radial x + 1 := by
  obtain ⟨a,b,p⟩ := x
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    simp [nbrs] at e <;> rcases e with rfl | rfl | rfl <;>
    simp [radial,axis] <;> omega

variable {C : Finset V} {d : V → ℕ}

/-- The first two turns force both signs to occur on some one axis. -/
theorem crossed (s : Clock C d) (fit : Fits C d) :
    ∃ (i j k : Fin 3) (x y z : V), i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      x ∈ C ∧ y ∈ C ∧ z ∈ C ∧ x ∈ nbrs origin ∧ y ∈ nbrs origin ∧ z ∈ nbrs y ∧
      axis i x = 1 ∧ axis j y = 1 ∧ axis i z = -1 ∧ axis j z = 1 ∧ axis k z = 0 := by
  let a : V := (-1,0,1)
  let b : V := (0,-1,1)
  let c : V := (0,0,1)
  have ha : a ∈ nbrs origin := by simp [a,nbrs]
  have hb : b ∈ nbrs origin := by simp [b,nbrs]
  have hc : c ∈ nbrs origin := by simp [c,nbrs]
  let early (n : ℕ) (y : V) := y ∈ (boundary C).filter (fun w => d w ≤ n)
  have first (x : V) (e : x ∈ nbrs origin) (h : x ∉ C) :
      early 1 x ∧ early 2 x := by
    have le := s.step _ s.mem _ e
    rw [s.zero] at le
    have hx : x ∈ boundary C :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_,s.mem,e⟩,h⟩
    exact ⟨Finset.mem_filter.mpr ⟨hx,le⟩,Finset.mem_filter.mpr ⟨hx,by omega⟩⟩
  have pair {x y : V} (e : early 1 x) (e' : early 1 y) (ne : x ≠ y) : False := by
    have sub : ({x,y} : Finset V) ⊆ (boundary C).filter (fun w => d w ≤ 1) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact e
      · rw [Finset.mem_singleton.mp h]
        exact e'
    have := (Finset.card_le_card sub).trans (fit 1)
    simp [ne] at this
  have triple {x y z : V} (e : early 2 x) (e' : early 2 y) (e'' : early 2 z)
      (ne : x ≠ y) (ne' : x ≠ z) (ne'' : y ≠ z) : False := by
    have sub : ({x,y,z} : Finset V) ⊆ (boundary C).filter (fun w => d w ≤ 2) := by
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact e
      · exact e'
      · exact e''
    have := (Finset.card_le_card sub).trans (fit 2)
    simp [ne,ne',ne''] at this
  by_contra miss
  have second {x y z : V} (i j k : Fin 3) (hi : i ≠ j) (hj : j ≠ k) (hk : i ≠ k)
      (hx : x ∈ C) (hy : y ∈ C)
      (e : x ∈ nbrs origin) (ey : y ∈ nbrs origin) (e' : z ∈ nbrs x)
      (ep : axis i y = 1) (eq : axis j x = 1) (em : axis i z = -1) (ez : axis j z = 1) (ek : axis k z = 0) : early 2 z := by
    have hz : z ∉ C := fun hz =>
      miss ⟨i,j,k,y,x,z,hi,hj,hk,hy,hx,hz,ey,e,e',ep,eq,em,ez,ek⟩
    have h₁ := s.step _ s.mem _ e
    have h₂ := s.step _ hx _ e'
    rw [s.zero] at h₁
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨_,hx,e'⟩, hz⟩, by omega⟩
  have ab (ha' : a ∈ C) (hb' : b ∈ C) : early 2 (-1,1,0) :=
    second 1 0 2 (by decide) (by decide) (by decide) ha' hb' ha hb (by simp [a,nbrs]) rfl rfl rfl rfl rfl
  have ba (hb' : b ∈ C) (ha' : a ∈ C) : early 2 (1,-1,0) :=
    second 0 1 2 (by decide) (by decide) (by decide) hb' ha' hb ha (by simp [b,nbrs]) rfl rfl rfl rfl rfl
  have ac (ha' : a ∈ C) (hc' : c ∈ C) : early 2 (-1,0,0) :=
    second 2 0 1 (by decide) (by decide) (by decide) ha' hc' ha hc (by simp [a,nbrs]) rfl rfl rfl rfl rfl
  have ca (hc' : c ∈ C) (ha' : a ∈ C) : early 2 (1,0,0) :=
    second 0 2 1 (by decide) (by decide) (by decide) hc' ha' hc ha (by simp [c,nbrs]) rfl rfl rfl rfl rfl
  have bc (hb' : b ∈ C) (hc' : c ∈ C) : early 2 (0,-1,0) :=
    second 2 1 0 (by decide) (by decide) (by decide) hb' hc' hb hc (by simp [b,nbrs]) rfl rfl rfl rfl rfl
  have cb (hc' : c ∈ C) (hb' : b ∈ C) : early 2 (0,1,0) :=
    second 1 2 0 (by decide) (by decide) (by decide) hc' hb' hc hb (by simp [c,nbrs]) rfl rfl rfl rfl rfl
  by_cases h₀ : a ∈ C
  · by_cases h₁ : b ∈ C
    · by_cases h₂ : c ∈ C
      · exact triple (ab h₀ h₁) (ba h₁ h₀) (ac h₀ h₂) (by decide) (by decide) (by decide)
      · exact triple (ab h₀ h₁) (ba h₁ h₀) (first _ hc h₂).2 (by decide) (by decide) (by decide)
    · by_cases h₂ : c ∈ C
      · exact triple (ac h₀ h₂) (ca h₂ h₀) (first _ hb h₁).2 (by decide) (by decide) (by decide)
      · exact pair (first _ hb h₁).1 (first _ hc h₂).1 (by decide)
  · by_cases h₁ : b ∈ C
    · by_cases h₂ : c ∈ C
      · exact triple (bc h₁ h₂) (cb h₂ h₁) (first _ ha h₀).2 (by decide) (by decide) (by decide)
      · exact pair (first _ ha h₀).1 (first _ hc h₂).1 (by decide)
    · exact pair (first _ ha h₀).1 (first _ hb h₁).1 (by decide)

theorem axis_card
    (i : Fin 3) {x : V} (path : Tight C d x) (hx : x ∈ C) :
    (axis i x).natAbs + 1 ≤ (C.image (axis i)).card ∧
    ((1:ℤ) ∈ C.image (axis i) → (-1:ℤ) ∈ C.image (axis i) →
     (axis i x).natAbs + 1 < (C.image (axis i)).card) := by
  have fill (v : V) (p : Tight C d v) (hv : v ∈ C) (z : ℤ)
      (hz : 0 ≤ z ∧ z ≤ axis i v ∨ axis i v ≤ z ∧ z ≤ 0) :
      z ∈ C.image (axis i) := by
    induction p with
    | start =>
      have ho : axis i origin = 0 := by simp [axis]
      exact Finset.mem_image.mpr ⟨origin,hv,by omega⟩
    | @go u v _ hu e _ ih =>
      by_cases he : z = axis i v
      · exact Finset.mem_image.mpr ⟨v,hv,he.symm⟩
      · have h := edge_axis i e
        exact ih hu (by omega)
  let inside (z : ℤ) := 0 ≤ z ∧ z ≤ axis i x ∨ axis i x ≤ z ∧ z ≤ 0
  let seg := (C.image (axis i)).filter inside
  have lower : (axis i x).natAbs + 1 ≤ seg.card := by
    rw [← Finset.card_range ((axis i x).natAbs + 1)]
    by_cases hp : 0 ≤ axis i x
    · refine Finset.card_le_card_of_injOn (fun n : ℕ => (n : ℤ)) ?_ ?_
      · intro n hn
        have h := Finset.mem_range.mp hn
        have hr : inside n := by unfold inside; omega
        exact Finset.mem_filter.mpr ⟨fill x path hx n hr, hr⟩
      · intro m hm n hn he
        exact Int.ofNat_inj.mp he
    · refine Finset.card_le_card_of_injOn (fun n : ℕ => -(n : ℤ)) ?_ ?_
      · intro n hn
        have h := Finset.mem_range.mp hn
        have hr : inside (-(n:ℤ)) := by unfold inside; omega
        exact Finset.mem_filter.mpr ⟨fill x path hx _ hr, hr⟩
      · intro m hm n hn he
        exact Int.ofNat_inj.mp (neg_inj.mp he)
  have sub : seg ⊆ C.image (axis i) := Finset.filter_subset _ _
  refine ⟨lower.trans (Finset.card_le_card sub),fun hp hm => lower.trans_lt ?_⟩
  refine Finset.card_lt_card ⟨sub, fun back => ?_⟩
  have p := (Finset.mem_filter.mp (back hp)).2
  have m := (Finset.mem_filter.mp (back hm)).2
  unfold inside at p m
  omega

/-- Every burning vertex, and hence every exposed guard, is well inside the
ambient radius allowed by the guard count. -/
theorem burn_radius (s : Clock C d) (fit : Fits C d)
    {x : V} (path : Tight C d x) (hx : x ∈ C) : radial x + 4 ≤ (boundary C).card := by
  have hw := width_bound C
  have hu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by ext i; simp; omega
  rw [hu] at hw
  simp at hw
  have h₀ := axis_card 0 path hx
  have h₁ := axis_card 1 path hx
  have h₂ := axis_card 2 path hx
  obtain ⟨i,_,_,u,_,v,_,_,_,hu,_,hv,_,_,_,hp,_,hm,_,_⟩ := crossed s fit
  have he := (axis_card i path hx).2 (Finset.mem_image.mpr ⟨u,hu,hp⟩)
    (Finset.mem_image.mpr ⟨v,hv,hm⟩)
  unfold radial
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> omega

theorem guard_radius
    (s : Best C d) {y : V} (hy : y ∈ boundary C) : radial y + 3 ≤ (boundary C).card := by
  cases s.attained y hy with
  | start => exact False.elim ((Finset.mem_sdiff.mp hy).2 s.mem)
  | go path hx e _ =>
    have h := burn_radius s.toClock s.budget path hx
    have h' := radial_step e
    omega

theorem late_guard (h : Clock C d) (fit : Fits C d) :
    ∃ y ∈ boundary C, (boundary C).card ≤ d y := by
  have hpos : 0 < (boundary C).card := by
    have hw := width_bound C
    have hu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by ext i; simp; omega
    rw [hu] at hw
    simp at hw
    have hp := Finset.card_pos.mpr (show (C.image (axis 0)).Nonempty from
      ⟨_, Finset.mem_image_of_mem _ h.mem⟩)
    omega
  by_contra! bad
  have hs : boundary C ⊆ (boundary C).filter (fun y => d y ≤ (boundary C).card - 1) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨hy, Nat.le_sub_one_of_lt (bad y hy)⟩
  have := (Finset.card_le_card hs).trans (fit _)
  omega

theorem radial_parity (x : V) : radial x % 2 = x.2.2.val := by
  simp [radial,axis]
  omega

theorem tight_parity (h : Clock C d) {x : V} (path : Tight C d x) :
    d x % 2 = x.2.2.val := by
  induction path with
  | start => rw [h.zero]; rfl
  | @go u v _ _ e hd ih =>
    obtain ⟨a,b,p⟩ := u
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
      simp [nbrs] at e <;> rcases e with rfl | rfl | rfl <;>
      rw [hd] <;> simp at ih ⊢ <;> omega

/-- A minimal containment requires a detour costing at least four turns. -/
theorem Best.detour (s : Best C d) :
    ∃ y ∈ boundary C, radial y + 4 ≤ d y := by
  obtain ⟨y,hy,hd⟩ := late_guard s.toClock s.budget
  have h := (guard_radius s hy).trans hd
  have h₁ := radial_parity y
  have h₂ := tight_parity s.toClock (s.attained _ hy)
  exact ⟨y,hy,by omega⟩

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open TwoFan
private theorem color_axis (i j : Fin 3) :
    axis j (e origin i) = if i = j then 1 else 0 := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> simp [axis,e]

private theorem second_axis (i j k : Fin 3) :
    axis k (e (e origin i) j) =
      (if i = k then 1 else 0) - (if j = k then 1 else 0) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> simp [axis,e]

def Crosses (C : Finset V) (i : Fin 3) : Prop :=
  (1:ℤ) ∈ C.image (axis i) ∧ (-1:ℤ) ∈ C.image (axis i)

theorem crossing_pair {C : Finset V} {d : V → ℕ} (s : Clock C d) (hf : Fits C d)
    (w : ∀ i j : Fin 3, i ≠ j → (∀ x ∈ C, axis i x ≠ 1) → (∀ x ∈ C, axis j x ≠ -1) → False)
    (i j : Fin 3) (ne : i ≠ j) : Crosses C i ∨ Crosses C j := by
  have pp : (1:ℤ) ∈ C.image (axis i) ∨ (1:ℤ) ∈ C.image (axis j) := by
    by_contra! bad
    have each (k : Fin 3) (hn : (1:ℤ) ∉ C.image (axis k)) :
        e origin k ∈ (boundary C).filter fun x => d x ≤ 1 := by
      have no : e origin k ∉ C := fun m =>
        hn (Finset.mem_image.mpr ⟨_,m,by simp [color_axis]⟩)
      exact Finset.mem_filter.mpr ⟨(TwoSite.near s.mem (edge _ _)).resolve_left no,
        by simpa [s.zero] using s.step origin s.mem _ (edge origin k)⟩
    have sub : ({e origin i,e origin j} : Finset V) ⊆
        (boundary C).filter fun x => d x ≤ 1 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact each _ bad.1
      rw [Finset.mem_singleton.mp h]
      exact each _ bad.2
    have z := (Finset.card_le_card sub).trans (hf 1)
    rw [Finset.card_pair (TwoFan.ne _ ne)] at z
    omega
  have mm : (-1:ℤ) ∈ C.image (axis i) ∨ (-1:ℤ) ∈ C.image (axis j) := by
    by_contra! bad
    let r (k : Fin 3) := if k = i then j else i
    have nr (k : Fin 3) : k ≠ r k := by unfold r; split <;> omega
    let g (k : Fin 3) := if e origin k ∈ C then e (e origin k) (r k) else e origin k
    have moves (k : Fin 3) : g k ∈ (boundary C).filter fun x => d x ≤ 2 := by
      have low := s.step origin s.mem _ (edge origin k)
      rw [s.zero] at low
      dsimp only [g]
      split
      next m =>
        have miss : (-1:ℤ) ∉ C.image (axis (r k)) := by
          unfold r
          split
          · exact bad.2
          · exact bad.1
        have no : e (e origin k) (r k) ∉ C :=
          fun h => miss (Finset.mem_image.mpr ⟨_,h,by simp [second_axis,nr]⟩)
        exact Finset.mem_filter.mpr ⟨(TwoSite.near m (edge _ _)).resolve_left no,
          (s.step _ m _ (edge _ _)).trans (Nat.succ_le_succ low)⟩
      next m =>
        exact Finset.mem_filter.mpr ⟨(TwoSite.near s.mem (edge _ _)).resolve_left m,by omega⟩
    have one : Function.Injective g := by
      intro a b he
      by_contra neq
      have e₁ : axis a (g a) = 1 := by
        unfold g
        split <;> simp [color_axis,second_axis,(nr a).symm]
      rw [he] at e₁
      unfold g at e₁
      split at e₁ <;> simp [color_axis,second_axis,Ne.symm neq] at e₁
      split at e₁ <;> omega
    have sub : Finset.univ.image g ⊆ (boundary C).filter fun x => d x ≤ 2 := by
      intro x hx
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
      exact moves k
    have z := (Finset.card_le_card sub).trans (hf 2)
    rw [Finset.card_image_of_injective _ one,Finset.card_univ,Fintype.card_fin] at z
    omega
  have pm (a b : Fin 3) (ab : a ≠ b) :
      (1:ℤ) ∈ C.image (axis a) ∨ (-1:ℤ) ∈ C.image (axis b) := by
    by_contra! h
    exact w a b ab (fun x m he => h.1 (Finset.mem_image.mpr ⟨x,m,he⟩))
      (fun x m he => h.2 (Finset.mem_image.mpr ⟨x,m,he⟩))
  have h := pm i j ne
  have h' := pm j i ne.symm
  unfold Crosses
  tauto

theorem stronger_radius {C : Finset V} {d : V → ℕ} (s : Best C d)
    (w : ∀ i j : Fin 3, i ≠ j → (∀ x ∈ C, axis i x ≠ 1) → (∀ x ∈ C, axis j x ≠ -1) → False)
    {y : V} (hy : y ∈ boundary C) : radial y + 4 ≤ (boundary C).card := by
  cases s.attained y hy with
  | start => exact False.elim ((Finset.mem_sdiff.mp hy).2 s.mem)
  | @go x _ path hx e _ =>
    have hw := width_bound C
    have hu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by ext i; simp; omega
    rw [hu] at hw
    simp at hw
    have extra (i j : Fin 3) (ne : i ≠ j) :
        (axis i x).natAbs + 1 < (C.image (axis i)).card ∨
        (axis j x).natAbs + 1 < (C.image (axis j)).card := by
      rcases crossing_pair s.toClock s.budget w i j ne with hi|hj
      · exact Or.inl ((axis_card i path hx).2 hi.1 hi.2)
      · exact Or.inr ((axis_card j path hx).2 hj.1 hj.2)
    have h₀ := (axis_card 0 path hx).1
    have h₁ := (axis_card 1 path hx).1
    have h₂ := (axis_card 2 path hx).1
    have h₃ := extra 0 1 (by decide)
    have h₄ := extra 0 2 (by decide)
    have h₅ := extra 1 2 (by decide)
    have hs := radial_step e
    unfold radial at hs ⊢
    omega
end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn

/-- Contact edges, with the guard first. -/
def contacts (C : Finset V) : Finset (V × V) :=
  (boundary C ×ˢ C).filter fun p => p.1 ∈ nbrs p.2

namespace Segments

variable {C : Finset V} {d : V → ℕ}

private theorem next_reverse (i : Fin 3) (x : V) : x ∈ nbrs (nextSite i x) := by
  obtain ⟨a,b,p⟩ := x
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    simp [nextSite,nbrs]

private theorem next_unique {i : Fin 3} {x y : V} (he : nextSite i x = nextSite i y) :
    x = y := by
  obtain ⟨a,b,p⟩ := x
  obtain ⟨c,d,q⟩ := y
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    simp [nextSite] at he ⊢ <;> omega

private theorem dir_unique {i j : Fin 3} {x : V} (he : nextSite i x = nextSite j x) :
    i = j := by
  obtain ⟨a,b,p⟩ := x
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
    simp [nextSite] at he ⊢ <;> omega

private theorem along_step (i : Fin 3) {x y : V} (e : y ∈ nbrs x) :
    (along i y - along i x).natAbs ≤ 1 := by
  obtain ⟨a,b,p⟩ := x
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    simp [nbrs] at e <;> rcases e with rfl | rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    simp [along] <;> omega

private theorem along_equal {x y : V} (e : y ∈ nbrs x) :
    ∃ i : Fin 3, along i y = along i x := by
  suffices along 0 y = along 0 x ∨ along 1 y = along 1 x ∨ along 2 y = along 2 x by
    rcases this with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨a,b,p⟩ := x
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    simp [nbrs] at e <;> rcases e with rfl | rfl | rfl <;>
    simp [along] <;> omega

/-- Walking along a line through the burn. -/
private inductive Line (C : Finset V) (i : Fin 3) (x : V) : V → Prop where
  | refl : x ∈ C → Line C i x x
  | more {y} : Line C i x y → nextSite i y ∈ C → Line C i x (nextSite i y)

private theorem line_mem {i : Fin 3} {x y : V} (h : Line C i x y) : x ∈ C ∧ y ∈ C := by
  induction h with
  | refl hx => exact ⟨hx,hx⟩
  | more _ hy ih => exact ⟨ih.1,hy⟩

private theorem line_bound (s : Clock C d) {i : Fin 3} {x y : V} (h : Line C i x y) :
    d y + (along i x : ℤ) ≤ d x + (along i y : ℤ) ∧
    d x + (along i x : ℤ) ≤ d y + (along i y : ℤ) := by
  induction h with
  | refl _ => exact ⟨le_rfl,le_rfl⟩
  | @more y h hn ih =>
    obtain ⟨e,_,he⟩ := nextSite_spec i y
    have hu := s.step _ (line_mem h).2 _ e
    have hl := s.step _ hn _ (next_reverse i y)
    omega

private theorem line_last {i : Fin 3} {x w : V} (h : Line C i x w) :
    x = w ∨ ∃ y, Line C i x y ∧ nextSite i y = w := by
  cases h with
  | refl _ => exact Or.inl rfl
  | more e _ => exact Or.inr ⟨_,e,rfl⟩

/-- Two sites assigned to the same segment endpoint obey a stronger clock
bound along that line, even if there are holes elsewhere in the burn. -/
private theorem common_end (s : Clock C d) {i : Fin 3} {x y w : V}
    (h : Line C i x w) (h' : Line C i y w) :
    d y ≤ d x + (along i y - along i x).natAbs := by
  induction h generalizing y with
  | refl hx =>
    have := line_bound s h'
    omega
  | @more w h hn ih =>
    rcases line_last h' with rfl | ⟨v,hv,e⟩
    · have := line_bound s (Line.more h hn)
      omega
    · have he := next_unique e
      subst v
      exact ih hv

private def ends (C : Finset V) : Finset (Fin 3 × V) :=
  (Finset.univ ×ˢ C).filter (fun p => nextSite p.1 p.2 ∉ C)

private theorem find_end {x : V} (hx : x ∈ C) (i : Fin 3) :
    ∃ w : V, (i,w) ∈ ends C ∧ Line C i x w := by
  classical
  let S := C.filter (Line C i x)
  have hs : S.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,Line.refl hx⟩⟩
  obtain ⟨w,hw,hmax⟩ := S.exists_max_image (along i) hs
  obtain ⟨hc,hl⟩ := Finset.mem_filter.mp hw
  refine ⟨w,Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,hc⟩,?_⟩,hl⟩
  change nextSite i w ∉ C
  intro hn
  have h := hmax _ (Finset.mem_filter.mpr ⟨hn,Line.more hl hn⟩)
  have he := (nextSite_spec i w).2.2
  omega

private theorem end_contacts (C : Finset V) :
    (ends C).card ≤ (contacts C).card := by
  refine Finset.card_le_card_of_injOn (fun p => (nextSite p.1 p.2,p.2)) ?_ ?_
  · rintro ⟨i,x⟩ hx
    obtain ⟨h,hn⟩ := Finset.mem_filter.mp hx
    have hc := (Finset.mem_product.mp h).2
    have e := (nextSite_spec i x).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hc,e⟩,hn⟩,hc⟩,e⟩
  · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy he
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨he,rfl⟩
    exact congrArg (fun k => (k,x)) (dir_unique he)

private theorem line_axis {i : Fin 3} {x y : V} (h : Line C i x y) :
    axis i y = axis i x := by
  induction h with
  | refl _ => rfl
  | more _ _ ih => exact (nextSite_spec i _).2.1.trans ih

/-- Three signed heights. Clock slack against either sign can only grow
along a tight path. -/
private def H (i : Fin 3) (x : V) : ℤ := 2 * axis i x - x.2.2.val

private def Before (d : V → ℕ) (x y : V) : Prop :=
  ∀ i, (d x : ℤ) + H i y - H i x ≤ d y ∧ (d x : ℤ) - H i y + H i x ≤ d y

private theorem before_refl (d : V → ℕ) (x : V) : Before d x x := by intro i; omega

private theorem before_trans {x y z : V} (a : Before d x y) (b : Before d y z) :
    Before d x z := by
  intro i
  have := a i
  have := b i
  omega

private theorem before_step {x y : V} (e : y ∈ nbrs x) (hd : d y = d x + 1) :
    Before d x y := by
  intro i
  suffices (H i y - H i x).natAbs ≤ 1 by omega
  obtain ⟨a,b,p⟩ := x
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    simp [nbrs] at e <;> rcases e with rfl | rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    simp [H,axis] <;> omega

private def Chain (d : V → ℕ) (T : Set V) :=
  (∀ x ∈ T, Before d origin x) ∧
  (∀ x ∈ T, ∀ y ∈ T, Before d x y ∨ Before d y x)

private theorem coords {i j k : Fin 3} (hi : i ≠ j) (hj : j ≠ k) (hk : i ≠ k) :
    (∀ x, H j x + H k x = -2 * axis i x) ∧
    ((∀ x, along i x = axis j x - axis k x) ∨
     (∀ x, along i x = axis k x - axis j x)) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    simp [H,axis,along] at hi hj hk ⊢ <;>
    (first | (constructor; intro x; omega; left; intro x; omega)
           | (constructor; intro x; omega; right; intro x; omega))

private theorem on_positive (s : Clock C d) {i j k : Fin 3}
    (hi : i ≠ j) (hj : j ≠ k) (hk : i ≠ k)
    {x u w : V} (e : x ∈ nbrs origin) (h : axis i x = 1)
    (a : Line C i x w) (b : Line C i u w) :
    axis i u = 1 ∧ ((d u : ℤ) ≤ -H j u ∨ (d u : ℤ) ≤ -H k u) := by
  have h₁ := ((line_axis b).symm.trans (line_axis a)).trans h
  have h₂ := common_end s a b
  have h₃ := s.step _ s.mem _ e
  rw [s.zero] at h₃
  have h₄ : along i x = 0 := by
    simp [nbrs] at e
    rcases e with rfl | rfl | rfl <;>
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp [axis,along] at h ⊢
  rw [h₄] at h₂
  obtain ⟨f,r⟩ := coords hi hj hk
  have h₅ := f u
  unfold H at h₅ ⊢
  rcases r with r | r <;> rw [r] at h₂ <;> omega

private theorem on_negative (s : Clock C d) {i j k : Fin 3}
    (hi : i ≠ j) (hj : j ≠ k) (hk : i ≠ k)
    {z v w : V} (hd : d z ≤ 2) (h : axis i z = -1)
    (h' : axis j z = 1) (h'' : axis k z = 0)
    (a : Line C i z w) (b : Line C i v w) :
    axis i v = -1 ∧ ((d v : ℤ) ≤ H j v ∨ (d v : ℤ) ≤ H k v + 2) := by
  have h₁ := ((line_axis b).symm.trans (line_axis a)).trans h
  have h₂ := common_end s a b
  obtain ⟨f,r⟩ := coords hi hj hk
  have h₅ := f v
  unfold H at h₅ ⊢
  rcases r with r | r <;> rw [r,r] at h₂ <;> omega

/-- No ordered set of tight visits can hit all three early segments. The
two positive levels are reached at no slack in one of the opposite heights.
Going from the positive levels to the negative one would require slack
at least four in the remaining height, but its line allows at most two. -/
private theorem incompatible {i j k : Fin 3} (hi : i ≠ j) (hj : j ≠ k) (hk : i ≠ k)
    {T : Set V} (chain : Chain d T) {p q r : V}
    (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T)
    (a : axis i p = 1 ∧ ((d p : ℤ) ≤ -H j p ∨ (d p : ℤ) ≤ -H k p))
    (b : axis j q = 1 ∧ ((d q : ℤ) ≤ -H i q ∨ (d q : ℤ) ≤ -H k q))
    (c : axis i r = -1 ∧ ((d r : ℤ) ≤ H j r ∨ (d r : ℤ) ≤ H k r + 2)) :
    False := by
  have low {u : V} (hu : u ∈ T) (l : Fin 3) :
      H l u ≤ d u ∧ -H l u ≤ (d u : ℤ) := by
    have h := chain.1 u hu l
    have e : H l origin = 0 := by simp [H,axis]
    omega
  have ep : H j p + H k p = -2 := by rw [(coords hi hj hk).1,a.1]; decide
  have eq : H i q + H k q = -2 := by rw [(coords hi.symm hk hj).1,b.1]; decide
  have er : H j r + H k r = 2 := by rw [(coords hi hj hk).1,c.1]; decide
  have pi : 2 ≤ (d p : ℤ) + H i p := by
    have l := low hp i
    have e : 1 ≤ H i p := by unfold H; rw [a.1]; omega
    omega
  have qj : 2 ≤ (d q : ℤ) + H j q := by
    have l := low hq j
    have e : 1 ≤ H j q := by unfold H; rw [b.1]; omega
    omega
  have rj := low hr j
  have rk := low hr k
  have pr : Before d p r := by
    rcases chain.2 _ hp _ hr with f | f
    · exact f
    · have l := f j
      have m := f k
      omega
  have qr : Before d q r := by
    rcases chain.2 _ hq _ hr with f | f
    · exact f
    · have l := (before_trans pr f) i
      have m := f k
      omega
  have p₀ := low hp k
  have pj := pr j
  have pk := pr k
  have qk := qr k
  rcases chain.2 _ hp _ hq with f | f
  · have l := f i
    omega
  · have l := f j
    omega

/-- The three segments through the origin and one new segment per tight
step are distinct. The witnesses of their visits form an ordered set. -/
private theorem marked (s : Clock C d) {x : V} (path : Tight C d x) (hx : x ∈ C) :
    ∃ (T : Set V), Chain d T ∧ (∀ u ∈ T, Before d u x) ∧
      ∃ M ⊆ ends C, d x + 3 ≤ M.card ∧
        ∀ p ∈ M, ∃ u ∈ T, Line C p.1 u p.2 ∧
          d u + (along p.1 x - along p.1 u).natAbs ≤ d x := by
  induction path with
  | start =>
    choose w hw hl using find_end hx
    let g := fun i : Fin 3 => (i, w i)
    refine ⟨{origin},?_,?_,Finset.univ.image g, ?_, ?_, ?_⟩
    · simp [Chain,before_refl]
    · simp [before_refl]
    · intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact hw i
    · have inj : Function.Injective g := fun i j eq => congrArg Prod.fst eq
      rw [Finset.card_image_of_injective _ inj, s.zero]
      simp
    · intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨origin,by simp,hl i,by simp⟩
  | @go u v path hu e hd ih =>
    obtain ⟨T,chain,old,M,hM,hk,hprev⟩ := ih hu
    obtain ⟨i,hi⟩ := along_equal e
    obtain ⟨w,hw,hl⟩ := find_end hx i
    have fresh : (i,w) ∉ M := by
      intro he
      obtain ⟨a,_,ha,hle⟩ := hprev _ he
      change d a + (along i u - along i a).natAbs ≤ d u at hle
      have h := common_end (i := i) s ha hl
      rw [hi] at h
      omega
    have next (a : V) (ha : a ∈ T) : Before d a v := before_trans (old a ha) (before_step e hd)
    refine ⟨insert v T,?_,?_,insert (i,w) M,Finset.insert_subset hw hM,?_,?_⟩
    · constructor
      · intro a ha
        rcases ha with rfl | ha
        · obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
          obtain ⟨b,hb,_⟩ := hprev _ hp
          exact before_trans (chain.1 b hb) (next b hb)
        · exact chain.1 _ ha
      · intro a ha b hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact Or.inl (before_refl _ _)
        · exact Or.inr (next _ hb)
        · exact Or.inl (next _ ha)
        · exact chain.2 _ ha _ hb
    · intro a ha
      rcases ha with rfl | ha
      · exact before_refl _ _
      · exact next _ ha
    · rw [Finset.card_insert_of_notMem fresh]
      omega
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | h
      · exact ⟨v,Set.mem_insert _ _,hl,by simp⟩
      · obtain ⟨a,hT,ha,hle⟩ := hprev p h
        have := along_step p.1 e
        exact ⟨a,Set.mem_insert_of_mem _ hT,ha,by omega⟩

/-- Counts contacts of an arbitrary finite burn, including burns with holes. -/
theorem contact_bound (s : Clock C d) {x : V} (path : Tight C d x) (hx : x ∈ C) :
    d x + 3 ≤ (contacts C).card := by
  obtain ⟨_,_,_,M,hM,hk,_⟩ := marked s path hx
  exact hk.trans ((Finset.card_le_card hM).trans (end_contacts C))

/-- The first two turns force a segment absent from every tight path.
This adds one contact to the purely geometric bound. -/
theorem strict_contact_bound (s : Clock C d) (fit : Fits C d)
    {x : V} (path : Tight C d x) (hx : x ∈ C) :
    d x + 4 ≤ (contacts C).card := by
  obtain ⟨T,chain,_,M,hM,hk,hprev⟩ := marked s path hx
  have strict : M ⊂ ends C := by
    refine ⟨hM, fun all => ?_⟩
    obtain ⟨i,j,k,a,b,c,hi,hj,hl,ha,hb,hc,ea,eb,ec,pa,pb,pc,qc,rc⟩ := crossed s fit
    obtain ⟨u,hu,la⟩ := find_end ha i
    obtain ⟨v,hv,lb⟩ := find_end hb j
    obtain ⟨w,hw,lc⟩ := find_end hc i
    obtain ⟨p,hp,lp,_⟩ := hprev _ (all hu)
    obtain ⟨q,hq,lq,_⟩ := hprev _ (all hv)
    obtain ⟨r,hr,lr,_⟩ := hprev _ (all hw)
    have hdc : d c ≤ 2 := by
      have h₁ := s.step _ s.mem _ eb
      have h₂ := s.step _ hb _ ec
      rw [s.zero] at h₁
      omega
    exact incompatible hi hj hl chain hp hq hr
      (on_positive s hi hj hl ea pa la lp)
      (on_positive s hi.symm hl hj eb pb lb lq)
      (on_negative s hi hj hl hdc pc qc rc lc lr)
  exact (Nat.succ_le_of_lt (hk.trans_lt (Finset.card_lt_card strict))).trans (end_contacts C)

end Segments

/-- Even in the normal form with one early contact per guard, at least
three additional contact edges must occur at later times. -/
theorem Best.extra_contacts {C : Finset V} {d : V → ℕ} (s : Best C d) :
    (boundary C).card + 3 ≤ (contacts C).card := by
  obtain ⟨y,hy,hd⟩ := late_guard s.toClock s.budget
  cases s.attained y hy with
  | start => exact False.elim ((Finset.mem_sdiff.mp hy).2 s.mem)
  | go path hx _ e =>
    have h := Segments.strict_contact_bound s.toClock s.budget path hx
    omega

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn

private theorem patch_symm {x y : V} (h : y ∈ nbrs x) : x ∈ nbrs y := by
  obtain ⟨a,b,i⟩ := x
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [nbrs] at h <;>
    rcases h with rfl | rfl | rfl <;> simp [nbrs]

/-- Remove two simultaneous dates from the calendar, preserving all dates
through the following turn. -/
private def bend (n k : ℕ) := min k (max (n+1) (k-2))

private theorem patch_fits {C D : Finset V} {d f : V → ℕ} (w : Fits C d)
    {g h : V} (hg : g ∈ boundary C) (hh : h ∈ boundary C)
    (hne : g ≠ h) (he : d g = d h)
    (hs : boundary D ⊆ ((boundary C).erase g).erase h)
    (hf : ∀ x ∈ boundary D, f x = bend (d g) (d x)) : Fits D f := by
  intro t
  by_cases hearly : t < d g
  · refine (Finset.card_le_card ?_).trans (w t)
    intro x hx
    obtain ⟨hx,hl⟩ := Finset.mem_filter.mp hx
    have hm := (Finset.mem_erase.mp (Finset.mem_erase.mp (hs hx)).2).2
    rw [hf x hx] at hl
    unfold bend at hl
    exact Finset.mem_filter.mpr ⟨hm, by omega⟩
  · let M := (boundary C).filter fun x => d x ≤ t+2
    have mg : g ∈ M := Finset.mem_filter.mpr ⟨hg,by omega⟩
    have mh : h ∈ M.erase g := Finset.mem_erase.mpr
      ⟨hne.symm, Finset.mem_filter.mpr ⟨hh,by omega⟩⟩
    have sub : (boundary D).filter (fun x => f x ≤ t) ⊆ (M.erase g).erase h := by
      intro x hx
      obtain ⟨hx,hl⟩ := Finset.mem_filter.mp hx
      obtain ⟨nh,hm⟩ := Finset.mem_erase.mp (hs hx)
      obtain ⟨ng,hc⟩ := Finset.mem_erase.mp hm
      rw [hf x hx] at hl
      unfold bend at hl
      exact Finset.mem_erase.mpr ⟨nh,Finset.mem_erase.mpr
        ⟨ng,Finset.mem_filter.mpr ⟨hc,by omega⟩⟩⟩
    apply (Finset.card_le_card sub).trans
    rw [Finset.card_erase_of_mem mh, Finset.card_erase_of_mem mg]
    have hm : M.card ≤ t+2 := w _
    omega

/-- A replacement for a small region may use two turns of slack if it
absorbs two guards with equal deadlines and exposes no new sites. -/
private theorem patch_false {C : Finset V} {d : V → ℕ} (s : Best C d)
    {g h : V} (hg : g ∈ boundary C) (hh : h ∈ boundary C)
    (hne : g ≠ h) (he : d g = d h)
    (A : Finset V) (L : V → ℕ) (ho : origin ∉ A) (mg : g ∈ A) (mh : h ∈ A)
    (hi : ∀ x ∈ A, ∀ y ∈ nbrs x, y ∈ A → L y ≤ L x + 1)
    (ho' : ∀ x ∈ A, ∀ y ∈ nbrs x, y ∉ A →
      y ∈ C ∪ boundary C ∧ (y ∈ C → L x ≤ bend (d g) (d y) + 1) ∧ bend (d g) (d y) ≤ L x + 1) :
    False := by
  let D := C ∪ A
  let f := fun x => if x ∈ A then L x else bend (d g) (d x)
  have hw : Clock D f := by
    refine ⟨Finset.mem_union_left _ s.mem, by simp [f,ho,s.zero,bend], ?_⟩
    intro x hx y hy
    by_cases hm : x ∈ A
    · by_cases hm' : y ∈ A
      · simpa only [f,if_pos hm,if_pos hm'] using hi x hm y hy hm'
      · simpa only [f,if_pos hm,if_neg hm'] using (ho' x hm y hy hm').2.2
    · by_cases hm' : y ∈ A
      · simpa only [f,if_neg hm,if_pos hm'] using (ho' y hm' x (patch_symm hy) hm).2.1
          ((Finset.mem_union.mp hx).resolve_right hm)
      · have ht := s.step x ((Finset.mem_union.mp hx).resolve_right hm) y hy
        simp only [f,if_neg hm,if_neg hm',bend]
        omega
  have hs : boundary D ⊆ ((boundary C).erase g).erase h := by
    intro y hy
    obtain ⟨hn,nn⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x,hx,hyx⟩ := Finset.mem_biUnion.mp hn
    have nc : y ∉ C := fun hc => nn (Finset.mem_union_left _ hc)
    have na : y ∉ A := fun ha => nn (Finset.mem_union_right _ ha)
    refine Finset.mem_erase.mpr ⟨fun e => na (e.symm ▸ mh), Finset.mem_erase.mpr
      ⟨fun e => na (e.symm ▸ mg), ?_⟩⟩
    rcases Finset.mem_union.mp hx with hc | ha
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hc,hyx⟩,nc⟩
    · exact (Finset.mem_union.mp (ho' x ha y hyx na).1).resolve_left nc
  have hf : Fits D f := by
    apply patch_fits s.budget hg hh hne he hs
    intro x hx
    have na : x ∉ A := fun ha => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ ha)
    exact if_neg na
  exact (s.first D f hw hf).not_gt (((Finset.card_le_card hs).trans
    (Finset.card_le_card (Finset.erase_subset _ _))).trans_lt (Finset.card_erase_lt_of_mem hg))

/-- A pair of simultaneous guards cannot have both flanks accessible on time.
The middle site and its third neighbor may lie outside the old burn and its boundary. -/
theorem Best.no_bridge {C : Finset V} {d : V → ℕ} (s : Best C d)
    {g h m z : V} (hg : g ∈ boundary C) (hh : h ∈ boundary C)
    (hne : g ≠ h) (he : d g = d h)
    (hm : nbrs m = {g,h,z}) (nm : m ≠ origin) (nz : z ≠ origin)
    (zm : z ≠ m) (zg : z ≠ g) (zh : z ≠ h) (mg : m ≠ g) (mh : m ≠ h)
    (ng : z ∉ nbrs g) (nh : z ∉ nbrs h)
    (outer : ∀ y ∈ nbrs g ∪ nbrs h, y ∉ ({g,h,m,z} : Finset V) →
      y ∈ C ∪ boundary C ∧ d g ≤ d y + 1 ∧ d y ≤ d g + 3)
    (inner : ∀ y ∈ nbrs z, y ∉ ({g,h,m,z} : Finset V) →
      y ∈ C ∪ boundary C ∧ (y ∈ C → d g + 1 ≤ d y) ∧ d y ≤ d g + 5) : False := by
  let A : Finset V := {g,h,m,z}
  let L := fun w : V => if w = z then d g + 2 else if w = m then d g + 1 else d g
  have go : origin ≠ g := fun e => (Finset.mem_sdiff.mp hg).2 (e ▸ s.mem)
  have ho : origin ≠ h := fun e => (Finset.mem_sdiff.mp hh).2 (e ▸ s.mem)
  have lo (w : V) : d g ≤ L w := by unfold L; split_ifs <;> omega
  apply patch_false s hg hh hne he A L
    (by simp [A,go,ho,nm.symm,nz.symm]) (by simp [A]) (by simp [A])
  · intro x hx y hy _
    by_cases hyz : y = z
    · subst y
      have xx : x ≠ g := by rintro rfl; exact ng hy
      have xy : x ≠ h := by rintro rfl; exact nh hy
      have hx' : x = m ∨ x = z := by simpa [A,xx,xy] using hx
      rcases hx' with e | e <;> subst x <;> simp [L,zm.symm]
    · have := lo x
      have hly : L y ≤ d g + 1 := by simp [L,hyz]; split <;> omega
      omega
  · intro x hx y hy hy'
    have sides (hx' : x = g ∨ x = h) : y ∈ nbrs g ∪ nbrs h := by
      rcases hx' with rfl | rfl
      · exact Finset.mem_union_left _ hy
      · exact Finset.mem_union_right _ hy
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | e | e | e
    · obtain ⟨a,b,c⟩ := outer y (sides (.inl e)) hy'
      subst x
      refine ⟨a,?_⟩
      simp only [L,if_neg zg.symm,if_neg mg.symm,bend]; constructor
      · intro _; omega
      · omega
    · obtain ⟨a,b,c⟩ := outer y (sides (.inr e)) hy'
      subst x
      refine ⟨a,?_⟩
      simp only [L,if_neg zh.symm,if_neg mh.symm,bend]; constructor
      · intro _; omega
      · omega
    · subst x
      rw [hm] at hy
      exact False.elim (hy' (by simp [A] at *; tauto))
    · subst x
      obtain ⟨a,b,c⟩ := inner y hy hy'
      refine ⟨a,?_⟩
      simp only [L,if_true,bend]; constructor
      · intro hC
        have := b hC
        omega
      · omega

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn

private theorem flank_symm {x y : V} (h : y ∈ nbrs x) : x ∈ nbrs y := by
  obtain ⟨a,b,i⟩ := x
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [nbrs] at h <;>
    rcases h with rfl | rfl | rfl <;> simp [nbrs]

private theorem opposite_color {x y : V} (h : y ∈ nbrs x) :
    x.2.2.val + y.2.2.val = 1 := by
  obtain ⟨a,b,i⟩ := x
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [nbrs] at h <;>
    rcases h with rfl | rfl | rfl <;> simp

private def parityTime (d : V → ℕ) (x : V) :=
  if d x % 2 = x.2.2.val then d x else d x + 1

private theorem parityTime_color (d : V → ℕ) (x : V) : parityTime d x % 2 = x.2.2.val := by
  unfold parityTime
  split <;> omega

/-- Round times up to the correct parity at each vertex. Best guard deadlines
do not change, even when some labels inside the burn have slack. -/
private theorem flank_parity {C : Finset V} {d : V → ℕ} (s : Best C d) :
    Best C (parityTime d) ∧ ∀ g ∈ boundary C, parityTime d g = d g := by
  have w : Clock C (parityTime d) := by
    refine ⟨s.mem, by simp [parityTime, s.zero, origin], ?_⟩
    intro x hx y hy
    have h := s.step _ hx _ hy
    have hc := opposite_color hy
    unfold parityTime
    split_ifs <;> omega
  have ge (x : V) : d x ≤ parityTime d x := by unfold parityTime; split <;> omega
  have eq := s.rigid w ge
  have dc (t : ℕ) : dueCount C (parityTime d) t = dueCount C d t := by
    unfold dueCount
    congr 1
    ext x
    by_cases hx : x ∈ boundary C
    · simp [hx, eq x hx]
    · simp [hx]
  refine ⟨⟨w,fun t => (dc t).trans_le (s.budget t),s.first,?_⟩,eq⟩
  intro D e hd hf he
  have h := s.second D e hd hf he
  simpa only [penalty,dc] using h

/-- A clear flank on one side of an aligned pair. The path from the early
contact p to the other contact L has four edges around a hexagon. The next
two edges lead from L via w to an exit X of the central block. -/
def ClearFlank (C : Finset V) (d : V → ℕ) (g m X : V) : Prop :=
  ∃ p L a b c w : V, nbrs g = {m,p,L} ∧ p ≠ L ∧ d p + 1 = d g ∧
    p ∈ C ∧ a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ L ∈ C ∧ w ∈ C ∧
    a ∈ nbrs p ∧ b ∈ nbrs a ∧ c ∈ nbrs b ∧ L ∈ nbrs c ∧ w ∈ nbrs L ∧ X ∈ nbrs w

private theorem flank_bounds {C : Finset V} {d : V → ℕ} {g m X : V}
    (hg : g ∈ boundary C) (e : Best C (parityTime d))
    (eg : parityTime d g = d g) (f : ClearFlank C d g m X) :
    (∀ y ∈ nbrs g, y ≠ m → y ∈ C ∪ boundary C ∧
      parityTime d g ≤ parityTime d y + 1 ∧ parityTime d y ≤ parityTime d g + 3) ∧
    X ∈ C ∪ boundary C ∧ (X ∈ C → parityTime d g + 1 ≤ parityTime d X) ∧
      parityTime d X ≤ parityTime d g + 5 := by
  obtain ⟨p,L,a,b,c,w,hn,ne,hp,cp,ca,cb,cc,cl,cw,ea,eb,ec,el,ew,ex⟩ := f
  have pg : p ∈ nbrs g := by simp [hn]
  have lg : L ∈ nbrs g := by simp [hn]
  have pe : parityTime d p + 1 = parityTime d g := by
    have ce := parityTime_color d g
    have co := opposite_color pg
    rw [eg] at ce ⊢
    unfold parityTime
    split <;> omega
  have h₁ := e.step _ cp _ ea
  have h₂ := e.step _ ca _ eb
  have h₃ := e.step _ cb _ ec
  have h₄ := e.step _ cc _ el
  have h₅ := e.step _ cl _ ew
  have h₆ := e.step _ cw _ ex
  have low : parityTime d g + 1 < parityTime d L := by
    apply lt_of_not_ge
    intro hbad
    exact ne (e.one_contact _ hg _ (Finset.mem_union_left _ cp) _
      (Finset.mem_union_left _ cl) pg lg (by omega) hbad)
  have sharp : parityTime d L = parityTime d g + 3 := by
    have a₁ := opposite_color lg
    have a₂ := parityTime_color d g
    have a₃ := parityTime_color d L
    omega
  refine ⟨?_, Finset.mem_union.mpr (TwoSite.near cw ex), ?_, by omega⟩
  · intro y hy hm
    rw [hn] at hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with hy | hy | hy
    · exact False.elim (hm hy)
    · subst y
      exact ⟨Finset.mem_union_left _ cp, by omega, by omega⟩
    · subst y
      exact ⟨Finset.mem_union_left _ cl, by omega, by omega⟩
  · intro cx
    have a₁ := e.step _ cx _ (flank_symm ex)
    have a₂ := e.step _ cw _ (flank_symm ew)
    omega

/-- Even an exterior midpoint cannot rescue two guards if both flank paths are clear. -/
theorem Best.no_clear_flanks {C : Finset V} {d : V → ℕ} (s : Best C d)
    {g h m z X Y : V} (hg : g ∈ boundary C) (hh : h ∈ boundary C)
    (hne : g ≠ h) (he : d g = d h)
    (hm : nbrs m = {g,h,z}) (hz : nbrs z = {m,X,Y}) (nm : m ≠ origin) (nz : z ≠ origin)
    (zm : z ≠ m) (zg : z ≠ g) (zh : z ≠ h) (mg : m ≠ g) (mh : m ≠ h)
    (ng : z ∉ nbrs g) (nh : z ∉ nbrs h)
    (fx : ClearFlank C d g m X) (fy : ClearFlank C d h m Y) : False := by
  obtain ⟨e,hb⟩ := flank_parity s
  have eq : parityTime d g = parityTime d h := by rw [hb _ hg, hb _ hh, he]
  obtain ⟨ox,ix⟩ := flank_bounds hg e (hb _ hg) fx
  obtain ⟨oy,iy⟩ := flank_bounds hh e (hb _ hh) fy
  apply e.no_bridge hg hh hne eq hm nm nz zm zg zh mg mh ng nh
  · intro w hw nw
    have wm : w ≠ m := by intro hm'; apply nw; simp [hm']
    rcases Finset.mem_union.mp hw with hl | hr
    · exact ox w hl wm
    · rw [eq]
      exact oy w hr wm
  · intro w hw nw
    rw [hz] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw
    · exact False.elim (nw (by simp [hw]))
    · rw [hw]; exact ix
    · rw [hw,eq]; exact iy

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn

open TwoFan

/-- Within one to three edges. -/
def WithinThree (v r : V) : Prop :=
  r ∈ nbrs v ∨ (∃ x ∈ nbrs v, r ∈ nbrs x) ∨ ∃ x ∈ nbrs v, ∃ y ∈ nbrs x, r ∈ nbrs y

private theorem shade (x : V) (i : Fin 3) :
    x.2.2.val + (e x i).2.2.val = 1 := by
  unfold e
  split_ifs <;> simp <;> omega

private theorem fan (x : V) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    nbrs x = {e x i, e x j, e x k} := by
  have size : (nbrs x).card = 3 := by
    obtain ⟨a,b,c⟩ := x
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;> simp [nbrs,sub_eq_add_neg]
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro a h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> exact edge _ _
  · rw [size]
    simp [TwoFan.ne x ij,TwoFan.ne x ik,TwoFan.ne x jk]

variable {C : Finset V} {d : V → ℕ}
private theorem forced_flank (s : Best C d) (m : V) {i j k : Fin 3}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (cp : e (e m i) k ∈ C) (hp : d (e (e m i) k) + 1 = d (e m i))
    (few : ∀ r ∈ boundary C, r ≠ e m i → r ≠ e m j → d r ≤ d (e m i) + 4 →
      WithinThree (e m i) r → False) :
    ClearFlank C d (e m i) m (e (e m k) j) := by
  let g := e m i
  let h := e m j
  let p := e g k
  let L := e g j
  let a := e p i
  let b := e a j
  let c := e L i
  let w := e L k
  have al : a ∈ nbrs p := edge _ _
  have bl : b ∈ nbrs a := edge _ _
  have cl : c ∈ nbrs b := by
    dsimp only [b,a,p,c,L]
    rw [hex g k j i]
    exact rev _ _
  have ll : L ∈ nbrs c := rev _ _
  have wl : w ∈ nbrs L := edge _ _
  have xl : e (e m k) j ∈ nbrs w := by
    dsimp only [w,L,g]
    rw [hex m i k j]
    exact rev _ _
  have au : a ≠ g ∧ a ≠ h := by
    constructor <;> intro eq <;> have ht := congrArg (fun t => tilt t i) eq <;>
      simp only [a,p,g,h,move,if_neg ik.symm,if_neg ij.symm,if_true] at ht <;> omega
  have cu : c ≠ g ∧ c ≠ h := by
    constructor <;> intro eq <;> have ht := congrArg (fun t => tilt t i) eq <;>
      simp only [c,L,g,h,move,if_neg ij.symm,if_true] at ht <;> omega
  have same : g.2.2.val = h.2.2.val := by
    have x := shade m i
    have y := shade m j
    dsimp [g,h]; omega
  have bu : b ≠ g ∧ b ≠ h := by
    have x : g.2.2.val + p.2.2.val = 1 := shade _ _
    have y : p.2.2.val + a.2.2.val = 1 := shade _ _
    have z : a.2.2.val + b.2.2.val = 1 := shade _ _
    constructor <;> intro eq <;> rw [eq] at z <;> omega
  have lu : L ≠ g ∧ L ≠ h := by
    have x : g.2.2.val + L.2.2.val = 1 := shade _ _
    constructor <;> intro eq <;> rw [eq] at x <;> omega
  have wu : w ≠ g ∧ w ≠ h := by
    constructor <;> intro eq <;> have ht := congrArg (fun t => tilt t j) eq <;>
      simp only [w,L,g,h,move,if_neg jk.symm,if_neg ij,if_true] at ht <;> omega
  have next {x y : V} (cx : x ∈ C) (e : y ∈ nbrs x) (u : y ≠ g ∧ y ≠ h)
      (t : d x ≤ d g + 3) (w : WithinThree g y) : y ∈ C ∧ d y ≤ d x + 1 := by
    have m' := s.step _ cx _ e
    refine ⟨?_,m'⟩
    exact (TwoSite.near cx e).resolve_right fun hb => few y hb u.1 u.2 (by change d y ≤ d g + 4; omega) w
  change p ∈ C at cp
  change d p + 1 = d g at hp
  obtain ⟨ca,ta⟩ := next cp al au (by omega) (.inr (.inl ⟨p,edge _ _, al⟩))
  obtain ⟨cb,tb⟩ := next ca bl bu (by omega) (.inr (.inr ⟨p,edge _ _, a,al,bl⟩))
  obtain ⟨cc,tc⟩ := next cb cl cu (by omega) (.inr (.inl ⟨L,edge _ _, edge _ _⟩))
  obtain ⟨cL,tL⟩ := next cc ll lu (by omega) (.inl (edge _ _))
  obtain ⟨cw,tw⟩ := next cL wl wu (by omega) (.inr (.inl ⟨L,edge _ _, wl⟩))
  have nf := fan (e m i) ik ij jk.symm
  rw [back] at nf
  exact ⟨p,L,a,b,c,w,nf,TwoFan.ne g jk.symm,hp,cp,ca,cb,cc,cL,cw,al,bl,cl,ll,wl,xl⟩

/-- Two aligned guards with a common deadline require a third guard
no further than three edges away, due within four more turns. -/
theorem Best.third_guard (s : Best C d) (m : V) {i j k : Fin 3}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hg : e m i ∈ boundary C) (hh : e m j ∈ boundary C) (he : d (e m i) = d (e m j))
    (cp : e (e m i) k ∈ C) (cq : e (e m j) k ∈ C)
    (hp : d (e (e m i) k) + 1 = d (e m i)) (hq : d (e (e m j) k) + 1 = d (e m j)) :
    ∃ r ∈ boundary C, r ≠ e m i ∧ r ≠ e m j ∧ d r ≤ d (e m i) + 4 ∧
      (WithinThree (e m i) r ∨ WithinThree (e m j) r) := by
  by_contra miss
  have fx := forced_flank s m ij ik jk cp hp fun r hr ri rj t h =>
    miss ⟨r,hr,ri,rj,t,.inl h⟩
  have fy := forced_flank s m ij.symm jk ik cq hq fun r hr rj ri t h =>
    miss ⟨r,hr,ri,rj,he.symm ▸ t,.inr h⟩
  have early : m ∈ C ∪ boundary C → d m ≤ d (e m i) + 1 → False := by
    intro hm hl
    exact (distinct m ik) (s.one_contact _ hg _ hm _ (Finset.mem_union_left _ cp)
      (rev _ _) (edge _ _) hl (by omega))
  have mo : m ≠ origin := by
    intro h
    apply early (Finset.mem_union_left _ (h.symm ▸ s.mem))
    rw [h,s.zero]; omega
  have zo : e m k ≠ origin := by
    intro h
    have hc : e m k ∈ C := h.symm ▸ s.mem
    have hi := s.step _ hc _ (rev m k)
    apply early (Finset.mem_union.mpr (TwoSite.near hc (rev m k)))
    rw [h,s.zero] at hi
    omega
  have nf := fan (e m k) jk.symm ik.symm ij.symm
  rw [back] at nf
  have sep (x : V) (l : Fin 3) : x ≠ e x l := by
    have h := shade x l
    intro he'
    rw [← he'] at h
    omega
  have side (l : Fin 3) : e m k ∉ nbrs (e m l) := by
    intro h
    have one := shade m l
    have two := shade m k
    have three : (e m l).2.2.val + (e m k).2.2.val = 1 := by
      rw [fan _ ij ik jk] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with h | h | h <;> rw [h] <;> exact shade _ _
    omega
  exact s.no_clear_flanks hg hh (TwoFan.ne m ij) he (fan m ij ik jk) nf
    mo zo (sep m k).symm (TwoFan.ne m ik.symm) (TwoFan.ne m jk.symm)
    (sep m i) (sep m j) (side i) (side j) fx fy

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn

theorem Best.guard_limit {C : Finset V} {d : V → ℕ} (s : Best C d)
    {y : V} (hy : y ∈ boundary C) : radial y + 4 ≤ (boundary C).card :=
  stronger_radius s (fun _ _ he => no_wedge s.toClock s.budget he) hy

private theorem radial_clock {C : Finset V} {d : V → ℕ} (_s : Best C d) {u : V}
    (p : Tight C d u) : radial u ≤ d u := by
  induction p with
  | start => simp [radial,axis,origin]
  | go _ _ h he ih =>
     rw [he]
     exact (radial_step h).trans (Nat.succ_le_succ ih)

private theorem radial_support {u : V} (k : Fin 3) :
    |TwoSite.ht k u| ≤ (radial u : ℤ) := by
  obtain ⟨a,b,p⟩ := u
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    simp [radial,axis,TwoSite.ht,abs_eq_max_neg] <;> omega

/-- A pair of geodesic guards with a common neighbor and a shared deadline. -/
def PairDue (C : Finset V) (d : V → ℕ) : Prop :=
    ∃ u ∈ boundary C, ∃ v ∈ boundary C, u ≠ v ∧ d u = d v ∧
      (∃ w, w ∈ nbrs u ∧ w ∈ nbrs v) ∧ TwoFan.Aligned C d u v ∧ radial u = d u ∧ radial v = d v ∧
      2 ≤ d u ∧ d u + 4 ≤ (boundary C).card

theorem Best.pair_due {C : Finset V} {d : V → ℕ} (s : Best C d) : PairDue C d := by
  obtain ⟨f,h,l,g⟩ := lift_all s.toClock
  have bound : AllHeight C d := by
    intro v hv k
    rw [← s.rigid h l v hv]
    exact g v hv k
  obtain ⟨u,hu,v,hv,ne,eq,w,a,k,h₁,h₂⟩ :=
    pair_collision s.toClock s.budget bound s.one_contact
  have ru := radial_clock s (s.attained u hu)
  have rv := radial_clock s (s.attained v hv)
  have h₃ := radial_support (u := u) k
  have h₄ := radial_support (u := v) k
  have h₅ := s.guard_limit hu
  have sub : ({u,v} : Finset V) ⊆ (boundary C).filter fun x => d x ≤ d u := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hu,hv,eq]
  have count := (Finset.card_le_card sub).trans (s.budget _)
  rw [Finset.card_pair ne] at count
  exact ⟨u,hu,v,hv,ne,eq,w,a,by omega,by omega,count,by omega⟩

/-- An optimal calendar needs at least four different guards with
deadlines strictly greater than their distances in the unobstructed grid. -/
def ManyDelayed (C : Finset V) (d : V → ℕ) : Prop :=
    4 ≤ ((boundary C).filter fun y => radial y + 2 ≤ d y).card

theorem Best.delays {C : Finset V} {d : V → ℕ} (s : Best C d) : ManyDelayed C d := by
  obtain ⟨u,hu,_⟩ := s.pair_due
  have pos := s.guard_limit hu
  let t := (boundary C).card - 4
  let E := (boundary C).filter fun x => d x ≤ t
  have early : E.card ≤ t := s.budget t
  have size : (boundary C).card - E.card = ((boundary C) \ E).card :=
    (Finset.card_sdiff_of_subset (Finset.filter_subset _ _)).symm
  have sub : (boundary C) \ E ⊆ (boundary C).filter fun y => radial y + 2 ≤ d y := by
    intro y hy
    obtain ⟨hb,he⟩ := Finset.mem_sdiff.mp hy
    have gt : ¬d y ≤ t := fun le => he (Finset.mem_filter.mpr ⟨hb,le⟩)
    have ha := s.guard_limit hb
    have h₁ := radial_parity y
    have h₂ := tight_parity s.toClock (s.attained _ hb)
    apply Finset.mem_filter.mpr
    exact ⟨hb,by dsimp [t] at *; omega⟩
  exact le_trans (by dsimp [t] at early; omega) (Finset.card_le_card sub)

def TwoLong (C : Finset V) (d : V → ℕ) : Prop :=
    2 ≤ ((boundary C).filter fun y => radial y + 4 ≤ d y).card

/-- The two last obligations both require a delay of at least four. -/
theorem Best.two_long {C : Finset V} {d : V → ℕ} (s : Best C d) : TwoLong C d := by
  obtain ⟨u,hu,_⟩ := s.pair_due
  have pos := s.guard_limit hu
  let t := (boundary C).card - 2
  let E := (boundary C).filter fun x => d x ≤ t
  have early : E.card ≤ t := s.budget t
  have size : (boundary C).card - E.card = ((boundary C) \ E).card :=
    (Finset.card_sdiff_of_subset (Finset.filter_subset _ _)).symm
  have sub : (boundary C) \ E ⊆ (boundary C).filter fun y => radial y + 4 ≤ d y := by
    intro y hy
    obtain ⟨hb,he⟩ := Finset.mem_sdiff.mp hy
    have gt : ¬d y ≤ t := fun le => he (Finset.mem_filter.mpr ⟨hb,le⟩)
    have ha := s.guard_limit hb
    have h₁ := radial_parity y
    have h₂ := tight_parity s.toClock (s.attained _ hb)
    apply Finset.mem_filter.mpr
    exact ⟨hb,by dsimp [t] at *; omega⟩
  exact le_trans (by dsimp [t] at early; omega) (Finset.card_le_card sub)

theorem Best.independent {C : Finset V} {d : V → ℕ} (s : Best C d)
    {x y : V} (hx : x ∈ boundary C) (hy : y ∈ boundary C) : y ∉ nbrs x := by
  have aux {a b : V} (ha : a ∈ boundary C) (hb : b ∈ boundary C)
      (e : b ∈ nbrs a) (le : d b ≤ d a) : False := by
    cases s.attained a ha with
    | start => exact (Finset.mem_sdiff.mp ha).2 s.mem
    | @go v _ _ hv he hd =>
      have eq := s.one_contact _ ha _ (Finset.mem_union_left _ hv)
        _ (Finset.mem_union_right _ hb) (TwoFan.sym he) e (by omega) (by omega)
      exact (Finset.mem_sdiff.mp hb).2 (eq ▸ hv)
  intro e
  rcases le_total (d x) (d y) with h|h
  · exact aux hy hx (TwoFan.sym e) h
  · exact aux hx hy e h

private theorem within_radius {u v : V} (h : WithinThree u v) : radial u ≤ radial v + 3 := by
  rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,h⟩
  · have := radial_step (TwoFan.sym h)
    omega
  · have h₁ := radial_step (TwoFan.sym ha)
    have h₂ := radial_step (TwoFan.sym h)
    omega
  · have h₁ := radial_step (TwoFan.sym ha)
    have h₂ := radial_step (TwoFan.sym hb)
    have h₃ := radial_step (TwoFan.sym h)
    omega

/-- A third guard is forced within three edges of the aligned pair.
It cannot be due more than three turns before or four turns after them. -/
def ClusterDue (C : Finset V) (d : V → ℕ) : Prop :=
  ∃ u ∈ boundary C, ∃ v ∈ boundary C, u ≠ v ∧ d u = d v ∧
    (∃ w, w ∈ nbrs u ∧ w ∈ nbrs v) ∧ TwoFan.Aligned C d u v ∧
    radial u = d u ∧ radial v = d v ∧ 2 ≤ d u ∧ d u + 4 ≤ (boundary C).card ∧
    ∃ r ∈ boundary C, r ≠ u ∧ r ≠ v ∧ d u ≤ d r + 3 ∧ d r ≤ d u + 4 ∧
       (WithinThree u r ∨ WithinThree v r)

theorem Best.cluster {C : Finset V} {d : V → ℕ} (s : Best C d) : ClusterDue C d := by
  obtain ⟨u,hu,v,hv,ne,eq,w,a,ru,rv,lo,hi⟩ := s.pair_due
  refine ⟨u,hu,v,hv,ne,eq,w,a,ru,rv,lo,hi,?_⟩
  obtain ⟨m,i,j,k,ij,ik,jk,rfl,rfl,cp,cq,hp,hq⟩ := a
  obtain ⟨r,hr,n₁,n₂,l,p⟩ := s.third_guard m ij ik jk hu hv eq cp cq hp hq
  have rr := radial_clock s (s.attained r hr)
  refine ⟨r,hr,n₁,n₂,?_,l,p⟩
  rcases p with h|h <;> have := within_radius h <;> omega

/-- Exact reduction for the proposed game. The right side has no strategy
quantifier. It forces both early simultaneous exposure and substantial detour. -/
theorem obstruction_iff :
    (∃ f : TacticFn, ∃ t : ℕ, Contained (play f t)) ↔
    ∃ C d, Best C d ∧ ClusterDue C d ∧ ManyDelayed C d ∧ TwoLong C d ∧
      (boundary C).card + 3 ≤ (contacts C).card ∧
      ∃ y ∈ boundary C, radial y + 4 ≤ d y ∧ (boundary C).card ≤ d y := by
  rw [calendar_iff]
  constructor
  · rintro ⟨A,f,h,w⟩
    obtain ⟨C,d,s⟩ := choose_best h w
    obtain ⟨y,hy,hd⟩ := late_guard s.toClock s.budget
    have h := (s.guard_limit hy).trans hd
    have h₁ := radial_parity y
    have h₂ := tight_parity s.toClock (s.attained _ hy)
    exact ⟨C,d,s,s.cluster,s.delays,s.two_long,s.extra_contacts,y,hy,by omega,hd⟩
  · rintro ⟨C,d,s,_⟩
    exact ⟨C,d,s.toClock,s.budget⟩

/-- Preserve the original horizon as a cap on the size of the boundary.
The reverse implication of obstruction_iff only asserts eventual containment. -/
theorem finite_reduction {f : TacticFn} {t : ℕ} (done : Contained (play f t)) :
    ∃ C d, Best C d ∧ (boundary C).card ≤ t ∧ ClusterDue C d ∧
      ManyDelayed C d ∧ TwoLong C d ∧ (boundary C).card + 3 ≤ (contacts C).card := by
  obtain ⟨A,g,h,w,k⟩ := to_clock done
  obtain ⟨C,d,s⟩ := choose_best h w
  exact ⟨C,d,s,(s.first A g h w).trans k,s.cluster,s.delays,s.two_long,s.extra_contacts⟩

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn
#print axioms calendar_iff
#print axioms Best.no_bridge
#print axioms Best.one_contact
#print axioms Best.attained
#print axioms Best.pair_due
#print axioms Best.cluster
#print axioms no_wedge
#print axioms Best.guard_limit
#print axioms Best.third_guard
#print axioms Best.delays
#print axioms Best.independent
#print axioms Best.extra_contacts
#print axioms Best.two_long
#print axioms finite_reduction
#print axioms obstruction_iff
end Bio.hexagonal_grid_firefighter_one_per_turn
