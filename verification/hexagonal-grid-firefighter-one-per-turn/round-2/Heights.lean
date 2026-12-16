import Firefighter

/-!
# Six moving fronts in the one-firefighter problem

Round two of the partial results for bigdog69-lab. The game definitions are from
the proposed statement in PR 81. The open conjecture there is never invoked.
The index n in U C n i refers to the spread on turn n+1. For the geometry
behind these lemmas see the projection note and the round-two README.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn
namespace Front
open TwoFan
/-- true means positive (E), false means negative (D). -/
abbrev Dir := Fin 3 × Bool
def ht (i : Dir) (x : V) : ℤ :=
  if i.2 then -TwoSite.ht i.1 x else TwoSite.ht i.1 x
def b (i : Dir) (h : ℕ) : ℕ := (h + if i.2 then 1 else 0) / 2
def reaches (i : Dir) (x : V) : Finset V :=
  (nbrs x).filter (fun y => ht i y = ht i x + 1)
def start (i : Dir) : Finset V := reaches i origin
def images (U : Dir → Finset V) (i : Dir) : Finset V := (U i).biUnion (reaches i)
def bulk (U : Dir → Finset V) (J : Finset Dir) : Finset V := J.biUnion U
def boost (i : Dir) (h : ℕ) : ℕ := b i h - b i (h - 1)
def Legal (J : Finset Dir) (U : Dir → Finset V) (H : Dir → ℕ) (p : ℕ) : Prop :=
  ∀ i ∈ J, ∀ x ∈ U i, x.2.2.val = p ∧ ht i x = (H i : ℤ) ∧
    0 < H i ∧ ∀ j ∈ J, ht j x ≤ (H j : ℤ)
end Front
end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open TwoFan
variable {C : Finset V} {d : V → ℕ}

def burn (C : Finset V) : ℕ → Finset V
  | 0 => {origin}
  | n+1 => burn C n ∪ ((burn C n).biUnion nbrs ∩ C)

/-- The guards exposed by the end of turn n+1. -/
def guards (C : Finset V) (n : ℕ) : Finset V := (burn C n).biUnion nbrs \ C

theorem burn_mono (C : Finset V) : Monotone (burn C) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [burn]
  exact Finset.subset_union_left

theorem root (C : Finset V) (n : ℕ) : origin ∈ burn C n :=
  burn_mono C (Nat.zero_le n) (by simp [burn])

theorem guard_mono (C : Finset V) : Monotone (guards C) := by
  intro m n h y hy
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨x,hx,hxy⟩ := Finset.mem_biUnion.mp a
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x,burn_mono C h hx,hxy⟩,b⟩

theorem burn_spec (h : Clock C d) (n : ℕ) (x : V) (hx : x ∈ burn C n) :
    x ∈ C ∧ d x ≤ n := by
  induction n generalizing x with
  | zero =>
    simp only [burn,Finset.mem_singleton] at hx
    subst x
    exact ⟨h.mem,h.zero.le⟩
  | succ n ih =>
    rw [burn] at hx
    rcases Finset.mem_union.mp hx with m|m
    · exact ⟨(ih _ m).1,Nat.le_succ_of_le (ih _ m).2⟩
    obtain ⟨e,xc⟩ := Finset.mem_inter.mp m
    obtain ⟨a,ha,ea⟩ := Finset.mem_biUnion.mp e
    obtain ⟨ac,ad⟩ := ih _ ha
    exact ⟨xc,(h.step a ac x ea).trans (Nat.succ_le_succ ad)⟩

theorem guard_spec (h : Clock C d) (n : ℕ) :
    guards C n ⊆ ((boundary C).filter fun y => d y ≤ n+1) := by
  intro y hy
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨x,hx,hxy⟩ := Finset.mem_biUnion.mp a
  obtain ⟨xc,xd⟩ := burn_spec h _ _ hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_biUnion.mpr ⟨x,xc,hxy⟩,b⟩,(h.step x xc y hxy).trans (Nat.succ_le_succ xd)⟩

theorem edge_parity {x y : V} (e : y ∈ nbrs x) : x.2.2.val + y.2.2.val = 1 := by
  obtain ⟨a,b,p⟩ := x
  rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl <;>
    simp [nbrs] at e <;> rcases e with rfl|rfl|rfl <;> rfl

theorem fresh_parity (C : Finset V) (n : ℕ) {x : V}
    (hx : x ∈ burn C (n+1)) (old : x ∉ burn C n) : x.2.2.val = (n+1)%2 := by
  induction n generalizing x with
  | zero =>
    have l : x ∈ nbrs origin := by
      simpa [burn] using (Finset.mem_inter.mp ((Finset.mem_union.mp
        (show x ∈ burn C 0 ∪ ((burn C 0).biUnion nbrs ∩ C) from hx)).resolve_left old)).1
    have e := edge_parity l
    have hy : origin.2.2.val = 0 := rfl
    omega
  | succ n ih =>
    rw [burn] at hx
    obtain ⟨a,xc⟩ := Finset.mem_inter.mp ((Finset.mem_union.mp hx).resolve_left old)
    obtain ⟨y,hy,e⟩ := Finset.mem_biUnion.mp a
    have p := edge_parity e
    have ny : y ∉ burn C n := by
      intro m
      apply old
      rw [burn]
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨y,m,e⟩,xc⟩)
    have py := ih hy ny
    omega

theorem ht_step (i : Dir) {x y : V} (e : y ∈ nbrs x) : ht i y ≤ ht i x + 1 := by
  have hl := TwoSite.inc i.1 e
  have hr := TwoSite.inc i.1 (TwoFan.sym e)
  unfold ht
  split <;> omega

def H (C : Finset V) (n : ℕ) (i : Dir) : ℕ :=
  (burn C n).sup (fun x => (ht i x).toNat)

def U (C : Finset V) (n : ℕ) (i : Dir) : Finset V :=
  (burn C (n+1)).filter (fun x => ht i x = (H C n i : ℤ)+1)

theorem max_le {n : ℕ} {x : V} (hx : x ∈ burn C n) (i : Dir) :
    ht i x ≤ (H C n i : ℤ) := by
  have le : (ht i x).toNat ≤ H C n i := Finset.le_sup (f := fun x => (ht i x).toNat) hx
  omega

theorem H_zero (C : Finset V) (i : Dir) : H C 0 i = 0 := by
  simp [H,burn,ht,TwoSite.ht]

theorem H_le (C : Finset V) (n : ℕ) (i : Dir) : H C (n+1) i ≤ H C n i + 1 := by
  apply Finset.sup_le
  intro y hy
  rw [burn] at hy
  rcases Finset.mem_union.mp hy with h|h
  · have := max_le h i
    omega
  obtain ⟨x,hx,ex⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h).1
  have := max_le hx i
  have := ht_step i ex
  omega

theorem H_move (C : Finset V) (n : ℕ) (i : Dir) :
    H C (n+1) i = H C n i + (if (U C n i).Nonempty then 1 else 0) := by
  have h := H_le C n i
  have h₀ : H C n i ≤ H C (n+1) i :=
    Finset.sup_mono (burn_mono C (Nat.le_succ n))
  split
  next e =>
    obtain ⟨x,hx⟩ := e
    obtain ⟨m,l⟩ := Finset.mem_filter.mp hx
    have := max_le m i
    omega
  next e =>
    apply le_antisymm _ (by omega)
    apply Finset.sup_le
    intro x hx
    have z := max_le hx i
    have l : ht i x ≠ (H C n i : ℤ)+1 := fun he =>
      e ⟨x, Finset.mem_filter.mpr ⟨hx,he⟩⟩
    dsimp
    omega

theorem wave_legal (C : Finset V) (n : ℕ) (J : Finset Dir) :
    Legal J (U C n) (H C (n+1)) ((n+1)%2) := by
  intro i hi x hx
  obtain ⟨m,e⟩ := Finset.mem_filter.mp hx
  have old : x ∉ burn C n := fun a => by have := max_le a i; omega
  have h := H_move C n i
  rw [if_pos (show (U C n i).Nonempty from ⟨x,hx⟩)] at h
  exact ⟨fresh_parity C n m old,by omega,by omega,fun j _ => max_le m j⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

open TwoFan

variable {J : Finset Dir} {U : Dir → Finset V} {H : Dir → ℕ} {p : ℕ}

private theorem ht_edge {x y : V} (h : y ∈ nbrs x) (i : Dir) : ht i y ≤ ht i x + 1 := by
  have a := TwoSite.inc i.1 h
  have b := TwoSite.inc i.1 (TwoFan.sym h)
  unfold ht
  split <;> omega

private theorem distinct_axis {i j : Dir} {x : V}
    (hi : 0 < ht i x) (hj : 0 < ht j x) (hne : i ≠ j) : i.1 ≠ j.1 := by
  obtain ⟨a, u⟩ := i
  obtain ⟨b, v⟩ := j
  change a ≠ b
  rintro rfl
  cases u <;> cases v <;> simp [ht] at hi hj hne <;> omega

private theorem same_vertex {i j : Dir} {x z : V}
    (hne : i.1 ≠ j.1) (hp : x.2.2.val = z.2.2.val)
    (hi : ht i x = ht i z) (hj : ht j x = ht j z) : x = z := by
  have unsign (k : Dir) (h : ht k x = ht k z) : TwoSite.ht k.1 x = TwoSite.ht k.1 z := by
    unfold ht at h
    split at h <;> omega
  have a := unsign i hi
  have b := unsign j hj
  obtain ⟨r,s,t⟩ := x
  obtain ⟨u,v,w⟩ := z
  rcases (show i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 by omega) with h | h | h <;>
    rcases (show j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 by omega) with g | g | g <;>
    simp [h,g,TwoSite.ht] at a b hp ⊢ <;> omega

/-- A vertex shared by two families has a unique parent, common to both. -/
theorem shared (h : Legal J U H p) :
    ∀ i ∈ J, ∀ x ∈ U i, ∀ y ∈ reaches i x, ∀ j ∈ J,
      y ∈ images U j → x ∈ U j ∧ y ∈ reaches j x := by
  intro i hi x hx y hy j hj hm
  by_cases e : i = j
  · subst j
    exact ⟨hx,hy⟩
  obtain ⟨z,hz,hzy⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨px,ix,ip,xmax⟩ := h i hi x hx
  obtain ⟨pz,jz,jp,zmax⟩ := h j hj z hz
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hy
  obtain ⟨c,d⟩ := Finset.mem_filter.mp hzy
  have xj := xmax j hj
  have zi := zmax i hi
  have xj' := ht_edge a j
  have zi' := ht_edge c i
  have ax := distinct_axis (i := i) (j := j) (x := x) (by omega) (by omega) e
  have eq := same_vertex ax (px.trans pz.symm) (by omega) (by omega)
  subst z
  exact ⟨hz,hzy⟩

private def splits (i : Dir) (q : ℕ) : Prop := q = i.2.toNat

private instance (i : Dir) (q : ℕ) : Decidable (splits i q) := by
  unfold splits
  infer_instance

private theorem reaches_color (x : V) (i : Dir) (k : Fin 3) :
    e x k ∈ reaches i x ↔ if splits i x.2.2.val then k ≠ i.1 else k = i.1 := by
  rw [reaches,Finset.mem_filter,and_iff_right (edge _ _)]
  have m := move x k i.1
  obtain ⟨j,q⟩ := i
  obtain ⟨a,b,c⟩ := x
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;> cases q <;>
    by_cases h : k = j <;>
    simp [ht,splits,h,tilt,e] at m ⊢ <;> omega

private theorem color_of_reach {x y : V} {i : Dir} (h : y ∈ reaches i x) :
    ∃ k : Fin 3, y = e x k := by
  have n := (Finset.mem_filter.mp h).1
  obtain ⟨a,b,c⟩ := x
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;>
    simp [nbrs] at n <;> rcases n with rfl | rfl | rfl
  · exact ⟨2, by simp [e]⟩
  · exact ⟨0, by simp [e,sub_eq_add_neg]⟩
  · exact ⟨1, by simp [e,sub_eq_add_neg]⟩
  · exact ⟨2, by simp [e]⟩
  · exact ⟨0, by simp [e]⟩
  · exact ⟨1, by simp [e]⟩

private theorem reach_card (x : V) (i : Dir) :
    (reaches i x).card = 1 + if splits i x.2.2.val then 1 else 0 := by
  by_cases h : splits i x.2.2.val
  · have eq : reaches i x = (Finset.univ.erase i.1).image (e x) := by
      ext y
      constructor
      · intro hy
        obtain ⟨k,rfl⟩ := color_of_reach hy
        exact Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr
          ⟨by simpa only [reaches_color,if_pos h] using hy, Finset.mem_univ _⟩,rfl⟩
      · intro hy
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
        rw [reaches_color,if_pos h]
        exact (Finset.mem_erase.mp hk).1
    have inj : Function.Injective (e x) := by
      intro j k he
      by_contra hne
      exact TwoFan.ne x hne he
    rw [eq,Finset.card_image_of_injective _ inj,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin,if_pos h]
  · have eq : reaches i x = {e x i.1} := by
      ext y
      constructor
      · intro hy
        obtain ⟨k,rfl⟩ := color_of_reach hy
        rw [reaches_color,if_neg h] at hy
        rw [hy]
        exact Finset.mem_singleton_self _
      · intro hy
        rw [Finset.mem_singleton.mp hy,reaches_color,if_neg h]
    rw [eq,Finset.card_singleton,if_neg h]

private theorem boost_split {x : V} {i : Dir} {n : ℕ}
    (hx : ht i x = (n:ℤ)) (hn : 0 < n) :
    boost i n = if splits i x.2.2.val then 1 else 0 := by
  have eq := Wedge.proj x i.1
  obtain ⟨j,q⟩ := i
  have cp : x.2.2.val = 0 ∨ x.2.2.val = 1 := by omega
  rcases cp with cp|cp <;> cases q <;>
    simp [boost,b,ht,splits,cp] at hx eq ⊢ <;> omega

private theorem inj_step (j : Fin 3) : Function.Injective (fun x : V => e x j) := by
  intro a b h
  simpa only [back] using congrArg (fun y => e y j) h

/-- A nonempty splitting front creates at least one extra candidate. -/
theorem single_growth (h : Legal J U H p) (i : Dir) (hi : i ∈ J) :
    (U i).card + (if (U i).Nonempty then boost i (H i) else 0) ≤ (images U i).card := by
  by_cases hn : (U i).Nonempty
  · rw [if_pos hn]
    obtain ⟨x,hx⟩ := hn
    have hx' := h i hi x hx
    rw [boost_split hx'.2.1 hx'.2.2.1,hx'.1]
    have sub (k : Fin 3) (hk : if splits i p then k ≠ i.1 else k = i.1) :
        (U i).image (fun z => e z k) ⊆ images U i := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_biUnion.mpr ⟨z,hz,?_⟩
      rw [reaches_color,(h i hi _ hz).1]
      exact hk
    by_cases hs : splits i p
    · rw [if_pos hs]
      obtain ⟨j,k,hj,hk,ne⟩ : ∃ j k : Fin 3, j ≠ i.1 ∧ k ≠ i.1 ∧ k ≠ j := by
        by_cases h₀ : i.1 = 0
        · exact ⟨1,2,by omega⟩
        by_cases h₁ : i.1 = 1
        · exact ⟨0,2,by omega⟩
        exact ⟨0,1,by omega⟩
      have incl := sub k (by rw [if_pos hs]; exact hk)
      obtain ⟨z,hz,hmin⟩ := (U i).exists_min_image (fun a => tilt a j) ⟨x,hx⟩
      have miss : e z j ∉ (U i).image (fun a => e a k) := by
        intro hh
        obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hh
        have lower := hmin w hw
        have ht := congrArg (fun a => tilt a j) he
        simp only [move,if_neg ne,if_true] at ht
        omega
      have extra := (sub j (by rw [if_pos hs]; exact hj)) (Finset.mem_image_of_mem _ hz)
      have hlt := Finset.card_lt_card (show (U i).image (fun a => e a k) ⊂ images U i from
        ⟨incl,fun h' => miss (h' extra)⟩)
      rw [Finset.card_image_of_injective _ (inj_step _)] at hlt
      exact hlt
    · rw [if_neg hs,Nat.add_zero]
      have h' := Finset.card_le_card (sub i.1 (by rw [if_neg hs]))
      rw [Finset.card_image_of_injective _ (inj_step _)] at h'
      exact h'
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private theorem tilt_pos {x : V} {i : Dir} (h : splits i x.2.2.val)
    (h' : 0 < ht i x) : 0 < tilt x i.1 := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨j,q⟩ := i
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> cases q <;>
    simp [tilt,ht,splits] at h h' ⊢ <;> omega

private theorem missing_axis (x : V) : ∃ i : Fin 3, tilt x i ≤ 0 := by
  by_cases h₀ : tilt x 0 ≤ 0
  · exact ⟨0,h₀⟩
  by_cases h₁ : tilt x 1 ≤ 0
  · exact ⟨1,h₁⟩
  refine ⟨2,?_⟩
  obtain ⟨a,b,c⟩ := x
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;>
    simp [tilt,TwoSite.ht] at h₀ h₁ ⊢ <;> omega

/-- At a given parent there are at most two active branching directions.
When there are two, all three edges are used. -/
private theorem output_count (x : V) (I : Finset Dir) (hne : I.Nonempty)
    (h : ∀ i ∈ I, 0 < ht i x) :
    (I.filter (fun i => splits i x.2.2.val)).card + 1 ≤
      (I.biUnion fun i => reaches i x).card := by
  let S := I.filter fun i => splits i x.2.2.val
  let Y := I.biUnion fun i => reaches i x
  change S.card + 1 ≤ Y.card
  by_cases h₂ : 1 < S.card
  · have hmax : S.card ≤ 2 := by
      obtain ⟨k,hk⟩ := missing_axis x
      have hcard : S.card ≤ (Finset.univ.erase k).card := by
        refine Finset.card_le_card_of_injOn (fun i : Dir => i.1) ?_ ?_
        · intro i hi
          obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
          refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
          intro he
          rw [← he] at hk
          exact hk.not_gt (tilt_pos hb (h _ hi))
        · intro i hi j hj he
          by_contra ne
          exact distinct_axis (h _ (Finset.mem_filter.mp hi).1)
            (h _ (Finset.mem_filter.mp hj).1) ne he
      rw [Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ,Fintype.card_fin] at hcard
      exact hcard
    obtain ⟨i,hi,j,hj,diff⟩ := Finset.one_lt_card.mp h₂
    obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,ht⟩ := Finset.mem_filter.mp hj
    have ij := distinct_axis (h i hi) (h j hj) diff
    have lower : (Finset.univ : Finset (Fin 3)).card ≤ Y.card := by
      refine Finset.card_le_card_of_injOn (e x) ?_ ?_
      · intro k _
        by_cases eq : k = i.1
        · exact Finset.mem_biUnion.mpr ⟨j,hj,by
            rw [reaches_color,if_pos ht,eq]
            exact ij⟩
        exact Finset.mem_biUnion.mpr ⟨i,hi,by rw [reaches_color,if_pos hs]; exact eq⟩
      · intro a _ b _ he
        by_contra hne
        exact TwoFan.ne _ hne he
    rw [Finset.card_univ,Fintype.card_fin] at lower
    omega
  · have le (i : Dir) (hi : i ∈ I) : (1 + if splits i x.2.2.val then 1 else 0 : ℕ) ≤ Y.card := by
      rw [← reach_card]
      exact Finset.card_le_card (fun z hz => Finset.mem_biUnion.mpr ⟨i,hi,hz⟩)
    by_cases h₁ : S.Nonempty
    · obtain ⟨i,hi⟩ := h₁
      obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hi
      have bound := le i hi
      rw [if_pos hs] at bound
      omega
    · obtain ⟨i,hi⟩ := hne
      rw [Finset.not_nonempty_iff_eq_empty.mp h₁,Finset.card_empty]
      have bound := le i hi
      omega

theorem sparse (h : Legal J U H p) : ∀ x ∈ bulk U J,
    (∑ i ∈ J.filter (fun j => x ∈ U j), (reaches i x).card) + 1 ≤
    (J.filter (fun j => x ∈ U j)).card +
      ((J.filter (fun j => x ∈ U j)).biUnion fun i => reaches i x).card := by
  intro x hx
  let I := J.filter fun j => x ∈ U j
  have nonempty : I.Nonempty := by
    obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hx
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hm⟩⟩
  have hp : ∀ i ∈ I, 0 < ht i x := by
    intro i hi
    obtain ⟨hJ,hU⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,he,hpos,_⟩ := h _ hJ _ hU
    omega
  have ct : (∑ i ∈ I, (reaches i x).card) =
      I.card + (I.filter fun i => splits i x.2.2.val).card := by
    simp only [reach_card, Finset.sum_add_distrib]
    rw [← Finset.card_eq_sum_ones,← Finset.sum_filter,← Finset.card_eq_sum_ones]
  rw [ct,Nat.add_assoc]
  exact Nat.add_le_add_left (output_count x I nonempty hp) _

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn
namespace Front

/-- Count incidences first by vertex and then by direction. -/
private theorem multiplicity_sum (J : Finset Dir) (U : Dir → Finset V) :
    (∑ x ∈ bulk U J, (J.filter (fun i => x ∈ U i)).card) =
    ∑ i ∈ J, (U i).card := by
  calc
    _ = ∑ x ∈ bulk U J, ∑ i ∈ J, (if x ∈ U i then 1 else 0 : ℕ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have he : (bulk U J).filter (fun x => x ∈ U i) = U i := by
        ext x
        exact ⟨fun h => (Finset.mem_filter.mp h).2, fun hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,hi,hx⟩, hx⟩⟩
      rw [← Finset.sum_filter, he, ← Finset.card_eq_sum_ones]

/-- Repetitions at a vertex after the first occurrence. -/
private def repetitions (J : Finset Dir) (U : Dir → Finset V) (x : V) :=
  (J.filter (fun i => x ∈ U i)).card - 1

private theorem repetitions_sum (J : Finset Dir) (U : Dir → Finset V) :
    (∑ x ∈ bulk U J, repetitions J U x) + (bulk U J).card =
    ∑ i ∈ J, (U i).card := by
  rw [← multiplicity_sum J U, Finset.card_eq_sum_ones (bulk U J),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
  have pos : 0 < (J.filter (fun i => x ∈ U i)).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,hxi⟩⟩
  unfold repetitions
  omega

private theorem union_mass_le (S : Finset V) (Y : V → Finset V) (f : V → ℕ) :
    (∑ y ∈ S.biUnion Y, f y) ≤ ∑ x ∈ S, ∑ y ∈ Y x, f y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hx]
    have u := Finset.sum_union_inter (f := f) (s₁ := Y x) (s₂ := S.biUnion Y)
    omega

/-- Moving every front one step adds its individual guaranteed growth to
the union. The local bounds prevent a common child consuming the same
unit of growth twice. -/
theorem overlap (J : Finset Dir) (U : Dir → Finset V) (r : Dir → ℕ)
    (grow : ∀ i ∈ J, (U i).card + r i ≤ (images U i).card)
    (shared : ∀ i ∈ J, ∀ x ∈ U i, ∀ y ∈ reaches i x, ∀ j ∈ J, y ∈ images U j →
      x ∈ U j ∧ y ∈ reaches j x)
    (sparse : ∀ x ∈ bulk U J, (∑ i ∈ J.filter (fun j => x ∈ U j), (reaches i x).card) + 1 ≤
      (J.filter (fun j => x ∈ U j)).card +
      ((J.filter (fun j => x ∈ U j)).biUnion fun i => reaches i x).card) :
    (bulk U J).card + (∑ i ∈ J, r i) ≤ (bulk (images U) J).card := by
  let I (x : V) := J.filter fun i => x ∈ U i
  let E (x : V) (i : Dir) := reaches i x
  let Y (x : V) := bulk (E x) (I x)
  have output : bulk (images U) J = (bulk U J).biUnion Y := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,hyi⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨x,hx,hyx⟩ := Finset.mem_biUnion.mp hyi
      exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_biUnion.mpr ⟨i,hi,hx⟩,
        Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩,hyx⟩⟩
    · intro hy
      obtain ⟨x,_,hyx⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨i,hi,hyi⟩ := Finset.mem_biUnion.mp hyx
      obtain ⟨hij,hxi⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_biUnion.mpr ⟨i,hij,Finset.mem_biUnion.mpr ⟨x,hxi,hyi⟩⟩
  have each (x : V) (hx : x ∈ bulk U J) :
      (∑ y ∈ Y x, repetitions J (images U) y) ≤ repetitions J U x := by
    have eq : (∑ y ∈ Y x, repetitions J (images U) y) =
        ∑ y ∈ Y x, repetitions (I x) (E x) y := by
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨i,hi,hyx⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨hij,hxi⟩ := Finset.mem_filter.mp hi
      have m : J.filter (fun j => y ∈ images U j) =
          (I x).filter (fun j => y ∈ E x j) := by
        ext j
        constructor
        · intro h
          obtain ⟨hj,hyj⟩ := Finset.mem_filter.mp h
          obtain ⟨h₁,h₂⟩ := shared i hij x hxi y hyx j hj hyj
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hj,h₁⟩,h₂⟩
        · intro h
          obtain ⟨hj,hyj⟩ := Finset.mem_filter.mp h
          obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨h₁,Finset.mem_biUnion.mpr ⟨x,h₂,hyj⟩⟩
      unfold repetitions
      rw [m]
    rw [eq]
    have a : (∑ y ∈ Y x, repetitions (I x) (E x) y) + (Y x).card =
        ∑ i ∈ I x, (E x i).card := repetitions_sum _ _
    have b : (∑ i ∈ I x, (E x i).card) + 1 ≤ (I x).card + (Y x).card := sparse x hx
    change _ ≤ (I x).card - 1
    omega
  have loss : (∑ y ∈ bulk (images U) J, repetitions J (images U) y) ≤
      ∑ x ∈ bulk U J, repetitions J U x := by
    rw [output]
    exact (union_mass_le _ _ _).trans (Finset.sum_le_sum each)
  have a := repetitions_sum J U
  have b := repetitions_sum J (images U)
  have c := Finset.sum_le_sum grow
  rw [Finset.sum_add_distrib] at c
  omega

end Front
end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

/-- The initial three moves either burn or consume exposed guards. -/
theorem initial (C : Finset V) (J : Finset Dir) :
    (J.biUnion start).card ≤ (guards C 0).card + (bulk (U C 0) J).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro y hy
  obtain ⟨i,hi,hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨he,hj⟩ := Finset.mem_filter.mp hy
  have nb : y ∈ (burn C 0).biUnion nbrs := Finset.mem_biUnion.mpr ⟨_,root _ _,he⟩
  by_cases h : y ∈ C
  · apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨nb,h⟩)
    · rw [H_zero]
      simpa [ht,TwoSite.ht] using hj
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨nb,h⟩)

/-- All directed images lie outside the previously exposed set. -/
theorem new_targets (C : Finset V) (n : ℕ) (J : Finset Dir) :
    (bulk (images (U C n)) J).card + (guards C n).card ≤
      (guards C (n+1)).card + (bulk (U C (n+1)) J).card := by
  have sub : bulk (images (U C n)) J ⊆
      (guards C (n+1) \ guards C n) ∪ bulk (U C (n+1)) J := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨x,hx,hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨m,e⟩ := Finset.mem_filter.mp hx
    obtain ⟨ed,l⟩ := Finset.mem_filter.mp hy
    have nb : y ∈ (burn C (n+1)).biUnion nbrs := Finset.mem_biUnion.mpr ⟨_,m,ed⟩
    by_cases h : y ∈ C
    · have mv := H_move C n i
      rw [if_pos (show (U C n i).Nonempty from ⟨x,hx⟩)] at mv
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨?_,by omega⟩⟩
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨nb,h⟩)
    · apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨nb,h⟩,?_⟩
      intro old
      obtain ⟨z,hz,ey⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp old).1
      have za := ht_step i ey
      have zb := max_le hz i
      omega
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have mono : guards C n ⊆ guards C (n+1) := guard_mono C (Nat.le_succ n)
  rw [Finset.card_sdiff_of_subset mono] at h
  have le := Finset.card_le_card mono
  omega

def gains (C : Finset V) (n : ℕ) (i : Dir) :=
  if (U C n i).Nonempty then boost i (H C (n+1) i) else 0

theorem gain_spec (C : Finset V) (n : ℕ) (i : Dir) :
    b i (H C n i) + gains C n i = b i (H C (n+1) i) := by
  unfold gains boost b
  rw [H_move]
  split <;> split <;> omega

def Expands (C : Finset V) : Prop :=
  ∀ n J, (bulk (U C n) J).card + (∑ i ∈ J, gains C n i) ≤
    (bulk (images (U C n)) J).card

def due (C : Finset V) (J : Finset Dir) (s : Dir → ℕ) (k : ℕ) :=
  (bulk (U C k) (J.filter fun i => s i = k)).card

def credit (C : Finset V) (J : Finset Dir) (s : Dir → ℕ) (n : ℕ) :=
  ∑ i ∈ J, b i (H C (min n (s i)) i)

private theorem credit_add (C : Finset V) (J : Finset Dir) (s : Dir → ℕ) (n : ℕ) :
    credit C J s n + (∑ i ∈ J.filter (fun i => n+1 ≤ s i), gains C n i) =
      credit C J s (n+1) := by
  unfold credit
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  next h =>
    rw [min_eq_left (show n ≤ s i by omega),min_eq_left h]
    exact gain_spec C n i
  next h =>
    rw [min_eq_right (show s i ≤ n by omega),min_eq_right (show s i ≤ n+1 by omega),Nat.add_zero]

private theorem drop (C : Finset V) (J : Finset Dir) (s : Dir → ℕ) (n : ℕ) :
    (bulk (U C n) (J.filter fun i => n ≤ s i)).card ≤
      due C J s n + (bulk (U C n) (J.filter fun i => n+1 ≤ s i)).card := by
  unfold due
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro x hx
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
  rcases eq_or_lt_of_le b with he|hl
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
       ⟨_,Finset.mem_filter.mpr ⟨a,he.symm⟩,hx⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
       ⟨_,Finset.mem_filter.mpr ⟨a,hl⟩,hx⟩)

/-- Each direction is free to stop contributing at an independently chosen turn. -/
theorem track {C : Finset V} (h : Expands C) (J : Finset Dir) (s : Dir → ℕ) (n : ℕ) :
    (J.biUnion start).card + credit C J s n ≤ (guards C n).card +
      (∑ k ∈ Finset.range n, due C J s k) +
      (bulk (U C n) (J.filter fun i => n ≤ s i)).card := by
  induction n with
  | zero =>
    have h₀ : credit C J s 0 = 0 := by
      unfold credit
      apply Finset.sum_eq_zero
      intro i _
      rw [Nat.zero_min,H_zero]
      unfold b
      split <;> rfl
    simpa [h₀] using initial C J
  | succ n ih =>
    have hg := h n (J.filter fun i => n+1 ≤ s i)
    have hnew := new_targets C n (J.filter fun i => n+1 ≤ s i)
    have hcredit := credit_add C J s n
    have hd := drop C J s n
    rw [Finset.sum_range_succ]
    omega

theorem projection {C : Finset V} (h : Expands C) (J : Finset Dir) (s : Dir → ℕ) (n : ℕ)
    (hs : ∀ i ∈ J, s i ≤ n) :
    (J.biUnion start).card + (∑ i ∈ J, b i (H C (s i) i)) ≤
      (guards C n).card + ∑ k ∈ Finset.range (n+1), due C J s k := by
  have htr := track h J s n
  have hcr : credit C J s n = ∑ i ∈ J, b i (H C (s i) i) := by
    exact Finset.sum_congr rfl fun i hi => by rw [min_eq_right (hs _ hi)]
  have hd := drop C J s n
  have hz : (J.filter fun i => n+1 ≤ s i) = ∅ := by
    ext i
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    exact fun x => by have := hs i x.1; omega
  rw [hz] at hd
  simp [bulk] at hd
  unfold bulk at htr
  rw [hcr] at htr
  rw [Finset.sum_range_succ]
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open TwoFan

/-! The six costs satisfy a short recurrence indexed by the number of directions
already stalled, with a one-unit bonus if the three positive directions have
all stalled. No assumption on the order of simultaneous stalls is needed. -/
namespace Order
private def plus (i : Fin 3) : Dir := (i,true)
private def minusD (i : Fin 3) : Dir := (i,false)
private def covered (J : Finset Dir) := (J.biUnion start).card
private def positives (J : Finset Dir) : Prop := ∀ k, plus k ∈ J
private def allpos (J : Finset Dir) : Prop := ∀ i ∈ J, i.2 = true

private theorem startE (k : Fin 3) : e origin k ∈ start (plus k) := by
  refine Finset.mem_filter.mpr ⟨edge _ _,?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
    simp [ht,TwoSite.ht,plus,e]

private theorem startD {i k : Fin 3} (ne : k ≠ i) : e origin k ∈ start (minusD i) := by
  refine Finset.mem_filter.mpr ⟨edge _ _,?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    simp [ht,TwoSite.ht,minusD,e] at ne ⊢

private theorem e_inj : Function.Injective (e origin) := by
  intro i j he
  by_contra hn
  exact TwoFan.ne _ hn he

private theorem full (J : Finset Dir)
    (h : ∀ k, e origin k ∈ J.biUnion start) : 3 ≤ covered J := by
  have hsub : (Finset.univ : Finset (Fin 3)).image (e origin) ⊆ J.biUnion start := by
    intro y hy
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
    exact h k
  have le := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ e_inj,Finset.card_univ,Fintype.card_fin] at le
  exact le

private theorem allE {J : Finset Dir} (h : positives J) : 3 ≤ covered J :=
  full J fun k => Finset.mem_biUnion.mpr ⟨plus k,h k,startE k⟩

private theorem allpos_count {J : Finset Dir} (h : allpos J) : J.card ≤ covered J := by
  refine Finset.card_le_card_of_injOn (fun i => e origin i.1) ?_ ?_
  · rintro ⟨k,p⟩ hk
    have hp : p = true := h _ hk
    subst p
    exact Finset.mem_biUnion.mpr ⟨_,hk,startE k⟩
  · intro i hi j hj hj'
    exact Prod.ext (e_inj hj') ((h i hi).trans (h j hj).symm)

/-- If a negative direction occurs in a set not covering all starts, all
remaining directions are positive: two different negative directions
would together already cover all three starting neighbors. -/
private theorem erase_negative {J : Finset Dir} (sm : covered J < 3) {i : Dir}
    (hi : i ∈ J) (neg : i.2 = false) : allpos (J.erase i) := by
  rcases i with ⟨i,p⟩
  change p = false at neg
  subst p
  rintro ⟨j,q⟩ hj
  obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
  cases q with
  | true => rfl
  | false =>
    apply False.elim
    apply sm.not_ge
    apply full
    intro k
    by_cases h : k = j
    · subst k
      have hn : j ≠ i := fun eq => ne (by rw [eq])
      exact Finset.mem_biUnion.mpr ⟨minusD i,hi,startD hn⟩
    · exact Finset.mem_biUnion.mpr ⟨minusD j,hj,startD h⟩

private theorem two {J : Finset Dir} (h : 2 ≤ J.card) : 2 ≤ covered J := by
  by_cases hp : allpos J
  · exact h.trans (allpos_count hp)
  unfold allpos at hp
  push Not at hp
  obtain ⟨⟨k,p⟩,hk,hp⟩ := hp
  cases p with
  | true => exact False.elim (hp rfl)
  | false =>
    have sub : start (minusD k) ⊆ J.biUnion start :=
      fun _ hy => Finset.mem_biUnion.mpr ⟨_,hk,hy⟩
    refine le_trans ?_ (Finset.card_le_card sub)
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
    · exact Finset.one_lt_card.mpr ⟨e origin 1,startD (by decide),e origin 2,
        startD (by decide),TwoFan.ne _ (by decide)⟩
    · exact Finset.one_lt_card.mpr ⟨e origin 0,startD (by decide),e origin 2,
        startD (by decide),TwoFan.ne _ (by decide)⟩
    · exact Finset.one_lt_card.mpr ⟨e origin 0,startD (by decide),e origin 1,
        startD (by decide),TwoFan.ne _ (by decide)⟩

private theorem four {J : Finset Dir} (h : 4 ≤ J.card) : 3 ≤ covered J := by
  by_contra! sm
  by_cases hp : allpos J
  · have := allpos_count hp
    omega
  unfold allpos at hp
  push Not at hp
  obtain ⟨i,hi,hp⟩ := hp
  have hs := allpos_count (erase_negative sm hi (by simpa using hp))
  rw [Finset.card_erase_of_mem hi] at hs
  have le : covered (J.erase i) ≤ covered J :=
    Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _))
  omega

theorem start_three {J : Finset Dir} (h : 4 ≤ J.card ∨ ∃ s, ∀ i : Fin 3, (i,s) ∈ J) :
    3 ≤ (J.biUnion start).card := by
  rcases h with h | ⟨s,hs⟩
  · exact four h
  cases s with
  | true => exact allE hs
  | false =>
    apply full
    intro k
    obtain ⟨j,hj⟩ := (show ∀ i : Fin 3, ∃ j, i ≠ j by decide) k
    exact Finset.mem_biUnion.mpr ⟨minusD j,hs j,startD hj⟩

def mass (s : Dir → ℕ) (J : Finset Dir) : ℕ := ∑ i ∈ J, b i (s i - 1)

def Timely (s : Dir → ℕ) : Prop :=
  ∀ (J : Finset Dir) (t : ℕ), (∀ i ∈ J, s i ≤ t) →
    (J.biUnion start).card + (∑ i ∈ J, b i (s i - 1)) ≤ t

variable {s : Dir → ℕ}

private theorem peel (bound : Timely s) {J : Finset Dir} (h : 0 < J.card) :
    ∃ i ∈ J, 2 * mass s (J.erase i) + covered J ≤ mass s J + (if i.2 then 1 else 2) := by
  obtain ⟨i,hi,mx⟩ := J.exists_max_image s (Finset.card_pos.mp h)
  have hb : covered J + mass s J ≤ s i := bound J (s i) mx
  have eq : mass s (J.erase i) + b i (s i - 1) = mass s J :=
    Finset.sum_erase_add J (fun j => b j (s j - 1)) hi
  refine ⟨i,hi,?_⟩
  unfold b at eq
  split at eq <;> rename_i hm <;> simp [hm] at eq ⊢ <;> omega

private theorem pair_mass (bound : Timely s) {J : Finset Dir} (h : J.card = 2)
    (hp : allpos J) : 1 ≤ mass s J := by
  obtain ⟨i,hi,le⟩ := peel bound (show 0 < J.card by omega)
  rw [if_pos (hp i hi)] at le
  have := allpos_count hp
  omega

private theorem triple (bound : Timely s) {J : Finset Dir} (h : J.card = 3) :
    1 ≤ mass s J ∧ (positives J → 2 ≤ mass s J) := by
  obtain ⟨i,hi,le⟩ := peel bound (show 0 < J.card by omega)
  have l := two (show 2 ≤ J.card by omega)
  have hh : (J.erase i).card = 2 := by rw [Finset.card_erase_of_mem hi,h]
  have tr : i.2 = false → covered J < 3 → 1 ≤ mass s (J.erase i) :=
    fun hn sm => pair_mass bound hh (erase_negative sm hi hn)
  have positive (hp : positives J) : allpos J := by
    have sub : (Finset.univ : Finset (Fin 3)).image plus ⊆ J := by
      intro j hj
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
      exact hp k
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_image_of_injective _ (show Function.Injective plus by
        intro x y e; exact congrArg Prod.fst e),Finset.card_univ,Fintype.card_fin,h])
    intro j hj
    rw [← eq] at hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
    rfl
  constructor
  · cases hi' : i.2 with
    | true => rw [if_pos hi'] at le; omega
    | false =>
      rw [if_neg (by simp [hi'])] at le
      by_cases sm : covered J < 3
      · have := tr hi' sm
        omega
      · omega
  · intro hp
    have := allE hp
    rw [if_pos (positive hp i hi)] at le
    omega

private theorem extend (bound : Timely s) {J : Finset Dir} {m : ℕ} (h : 4 ≤ J.card)
    (ih : ∀ U : Finset Dir, U.card = J.card-1 →
      m ≤ mass s U ∧ (positives U → m+1 ≤ mass s U)) :
    2 * m + 1 ≤ mass s J ∧ (positives J → 2 * m + 2 ≤ mass s J) := by
  obtain ⟨i,hi,le⟩ := peel bound (show 0 < J.card by omega)
  have lo := four h
  obtain ⟨a,c⟩ := ih (J.erase i) (Finset.card_erase_of_mem hi)
  cases hi' : i.2 with
  | true => rw [if_pos hi'] at le; omega
  | false =>
    rw [if_neg (by simp [hi'])] at le
    refine ⟨by omega,fun hp => ?_⟩
    have hh : positives (J.erase i) := by
      intro k
      apply Finset.mem_erase.mpr
      refine ⟨?_,hp k⟩
      intro e
      rw [← e] at hi'
      contradiction
    have := c hh
    omega

theorem mass_bound (bound : Timely s) : 16 ≤ mass s Finset.univ := by
  have f4 (U : Finset Dir) (h : U.card = 4) :
      3 ≤ mass s U ∧ (positives U → 4 ≤ mass s U) :=
    extend (m := 1) bound (by omega) (fun V e => triple bound (by omega))
  have f5 (U : Finset Dir) (h : U.card = 5) :
      7 ≤ mass s U ∧ (positives U → 8 ≤ mass s U) :=
    extend (m := 3) bound (by omega) (fun V e => f4 V (by omega))
  have h : (Finset.univ : Finset Dir).card = 6 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact (extend (m := 7) bound (show 4 ≤ (Finset.univ : Finset Dir).card by omega)
    (fun U e => f5 U (by omega))).2 (fun _ => Finset.mem_univ _)

end Order

theorem order_bound (T : ℕ) (s : Dir → ℕ) (_pos : ∀ i, 1 ≤ s i)
    (cap : ∀ i, s i ≤ T)
    (bound : ∀ (J : Finset Dir) (t : ℕ), (∀ i ∈ J, s i ≤ t) →
      (J.biUnion start).card + (∑ i ∈ J, b i (s i - 1)) ≤ t) : 19 ≤ T := by
  have hm := Order.mass_bound (s := s) bound
  have hc := Order.allE (J := Finset.univ) (fun _ => Finset.mem_univ _)
  have ht := bound Finset.univ T (fun i _ => cap i)
  unfold Order.mass at hm
  unfold Order.covered at hc
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

theorem expands (C : Finset V) : Expands C := by
  intro n J
  have h := wave_legal C n J
  exact overlap J (U C n) (gains C n) (single_growth h) (shared h) (sparse h)

/-- The guard budget at separately chosen stalls, including stalls after restarts. -/
theorem stopped {C : Finset V} {d : V → ℕ} (s : Clock C d) (fit : Fits C d)
    (J : Finset Dir) (t : Dir → ℕ) (n : ℕ)
    (hs : ∀ i ∈ J, t i ≤ n) (miss : ∀ i ∈ J, ¬(U C (t i) i).Nonempty) :
    (J.biUnion start).card + (∑ i ∈ J, b i (H C (t i) i)) ≤
      min (n+1) (boundary C).card := by
  have h := projection (expands C) J t n hs
  have hz : ∑ k ∈ Finset.range (n+1), due C J t k = 0 := by
    refine Finset.sum_eq_zero fun k _ => Finset.card_eq_zero.mpr ?_
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hij,e⟩ := Finset.mem_filter.mp hi
    subst k
    exact miss _ hij ⟨x,hx⟩
  rw [hz,Nat.add_zero] at h
  have h₁ := Finset.card_le_card (guard_spec s n)
  exact h.trans (h₁.trans (le_min (fit _) (Finset.card_le_card (Finset.filter_subset _ _))))

theorem find_stop {C : Finset V} {d : V → ℕ} (s : Clock C d) (i : Dir) :
    ∃ t : ℕ, 1 ≤ t ∧ H C (t-1) i = t-1 ∧ ¬(U C (t-1) i).Nonempty := by
  by_contra bad
  have step (n : ℕ) : H C n i = n := by
    induction n with
    | zero => exact H_zero C i
    | succ n ih =>
      have h : (U C n i).Nonempty := by
        by_contra miss
        exact bad ⟨n+1,by omega,ih,miss⟩
      rw [H_move,if_pos h,ih]
  let m := C.sup fun x => (ht i x).toNat
  have le : H C (m+1) i ≤ m := by
    apply Finset.sup_mono
    intro x hx
    exact (burn_spec s _ _ hx).1
  rw [step] at le
  omega

theorem first_stalls {C : Finset V} {d : V → ℕ} (s : Best C d) :
    ∃ t : Dir → ℕ, (∀ i, 1 ≤ t i) ∧ (∀ i, H C (t i - 1) i = t i - 1) ∧
    (∀ i, ¬(U C (t i - 1) i).Nonempty) ∧
    (∀ (J : Finset Dir) (n : ℕ), (∀ i ∈ J, t i ≤ n) →
      (J.biUnion start).card + (∑ i ∈ J, b i (t i - 1)) ≤ n) := by
  choose t pos hits miss using find_stop s.toClock
  refine ⟨t,pos,hits,miss,?_⟩
  intro J n hn
  by_cases h : J.Nonempty
  · obtain ⟨i,hi⟩ := h
    have p := (pos i).trans (hn i hi)
    have le := stopped s.toClock s.budget J (fun i => t i - 1) (n-1)
      (fun j hj => Nat.sub_le_sub_right (hn j hj) _) (fun j _ => miss j)
    simp only [hits,Nat.sub_add_cancel p] at le
    exact le.trans (min_le_left _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

theorem longest {C : Finset V} {d : V → ℕ} (s : Best C d) :
    ∃ i : Dir, H C 18 i = 18 := by
  obtain ⟨t,pos,hits,miss,bound⟩ := first_stalls s
  have finite := order_bound (Finset.univ.sup t) t pos
    (fun i => Finset.le_sup (Finset.mem_univ i)) bound
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty t
  rw [eq] at finite
  have rise (n : ℕ) : H C n i ≤ n := by
    induction n with
    | zero => exact (H_zero C i).le
    | succ n ih => exact (H_le C n i).trans (Nat.succ_le_succ ih)
  have tail (m : ℕ) : H C (18+m) i ≤ H C 18 i + m := by
    induction m with
    | zero => simp
    | succ m ih => exact (H_le C (18+m) i).trans (Nat.succ_le_succ ih)
  have he := tail (t i - 1 - 18)
  rw [show 18+(t i - 1 - 18) = t i - 1 by omega,hits] at he
  exact ⟨i,le_antisymm (rise _) (by omega)⟩
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open TwoFan

private theorem geo_forward (x : V) (i : Dir) :
    ∃ y ∈ nbrs x, ht i y = ht i x + 1 := by
  by_contra! h
  have h₀ := h (e x 0) (edge _ _)
  have h₁ := h (e x 1) (edge _ _)
  have h₂ := h (e x 2) (edge _ _)
  rcases x with ⟨a,b,p⟩
  rcases i with ⟨k,sgn⟩
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;>
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
    cases sgn <;> simp [e,ht,TwoSite.ht] at h₀ h₁ h₂ <;> omega

private theorem geo_support (g : V) (i : Dir) : ht i g ≤ (radial g : ℤ) := by
  obtain ⟨a,b,p⟩ := g
  obtain ⟨k,sgn⟩ := i
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    cases sgn <;> simp [radial,axis,TwoSite.ht,ht,abs_eq_max_neg] <;> omega

/-- At any stalled front, there is a guard beyond its current height. -/
theorem geo_at_stall {C : Finset V} {d : V → ℕ} (s : Best C d) (n : ℕ) (i : Dir)
    (miss : ¬(U C n i).Nonempty) :
    ∃ g ∈ boundary C, H C n i + 1 ≤ radial g := by
  obtain ⟨x,hx,hm⟩ := (burn C n).exists_max_image (ht i) ⟨origin, root C n⟩
  have ho : ht i origin = 0 := by simp [ht,TwoSite.ht]
  have hx₀ := hm origin (root C n)
  have he : ht i x = (H C n i : ℤ) := by
    have hi : H C n i ≤ (ht i x).toNat := by
      apply Finset.sup_le
      intro z hz
      have := hm z hz
      omega
    have := max_le hx i
    omega
  obtain ⟨g,hg,hg'⟩ := geo_forward x i
  have near : g ∈ (burn C n).biUnion nbrs := Finset.mem_biUnion.mpr ⟨x,hx,hg⟩
  have hb : g ∉ C := by
    intro h
    apply miss
    have hbg : g ∈ burn C (n+1) := by
      rw [burn]
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨near,h⟩)
    exact ⟨g, Finset.mem_filter.mpr ⟨hbg,hg'.trans (congrArg (· + 1) he)⟩⟩
  have hs := guard_spec s.toClock n (show g ∈ guards C n from Finset.mem_sdiff.mpr ⟨near,hb⟩)
  refine ⟨g,(Finset.mem_filter.mp hs).1,?_⟩
  have hrad := geo_support g i
  omega

/-- The first missed ambient height has a guard at that distance or farther.
The parent attaining the preceding height has at least one forward step,
and any such step inside the region would force the missed advance. -/
theorem geo_limit {C : Finset V} {d : V → ℕ} (s : Best C d) (t : Dir → ℕ)
    (pos : ∀ i, 1 ≤ t i) (hits : ∀ i, H C (t i - 1) i = t i - 1)
    (miss : ∀ i, ¬(U C (t i - 1) i).Nonempty) (i : Dir) :
    ∃ g ∈ boundary C, t i ≤ radial g := by
  obtain ⟨g,hg,hr⟩ := geo_at_stall s (t i - 1) i (miss i)
  rw [hits i,Nat.sub_add_cancel (pos i)] at hr
  exact ⟨g,hg,hr⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

/-! The total height can slow down only when the stalled directions fit
the budget.  Three successive lower bounds with slopes 3, 2, and 1
control the earliest time at which even a complete stall could fit. -/

private theorem speed_limits {h : ℕ → ℕ}
    (budget : ∀ n, h (n+1) - h n ≤ 2 →
      h (n+1) + 3 ≤ (2 + (h (n+1) - h n)) * (n+1)) (n : ℕ) :
    (h (n+1) = h n → h (n+1) + 3 ≤ 2 * (n+1)) ∧
    (h (n+1) = h n + 1 → h (n+1) + 3 ≤ 3 * (n+1)) ∧
    (h (n+1) = h n + 2 → h (n+1) + 3 ≤ 4 * (n+1)) := by
  have step (k : ℕ) (small : k ≤ 2) (inc : h (n+1) = h n + k) :
      h (n+1) + 3 ≤ (2 + k) * (n+1) := by
    have eq : h (n+1) - h n = k := by omega
    have b := budget n (by omega)
    rwa [eq] at b
  exact ⟨step 0 (by decide), step 1 (by decide), step 2 (by decide)⟩

/-- If the total height at time `u` is at least `3*u+a`, then a complete
stall cannot fit before time `4*a+5`, provided `u ≤ a+1`. -/
theorem amplify_general (h : ℕ → ℕ) (mono : ∀ n, h n ≤ h (n+1))
    (budget : ∀ n, h (n+1) - h n ≤ 2 →
      h (n+1) + 3 ≤ (2 + (h (n+1) - h n)) * (n+1))
    (u a t : ℕ) (early : u ≤ a+1) (start : 3*u + a ≤ h u) (le : u ≤ t)
    (stop : h t + 3 ≤ 2*t) : 4*a + 5 ≤ t := by
  have first (n : ℕ) (lo : u ≤ n) (hi : n ≤ a+1) : 3*n + a ≤ h n := by
    induction n, lo using Nat.le_induction with
    | base => exact start
    | succ n _ ih =>
      have p := ih (by omega)
      obtain ⟨z,o,w⟩ := speed_limits budget n
      have := mono n
      omega
  have second (n : ℕ) (lo : a+1 ≤ n) (hi : n ≤ 2*a+2) : 2*n + 2*a+1 ≤ h n := by
    induction n, lo using Nat.le_induction with
    | base =>
      have := first (a+1) early le_rfl
      omega
    | succ n _ ih =>
      have p := ih (by omega)
      obtain ⟨z,o,_⟩ := speed_limits budget n
      have := mono n
      omega
  have third (n : ℕ) (lo : 2*a+2 ≤ n) (hi : n ≤ 4*a+4) : n + 4*a+3 ≤ h n := by
    induction n, lo using Nat.le_induction with
    | base =>
      have := second (2*a+2) (by omega) le_rfl
      omega
    | succ n _ ih =>
      have p := ih (by omega)
      have z := (speed_limits budget n).1
      have := mono n
      omega
  by_contra! lt
  by_cases l : t ≤ a+1
  · have := first t le l
    omega
  by_cases r : t ≤ 2*a+2
  · have := second t (by omega) r
    omega
  have := third t (by omega) (by omega)
  omega

theorem amplify (h : ℕ → ℕ) (mono : ∀ n, h n ≤ h (n+1))
    (budget : ∀ n, h (n+1) - h n ≤ 2 →
      h (n+1) + 3 ≤ (2 + (h (n+1) - h n)) * (n+1))
    (u c t : ℕ) (start : 4*u + c ≤ h u) (le : u ≤ t)
    (stop : h t + 3 ≤ 2*t) : 4*u + 4*c + 5 ≤ t := by
  have := amplify_general h mono budget u (u+c) t (by omega) (by omega) le stop
  omega
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

def totalH (C : Finset V) (n : ℕ) := ∑ i, H C n i

theorem totalH_step (C : Finset V) (n : ℕ) :
    totalH C (n+1) = totalH C n +
      (Finset.univ.filter fun i => (U C n i).Nonempty).card := by
  unfold totalH
  simp_rw [H_move]
  rw [Finset.sum_add_distrib,←Finset.sum_filter]
  simp

theorem totalH_mono (C : Finset V) (n : ℕ) : totalH C n ≤ totalH C (n+1) := by
  rw [totalH_step]
  omega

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

variable {C : Finset V} {d : V → ℕ}

private theorem height_by_time (C : Finset V) (n : ℕ) (i : Dir) : H C n i ≤ n := by
  induction n with
  | zero => exact (H_zero C i).le
  | succ n ih => exact (H_le C n i).trans (Nat.succ_le_succ ih)

/-- Any set of at least four stalled directions has enough starting
neighbors to absorb the three possible rounding losses. -/
private theorem stalled_budget (s : Best C d) (J : Finset Dir) (n : ℕ) (size : 4 ≤ J.card)
    (miss : ∀ i ∈ J, ¬(U C n i).Nonempty) :
    (∑ i ∈ J, H C n i) + 3 ≤ 2 * min (n+1) (boundary C).card := by
  have bd := stopped s.toClock s.budget J (fun _ => n) n (fun _ _ => le_rfl) miss
  have cov := Order.start_three (Or.inl size)
  have un := unround J (H C n)
  omega

theorem totalH_budget (s : Best C d) (n : ℕ) :
    totalH C (n+1) - totalH C n ≤ 2 →
    totalH C (n+1) + 3 ≤ (2 + (totalH C (n+1) - totalH C n)) * (n+1) := by
  let A := Finset.univ.filter fun i => (U C n i).Nonempty
  let J := Finset.univ.filter fun i => ¬(U C n i).Nonempty
  have diff : totalH C (n+1) - totalH C n = A.card := by
    rw [totalH_step, Nat.add_sub_cancel_left]
  rw [diff,Nat.add_mul]
  intro small
  have card : A.card + J.card = 6 := by
    have z := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Dir)
      (fun i => (U C n i).Nonempty) (fun _ => (1 : ℕ))
    simpa [A,J,Dir,Fintype.card_prod] using z
  have miss (i : Dir) (hi : i ∈ J) : ¬(U C n i).Nonempty := (Finset.mem_filter.mp hi).2
  have bd := stalled_budget s J n (by omega) miss
  have split : (∑ i ∈ A, H C (n+1) i) + (∑ i ∈ J, H C (n+1) i) = totalH C (n+1) :=
    Finset.sum_filter_add_sum_filter_not _ (fun i => (U C n i).Nonempty) _
  have eq : ∑ i ∈ J, H C (n+1) i = ∑ i ∈ J, H C n i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [H_move,if_neg (miss i hi),Nat.add_zero]
  have cap : ∑ i ∈ A, H C (n+1) i ≤ A.card * (n+1) := by
    calc
      _ ≤ ∑ _i ∈ A, (n+1) := Finset.sum_le_sum fun i _ => height_by_time C (n+1) i
      _ = _ := by simp
  omega

private theorem eventual_pause (s : Best C d) (n : ℕ) :
    ∃ m ≥ n, totalH C (m+1) = totalH C m := by
  let maxH (i : Dir) := C.sup fun x => (ht i x).toNat
  let M := ∑ i, maxH i
  have bounded (k : ℕ) : totalH C k ≤ M := by
    refine Finset.sum_le_sum fun i _ => ?_
    apply Finset.sup_mono
    intro x hx
    exact (burn_spec s.toClock _ _ hx).1
  by_contra! moves
  have lower (j : ℕ) : j ≤ totalH C (n+j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have h₁ := totalH_mono C (n+j)
      have h₂ := moves (n+j) (by omega)
      rw [← Nat.add_assoc]
      omega
  have := lower (M+1)
  have := bounded (n+(M+1))
  omega

theorem totalH_limit (s : Best C d) (n : ℕ) :
    totalH C n + 3 ≤ 2 * (boundary C).card := by
  obtain ⟨m,hm,eq⟩ := eventual_pause s n
  have monotone : Monotone (totalH C) := monotone_nat_of_le_succ (totalH_mono C)
  have miss (i : Dir) (_ : i ∈ (Finset.univ : Finset Dir)) : ¬(U C m i).Nonempty := by
    intro hx
    have l : 0 < (Finset.univ.filter fun i => (U C m i).Nonempty).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
    rw [totalH_step] at eq
    omega
  have bd : totalH C m + 3 ≤ 2 * min (m+1) (boundary C).card :=
    stalled_budget s Finset.univ m (by simp [Dir,Fintype.card_prod]) miss
  have := monotone hm
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

/-- First stall of a chosen direction after an arbitrary observation time.
Its lag at that stall is exactly the lag at observation time. -/
theorem next_stall {C : Finset V} {d : V → ℕ} (s : Clock C d) (u : ℕ) (i : Dir) :
    ∃ t : ℕ, u ≤ t ∧ H C t i + u = H C u i + t ∧ ¬(U C t i).Nonempty := by
  by_contra bad
  have step (n : ℕ) : H C (u+n) i = H C u i + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have moves : (U C (u+n) i).Nonempty := by
        by_contra miss
        exact bad ⟨u+n,by omega,by omega,miss⟩
      rw [← Nat.add_assoc, H_move, if_pos moves, ih, Nat.add_assoc]
  let m := C.sup fun x => (ht i x).toNat
  have le : H C (u+(m+1)) i ≤ m := by
    apply Finset.sup_mono
    intro x hx
    exact (burn_spec s _ _ hx).1
  rw [step] at le
  omega

namespace Moving
private def weight (f : Dir → ℕ) (J : Finset Dir) := ∑ i ∈ J, f i

private theorem peel (t q δ : Dir → ℕ)
    (cost : ∀ J : Finset Dir, ∀ n : ℕ, 4 ≤ J.card → (∀ i ∈ J, t i ≤ n) →
      weight q J + 2 ≤ n)
    (rise : ∀ i, t i ≤ 2 * q i + δ i)
    (J : Finset Dir) (size : 4 ≤ J.card) :
    ∃ i ∈ J, (J.erase i).card = J.card - 1 ∧
      (∀ k ∈ J, t k ≤ t i) ∧ weight q J + 2 ≤ t i ∧
      2 * weight q (J.erase i) + 2 ≤ weight q J + δ i ∧
      weight δ (J.erase i) + δ i = weight δ J := by
  obtain ⟨i,hi,mx⟩ := J.exists_max_image t (Finset.card_pos.mp (by omega))
  have pay := cost J (t i) size mx
  refine ⟨i,hi,Finset.card_erase_of_mem hi,mx,pay,?_,Finset.sum_erase_add J δ hi⟩
  have split : weight q (J.erase i) + q i = weight q J := Finset.sum_erase_add J q hi
  have := rise i
  omega

/-- Peel the last three of the six stalls in reverse order. At each peel
the earlier costs double, and the deficits of the last two directions
carry smaller coefficients. -/
private theorem latest (t q δ : Dir → ℕ) (u a : ℕ)
    (lag : weight δ Finset.univ + a ≤ 3*u + 3)
    (after : ∀ i, u ≤ t i) (rise : ∀ i, t i ≤ 2 * q i + δ i)
    (cost : ∀ J : Finset Dir, ∀ n : ℕ, 4 ≤ J.card → (∀ i ∈ J, t i ≤ n) →
      weight q J + 2 ≤ n) :
    ∃ i j, i ≠ j ∧ t j ≤ t i ∧
      4*a + 4 + 3 * δ i + 2 * δ j ≤ t i ∧ 2*a + 2 + δ j ≤ t j := by
  have size : (Finset.univ : Finset Dir).card = 6 := by simp [Dir,Fintype.card_prod]
  obtain ⟨i,_,c5,mx,l6,p6,s6⟩ := peel t q δ cost rise Finset.univ (by omega)
  obtain ⟨j,hj,c4,_,l5,p5,s5⟩ := peel t q δ cost rise (Finset.univ.erase i) (by omega)
  obtain ⟨k,_,c3,_,_,p4,s4⟩ := peel t q δ cost rise ((Finset.univ.erase i).erase j) (by omega)
  let J := ((Finset.univ.erase i).erase j).erase k
  have triple : 3*u ≤ 2 * weight q J + weight δ J := by
    have l : ∑ _i ∈ J, u ≤ ∑ i ∈ J, (q i + q i + δ i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := after i
      have := rise i
      omega
    have eq : J.card = 3 := by unfold J; omega
    rw [Finset.sum_const,eq,Finset.sum_add_distrib,Finset.sum_add_distrib] at l
    simp at l
    unfold weight
    omega
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
  refine ⟨i,j,hne.symm,mx j hj',?_⟩
  unfold J at triple
  constructor <;> omega

end Moving

variable {C : Finset V} {d : V → ℕ}

/-- A large sum of heights at earlier time `u` forces a single later
stall at large height.  Even if the last front was already lagging at
time `u`, its lag is more than paid for by the other five directions. -/
theorem moving_pair (s : Best C d) (u a : ℕ) (start : 3*u+a ≤ totalH C u) :
    ∃ n i j, i ≠ j ∧ ¬(U C n i).Nonempty ∧ 4*a+4 ≤ H C n i ∧
      2*a+2 ≤ H C n j ∧ (4*a+6 ≤ H C n i ∨ i.2 = true ∧ j.2 = true) := by
  choose t after hit miss using next_stall s.toClock u
  let q (i : Dir) := b i (H C (t i) i)
  let δ (i : Dir) := (u - H C u i) + if i.2 = false then 1 else 0
  have ht (n : ℕ) (i : Dir) : H C n i ≤ n := by
    induction n with
    | zero => exact (H_zero C i).le
    | succ n ih => exact (H_le C n i).trans (Nat.succ_le_succ ih)
  have lag : Moving.weight δ Finset.univ + a ≤ 3*u + 3 := by
    have eq : (∑ i : Dir, (u - H C u i)) + totalH C u = 6*u := by
      unfold totalH
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ _i : Dir, u := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (ht _ _)
        _ = _ := by simp [Dir,Fintype.card_prod]
    have three : (∑ i : Dir, if i.2 = false then 1 else 0) ≤ (3 : ℕ) := by decide
    unfold Moving.weight δ
    rw [Finset.sum_add_distrib]
    omega
  have rise (i : Dir) : t i ≤ 2 * q i + δ i := by
    have := ht u i
    have := hit i
    unfold q b δ
    cases i.2 <;> simp <;> omega
  have cost (J : Finset Dir) (n : ℕ) (size : 4 ≤ J.card) (mx : ∀ i ∈ J, t i ≤ n) :
      Moving.weight q J + 2 ≤ n := by
    have l := stopped s.toClock s.budget J t n mx (fun i _ => miss i)
    have := Order.start_three (Or.inl size)
    unfold Moving.weight q
    omega
  obtain ⟨i,j,ne,le,hi,hj⟩ := Moving.latest t q δ u a lag after rise cost
  refine ⟨t i,i,j,ne,miss i,?_⟩
  have step : H C (t j) j ≤ H C (t i) j := Finset.sup_mono (burn_mono C le)
  have := hit i
  have := hit j
  unfold δ at hi hj
  cases hi' : i.2 <;> cases hj' : j.2 <;> simp [hi',hj'] at hi hj ⊢ <;> omega

theorem moving_stall (s : Best C d) (u a : ℕ) (start : 3*u+a ≤ totalH C u) :
    ∃ n i, ¬(U C n i).Nonempty ∧ 4*a+4 ≤ H C n i := by
  obtain ⟨n,i,j,_,miss,hi,_⟩ := moving_pair s u a start
  exact ⟨n,i,miss,hi⟩

theorem moving_bound (s : Best C d) (u a c : ℕ) (start : 3*u+a ≤ totalH C u)
    (guard : ∀ y ∈ boundary C, radial y + c ≤ (boundary C).card) :
    4*a + 5 + c ≤ (boundary C).card := by
  obtain ⟨n,i,miss,hi⟩ := moving_stall s u a start
  obtain ⟨g,hg,l⟩ := geo_at_stall s n i miss
  have := guard g hg
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
namespace Twin

variable {C : Finset V} {d : V → ℕ}

/-- Advance until every reachable vertex has burned. -/
private theorem full_burn (s : Clock C d) (n : ℕ) :
    ∃ m ≥ n, burn C m = burn C (m+1) := by
  by_contra! h
  have lower (k : ℕ) : k ≤ (burn C (n+k)).card := by
    induction k with
    | zero => omega
    | succ k ih =>
      have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨burn_mono C (Nat.le_succ (n+k)),h _ (by omega)⟩)
      rw [← Nat.add_assoc]
      simp only [Nat.succ_eq_add_one] at lt
      omega
  have sub : burn C (n+(C.card+1)) ⊆ C := fun x hx => (burn_spec s _ _ hx).1
  have := Finset.card_le_card sub
  have := lower (C.card+1)
  omega

private theorem restricted (s : Best C d) (m : ℕ) (eq : burn C m = burn C (m+1)) :
    Clock (burn C m) d ∧ Fits (burn C m) d := by
  have sub : burn C m ⊆ C := fun x hx => (burn_spec s.toClock _ _ hx).1
  have bd : boundary (burn C m) ⊆ boundary C := by
    intro y hy
    obtain ⟨near,out⟩ := Finset.mem_sdiff.mp hy
    refine Finset.mem_sdiff.mpr
      ⟨Finset.biUnion_subset_biUnion_of_subset_left _ sub near,fun mem => out ?_⟩
    rw [eq,burn]
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨near,mem⟩)
  refine ⟨⟨root _ _,s.zero,fun x hx => s.step _ (sub hx)⟩,?_⟩
  exact fun t => (Finset.card_le_card (Finset.filter_subset_filter _ bd)).trans (s.budget t)

private theorem final_charge (s : Best C d) (m : ℕ) (eq : burn C m = burn C (m+1)) :
    3 + (∑ l, b l (H C m l)) ≤ (boundary C).card := by
  have no (i : Dir) (_ : i ∈ (Finset.univ : Finset Dir)) : ¬(U C m i).Nonempty := by
    rintro ⟨x,hx⟩
    obtain ⟨mem,val⟩ := Finset.mem_filter.mp hx
    rw [← eq] at mem
    have := max_le mem i
    omega
  have st := stopped s.toClock s.budget Finset.univ (fun _ => m) m (fun _ _ => le_rfl) no
  have cov := Order.start_three (J := Finset.univ) (Or.inr ⟨true,fun _ => Finset.mem_univ _⟩)
  omega

private theorem plus_axis {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (x : V) :
    axis i x + axis j x + axis k x = x.2.2.val := by
  have permutations :
      (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=2 ∧ k=1) ∨
      (i=1 ∧ j=0 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨
      (i=2 ∧ j=0 ∧ k=1) ∨ (i=2 ∧ j=1 ∧ k=0) := by
    revert i j k
    decide
  rcases permutations with h|h|h|h|h|h <;>
    rcases h with ⟨rfl,rfl,rfl⟩ <;> simp [axis] <;> omega

private theorem adjacent_charge (m : ℕ) {i j k : Fin 3}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    H C m (i,true) ≤ 2 * (b (j,false) (H C m (j,false)) +
      b (k,false) (H C m (k,false))) + 1 := by
  apply Finset.sup_le
  intro x hx
  have l := max_le hx (j,false)
  have r := max_le hx (k,false)
  have := plus_axis ij ik jk x
  simp [ht,b,Wedge.proj] at l r ⊢
  omega

private theorem wedge_charge (m : ℕ) (clock : Clock (burn C m) d) (fit : Fits (burn C m) d)
    {i k : Fin 3} (ik : i ≠ k) :
    1 ≤ b (i,false) (H C m (i,false)) + b (k,true) (H C m (k,true)) := by
  by_contra! low
  apply no_wedge clock fit ik.symm
  · intro x hx
    have l := max_le hx (k,true)
    simp [ht,b,Wedge.proj] at low l
    omega
  · intro x hx
    have l := max_le hx (i,false)
    simp [ht,b,Wedge.proj] at low l
    omega

theorem positive_pair (s : Best C d) (n a : ℕ) {i j : Fin 3} (ij : i ≠ j)
    (hi : 4*a+4 ≤ H C n (i,true)) (hj : 2*a+2 ≤ H C n (j,true)) :
    5*a+9 ≤ (boundary C).card := by
  obtain ⟨m,le,eq⟩ := full_burn s.toClock n
  obtain ⟨k,ik,jk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    exact (show ∀ x y : Fin 3, ∃ z, x ≠ z ∧ y ≠ z by decide) i j
  obtain ⟨clock,fit⟩ := restricted s m eq
  have adj := adjacent_charge (C := C) m ij ik jk
  have wedge := wedge_charge m clock fit ik
  have top : 2*a+2 ≤ b (i,true) (H C m (i,true)) := by
    have ht : 4*a+4 ≤ H C m (i,true) := hi.trans (Finset.sup_mono (burn_mono C le))
    simp [b]
    omega
  have next : a+1 ≤ b (j,true) (H C m (j,true)) := by
    have ht : 2*a+2 ≤ H C m (j,true) := hj.trans (Finset.sup_mono (burn_mono C le))
    simp [b]
    omega
  have ht : 4*a+4 ≤ H C m (i,true) := hi.trans (Finset.sup_mono (burn_mono C le))
  have all : (Finset.univ : Finset Dir) =
      {(i,true),(j,true),(k,true),(i,false),(j,false),(k,false)} := by
    ext ⟨l,p⟩
    cases p <;> simp <;> omega
  have bound := final_charge s m eq
  rw [all] at bound
  simp [ij,ik,jk] at bound
  omega

end Twin

theorem moving_pair_bound {C : Finset V} {d : V → ℕ} (s : Best C d) (u a c : ℕ)
    (start : 3*u+a ≤ totalH C u)
    (guard : ∀ y ∈ boundary C, radial y + c ≤ (boundary C).card) :
    min (4*a+7+c) (5*a+9) ≤ (boundary C).card := by
  obtain ⟨n,⟨i,p⟩,⟨j,q⟩,ne,miss,hi,hj,alt⟩ := moving_pair s u a start
  rcases alt with boost | ⟨hp,hq⟩
  · obtain ⟨g,hg,l⟩ := geo_at_stall s n (i,p) miss
    have := guard g hg
    omega
  · change p = true at hp
    change q = true at hq
    subst p q
    have ij : i ≠ j := by rintro rfl; contradiction
    have := Twin.positive_pair s n a ij hi hj
    omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn
namespace Front

/-- Consecutive directions of the hexagon. -/
def Adj (i j : Dir) : Prop := i.1 ≠ j.1 ∧ i.2 ≠ j.2

theorem Adj.symm {i j : Dir} (a : Adj i j) : Adj j i := ⟨a.1.symm, a.2.symm⟩

def sign (i : Dir) : ℤ := if i.2 then 1 else -1

def miss (H : Dir → ℕ) (p : ℕ) (i : Dir) : ℤ := if H i % 2 = p then 0 else 1

/-- Twice the number of available sites on the line at the prescribed parity. -/
def cap2 (H : Dir → ℕ) (p : ℕ) (i j k : Dir) : ℤ :=
  2 + (H j : ℤ) + (H k : ℤ) - (H i : ℤ) - sign i * (p : ℤ) - miss H p j - miss H p k

theorem face_parity (i : Dir) (x : V) : ht i x % 2 = (x.2.2.val : ℤ) := by
  obtain ⟨a,s⟩ := i
  cases s <;> simp only [ht,TwoSite.ht] <;> split_ifs <;> omega

set_option maxHeartbeats 800000 in
theorem face_identity {i j k : Dir} (a : Adj i j) (b : Adj i k) (c : j ≠ k) (x : V) :
    ht i x + sign i * (x.2.2.val : ℤ) = ht j x + ht k x := by
  obtain ⟨i,s⟩ := i
  obtain ⟨j,t⟩ := j
  obtain ⟨k,u⟩ := k
  have neq : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    cases s <;> cases t <;> cases u <;> simp [Adj] at a b c <;> exact ⟨a,b,c⟩
  have enum : ∀ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k → (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
    intro i j k d
    omega
  have ord := enum i j k neq
  cases s <;> cases t <;> cases u <;> simp [Adj] at a b <;>
    rcases ord with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp [ht,TwoSite.ht,sign] <;> omega

theorem corner_unique {i j : Dir} (a : Adj i j) {x y : V}
    (p : x.2.2.val = y.2.2.val) (hi : ht i x = ht i y) (hj : ht j x = ht j y) :
    x = y := by
  obtain ⟨i,s⟩ := i
  obtain ⟨j,t⟩ := j
  have ij : i ≠ j := a.1
  obtain ⟨u,v,r⟩ := x
  obtain ⟨u',v',r'⟩ := y
  have h₁ : TwoSite.ht i (u,v,r) = TwoSite.ht i (u',v',r') := by
    cases s <;> simpa [ht] using hi
  have h₂ : TwoSite.ht j (u,v,r) = TwoSite.ht j (u',v',r') := by
    cases t <;> simpa [ht] using hj
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
    simp [TwoSite.ht] at h₁ h₂ p ⊢ <;> omega

/-- Subtract a vacant endpoint only when its parity would have allowed occupancy. -/
noncomputable def vacant (U : Dir → Finset V) (H : Dir → ℕ) (p : ℕ) (i j : Dir) : ℤ := by
  classical
  exact if H j % 2 = p ∧ ¬ ∃ x ∈ U i, ht j x = (H j : ℤ) then 1 else 0

theorem vacant_nonneg (U : Dir → Finset V) (H : Dir → ℕ) (p : ℕ) (i j : Dir) :
    0 ≤ vacant U H p i j := by unfold vacant; split <;> omega

variable {U : Dir → Finset V} {H : Dir → ℕ} {p : ℕ}

private theorem endpoint_bound (h : Legal Finset.univ U H p) (i j : Dir)
    {x : V} (hx : x ∈ U i) :
    ht j x ≤ (H j : ℤ) - miss H p j - 2 * vacant U H p i j := by
  have u := h i (Finset.mem_univ _) x hx
  have lim := u.2.2.2 j (Finset.mem_univ _)
  have par := face_parity j x
  rw [u.1] at par
  unfold miss vacant
  split
  · rename_i hp
    split
    · rename_i v
      have ne : ht j x ≠ (H j : ℤ) := fun e => v.2 ⟨x,hx,e⟩
      omega
    · omega
  · rename_i hp
    split
    · rename_i v
      exact (hp v.1).elim
    · omega

theorem capacity_with_endpoints (h : Legal Finset.univ U H p) (i j k : Dir)
    (a : Adj i j) (b : Adj i k) (c : j ≠ k) (act : (U i).Nonempty) :
    2 * ((U i).card : ℤ) + 2 * (vacant U H p i j + vacant U H p i k) ≤ cap2 H p i j k := by
  let upper := (H j : ℤ) - miss H p j - 2 * vacant U H p i j
  let lower := (H i : ℤ) + sign i * (p : ℤ) -
    ((H k : ℤ) - miss H p k - 2 * vacant U H p i k)
  have bounds (x : V) (hx : x ∈ U i) : lower ≤ ht j x ∧ ht j x ≤ upper := by
    have u := h i (Finset.mem_univ _) x hx
    have eq := face_identity a b c x
    rw [u.2.1,u.1] at eq
    have e := endpoint_bound h i k hx
    exact ⟨by unfold lower; omega, endpoint_bound h i j hx⟩
  have size : (U i).card ≤ (Finset.range (((upper-lower)/2 + 1).toNat)).card := by
    refine Finset.card_le_card_of_injOn (fun x => ((ht j x - lower)/2).toNat) ?_ ?_
    · intro x hx
      have q := bounds x hx
      apply Finset.mem_range.mpr
      dsimp only
      omega
    · intro x hx y hy e
      have q := bounds x hx
      have r := bounds y hy
      have ux := h i (Finset.mem_univ _) x hx
      have uy := h i (Finset.mem_univ _) y hy
      have px := face_parity j x
      have py := face_parity j y
      rw [ux.1] at px
      rw [uy.1] at py
      dsimp at e
      exact corner_unique a (ux.1.trans uy.1.symm) (ux.2.1.trans uy.2.1.symm) (by omega)
  rw [Finset.card_range] at size
  obtain ⟨x,hx⟩ := act
  have fit := bounds x hx
  unfold cap2
  dsimp only [lower,upper] at size fit
  omega

theorem capacity (h : Legal Finset.univ U H p) (i j k : Dir)
    (a : Adj i j) (b : Adj i k) (c : j ≠ k) (act : (U i).Nonempty) :
    2 * ((U i).card : ℤ) ≤ cap2 H p i j k := by
  have bnd := capacity_with_endpoints h i j k a b c act
  have ej := vacant_nonneg U H p i j
  have ek := vacant_nonneg U H p i k
  omega

theorem active_parity (h : Legal Finset.univ U H p) (i : Dir) (act : (U i).Nonempty) :
    H i % 2 = p := by
  obtain ⟨x,hx⟩ := act
  have u := h i (Finset.mem_univ _) x hx
  have he := face_parity i x
  rw [u.1, u.2.1] at he
  omega

/-- If the endpoint is used on both sides it is a shared point. Otherwise
    the interval estimate of at least one of the sides saves an endpoint. -/
theorem corner_saving (h : Legal Finset.univ U H p) (i j : Dir) (a : Adj i j)
    (ui : (U i).Nonempty) (uj : (U j).Nonempty) :
    1 ≤ vacant U H p i j + vacant U H p j i + ((U i ∩ U j).card : ℤ) := by
  have e1 := vacant_nonneg U H p i j
  have e2 := vacant_nonneg U H p j i
  by_cases e : ∃ x ∈ U i, ht j x = (H j : ℤ)
  · by_cases f : ∃ y ∈ U j, ht i y = (H i : ℤ)
    · obtain ⟨x,hx,ex⟩ := e
      obtain ⟨y,hy,ey⟩ := f
      have ux := h i (Finset.mem_univ _) x hx
      have uy := h j (Finset.mem_univ _) y hy
      have eq := corner_unique a (ux.1.trans uy.1.symm)
        (ux.2.1.trans ey.symm) (ex.trans uy.2.1.symm)
      subst y
      have pos : 0 < (U i ∩ U j).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx,hy⟩⟩
      omega
    · have one : vacant U H p j i = 1 := by
        unfold vacant
        rw [if_pos ⟨active_parity h i ui,f⟩]
      omega
  · have one : vacant U H p i j = 1 := by
      unfold vacant
      rw [if_pos ⟨active_parity h j uj,e⟩]
    omega

theorem capacity_pair (h : Legal Finset.univ U H p) (i j k l : Dir)
    (ij : Adj i j) (ik : Adj i k) (jl : Adj j l) (jk : j ≠ k) (il : i ≠ l)
    (ui : (U i).Nonempty) (uj : (U j).Nonempty) :
    2 * ((U i ∪ U j).card : ℤ) + 2 ≤ cap2 H p i j k + cap2 H p j i l := by
  have bi := capacity_with_endpoints h i j k ij ik jk ui
  have bj := capacity_with_endpoints h j i l ij.symm jl il uj
  have c := corner_saving h i j ij ui uj
  have vi := vacant_nonneg U H p i k
  have vj := vacant_nonneg U H p j l
  have e := Finset.card_union_add_card_inter (U i) (U j)
  omega

theorem capacity_triple (h : Legal Finset.univ U H p) (i j k l m : Dir)
    (ij : Adj i j) (jk : Adj j k) (il : Adj i l) (km : Adj k m)
    (jl : j ≠ l) (ik : i ≠ k) (jm : j ≠ m)
    (ui : (U i).Nonempty) (uj : (U j).Nonempty) (uk : (U k).Nonempty) :
    2 * ((U i ∪ U j ∪ U k).card : ℤ) + 4 ≤
      cap2 H p i j l + cap2 H p j i k + cap2 H p k j m := by
  have bi := capacity_with_endpoints h i j l ij il jl ui
  have bj := capacity_with_endpoints h j i k ij.symm jk ik uj
  have bk := capacity_with_endpoints h k j m jk.symm km jm uk
  have c := corner_saving h i j ij ui uj
  have d := corner_saving h j k jk uj uk
  have vi := vacant_nonneg U H p i l
  have vk := vacant_nonneg U H p k m
  have e := Finset.card_union_add_card_inter (U i) (U j)
  have f := Finset.card_union_add_card_inter (U i ∪ U j) (U k)
  have g : (U j ∩ U k).card ≤ ((U i ∪ U j) ∩ U k).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hj,hk⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hj,hk⟩
  omega

/-- The terms of twice the projection inequality after subtracting front sizes. -/
def riseCharge (H : Dir → ℕ) (p : ℕ) (i j k : Dir) : ℤ :=
  2 * (H i : ℤ) - (H j : ℤ) - (H k : ℤ) - (if i.2 then 2 else 4)
    + miss H p j + miss H p k

def stallCharge (H : Dir → ℕ) (i : Dir) : ℤ :=
  (H i : ℤ) + sign i * ((H i % 2 : ℕ) : ℤ)

theorem riseCharge_eq (h : Legal Finset.univ U H p) (i j k : Dir) (ui : (U i).Nonempty) :
    riseCharge H p i j k + cap2 H p i j k = 2 * (b i (H i - 1) : ℤ) := by
  have par := active_parity h i ui
  obtain ⟨x,hx⟩ := ui
  have pos := (h i (Finset.mem_univ _) x hx).2.2.1
  cases e : i.2 <;> simp [riseCharge, cap2, sign, b, e] <;> omega

theorem stallCharge_eq (H : Dir → ℕ) (i : Dir) :
    stallCharge H i = 2 * (b i (H i) : ℤ) := by
  cases e : i.2 <;> simp [stallCharge, sign, b, e] <;> omega

theorem riseCharge_le (h : Legal Finset.univ U H p) (i j k : Dir)
    (a : Adj i j) (b' : Adj i k) (c : j ≠ k) (ui : (U i).Nonempty) :
    riseCharge H p i j k + 2 * ((U i).card : ℤ) ≤ 2 * (b i (H i - 1) : ℤ) := by
  have e := riseCharge_eq h i j k ui
  have f := capacity h i j k a b' c ui
  omega

end Front
end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

/-- A turn is indexed by the number of spreads preceding it. -/
def charge (C : Finset V) (n : ℕ) (i j k : Dir) : ℤ :=
  if (U C n i).Nonempty then riseCharge (H C (n+1)) ((n+1)%2) i j k
    else stallCharge (H C (n+1)) i

theorem charge_le (C : Finset V) (n : ℕ) (i j k : Dir)
    (a : Adj i j) (b' : Adj i k) (c : j ≠ k) :
    charge C n i j k + 2 * ((U C n i).card : ℤ) ≤ 2 * (b i (H C n i) : ℤ) := by
  have mv := H_move C n i
  unfold charge
  by_cases ui : (U C n i).Nonempty
  · rw [if_pos ui] at mv ⊢
    have e := riseCharge_le (wave_legal C n Finset.univ) i j k a b' c ui
    rw [mv, Nat.add_sub_cancel] at e
    exact e
  · rw [if_neg ui] at mv ⊢
    rw [stallCharge_eq, mv, Nat.add_zero, Finset.not_nonempty_iff_eq_empty.mp ui, Finset.card_empty]
    omega

theorem projection_separate {C : Finset V} (h : Expands C) (J : Finset Dir)
    (s : Dir → ℕ) (n : ℕ) (hs : ∀ i ∈ J, s i ≤ n) :
    (J.biUnion start).card + (∑ i ∈ J, b i (H C (s i) i)) ≤
      (guards C n).card + ∑ i ∈ J, (U C (s i) i).card := by
  refine (projection h J s n hs).trans (Nat.add_le_add_left ?_ _)
  have upper (k : ℕ) : due C J s k ≤ ∑ i ∈ J, if s i = k then (U C k i).card else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.card_biUnion_le
  refine (Finset.sum_le_sum (s := Finset.range (n+1)) (fun k _ => upper k)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem (s i) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hs i hi)))]
  · simp
  · intro k hk ne
    rw [if_neg ne.symm]

private theorem twice_nat_sum (J : Finset Dir) (f : Dir → ℕ) :
    (∑ i ∈ J, 2 * (f i : ℤ)) = 2 * ((∑ i ∈ J, f i : ℕ) : ℤ) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
    omega

theorem projection_charge {C : Finset V} (h : Expands C) (J : Finset Dir)
    (s : Dir → ℕ) (n : ℕ) (hs : ∀ i ∈ J, s i ≤ n) (l r : Dir → Dir)
    (adj : ∀ i ∈ J, Adj i (l i) ∧ Adj i (r i) ∧ l i ≠ r i) :
    2 * ((J.biUnion start).card : ℤ) + (∑ i ∈ J, charge C (s i) i (l i) (r i)) ≤
      2 * ((guards C n).card : ℤ) := by
  have pr := projection_separate h J s n hs
  have terms := Finset.sum_le_sum (s := J) (fun i hi =>
    charge_le C (s i) i (l i) (r i) (adj i hi).1 (adj i hi).2.1 (adj i hi).2.2)
  rw [Finset.sum_add_distrib, twice_nat_sum, twice_nat_sum] at terms
  omega

/-- The largest charge available to one direction through turn n+1. -/
def bestCharge (C : Finset V) (n : ℕ) (i j k : Dir) : ℤ :=
  (Finset.range (n+1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun m => charge C m i j k)

/-- Independent best stopping times for all directions in the chosen set. -/
theorem projection_best {C : Finset V} {d : V → ℕ} (clock : Clock C d) (fit : Fits C d)
    (J : Finset Dir) (size : 4 ≤ J.card ∨ ∃ s, ∀ i : Fin 3, (i,s) ∈ J)
    (n : ℕ) (l r : Dir → Dir)
    (adj : ∀ i ∈ J, Adj i (l i) ∧ Adj i (r i) ∧ l i ≠ r i) :
    6 + (∑ i ∈ J, bestCharge C n i (l i) (r i)) ≤ 2 * ((n+1 : ℕ) : ℤ) := by
  have pick (i : Dir) : ∃ k ∈ Finset.range (n+1),
      bestCharge C n i (l i) (r i) = charge C k i (l i) (r i) :=
    Finset.exists_mem_eq_sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ _
  choose s hs val using pick
  have cost := projection_charge (expands C) J s n
    (fun i _ => Nat.le_of_lt_succ (Finset.mem_range.mp (hs i))) l r adj
  have init := Order.start_three size
  have budget := (Finset.card_le_card (guard_spec clock n)).trans (fit _)
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ J) => val i)]
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

/-- Sum over stopping groups. A term counts only the union of newly burnt
    vertices among the directions that stop at that turn. -/
def paid (C : Finset V) (s : Dir → ℕ) (n : ℕ) (J : Finset Dir) : ℕ :=
  ∑ k ∈ Finset.range (n+1), due C J s k

/-- A lower bound on the net doubled projection contribution of J. -/
def Packet (C : Finset V) (s : Dir → ℕ) (n : ℕ) (J : Finset Dir) (z : ℤ) : Prop :=
  z + 2 * (paid C s n J : ℤ) ≤ 2 * ((∑ i ∈ J, b i (H C (s i) i) : ℕ) : ℤ)

variable {C : Finset V} {s : Dir → ℕ} {n : ℕ} {J K : Finset Dir} {a z : ℤ}

theorem Packet.join (p : Packet C s n J a) (q : Packet C s n K z) (d : Disjoint J K) :
    Packet C s n (J ∪ K) (a+z) := by
  have le : paid C s n (J ∪ K) ≤ paid C s n J + paid C s n K := by
    unfold paid
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k hk
    unfold due bulk
    rw [Finset.filter_union, Finset.union_biUnion]
    exact Finset.card_union_le _ _
  unfold Packet at *
  rw [Finset.sum_union d]
  omega

theorem Packet.budget (p : Packet C s n J z) {d : V → ℕ}
    (clock : Clock C d) (fit : Fits C d) (hs : ∀ i ∈ J, s i ≤ n) :
    2 * ((J.biUnion start).card : ℤ) + z ≤ 2 * ((n+1 : ℕ) : ℤ) := by
  have h := projection (expands C) J s n hs
  have g := (Finset.card_le_card (guard_spec clock n)).trans (fit _)
  unfold Packet paid at p
  omega

theorem Packet.budget_three (p : Packet C s n J z) {d : V → ℕ}
    (clock : Clock C d) (fit : Fits C d) (hs : ∀ i ∈ J, s i ≤ n)
    (size : 4 ≤ J.card ∨ ∃ t, ∀ i : Fin 3, (i,t) ∈ J) :
    6 + z ≤ 2 * ((n+1 : ℕ) : ℤ) := by
  have h := p.budget clock fit hs
  have init := Order.start_three size
  omega

theorem Packet.together {t : ℕ} (tn : t ≤ n) (ht : ∀ i ∈ J, s i = t)
    (pr : z + 2 * ((J.biUnion (U C t)).card : ℤ) ≤
      2 * ((∑ i ∈ J, b i (H C t i) : ℕ) : ℤ)) :
    Packet C s n J z := by
  have eq : (∑ i ∈ J, b i (H C (s i) i)) = ∑ i ∈ J, b i (H C t i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ht i hi]
  have le : paid C s n J ≤ (J.biUnion (U C t)).card := by
    unfold paid
    rw [Finset.sum_eq_single t]
    · unfold due bulk
      exact Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _
        (Finset.filter_subset _ _))
    · intro k hk ne
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨i,hi,_⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hi,e⟩ := Finset.mem_filter.mp hi
      exact ne (e.symm.trans (ht i hi))
    · intro hn
      exact (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le tn))).elim
  unfold Packet
  rw [eq]
  omega

theorem Packet.one (C : Finset V) (s : Dir → ℕ) (n : ℕ) (i j k : Dir)
    (tn : s i ≤ n) (ij : Adj i j) (ik : Adj i k) (jk : j ≠ k) :
    Packet C s n {i} (charge C (s i) i j k) := by
  apply Packet.together tn
  · simp
  · simpa using charge_le C (s i) i j k ij ik jk

theorem charge_active (C : Finset V) (t : ℕ) (i j k : Dir) (ui : (U C t i).Nonempty) :
    charge C t i j k + cap2 (H C (t+1)) ((t+1)%2) i j k = 2 * (b i (H C t i) : ℤ) := by
  have e := riseCharge_eq (wave_legal C t Finset.univ) i j k ui
  have mv := H_move C t i
  rw [if_pos ui] at mv
  rw [mv,Nat.add_sub_cancel] at e
  rw [charge, if_pos ui]
  exact e

theorem Packet.pair (C : Finset V) (s : Dir → ℕ) {n t : ℕ} (tn : t ≤ n) (i j k l : Dir)
    (si : s i = t) (sj : s j = t)
    (ij : Adj i j) (ik : Adj i k) (jl : Adj j l) (jk : j ≠ k) (il : i ≠ l)
    (ui : (U C t i).Nonempty) (uj : (U C t j).Nonempty) :
    Packet C s n {i,j} (charge C t i j k + charge C t j i l + 2) := by
  have ne : i ≠ j := fun e => ij.1 (congrArg Prod.fst e)
  apply Packet.together tn
  · simp [si,sj]
  · have pair := capacity_pair (wave_legal C t Finset.univ) i j k l ij ik jl jk il ui uj
    have ci := charge_active C t i j k ui
    have cj := charge_active C t j i l uj
    simp [ne]
    omega

theorem Packet.triple (C : Finset V) (s : Dir → ℕ) {n t : ℕ} (tn : t ≤ n)
    (i j k l m : Dir) (si : s i = t) (sj : s j = t) (sk : s k = t)
    (ij : Adj i j) (jk : Adj j k) (il : Adj i l) (km : Adj k m)
    (jl : j ≠ l) (ik : i ≠ k) (jm : j ≠ m)
    (ui : (U C t i).Nonempty) (uj : (U C t j).Nonempty) (uk : (U C t k).Nonempty) :
    Packet C s n {i,j,k} (charge C t i j l + charge C t j i k + charge C t k j m + 4) := by
  have a : i ≠ j := fun e => ij.1 (congrArg Prod.fst e)
  have b' : j ≠ k := fun e => jk.1 (congrArg Prod.fst e)
  apply Packet.together tn
  · simp [si,sj,sk]
  · have tri := capacity_triple (wave_legal C t Finset.univ) i j k l m ij jk il km jl ik jm ui uj uk
    have ci := charge_active C t i j l ui
    have cj := charge_active C t j i k uj
    have ck := charge_active C t k j m uk
    simp [a,b',ik,←Finset.union_assoc]
    omega
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn
namespace Cone5
open TwoFan

/-- A certificate chooses a previously established hot vertex by index
and an edge color. Both possibilities at its neighbor must be covered. -/
private inductive Cert
| stop
| ask (n : ℕ) (i : Fin 3) (burn guard : Cert)

private def test (out : V → Bool) : Cert → List (V × ℕ) → List V → ℕ → Bool
  | .stop, _, _, _ => false
  | .ask n i b g, H, G, m =>
    match H[n]? with
    | none => false
    | some (x,t) =>
      let y := e x i
      let u := max m (t+1)
      (out y || test out b ((y,t+1)::H) G m) &&
      !(G.contains y) && (decide (u ≤ G.length) || test out g H (y::G) u)

private structure Frame (i j k : Fin 3) where
  map : V → V
  inj : Function.Injective map
  root : map origin = origin
  step : ∀ x a, map (e x a) ∈ nbrs (map x)
  first : ∀ x, axis i (map x) = axis 0 x
  second : ∀ x, axis j (map x) = axis 1 x
  third : ∀ x, axis k (map x) = axis 2 x

variable {C : Finset V} {d : V → ℕ} {i j k : Fin 3}

private theorem axes_determine {x y : V} (a : axis 0 x = axis 0 y)
    (b : axis 1 x = axis 1 y) (c : axis 2 x = axis 2 y) : x = y := by
  obtain ⟨u,v,p⟩ := x
  obtain ⟨r,s,q⟩ := y
  simp [axis] at a b c ⊢
  omega

private theorem axes_sum (x : V) : axis 0 x + axis 1 x + axis 2 x = (x.2.2.val : ℤ) := by
  simp [axis]
  omega

private def frame (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : Frame i j k := by
  let r (x : V) (a : Fin 3) := if a = i then axis 0 x else if a = j then axis 1 x else axis 2 x
  let ρ (x : V) : V := (-r x 0, -r x 1, x.2.2)
  have all (x : V) : axis i (ρ x) = axis 0 x ∧ axis j (ρ x) = axis 1 x ∧
      axis k (ρ x) = axis 2 x := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
      rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
      first | omega | simp [axis,ρ,r] <;> omega
  have ext {x y : V} (a : axis i x = axis i y) (b : axis j x = axis j y)
      (c : axis k x = axis k y) : x = y := by
    have eq (l : Fin 3) : axis l x = axis l y := by
      rcases (show l=i ∨ l=j ∨ l=k by omega) with rfl|rfl|rfl <;> assumption
    exact axes_determine (eq 0) (eq 1) (eq 2)
  have ai (x) := (all x).1
  have aj (x) := (all x).2.1
  have ak (x) := (all x).2.2
  refine ⟨ρ,?_,?_,?_,ai,aj,ak⟩
  · intro x y eq
    apply axes_determine
    · rw [← ai,← ai,eq]
    · rw [← aj,← aj,eq]
    · rw [← ak,← ak,eq]
  · apply ext <;> simp only [ai,aj,ak] <;> simp [axis]
  · intro x a
    have col (x) : (ρ x).2.2 = x.2.2 := rfl
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl
    · refine (show ρ (e x 0) = e (ρ x) i from ?_) ▸ ?_
      all_goals first | exact edge _ _ | apply ext <;>
        simp [ai,aj,ak,Wedge.edge_axis,col,ij,ik]
    · have h : ρ (e x 1) = e (ρ x) j := by
        apply ext <;> simp [ai,aj,ak,Wedge.edge_axis,col,ij.symm,jk]
      rw [h]
      exact edge _ _
    · have h : ρ (e x 2) = e (ρ x) k := by
        apply ext <;> simp [ai,aj,ak,Wedge.edge_axis,col,ik.symm,jk.symm]
      rw [h]
      exact edge _ _

/-- Connectivity is needed only along the paths queried in a certificate. -/
private inductive FromRoot (C : Finset V) : V → Prop
  | base : FromRoot C origin
  | next {x y : V} : FromRoot C x → y ∈ nbrs x → y ∈ C → FromRoot C y

private theorem certify (s : Clock C d) (f : Fits C d) (F : Frame i j k)
    (out : V → Bool) (no : ∀ x, FromRoot C (F.map x) → out x ≠ true)
    (c : Cert) (H : List (V × ℕ)) (G : List V) (m : ℕ)
    (hh : ∀ z ∈ H, F.map z.1 ∈ C ∧ d (F.map z.1) ≤ z.2 ∧ FromRoot C (F.map z.1))
    (hn : G.Nodup) (hg : ∀ y ∈ G, F.map y ∈ boundary C ∧ d (F.map y) ≤ m)
    (pass : test out c H G m = true) : False := by
  induction c generalizing H G m with
  | stop => simp [test] at pass
  | ask n a b g ihb ihg =>
    rw [test] at pass
    cases h : H[n]? with
    | none => simp [h] at pass
    | some p =>
      obtain ⟨x,t⟩ := p
      simp only [h,Bool.and_eq_true_iff,Bool.or_eq_true_iff,Bool.not_eq_true',
        decide_eq_true_eq] at pass
      let y := e x a
      let u := max m (t+1)
      obtain ⟨hx,ht,tr⟩ := hh (x,t) (List.mem_of_getElem? h)
      have hy : d (F.map y) ≤ t+1 := (s.step _ hx _ (F.step x a)).trans (Nat.succ_le_succ ht)
      rcases TwoSite.near hx (F.step x a) with hb|hb
      · have tr' := FromRoot.next tr (F.step x a) hb
        apply ihb ((y,t+1)::H) G m _ hn hg (pass.1.1.resolve_left (no y tr'))
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hb,hy,tr'⟩
        exact hh _ hz
      · have hnd : (y::G).Nodup := by
          apply List.nodup_cons.mpr
          exact ⟨fun hy => by
            have he : G.contains y = true := List.contains_iff_mem.mpr hy
            exact Bool.false_ne_true (pass.1.2.symm.trans he),hn⟩
        have hgu (z : V) (hz : z ∈ y::G) : F.map z ∈ boundary C ∧ d (F.map z) ≤ u := by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨hb,hy.trans (le_max_right _ _)⟩
          exact ⟨(hg _ hz).1,(hg _ hz).2.trans (le_max_left _ _)⟩
        rcases pass.2 with excessDue|sub
        · have le : ((y::G).toFinset).card ≤
              ((boundary C).filter fun z => d z ≤ u).card :=
            Finset.card_le_card_of_injOn F.map
              (fun z hz => Finset.mem_filter.mpr (hgu z (List.mem_toFinset.mp hz)))
              F.inj.injOn
          have he := le.trans (f u)
          rw [List.toFinset_card_of_nodup hnd,List.length_cons] at he
          exact (Nat.not_succ_le_self _) (he.trans excessDue)
        exact ihg H (y::G) u hh hnd hgu sub

private def hits (out : V → Bool) (c : Cert) :=
  test out c [(origin,0)] [] 0

private theorem hit (s : Clock C d) (f : Fits C d) (F : Frame i j k)
    {out : V → Bool} {c : Cert} (pass : hits out c = true)
    (no : ∀ x, FromRoot C (F.map x) → out x ≠ true) : False := by
  apply certify s f F out no c [(origin,0)] [] 0 _ (by simp) (by simp) pass
  simp [F.root,s.mem,s.zero,FromRoot.base]

private def outside (pos : Bool) (a b c : ℕ) (x : V) : Bool :=
  let signed (i : Fin 3) := if pos then axis i x else -axis i x
  decide ((a:ℤ) < signed 0 ∨ (b:ℤ) < signed 1 ∨ (c:ℤ) < -signed 2)

/- The following fourteen trees exclude signed triples of total width four.
Repeated subtrees are shared, even between different triples. A test at
the root checks all the way down, including each shared subtree in its
particular context. A stop leaf can only succeed when its branch was
ruled out by the level bound or by the guard budget. -/
open Cert

private def s1 : Cert := (ask 1 1 stop stop)
private def s2 : Cert := (ask 0 0 stop s1)
private def s4 : Cert := (ask 2 0 stop (ask 3 1 stop s2))
private def s5 : Cert := (ask 0 1 stop stop)
private def s7 : Cert := (ask 1 0 stop (ask 2 1 stop s5))
private def s9 : Cert := (ask 0 0 stop stop)
private def s11 : Cert := (ask 1 0 stop (ask 2 1 stop s9))
private def s12 : Cert := (ask 3 1 s11 s2)
private def s14 : Cert := (ask 2 1 stop s2)
private def s15 : Cert := (ask 1 1 stop s5)
private def s17 : Cert := (ask 1 1 stop s9)
private def s18 : Cert := (ask 2 1 s17 stop)
private def s19 : Cert := (ask 1 0 (ask 3 1 s14 s15) s18)
private def s21 : Cert := (ask 2 0 stop s2)
private def s22 : Cert := (ask 1 0 stop s5)
private def s23 : Cert := (ask 3 1 s21 s22)
private def s24 : Cert := (ask 1 0 stop s9)
private def s25 : Cert := (ask 2 1 s24 stop)
private def s26 : Cert := (ask 1 0 s23 s25)
private def s27 : Cert := (ask 2 1 s2 stop)
private def s28 : Cert := (ask 0 0 s27 stop)
private def s29 : Cert := (ask 1 2 s26 s28)
private def s30 : Cert := (ask 0 2 (ask 2 2 (ask 2 0 (ask 4 1 s4 s7) s12) s19) s29)
private def s31 : Cert := (ask 1 0 stop s15)
private def s32 : Cert := (ask 0 0 stop s5)
private def s33 : Cert := (ask 2 0 s31 s32)
private def s34 : Cert := (ask 1 2 s15 stop)
private def s35 : Cert := (ask 1 0 s34 stop)
private def s37 : Cert := (ask 1 1 (ask 1 2 s33 s35) stop)
private def s48 : Cert := (ask 0 2 s19 s28)
private def s50 : Cert := (ask 0 0 (ask 2 1 s48 stop) stop)
private def s61 : Cert := (ask 1 1 (ask 1 2 s24 stop) stop)
private def s63 : Cert := (ask 1 0 (ask 1 2 (ask 2 1 (ask 1 0 stop s17) s32) s61) stop)
private def s75 : Cert := (ask 0 0 (ask 2 1 s29 stop) stop)
private def s84 : Cert := (ask 1 0 s15 stop)
private def s85 : Cert := (ask 0 2 s84 stop)
private def s88 : Cert := (ask 1 2 stop stop)
private def s89 : Cert := (ask 0 2 stop s88)
private def s91 : Cert := (ask 1 2 stop s85)
private def s92 : Cert := (ask 1 1 s91 stop)
private def s94 : Cert := (ask 1 1 s92 stop)
private def s95 : Cert := (ask 1 0 (ask 2 1 (ask 2 1 (ask 1 2 stop (ask 2 2 stop s85)) s89) s92) s94)
private def s97 : Cert := (ask 0 0 (ask 1 1 s89 stop) stop)
private def s98 : Cert := (ask 3 0 s95 s97)
private def s101 : Cert := (ask 2 1 s92 stop)
private def s104 : Cert := (ask 1 0 stop (ask 0 0 stop (ask 2 0 s101 stop)))
private def s107 : Cert := (ask 1 0 stop (ask 2 0 s95 s97))
private def s109 : Cert := (ask 0 0 stop (ask 1 0 s94 stop))
private def s113 : Cert := (ask 2 1 stop s17)
private def s114 : Cert := (ask 2 1 s113 s15)
private def s115 : Cert := (ask 1 1 s17 stop)
private def s116 : Cert := (ask 2 0 s114 s115)
private def s117 : Cert := (ask 1 0 s115 stop)
private def s118 : Cert := (ask 1 2 s116 s117)
private def s119 : Cert := (ask 1 0 s118 stop)
private def s120 : Cert := (ask 1 1 s119 stop)
private def s121 : Cert := (ask 1 1 s120 stop)
private def s123 : Cert := (ask 1 0 stop (ask 2 0 s121 stop))
private def s129 : Cert := (ask 0 2 (ask 1 0 s95 stop) stop)
private def s135 : Cert := (ask 2 1 (ask 2 1 (ask 2 2 stop (ask 1 2 s34 stop)) stop) stop)
private def s145 : Cert := (ask 1 0 (ask 1 2 stop (ask 3 0 (ask 1 1 (ask 1 1 (ask 4 0 (ask 2 0 stop (ask
  1 2 (ask 2 0 (ask 2 1 s135 stop) stop) stop)) stop) stop) stop) stop)) stop)
private def s157 : Cert := (ask 2 1 stop s15)
private def s163 : Cert := (ask 1 2 (ask 2 0 s157 s15) s84)
private def s164 : Cert := (ask 1 2 s163 s85)
private def s167 : Cert := (ask 2 1 (ask 2 1 (ask 2 0 (ask 2 2 (ask 2 2 (ask 3 0 (ask 3 1 (ask 3 1 stop
  s113) s157) s114) s116) s118) s164) s119) s120)
private def s169 : Cert := (ask 1 1 (ask 1 1 s164 stop) stop)
private def s172 : Cert := (ask 1 0 s121 stop)
private def s179 : Cert := (ask 1 2 (ask 2 0 (ask 2 1 s167 stop) stop) stop)
private def s184 : Cert := (ask 0 0 (ask 2 0 (ask 1 1 (ask 1 1 (ask 4 2 (ask 2 0 stop (ask 1 2 (ask 2 0
  (ask 2 1 s167 s169) s121) s172)) stop) stop) (ask 0 1 (ask 3 2 s179 stop) stop)) stop) stop)
private def s191 : Cert := (ask 2 0 s7 s2)
private def s193 : Cert := (ask 1 0 s22 stop)
private def s199 : Cert := (ask 0 2 stop (ask 1 2 stop s28))
private def s202 : Cert := (ask 1 1 s193 stop)
private def s204 : Cert := (ask 1 2 stop (ask 0 2 (ask 2 1 s191 s84) s202))
private def s206 : Cert := (ask 1 0 (ask 1 2 stop s61) stop)
private def s209 : Cert := (ask 1 0 stop stop)
private def s210 : Cert := (ask 0 1 stop s209)
private def s211 : Cert := (ask 2 1 stop s210)
private def s213 : Cert := (ask 2 0 s15 stop)
private def s214 : Cert := (ask 1 2 (ask 3 0 s211 s17) s213)
private def s216 : Cert := (ask 0 2 (ask 2 0 s210 stop) stop)
private def s217 : Cert := (ask 1 2 s214 s216)
private def s218 : Cert := (ask 2 2 stop s217)
private def s219 : Cert := (ask 2 0 s218 s91)
private def s220 : Cert := (ask 1 2 s17 stop)
private def s221 : Cert := (ask 1 0 s220 stop)
private def s223 : Cert := (ask 1 0 (ask 1 2 stop s221) stop)
private def s224 : Cert := (ask 2 1 s219 s223)
private def s226 : Cert := (ask 1 1 (ask 1 0 s217 stop) stop)
private def s227 : Cert := (ask 2 1 s224 s226)
private def s230 : Cert := (ask 0 2 (ask 3 1 s2 stop) stop)
private def s234 : Cert := (ask 0 2 s27 stop)
private def s246 : Cert := (ask 1 1 stop (ask 2 0 stop s9))
private def s249 : Cert := (ask 2 1 stop s24)
private def s250 : Cert := (ask 2 1 s249 s17)
private def s254 : Cert := (ask 1 1 s24 stop)
private def s256 : Cert := (ask 0 2 (ask 2 0 (ask 2 1 s246 s210) s254) s117)
private def s260 : Cert := (ask 2 1 (ask 2 0 (ask 2 2 stop s216) stop) stop)
private def s286 : Cert := (ask 2 0 stop s172)
private def s291 : Cert := (ask 1 1 (ask 4 2 s286 stop) stop)
private def s297 : Cert := (ask 1 1 (ask 1 0 (ask 1 2 (ask 1 2 (ask 3 0 (ask 3 1 (ask 3 1 stop s246)
  s211) s250) s116) s256) (ask 3 0 (ask 1 2 (ask 2 0 (ask 2 1 (ask 5 2 (ask 3 1 stop (ask 2 1 stop (ask
  1 0 (ask 1 1 (ask 5 0 s260 stop) stop) stop))) stop) stop) (ask 1 1 (ask 4 2 (ask 2 1 stop (ask 1 0
  (ask 1 1 (ask 4 0 s260 stop) stop) stop)) stop) stop)) (ask 1 0 (ask 1 1 (ask 4 2 (ask 2 1 stop (ask 1
  0 (ask 1 1 (ask 1 1 (ask 1 0 s256 stop) stop) stop) stop)) stop) stop) stop)) stop)) (ask 0 0 (ask 3 0
  (ask 1 2 (ask 2 1 (ask 2 1 (ask 5 2 (ask 3 0 stop s286) stop) stop) s291) (ask 1 1 s291 stop)) stop)
  stop))
private def s310 : Cert := (ask 1 2 (ask 1 0 stop (ask 2 0 s94 stop)) stop)
private def s311 : Cert := (ask 1 1 s310 stop)
private def s321 : Cert := (ask 1 2 stop s117)
private def s322 : Cert := (ask 1 0 s321 stop)
private def s324 : Cert := (ask 2 1 (ask 2 1 (ask 2 0 (ask 2 2 stop s118) s91) s322) s120)
private def s327 : Cert := (ask 1 2 (ask 2 0 (ask 2 1 s324 stop) stop) stop)
private def s337 : Cert := (ask 0 1 (ask 2 2 s118 stop) stop)
private def s339 : Cert := (ask 0 0 stop (ask 1 0 s337 stop))
private def s353 : Cert := (ask 1 1 (ask 1 2 (ask 1 2 s31 s32) s85) stop)
private def s354 : Cert := (ask 2 1 s353 stop)
private def s358 : Cert := (ask 1 1 s353 stop)
private def s369 : Cert := (ask 1 1 s322 stop)
private def s370 : Cert := (ask 1 1 s369 stop)
private def s371 : Cert := (ask 2 0 stop s370)
private def s376 : Cert := (ask 1 0 (ask 1 2 stop (ask 0 1 (ask 3 2 (ask 3 0 s371 stop) stop) stop))
  stop)
private def s381 : Cert := (ask 2 1 (ask 2 0 (ask 1 0 stop (ask 2 1 (ask 1 1 s376 stop) stop)) stop)
  stop)
private def s388 : Cert := (ask 2 2 (ask 2 0 stop (ask 3 0 (ask 2 1 s324 s94) s370)) s123)
private def s390 : Cert := (ask 4 2 s327 stop)
private def s393 : Cert := (ask 4 2 (ask 4 0 s371 stop) stop)
private def s394 : Cert := (ask 0 1 s393 stop)
private def s399 : Cert := (ask 1 2 (ask 2 0 (ask 2 2 s113 s15) s220) s221)
private def s412 : Cert := (ask 2 0 (ask 2 2 stop (ask 1 1 (ask 1 1 (ask 5 2 s388 s310) s390) s394))
  (ask 1 2 stop (ask 0 1 (ask 3 2 (ask 1 2 (ask 2 0 (ask 2 1 (ask 2 1 (ask 2 1 (ask 2 0 (ask 2 2 stop
  s399) s91) s223) (ask 1 1 (ask 1 0 s399 stop) stop)) stop) stop) stop) stop) stop)))
private def s415 : Cert := (ask 3 2 s327 stop)
private def s418 : Cert := (ask 1 0 (ask 1 1 (ask 1 1 (ask 4 2 s388 stop) s415) stop) stop)
private def s419 : Cert := (ask 4 0 s418 stop)
private def s422 : Cert := (ask 2 2 stop (ask 1 1 s311 stop))
private def s428 : Cert := (ask 2 2 stop s91)
private def s429 : Cert := (ask 0 2 stop stop)
private def s430 : Cert := (ask 1 2 stop s429)
private def s434 : Cert := (ask 1 1 (ask 2 0 (ask 2 1 s428 s430) s92) (ask 1 0 s92 stop))
private def s435 : Cert := (ask 1 0 s430 stop)
private def s436 : Cert := (ask 0 1 s435 stop)
private def s439 : Cert := (ask 2 2 (ask 2 0 stop (ask 3 0 s434 s436)) s123)
private def s442 : Cert := (ask 0 2 (ask 1 0 s434 stop) stop)
private def s452 : Cert := (ask 3 0 s418 stop)
private def s455 : Cert := (ask 1 2 (ask 1 1 (ask 1 1 (ask 4 0 s412 stop) s452) stop) stop)
private def s460 : Cert := (ask 2 0 (ask 1 0 (ask 1 1 (ask 1 1 (ask 4 2 (ask 2 2 (ask 2 0 stop (ask 1 1
  (ask 1 1 (ask 5 0 s412 s376) s419) (ask 0 1 (ask 4 0 (ask 4 2 s422 stop) stop) stop))) (ask 1 0 stop
  (ask 0 1 (ask 3 0 (ask 1 0 (ask 1 1 (ask 1 1 (ask 4 2 s439 stop) s442) stop) stop) stop) stop))) stop)
  (ask 3 2 s455 stop)) stop) stop) stop)
private def s468 : Cert := (ask 2 0 stop s209)
private def s474 : Cert := (ask 1 2 s250 s115)
private def s475 : Cert := (ask 0 2 s254 stop)
private def s494 : Cert := (ask 4 2 s123 stop)
private def s515 : Cert := (ask 4 2 (ask 1 0 stop (ask 0 1 s452 stop)) stop)
private def s522 : Cert := (ask 1 1 (ask 3 0 (ask 2 0 (ask 2 2 stop (ask 0 2 (ask 1 1 (ask 5 2 (ask 5 0
  (ask 3 0 stop s371) s468) s24) s393) s394)) (ask 1 2 stop (ask 0 1 (ask 3 2 (ask 3 0 (ask 1 1 (ask 1 1
  (ask 4 0 (ask 2 0 (ask 2 2 stop (ask 2 0 s474 s475)) (ask 1 2 stop (ask 0 1 (ask 2 0 (ask 4 2 (ask 1 1
  stop (ask 2 0 (ask 1 1 (ask 1 1 (ask 1 0 (ask 1 0 s474 s475) stop) stop) stop) stop)) stop) stop)
  stop))) stop) (ask 3 0 (ask 1 0 (ask 1 1 (ask 1 2 (ask 2 1 (ask 5 2 (ask 2 0 stop (ask 1 0 stop (ask 3
  0 s121 stop))) stop) s494) (ask 1 1 s494 stop)) stop) stop) stop)) stop) stop) stop) stop))) stop)
  (ask 2 0 (ask 1 0 (ask 1 1 (ask 1 2 (ask 2 1 (ask 5 2 (ask 2 0 stop (ask 1 0 stop (ask 0 1 s419
  stop))) stop) s515) (ask 1 1 s515 stop)) stop) stop) stop))
private def s531 : Cert := (ask 0 0 stop (ask 1 0 (ask 3 1 s50 stop) stop))
private def s535 : Cert := (ask 2 2 stop (ask 0 0 (ask 2 1 (ask 4 1 s531 stop) stop) stop))
private def s541 : Cert := (ask 0 1 stop (ask 1 0 (ask 3 1 s75 stop) stop))
private def s545 : Cert := (ask 2 2 stop (ask 0 0 (ask 2 1 (ask 4 0 s541 stop) stop) stop))
private def s559 : Cert := (ask 2 1 (ask 1 0 (ask 3 1 (ask 2 2 stop s48) s321) (ask 2 1 s91 stop)) s50)
private def s571 : Cert := (ask 3 1 s113 s15)
private def s576 : Cert := (ask 2 1 s164 stop)
private def s578 : Cert := (ask 2 1 (ask 1 0 (ask 3 1 (ask 2 2 (ask 1 2 (ask 2 0 (ask 4 1 (ask 3 1 stop
  s14) s157) s571) s19) s48) s118) s576) s50)
private def s583 : Cert := (ask 0 0 (ask 2 1 s50 stop) stop)
private def s603 : Cert := (ask 3 1 s310 stop)
private def s606 : Cert := (ask 2 2 stop (ask 0 0 (ask 2 1 (ask 4 1 (ask 1 2 (ask 1 0 stop (ask 2 0 (ask
  4 1 s559 s94) (ask 3 1 s369 stop))) s531) (ask 0 2 (ask 1 0 (ask 3 1 s559 stop) stop) stop)) (ask 3 1
  (ask 0 0 stop (ask 2 2 (ask 4 2 (ask 3 1 (ask 0 0 (ask 2 0 (ask 4 1 (ask 2 1 (ask 1 0 (ask 3 1 (ask 2
  0 stop (ask 0 2 (ask 1 0 (ask 3 1 s578 s169) (ask 2 1 s120 stop)) s583)) stop) stop) (ask 0 0 (ask 2 1
  (ask 0 2 (ask 1 0 (ask 3 1 s578 stop) stop) stop) stop) stop)) stop) stop) stop) stop) stop) stop))
  stop)) (ask 1 1 s603 stop)))
private def s609 : Cert := (ask 2 2 stop s30)
private def s610 : Cert := (ask 1 2 stop s256)
private def s613 : Cert := (ask 0 0 (ask 2 1 s75 stop) stop)
private def s614 : Cert := (ask 2 1 stop s613)
private def s615 : Cert := (ask 3 1 stop s614)
private def s620 : Cert := (ask 1 0 (ask 3 1 s614 stop) stop)
private def s622 : Cert := (ask 2 0 s620 stop)
private def s623 : Cert := (ask 2 2 (ask 3 0 (ask 2 0 (ask 4 1 s615 (ask 2 1 stop s1)) s15) s620) s622)
private def s624 : Cert := (ask 1 2 s213 stop)
private def s629 : Cert := (ask 1 2 s25 stop)
private def s630 : Cert := (ask 0 2 (ask 2 2 s12 s18) s629)
private def s632 : Cert := (ask 0 0 (ask 2 1 s630 stop) stop)
private def s634 : Cert := (ask 0 0 (ask 2 1 s632 stop) stop)
private def s638 : Cert := (ask 2 0 (ask 1 0 (ask 3 1 (ask 2 1 stop s634) stop) stop) stop)
private def s644 : Cert := (ask 2 0 stop s583)
private def s645 : Cert := (ask 3 0 stop s644)
private def s649 : Cert := (ask 1 0 (ask 3 1 s644 stop) stop)
private def s651 : Cert := (ask 2 1 s649 stop)
private def s652 : Cert := (ask 2 2 (ask 3 1 (ask 2 0 (ask 4 1 s645 stop) stop) s649) s651)
private def s655 : Cert := (ask 2 1 s30 (ask 3 0 (ask 5 1 s652 stop) stop))
private def s659 : Cert := (ask 2 2 (ask 3 0 (ask 2 0 (ask 4 1 s615 stop) stop) s620) s622)
private def s662 : Cert := (ask 1 1 (ask 3 0 (ask 5 1 s659 stop) stop) stop)
private def s663 : Cert := (ask 0 0 s655 s662)
private def s670 : Cert := (ask 0 2 stop (ask 2 0 (ask 4 1 s638 stop) stop))
private def s674 : Cert := (ask 0 1 (ask 2 0 (ask 4 1 s659 stop) stop) stop)
private def s680 : Cert := (ask 0 0 (ask 2 0 (ask 4 1 s652 stop) stop) stop)
private def s686 : Cert := (ask 1 2 stop s475)
private def s687 : Cert := (ask 1 0 s686 stop)
private def s709 : Cert := (ask 0 0 (ask 2 1 (ask 0 2 (ask 3 2 (ask 5 2 (ask 3 0 (ask 5 1 (ask 4 1 (ask
  1 0 (ask 3 1 s609 s610) (ask 2 1 (ask 1 2 stop (ask 4 0 (ask 6 1 s623 s624) s85)) (ask 0 2 stop (ask 3
  0 (ask 5 1 s638 stop) stop)))) s663) (ask 3 1 (ask 1 1 (ask 1 2 stop (ask 3 0 (ask 5 1 s623 s624)
  s85)) s670) s674)) (ask 4 1 (ask 3 1 (ask 1 0 s610 s670) s680) stop)) stop) stop) (ask 2 2 (ask 4 2
  (ask 2 0 (ask 4 1 (ask 0 0 s655 (ask 1 1 (ask 3 0 (ask 5 1 (ask 2 2 (ask 3 0 (ask 2 0 (ask 2 1 stop
  (ask 1 1 stop (ask 0 1 (ask 3 0 s687 stop) stop))) stop) (ask 1 0 (ask 1 1 stop (ask 0 1 (ask 2 0 s687
  stop) stop)) stop)) s622) stop) stop) stop)) stop) stop) stop) stop)) stop) stop)
private def s719 : Cert := (ask 1 2 stop s202)
private def s722 : Cert := (ask 2 0 (ask 1 0 (ask 3 1 (ask 2 2 stop s29) s686) (ask 2 1 s719 stop)) s75)
private def s726 : Cert := (ask 1 0 s687 stop)
private def s741 : Cert := (ask 2 0 stop s22)
private def s743 : Cert := (ask 2 0 stop s24)
private def s744 : Cert := (ask 3 1 s743 s24)
private def s750 : Cert := (ask 1 2 (ask 1 2 (ask 2 1 s743 s24) s254) s475)
private def s754 : Cert := (ask 1 2 (ask 2 1 (ask 2 0 s741 s24) s193) s202)
private def s757 : Cert := (ask 2 0 (ask 1 0 (ask 3 1 (ask 2 2 (ask 2 2 (ask 2 0 (ask 4 1 (ask 3 0 stop
  s21) s741) s744) s26) s29) s750) (ask 2 1 s754 stop)) s75)
private def s761 : Cert := (ask 1 0 s750 stop)
private def s785 : Cert := (ask 2 2 stop (ask 0 0 (ask 2 1 (ask 4 0 (ask 2 2 (ask 1 1 stop (ask 2 0 (ask
  4 1 s722 (ask 1 0 (ask 1 1 s719 stop) stop)) (ask 3 1 s726 stop))) s541) (ask 1 2 (ask 1 0 (ask 3 1
  s722 stop) stop) stop)) (ask 3 0 (ask 1 2 (ask 1 1 stop (ask 2 1 s726 stop)) stop) stop)) (ask 1 1
  (ask 3 0 (ask 0 1 stop (ask 2 2 (ask 4 2 (ask 3 0 (ask 0 1 (ask 2 0 (ask 4 1 (ask 2 0 (ask 1 0 (ask 3
  1 (ask 2 1 stop (ask 1 2 (ask 1 0 (ask 3 1 s757 (ask 1 0 (ask 1 1 s754 stop) stop)) (ask 2 1 (ask 1 0
  s761 stop) stop)) s613)) stop) stop) (ask 0 0 (ask 2 1 (ask 1 2 (ask 1 0 (ask 3 1 s757 stop) stop)
  stop) stop) stop)) stop) stop) stop) stop) stop) stop)) stop) stop)))
private def s791 : Cert := (ask 2 2 (ask 3 1 (ask 2 0 (ask 4 1 s645 s468) s24) s649) s651)
private def s799 : Cert := (ask 2 1 (ask 1 0 (ask 3 1 (ask 2 0 stop s634) stop) stop) stop)
private def s808 : Cert := (ask 0 2 stop (ask 2 0 (ask 4 1 s799 stop) stop))
private def s821 : Cert := (ask 0 2 s18 stop)
private def s824 : Cert := (ask 1 0 (ask 3 1 (ask 2 2 stop s821) stop) stop)
private def s850 : Cert := (ask 0 0 (ask 2 1 (ask 1 2 (ask 3 2 (ask 5 2 (ask 3 0 (ask 5 1 (ask 4 0 (ask
  1 0 (ask 3 1 s609 (ask 1 2 stop (ask 4 0 (ask 6 1 s791 s629) s475))) (ask 2 1 s204 (ask 0 2 stop (ask
  3 0 (ask 5 1 s799 stop) stop)))) s663) (ask 3 0 (ask 1 1 s204 s808) s674)) (ask 4 1 (ask 3 0 (ask 1 0
  (ask 1 2 stop (ask 3 0 (ask 5 1 s791 s629) s475)) s808) s680) stop)) stop) stop) (ask 2 2 (ask 4 2
  (ask 2 0 (ask 4 1 (ask 0 0 (ask 2 1 s30 (ask 3 0 (ask 5 1 (ask 2 2 (ask 3 1 (ask 2 0 (ask 4 1 (ask 3 0
  stop (ask 2 0 stop (ask 0 0 (ask 2 1 (ask 5 1 s824 stop) stop) stop))) stop) stop) (ask 1 0 (ask 3 1
  (ask 2 0 stop (ask 0 0 (ask 2 1 (ask 4 1 s824 stop) stop) stop)) stop) stop)) s651) stop) stop)) s662)
  stop) stop) stop) stop)) stop) stop)
private def s876 : Cert := (ask 1 2 (ask 3 2 (ask 4 1 (ask 3 1 stop s11) s14) s571) (ask 2 2 (ask 3 1
  s249 s17) s18))
private def s881 : Cert := (ask 3 1 (ask 2 0 stop s17) s22)
private def s884 : Cert := (ask 1 2 (ask 3 2 (ask 4 1 (ask 3 0 stop s11) s21) s881) (ask 2 2 s744 s25))
private def s898 : Cert := (ask 1 2 (ask 3 2 (ask 2 2 (ask 4 0 (ask 2 0 stop (ask 3 1 stop s210)) s11)
  (ask 3 0 s7 s2)) s214) (ask 2 2 (ask 1 2 (ask 3 0 (ask 2 0 stop s210) s24) (ask 2 0 s22 stop)) s216))
private def s911 : Cert := (ask 1 2 (ask 3 2 (ask 2 2 (ask 5 1 s4 s7) (ask 4 1 s11 s2)) (ask 1 2 (ask 4
  1 s14 s15) (ask 3 1 s17 stop))) (ask 2 2 (ask 1 2 (ask 4 1 s21 s22) (ask 3 1 s24 stop)) s230))
private def s917 : Cert := (ask 1 2 (ask 1 2 s23 s25) s234)
private def s939 : Cert := (ask 1 0 (ask 3 1 (ask 2 2 (ask 1 2 s881 s25) s821) stop) stop)
private def s960 : Cert := (ask 1 0 (ask 1 2 s474 s475) stop)
private def s985 : Cert := (ask 1 2 (ask 2 1 (ask 2 2 (ask 2 0 stop (ask 1 0 stop (ask 3 0 s94 stop)))
  s24) s310) s311)
private def s987 : Cert := (ask 2 2 stop (ask 1 1 s985 s475))
private def s991 : Cert := (ask 2 2 stop (ask 1 2 stop (ask 0 1 s603 stop)))
private def s998 : Cert := (ask 1 2 stop (ask 0 1 (ask 2 1 s310 stop) stop))
private def s1040 : Cert := (ask 2 0 (ask 1 2 stop (ask 2 2 stop s429)) s89)
private def s1060 : Cert := (ask 1 0 stop (ask 0 2 (ask 1 0 s169 stop) stop))
private def s1065 : Cert := (ask 1 0 (ask 1 2 stop (ask 3 0 (ask 1 1 (ask 1 1 s1060 stop) stop) stop))
  stop)
private def s1090 : Cert := (ask 2 0 (ask 2 2 stop (ask 1 2 stop (ask 2 0 s220 stop))) s430)
private def s1120 : Cert := (ask 3 0 (ask 3 2 s422 stop) stop)
private def s1121 : Cert := (ask 0 1 s1120 stop)
private def s1161 : Cert := (ask 4 0 (ask 1 2 stop (ask 0 1 s415 stop)) stop)
private def s1198 : Cert := (ask 1 1 (ask 1 2 stop s35) stop)
private def s1221 : Cert := (ask 1 2 (ask 2 0 (ask 2 0 stop s15) s22) s193)
private def s1226 : Cert := (ask 0 2 (ask 2 2 s191 s84) (ask 1 2 s193 stop))
private def s1231 : Cert := (ask 1 0 (ask 2 1 (ask 2 1 (ask 1 2 (ask 3 2 (ask 2 2 (ask 3 0 (ask 2 0 stop
  (ask 3 1 stop s15)) s7) s191) s163) (ask 2 2 s1221 s85)) s1226) (ask 1 1 (ask 1 2 s1221 s85) stop))
  s169)
private def c1112 : Cert := (ask 0 0 (ask 1 1 s30 (ask 0 2 (ask 1 1 (ask 3 2 (ask 2 0 stop (ask 1 0 stop
  (ask 0 0 (ask 3 1 s37 stop) stop))) stop) (ask 2 2 (ask 1 0 stop (ask 0 0 (ask 2 1 s37 stop) stop))
  stop)) (ask 0 1 (ask 2 2 (ask 1 0 stop (ask 0 0 (ask 1 1 s50 stop) stop)) stop) stop))) (ask 0 1 (ask
  0 2 (ask 1 0 (ask 3 2 (ask 2 1 stop (ask 1 1 stop (ask 0 1 (ask 3 0 s63 stop) stop))) stop) (ask 2 2
  (ask 1 1 stop (ask 0 1 (ask 2 0 s63 stop) stop)) stop)) (ask 0 0 (ask 2 2 (ask 1 1 stop (ask 0 0 (ask
  1 1 s75 stop) stop)) stop) stop)) stop))
set_option maxHeartbeats 4000000 in
private theorem ok1112 : hits (outside true 1 1 2) c1112 = true := by decide +kernel

private def c1121 : Cert := (ask 0 0 (ask 1 1 (ask 1 2 (ask 2 1 (ask 2 2 (ask 2 0 stop (ask 1 0 stop
  s98)) s104) (ask 1 2 s107 s109)) (ask 1 1 (ask 3 2 (ask 2 2 (ask 2 0 stop s98) s123) (ask 1 2 (ask 1 0
  stop s97) stop)) s129)) (ask 0 2 (ask 1 1 (ask 3 2 (ask 2 0 stop (ask 1 0 stop (ask 0 1 (ask 3 1 s145
  stop) stop))) stop) (ask 2 2 (ask 1 0 stop (ask 0 1 (ask 2 1 s145 stop) stop)) stop)) (ask 0 1 (ask 2
  2 (ask 1 0 stop (ask 0 1 s184 stop)) stop) stop))) (ask 0 1 (ask 1 2 (ask 1 2 (ask 2 0 (ask 2 1 (ask 2
  0 (ask 3 1 (ask 3 1 (ask 1 2 stop (ask 2 2 stop (ask 0 2 (ask 3 1 s191 s84) (ask 2 1 s193 stop))))
  s199) (ask 2 1 s204 s206)) s227) (ask 1 0 (ask 2 1 (ask 2 1 (ask 1 2 stop (ask 2 2 stop s230)) s89)
  (ask 1 1 (ask 1 2 stop s234) stop)) s94)) (ask 1 1 (ask 1 0 (ask 2 1 s199 s206) (ask 1 1 s223 stop))
  stop)) (ask 1 0 (ask 1 1 s297 stop) stop)) stop) stop))
set_option maxHeartbeats 4000000 in
private theorem ok1121 : hits (outside true 1 2 1) c1121 = true := by decide +kernel

private def c1013 : Cert := (ask 0 0 stop (ask 0 1 (ask 1 2 (ask 1 2 s33 s117) stop) stop))
set_option maxHeartbeats 4000000 in
private theorem ok1013 : hits (outside true 0 1 3) c1013 = true := by decide +kernel

private def c1031 : Cert := (ask 0 0 stop (ask 0 1 (ask 1 2 (ask 1 2 (ask 1 1 (ask 1 0 stop (ask 0 0
  stop (ask 3 0 (ask 2 1 (ask 2 2 (ask 1 2 stop (ask 2 1 s311 stop)) stop) stop) stop))) (ask 0 0 stop
  (ask 2 0 (ask 2 0 (ask 2 1 (ask 0 2 stop (ask 2 1 (ask 2 2 s327 stop) stop)) stop) stop) stop))) (ask
  0 1 (ask 0 0 stop (ask 2 0 (ask 1 2 (ask 1 1 (ask 1 1 (ask 1 2 s107 s339) s129) stop) stop) stop))
  stop)) stop) stop))
set_option maxHeartbeats 4000000 in
private theorem ok1031 : hits (outside true 0 3 1) c1031 = true := by decide +kernel

private def c1022 : Cert := (ask 0 0 stop (ask 0 1 (ask 1 2 (ask 1 2 (ask 1 1 (ask 1 0 stop (ask 0 0
  stop (ask 3 0 s354 stop))) (ask 0 0 stop (ask 2 0 s358 stop))) (ask 0 1 (ask 0 0 stop (ask 2 0 s337
  stop)) stop)) stop) stop))
set_option maxHeartbeats 4000000 in
private theorem ok1022 : hits (outside true 0 2 2) c1022 = true := by decide +kernel

private def c1130 : Cert := (ask 0 0 (ask 1 1 (ask 1 2 stop (ask 0 2 stop (ask 2 2 s381 stop))) (ask 0 2
  stop (ask 1 2 (ask 1 1 (ask 0 0 stop (ask 1 1 s460 stop)) stop) stop))) (ask 0 1 (ask 0 2 stop (ask 1
  2 (ask 1 0 (ask 1 1 s522 stop) stop) stop)) stop))
set_option maxHeartbeats 4000000 in
private theorem ok1130 : hits (outside true 1 3 0) c1130 = true := by decide +kernel

private def c1220 : Cert := (ask 0 0 (ask 1 1 (ask 0 2 stop (ask 1 2 stop (ask 2 2 (ask 1 0 (ask 3 1
  (ask 0 0 (ask 2 1 s199 (ask 3 0 (ask 4 1 s535 stop) stop)) (ask 1 1 (ask 3 0 (ask 4 1 s545 stop) stop)
  stop)) stop) stop) stop))) (ask 0 2 stop (ask 1 2 (ask 1 1 (ask 0 0 (ask 2 0 (ask 3 1 s606 stop) stop)
  (ask 1 0 (ask 2 1 s709 stop) stop)) stop) stop))) (ask 0 1 (ask 0 2 stop (ask 1 2 (ask 1 0 (ask 0 1
  (ask 2 0 (ask 3 1 s785 stop) stop) (ask 1 0 (ask 2 1 s850 stop) stop)) stop) stop)) stop))
set_option maxHeartbeats 4000000 in
private theorem ok1220 : hits (outside true 2 2 0) c1220 = true := by decide +kernel

private def c0112 : Cert := (ask 0 2 (ask 1 0 (ask 2 1 (ask 2 0 (ask 3 1 (ask 2 0 (ask 4 1 (ask 2 2 (ask
  4 2 (ask 2 2 (ask 4 2 (ask 5 1 (ask 3 0 stop (ask 4 1 stop s11)) s4) (ask 4 1 (ask 2 0 stop (ask 3 1
  stop s17)) s7)) (ask 3 2 (ask 4 1 (ask 2 0 stop (ask 3 1 stop s24)) s11) s12)) s876) (ask 3 2 s884
  s630)) s898) (ask 3 1 s911 s630)) (ask 1 0 (ask 3 1 (ask 2 2 s884 s630) s750) (ask 2 1 s917 stop)))
  (ask 2 1 (ask 1 0 (ask 3 1 (ask 2 2 s876 s630) s217) s576) s632)) (ask 1 0 (ask 2 1 (ask 2 1 s911
  s630) (ask 1 1 s917 stop)) s169)) (ask 1 1 (ask 1 0 (ask 2 1 (ask 2 0 s898 s630) s761) s226) stop))
  (ask 0 0 (ask 1 1 (ask 0 0 (ask 2 1 s30 (ask 0 2 (ask 1 1 (ask 3 2 (ask 5 2 (ask 3 0 stop (ask 2 0
  stop (ask 0 0 (ask 2 1 (ask 5 1 s939 stop) stop) stop))) stop) stop) (ask 2 2 (ask 4 2 (ask 2 0 stop
  (ask 0 0 (ask 2 1 (ask 4 1 s939 stop) stop) stop)) stop) stop)) (ask 0 1 (ask 2 2 (ask 4 2 s644 stop)
  stop) stop))) (ask 1 1 (ask 0 2 (ask 1 0 (ask 3 2 (ask 2 1 stop (ask 1 1 stop (ask 0 1 (ask 3 0 s960
  stop) stop))) stop) (ask 2 2 (ask 1 1 stop (ask 0 1 (ask 2 0 s960 stop) stop)) stop)) (ask 0 0 (ask 2
  2 (ask 4 2 s614 stop) stop) stop)) stop)) stop) stop))
set_option maxHeartbeats 4000000 in
private theorem ok0112 : hits (outside false 1 1 2) c0112 = true := by decide +kernel

private def c0121 : Cert := (ask 0 2 (ask 1 1 (ask 1 0 (ask 2 1 (ask 4 0 (ask 3 0 (ask 3 2 stop s987)
  s991) (ask 2 0 (ask 2 2 stop s686) s430)) (ask 3 0 (ask 2 0 s987 s998) s687)) (ask 1 1 (ask 3 0 (ask 2
  0 s987 (ask 1 2 stop (ask 0 1 (ask 3 2 (ask 1 2 (ask 2 0 (ask 2 1 s227 stop) stop) stop) stop) stop)))
  s687) (ask 2 0 (ask 1 0 (ask 1 1 s985 stop) stop) stop))) (ask 0 0 (ask 1 1 (ask 3 0 s991 stop) (ask 2
  0 s998 stop)) (ask 0 1 (ask 2 0 (ask 1 2 stop (ask 0 1 (ask 0 2 (ask 2 2 (ask 2 0 (ask 2 1 (ask 1 1
  (ask 1 2 stop (ask 3 0 (ask 4 1 s623 s624) s85)) (ask 0 2 stop (ask 2 0 (ask 3 1 s638 stop) stop)))
  (ask 0 1 (ask 2 0 (ask 3 1 s659 stop) stop) stop)) stop) stop) stop) stop)) stop) stop))) (ask 0 1
  (ask 1 0 (ask 1 0 (ask 1 1 (ask 1 2 (ask 2 1 (ask 2 2 (ask 2 0 stop (ask 1 0 stop (ask 0 1 (ask 3 1
  s1040 s435) (ask 2 1 s435 stop)))) s104) (ask 1 2 (ask 1 0 stop (ask 0 1 (ask 2 1 s1040 s435) (ask 1 1
  s435 stop))) s109)) (ask 1 1 (ask 4 2 s439 (ask 1 2 (ask 1 0 stop s436) stop)) s442)) (ask 0 2 (ask 1
  1 (ask 4 2 (ask 2 0 stop (ask 1 0 stop (ask 4 2 (ask 1 1 (ask 4 1 s1065 stop) stop) stop))) stop) (ask
  3 2 (ask 1 0 stop (ask 3 2 (ask 1 1 (ask 3 1 s1065 stop) stop) stop)) stop)) (ask 0 1 (ask 3 2 (ask 1
  0 stop (ask 3 2 (ask 1 1 s184 stop) stop)) stop) stop))) (ask 0 1 (ask 2 2 (ask 1 2 (ask 2 0 (ask 2 1
  (ask 2 1 (ask 3 0 (ask 3 1 (ask 3 0 (ask 3 2 stop s218) s428) s1090) s224) (ask 2 0 (ask 2 1 s219
  s687) s226)) s434) (ask 1 1 (ask 1 1 (ask 2 0 s1090 s223) s726) stop)) (ask 2 2 (ask 2 0 (ask 2 1 s297
  stop) stop) stop)) stop) stop)) stop) stop))
set_option maxHeartbeats 4000000 in
private theorem ok0121 : hits (outside false 1 2 1) c0121 = true := by decide +kernel

private def c0013 : Cert := (ask 0 2 (ask 1 1 (ask 1 0 stop (ask 0 0 stop (ask 2 0 s354 stop))) (ask 0 0
  stop (ask 1 0 s358 stop))) (ask 0 1 s339 stop))
set_option maxHeartbeats 4000000 in
private theorem ok0013 : hits (outside false 0 1 3) c0013 = true := by decide +kernel

private def c0031 : Cert := (ask 0 2 (ask 1 1 (ask 1 0 stop (ask 0 0 stop (ask 2 0 (ask 2 1 (ask 2 2
  (ask 1 2 stop (ask 2 1 (ask 1 1 (ask 1 2 (ask 1 0 stop s1121) stop) stop) stop)) stop) stop) stop)))
  (ask 0 0 stop (ask 1 0 (ask 1 1 (ask 0 2 stop (ask 1 1 (ask 2 2 s455 stop) stop)) stop) stop))) (ask 0
  1 (ask 0 0 stop (ask 1 0 (ask 1 2 (ask 1 1 (ask 1 1 (ask 1 2 (ask 1 0 stop (ask 0 0 (ask 1 1 (ask 4 0
  (ask 4 2 (ask 3 2 stop s422) (ask 2 2 stop s88)) s430) s1120) s1121)) (ask 0 0 stop (ask 1 0 (ask 1 2
  (ask 1 1 (ask 1 1 (ask 1 2 (ask 1 0 stop (ask 2 0 s434 s436)) s339) s442) stop) stop) stop))) (ask 2 2
  (ask 1 2 (ask 1 1 (ask 1 0 (ask 2 1 (ask 5 0 (ask 2 2 stop (ask 1 2 stop (ask 0 1 s390 stop))) stop)
  s1161) (ask 1 1 s1161 stop)) stop) stop) stop)) stop) stop) stop)) stop))
set_option maxHeartbeats 4000000 in
private theorem ok0031 : hits (outside false 0 3 1) c0031 = true := by decide +kernel

private def c0022 : Cert := (ask 0 2 (ask 1 1 (ask 1 0 stop (ask 0 0 stop (ask 2 0 (ask 2 1 (ask 2 2
  (ask 1 2 (ask 1 1 (ask 4 1 (ask 2 0 stop (ask 1 0 stop (ask 0 2 (ask 1 0 (ask 4 1 s135 stop) stop)
  stop))) stop) (ask 3 1 (ask 1 0 stop (ask 0 2 (ask 1 0 (ask 3 1 s135 stop) stop) stop)) stop)) (ask 0
  1 (ask 3 1 s1060 stop) stop)) stop) stop) stop))) (ask 0 0 stop (ask 1 0 (ask 1 1 (ask 0 2 (ask 2 1
  (ask 1 0 stop (ask 0 2 (ask 1 0 (ask 3 1 (ask 2 1 (ask 2 1 (ask 2 2 stop s164) s91) s1198) s169) s101)
  (ask 0 0 (ask 2 1 s1198 stop) stop))) stop) (ask 1 1 (ask 2 2 s179 stop) stop)) stop) stop))) (ask 0 1
  (ask 0 0 stop (ask 1 0 (ask 1 2 (ask 0 1 (ask 2 1 (ask 1 0 stop (ask 0 2 (ask 1 0 s1231 (ask 0 0 (ask
  1 1 s1226 stop) stop)) (ask 0 0 (ask 0 1 (ask 3 2 s118 stop) stop) stop))) stop) (ask 1 1 (ask 0 2
  (ask 1 0 s1231 stop) stop) stop)) stop) stop)) stop))
set_option maxHeartbeats 4000000 in
private theorem ok0022 : hits (outside false 0 2 2) c0022 = true := by decide +kernel

private def c0130 : Cert := (ask 0 2 stop (ask 0 1 (ask 1 0 (ask 1 0 (ask 1 1 (ask 1 2 stop (ask 0 2
  stop (ask 3 2 s381 stop))) (ask 0 2 stop (ask 2 2 (ask 2 2 (ask 2 1 (ask 0 0 stop (ask 2 1 s460 stop))
  stop) stop) stop))) (ask 0 1 (ask 0 2 stop (ask 2 2 (ask 2 2 (ask 2 0 (ask 2 1 s522 stop) stop) stop)
  stop)) stop)) stop) stop))
set_option maxHeartbeats 4000000 in
private theorem ok0130 : hits (outside false 1 3 0) c0130 = true := by decide +kernel

private def c0220 : Cert := (ask 0 2 stop (ask 0 0 (ask 1 1 (ask 0 0 (ask 2 1 (ask 0 2 stop (ask 1 2
  stop (ask 2 2 (ask 4 2 (ask 2 0 (ask 4 1 (ask 0 0 (ask 2 1 s199 (ask 3 0 (ask 5 1 s535 stop) stop))
  (ask 1 1 (ask 3 0 (ask 5 1 s545 stop) stop) stop)) stop) stop) stop) stop))) (ask 0 2 stop (ask 1 2
  (ask 3 2 (ask 2 1 (ask 0 0 (ask 2 0 (ask 4 1 s606 stop) stop) (ask 1 0 (ask 3 1 s709 stop) stop))
  stop) stop) stop))) (ask 1 1 (ask 0 2 stop (ask 1 2 (ask 3 2 (ask 2 0 (ask 0 1 (ask 2 0 (ask 4 1 s785
  stop) stop) (ask 1 0 (ask 3 1 s850 stop) stop)) stop) stop) stop)) stop)) stop) stop))
set_option maxHeartbeats 4000000 in
private theorem ok0220 : hits (outside false 2 2 0) c0220 = true := by decide +kernel

private def unused (C : Finset V) (v : V) (i : Fin 3) :=
  (C.image (axis i)).card - ((axis i v).natAbs + 1)

private theorem levels (s : Clock C d) {x : V} (hx : FromRoot C x) (i : Fin 3)
    (z : ℤ) (h : 0 ≤ z ∧ z ≤ axis i x ∨ axis i x ≤ z ∧ z ≤ 0) :
    z ∈ C.image (axis i) := by
  induction hx with
  | base =>
    have he : axis i origin = 0 := by simp [axis]
    exact Finset.mem_image.mpr ⟨origin,s.mem,by omega⟩
  | @next x y _ e hy ih =>
    by_cases he : z = axis i y
    · exact Finset.mem_image.mpr ⟨y,hy,he.symm⟩
    have bound : (axis i y - axis i x).natAbs ≤ 1 := by
      obtain ⟨a,b,p⟩ := x
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
        simp [nbrs] at e <;> rcases e with rfl|rfl|rfl <;>
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
        simp [axis] <;> omega
    exact ih (by omega)

private theorem gap (s : Clock C d) {x y : V} (hx : FromRoot C x) (hy : FromRoot C y)
    (i : Fin 3) : axis i y - axis i x + 1 ≤ ((C.image (axis i)).card : ℤ) := by
  let n := (axis i y - axis i x + 1).toNat
  have h : (Finset.range n).card ≤ (C.image (axis i)).card := by
    refine Finset.card_le_card_of_injOn (fun a : ℕ => axis i x + (a:ℤ)) ?_ ?_
    · intro a ha
      have l := Finset.mem_range.mp ha
      unfold n at l
      by_cases m : 0 ≤ axis i x + (a:ℤ)
      · exact levels s hy i (axis i x + (a:ℤ)) (by omega)
      · exact levels s hx i (axis i x + (a:ℤ)) (by omega)
    · intro a _ b _ he
      exact Int.ofNat_inj.mp (add_left_cancel he)
  rw [Finset.card_range] at h
  unfold n at h
  omega

private def signed (p : Bool) (i : Fin 3) (x : V) := if p then axis i x else -axis i x

private theorem margin (s : Clock C d) {v x : V} (hv : FromRoot C v) (hx : FromRoot C x)
    (i : Fin 3) (p : Bool) (h : signed p i v ≤ 0) :
    signed p i x ≤ (unused C v i : ℤ) := by
  have h₁ := gap s hv hx i
  have h₂ := gap s hx hv i
  unfold unused
  cases p <;> simp [signed] at h ⊢ <;> omega

private theorem small (s : Clock C d) (fit : Fits C d) {v : V}
    (hv : FromRoot C v) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (p : Bool) (hi : signed p i v ≤ 0) (hj : signed p j v ≤ 0)
    (hk : 0 ≤ signed p k v) {a b c : ℕ} {cert : Cert}
    (pass : hits (outside p a b c) cert = true)
    (ha : unused C v i ≤ a) (hb : unused C v j ≤ b) (hc : unused C v k ≤ c) : False := by
  let F := frame ij ik jk
  apply hit s fit F pass
  intro x hx
  have hi' := margin s hv hx i p hi
  have hj' := margin s hv hx j p hj
  have hk' := margin s hv hx k (!p) (by cases p <;> simp [signed] at hk ⊢ <;> omega)
  cases p <;> simp only [signed,F.first,F.second,F.third] at hi' hj' hk' <;>
    simp [outside] at hi' hj' hk' ⊢ <;> omega

private theorem enough (s : Clock C d) (fit : Fits C d) {v : V}
    (hv : FromRoot C v) (path : Tight C d v) (mem : v ∈ C)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (p : Bool) (hi : signed p i v ≤ 0) (hj : signed p j v ≤ 0) (hk : 0 ≤ signed p k v)
    (ord : unused C v i ≤ unused C v j) :
    5 ≤ unused C v i + unused C v j + unused C v k := by
  have pair (a b : Fin 3) (h : a ≠ b) : 0 < unused C v a ∨ 0 < unused C v b := by
    unfold unused
    rcases crossing_pair s fit (fun _ _ => no_wedge s fit) a b h with c|c
    · have := (axis_card a path mem).2 c.1 c.2
      omega
    · have := (axis_card b path mem).2 c.1 c.2
      omega
  have pab := pair i j ij
  have pac := pair i k ik
  have pbc := pair j k jk
  by_contra! low
  have cases' :
      (unused C v i ≤ 1 ∧ unused C v j ≤ 1 ∧ unused C v k ≤ 2) ∨
      (unused C v i ≤ 1 ∧ unused C v j ≤ 2 ∧ unused C v k ≤ 1) ∨
      (unused C v i ≤ 0 ∧ unused C v j ≤ 1 ∧ unused C v k ≤ 3) ∨
      (unused C v i ≤ 0 ∧ unused C v j ≤ 3 ∧ unused C v k ≤ 1) ∨
      (unused C v i ≤ 0 ∧ unused C v j ≤ 2 ∧ unused C v k ≤ 2) ∨
      (unused C v i ≤ 1 ∧ unused C v j ≤ 3 ∧ unused C v k ≤ 0) ∨
      (unused C v i ≤ 2 ∧ unused C v j ≤ 2 ∧ unused C v k ≤ 0) := by omega
  cases p
  · rcases cases' with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
    · exact small s fit hv ij ik jk false hi hj hk ok0112 a b c
    · exact small s fit hv ij ik jk false hi hj hk ok0121 a b c
    · exact small s fit hv ij ik jk false hi hj hk ok0013 a b c
    · exact small s fit hv ij ik jk false hi hj hk ok0031 a b c
    · exact small s fit hv ij ik jk false hi hj hk ok0022 a b c
    · exact small s fit hv ij ik jk false hi hj hk ok0130 a b c
    · exact small s fit hv ij ik jk false hi hj hk ok0220 a b c
  · rcases cases' with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
    · exact small s fit hv ij ik jk true hi hj hk ok1112 a b c
    · exact small s fit hv ij ik jk true hi hj hk ok1121 a b c
    · exact small s fit hv ij ik jk true hi hj hk ok1013 a b c
    · exact small s fit hv ij ik jk true hi hj hk ok1031 a b c
    · exact small s fit hv ij ik jk true hi hj hk ok1022 a b c
    · exact small s fit hv ij ik jk true hi hj hk ok1130 a b c
    · exact small s fit hv ij ik jk true hi hj hk ok1220 a b c

private theorem three (s : Clock C d) (fit : Fits C d) {v : V}
    (hv : FromRoot C v) (path : Tight C d v) (mem : v ∈ C)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : axis i v ≤ 0 ∧ axis j v ≤ 0 ∧ 0 ≤ axis k v ∨
          0 ≤ axis i v ∧ 0 ≤ axis j v ∧ axis k v ≤ 0) :
    5 ≤ unused C v i + unused C v j + unused C v k := by
  obtain ⟨p,ha,hb,hc⟩ : ∃ p, signed p i v ≤ 0 ∧ signed p j v ≤ 0 ∧ 0 ≤ signed p k v := by
    rcases hi with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,by simp [signed]; omega⟩
  rcases le_total (unused C v i) (unused C v j) with h | h
  · exact enough s fit hv path mem ij ik jk p ha hb hc h
  rw [Nat.add_comm (unused C v i)]
  exact enough s fit hv path mem ij.symm jk ik p hb ha hc h

theorem burn_limit (s : Clock C d) (fit : Fits C d) {v : V}
    (path : Tight C d v) (mem : v ∈ C) : radial v + 8 ≤ (boundary C).card := by
  have hv : FromRoot C v := by
    induction path with
    | start => exact FromRoot.base
    | go _ h e _ ih => exact FromRoot.next (ih h) e mem
  have sum : 5 ≤ unused C v 0 + unused C v 1 + unused C v 2 := by
    have h := axes_sum v
    have a := three s fit hv path mem (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    have b := three s fit hv path mem (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
    have c := three s fit hv path mem (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
    omega
  have hw := width_bound C
  have hu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by ext i; simp; omega
  rw [hu] at hw
  simp at hw
  have a := (axis_card 0 path mem).1
  have b := (axis_card 1 path mem).1
  have c := (axis_card 2 path mem).1
  unfold radial
  unfold unused at sum
  omega

end Cone5

theorem Best.guard_limit7 {C : Finset V} {d : V → ℕ} (s : Best C d)
    {y : V} (hy : y ∈ boundary C) : radial y + 7 ≤ (boundary C).card := by
  cases s.attained y hy with
  | start => exact False.elim ((Finset.mem_sdiff.mp hy).2 s.mem)
  | go path hx e _ =>
    have h := Cone5.burn_limit s.toClock s.budget path hx
    have h' := radial_step e
    omega

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Dynamic
open TwoFan
/-- A two-way query is indexed by a known burning site and a color.
The four terminal judgments are justified below, for every search tree. -/
inductive Tree
  | ask (n : ℕ) (i : Fin 3) (hot cold : Tree)
  | high (a b c d e f : ℕ)
  | clash (g p z : ℕ) (i k : Fin 3) (l : ℕ)
  | adj (g : ℕ) (i : Fin 3)
  | budget

abbrev Sites := List (V × ℕ)
def site (L : Sites) (n : ℕ) : V × ℕ := L[n]?.getD (origin,0)
def value (L : Sites) (n : ℕ) (i : Dir) : ℕ := (ht i (site L n).1).toNat

def check (a : ℕ) : Tree → Sites → List V → ℕ → Bool
  | .ask n i b g, L, G, m =>
    let p := site L n
    let y := e p.1 i
    check a b ((y,p.2+1)::L) G (max m (p.2+1)) &&
      !(G.contains y) && check a g L (y::G) (max m (p.2+1))
  | .high x y z w u v, L, _, m =>
    decide (m ≤ a ∧ 3*m + a ≤ value L x (0,true) + value L y (0,false) +
      value L z (1,true) + value L w (1,false) + value L u (2,true) + value L v (2,false))
  | .budget, _, G, m => decide (m < G.length)
  | .adj j i, _, G, _ =>
    match G[0]?, G[j]? with
    | some x, some y => decide (e x i = y)
    | _,_ => false
  | .clash g p z i k l, L, G, _ =>
    match G[g]? with
    | none => false
    | some y =>
      let q := site L p
      let v := site L z
      let r := radial y
      decide (i ≠ k ∧ e y i = q.1 ∧ q.2 ≤ r+1) &&
        (if l = 3 then decide (e y k = v.1 ∧ v.2 ≤ r+1)
         else decide (e y k = e v.1 ⟨l%3,by omega⟩ ∧ v.2 ≤ r))

variable {C : Finset V} {d : V → ℕ} {t a : ℕ}
def Ok (C : Finset V) (t : ℕ) (L : Sites) := ∀ z ∈ L, z.1 ∈ burn C z.2 ∧ z.2 ≤ t

theorem get {L : Sites} (h : Ok C t L) (n : ℕ) :
    (site L n).1 ∈ burn C (site L n).2 ∧ (site L n).2 ≤ t := by
  unfold site
  cases e : L[n]? with
  | none => exact ⟨root C 0,Nat.zero_le _⟩
  | some x => exact h _ (List.mem_of_getElem? e)

private theorem lower (s : Best C d) {y : V} (hy : y ∈ boundary C) : radial y ≤ d y := by
  suffices ∀ x, Tight C d x → radial x ≤ d x from this _ (s.attained _ hy)
  intro x path
  induction path with
  | start => simp [radial,axis,origin]
  | go _ _ h he ih =>
    rw [he]
    exact (radial_step h).trans (Nat.succ_le_succ ih)

private theorem height {L : Sites} (h : Ok C t L) (x y z w u v : ℕ)
    (p : check a (.high x y z w u v) L [] t = true) :
    t ≤ a ∧ 3*t+a ≤ totalH C t := by
  have le (r : ℕ) (i : Dir) : value L r i ≤ H C t i := by
    obtain ⟨m,l⟩ := get h r
    exact Finset.le_sup (f := fun x => (ht i x).toNat) (burn_mono C l m)
  have hx := le x (0,true)
  have hy := le y (0,false)
  have hz := le z (1,true)
  have hw := le w (1,false)
  have hu := le u (2,true)
  have hv := le v (2,false)
  simp only [check,decide_eq_true_eq] at p
  unfold totalH
  rw [show (Finset.univ : Finset Dir) =
    {(0,true),(0,false),(1,true),(1,false),(2,true),(2,false)} by decide]
  simp
  omega

set_option maxHeartbeats 800000 in
theorem sound (s : Best C d) (c : Tree) (L : Sites) (G : List V) (m : ℕ)
    (h : Ok C m L) (nd : G.Nodup) (hg : ∀ g ∈ G, g ∈ boundary C ∧ d g ≤ m)
    (pass : check a c L G m = true) : ∃ u ≤ a, 3*u+a ≤ totalH C u := by
  induction c generalizing L G m with
  | high x y z w u v => exact ⟨m,height h x y z w u v (by simpa only [check] using pass)⟩
  | budget =>
    simp only [check,decide_eq_true_eq] at pass
    have le : G.toFinset.card ≤ ((boundary C).filter fun g => d g ≤ m).card := by
      apply Finset.card_le_card
      exact fun _ hx => Finset.mem_filter.mpr (hg _ (List.mem_toFinset.mp hx))
    rw [List.toFinset_card_of_nodup nd] at le
    exact False.elim (pass.not_ge (le.trans (s.budget m)))
  | adj j i =>
    rw [check] at pass
    cases a₀ : G[0]? with
    | none => simp [a₀] at pass
    | some x =>
      cases a₁ : G[j]? with
      | none => simp [a₀,a₁] at pass
      | some y =>
        simp only [a₀,a₁,decide_eq_true_eq] at pass
        exact False.elim (s.independent (hg x (List.mem_of_getElem? a₀)).1
          (hg y (List.mem_of_getElem? a₁)).1 (pass ▸ edge x i))
  | clash g p z i k l =>
    rw [check] at pass
    cases ey : G[g]? with
    | none => simp [ey] at pass
    | some y =>
      have hy := (hg _ (List.mem_of_getElem? ey)).1
      have lo := lower s hy
      have ⟨mp,lp⟩ := burn_spec s.toClock _ _ (get h p).1
      have ⟨mz,lz⟩ := burn_spec s.toClock _ _ (get h z).1
      simp only [ey,Bool.and_eq_true_iff,decide_eq_true_eq] at pass
      obtain ⟨⟨ik,eq,tq⟩,r⟩ := pass
      have hw : e y k ∈ C ∪ boundary C ∧ d (e y k) ≤ d y + 1 := by
        split at r <;> simp only [decide_eq_true_eq] at r
        · rw [r.1]
          exact ⟨Finset.mem_union_left _ mz,lz.trans (r.2.trans (by omega))⟩
        · rw [r.1]
          exact ⟨Finset.mem_union.mpr (TwoSite.near mz (edge _ _)),
            (s.step _ mz _ (edge _ _)).trans (Nat.succ_le_succ (lz.trans (r.2.trans lo)))⟩
      have hp : e y i ∈ C ∪ boundary C ∧ d (e y i) ≤ d y + 1 := by
        rw [eq]
        exact ⟨Finset.mem_union_left _ mp,lp.trans (tq.trans (by omega))⟩
      exact False.elim (TwoFan.ne y ik (s.one_contact _ hy _ hp.1 _ hw.1
        (edge _ _) (edge _ _) hp.2 hw.2))
  | ask n i b g ihb ihg =>
    simp only [check,Bool.and_eq_true_iff,Bool.not_eq_true'] at pass
    obtain ⟨⟨pb,fresh⟩,pg⟩ := pass
    obtain ⟨hx,le⟩ := get h n
    obtain ⟨xc,xt⟩ := burn_spec s.toClock _ _ hx
    let y := e (site L n).1 i
    rcases TwoSite.near xc (edge _ i) with hy|hy
    · refine ihb _ _ _ ?_ nd (fun q hq => ⟨(hg q hq).1,(hg q hq).2.trans (le_max_left _ _)⟩) pb
      intro z hz
      rcases List.mem_cons.mp hz with rfl|mem
      · refine ⟨?_,le_max_right _ _⟩
        rw [burn]
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨_,hx,edge _ _⟩,hy⟩)
      exact ⟨(h _ mem).1,(h _ mem).2.trans (le_max_left _ _)⟩
    · apply ihg _ _ _ (fun q hq => ⟨(h q hq).1,(h q hq).2.trans (le_max_left _ _)⟩) _ _ pg
      · exact List.nodup_cons.mpr ⟨fun m => Bool.false_ne_true
          (fresh.symm.trans (List.contains_iff_mem.mpr m)),nd⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|mem
      · exact ⟨hy,((s.step _ xc _ (edge _ i)).trans (Nat.succ_le_succ xt)).trans (le_max_right _ _)⟩
      exact ⟨(hg z mem).1,(hg z mem).2.trans (le_max_left _ _)⟩

theorem certified (s : Best C d) (c : Tree) (pass : check a c [(origin,0)] [] 0 = true) :
    ∃ u ≤ a, 3*u+a ≤ totalH C u :=
  sound s c _ _ _ (by simp [Ok,root]) (by simp) (by simp) pass

end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Dynamic

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Dynamic
open _root_.Bio.hexagonal_grid_firefighter_one_per_turn.Front.Dynamic.Tree TwoFan

/-- A compact, postfix tree encoding. The parser need not be trusted.
The soundness theorem applies to every possible decoded tree. -/
private def color (n : ℕ) : Fin 3 := ⟨n%3,by omega⟩
def read : ℕ → ℕ → List Tree → Tree
  | 0, _, l => l.headD budget
  | k+1, n, l =>
    if n%4 = 0 then read k (n/4) (budget::l)
    else if n%4 = 1 then
      match l with
      | g::b::r => read k (n/1024) (ask (n/16%64) (color (n/4%4)) b g::r)
      | _ => budget
    else if n%4 = 2 then
      read k (n/16777216) (clash (n/4%16) (n/64%64) (n/4096%64)
        (color (n/262144%4)) (color (n/1048576%4)) (n/4194304%4)::l)
    else if n%8 = 3 then read k (n/512) (adj (n/8%16) (color (n/128%4))::l)
    else
      read k (n/549755813888) (high (n/8%64) (n/512%64) (n/32768%64)
          (n/2097152%64) (n/134217728%64) (n/8589934592%64)::l)

structure Position where
  sites : Sites
  guards : List V
  turn : ℕ
def start : Position := ⟨[(origin,0)],[],0⟩
def target (s : Position) (n : ℕ) (i : Fin 3) := e (site s.sites n).1 i
def hot (s : Position) (n : ℕ) (i : Fin 3) : Position :=
  let m := (site s.sites n).2+1
  ⟨(target s n i,m)::s.sites,s.guards,max s.turn m⟩
def cold (s : Position) (n : ℕ) (i : Fin 3) : Position :=
  ⟨s.sites,target s n i::s.guards,max s.turn ((site s.sites n).2+1)⟩
def test (a : ℕ) (s : Position) (t : Tree) : Bool := check a t s.sites s.guards s.turn

theorem node {a : ℕ} (s : Position) (n : ℕ) (i : Fin 3) {b g : Tree}
    (hb : test a (hot s n i) b = true) (hg : test a (cold s n i) g = true)
    (fresh : s.guards.contains (target s n i) = false) :
    test a s (ask n i b g) = true := by
  unfold test hot cold target at *
  simp only [check,hb,hg,fresh,Bool.not_false,Bool.and_self]
end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Dynamic

#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Front.projection
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Front.stopped
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Front.longest
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Front.projection_best
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Front.Packet.pair
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Front.Packet.triple
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Front.amplify_general
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Front.totalH_budget
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Front.moving_pair_bound
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Best.guard_limit7
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Front.Dynamic.certified
