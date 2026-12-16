import Statements.«hexagonal-grid-firefighter-one-per-turn»

/-!
# One firefighter cannot contain the fire on the infinite honeycomb

A proof of Messinger's conjecture for the game proposed by gabriellignelli
in lefttosolve-bio/left-to-solve-biology PR 81. The final theorem is
Bio.hexagonal_grid_firefighter_one_per_turn.proof.

Start from a hypothetical contained play and keep its finite burned set
with the guard exposure deadlines. The six directed maxima in that set
must have a first positive return to four times the clock. Independent
stopping times give the order of stalls. A count of delayed paths in a
strip then forces equality and three parity cases. The last restart
contradicts the required equalities in every case.

Developed by bigdog69-lab with OpenAI Codex (gpt-6). The projection method
builds on TheBeems' directional fans (PR 346) and moving fronts of Feldheim
and Hod. The calendar arguments build on thatoneguy006's desk notes
1722, 1732 and 1734. See also npnelson's notes 4283 and 4653.
-/

/- Section 1. Firefighter -/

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

/-- Only the clock and its guard budget are needed. No optimality
or normalization of the protecting strategy is assumed. -/
structure Best (C : Finset V) (d : V → ℕ) : Prop extends Clock C d where
  budget : Fits C d

theorem finite_reduction {f : TacticFn} {t : ℕ} (done : Contained (play f t)) :
    ∃ C d, Best C d ∧ (boundary C).card ≤ t := by
  obtain ⟨C,d,h,b,k⟩ := to_clock done
  exact ⟨C,d,⟨h,b⟩,k⟩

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

end TwoSite

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open TwoSite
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
/-- Constant-coordinate lines in the sum-zero and sum-one realization. -/
def axis (i : Fin 3) (x : V) : ℤ :=
  if i = 0 then -x.1 else if i = 1 then -x.2.1 else x.1 + x.2.1 + x.2.2.val

namespace Wedge
open TwoFan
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
end Wedge
end Bio.hexagonal_grid_firefighter_one_per_turn

/- Section 2. Heights -/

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

theorem burn_spec {C : Finset V} {d : V → ℕ} (h : Clock C d) (n : ℕ) (x : V) (hx : x ∈ burn C n) :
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

theorem guard_spec {C : Finset V} {d : V → ℕ} (h : Clock C d) (n : ℕ) :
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

theorem max_le {C : Finset V} {n : ℕ} {x : V} (hx : x ∈ burn C n) (i : Dir) :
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
theorem shared {J : Finset Dir} {U : Dir → Finset V} {H : Dir → ℕ} {p : ℕ} (h : Legal J U H p) :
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
theorem single_growth {J : Finset Dir} {U : Dir → Finset V} {H : Dir → ℕ} {p : ℕ} (h : Legal J U H p) (i : Dir) (hi : i ∈ J) :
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

theorem sparse {J : Finset Dir} {U : Dir → Finset V} {H : Dir → ℕ} {p : ℕ} (h : Legal J U H p) : ∀ x ∈ bulk U J,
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

end Order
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

private theorem height_by_time (C : Finset V) (n : ℕ) (i : Dir) : H C n i ≤ n := by
  induction n with
  | zero => exact (H_zero C i).le
  | succ n ih => exact (H_le C n i).trans (Nat.succ_le_succ ih)

/-- Any set of at least four stalled directions has enough starting
neighbors to absorb the three possible rounding losses. -/
private theorem stalled_budget {C : Finset V} {d : V → ℕ} (s : Best C d) (J : Finset Dir) (n : ℕ) (size : 4 ≤ J.card)
    (miss : ∀ i ∈ J, ¬(U C n i).Nonempty) :
    (∑ i ∈ J, H C n i) + 3 ≤ 2 * min (n+1) (boundary C).card := by
  have bd := stopped s.toClock s.budget J (fun _ => n) n (fun _ _ => le_rfl) miss
  have cov := Order.start_three (Or.inl size)
  have un := unround J (H C n)
  omega

theorem totalH_budget {C : Finset V} {d : V → ℕ} (s : Best C d) (n : ℕ) :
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

private theorem eventual_pause {C : Finset V} {d : V → ℕ} (s : Best C d) (n : ℕ) :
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

theorem totalH_limit {C : Finset V} {d : V → ℕ} (s : Best C d) (n : ℕ) :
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

private theorem endpoint_bound {U : Dir → Finset V} {H : Dir → ℕ} {p : ℕ} (h : Legal Finset.univ U H p) (i j : Dir)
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

theorem capacity_with_endpoints {U : Dir → Finset V} {H : Dir → ℕ} {p : ℕ} (h : Legal Finset.univ U H p) (i j k : Dir)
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

theorem capacity {U : Dir → Finset V} {H : Dir → ℕ} {p : ℕ} (h : Legal Finset.univ U H p) (i j k : Dir)
    (a : Adj i j) (b : Adj i k) (c : j ≠ k) (act : (U i).Nonempty) :
    2 * ((U i).card : ℤ) ≤ cap2 H p i j k := by
  have bnd := capacity_with_endpoints h i j k a b c act
  have ej := vacant_nonneg U H p i j
  have ek := vacant_nonneg U H p i k
  omega

theorem active_parity {U : Dir → Finset V} {H : Dir → ℕ} {p : ℕ} (h : Legal Finset.univ U H p) (i : Dir) (act : (U i).Nonempty) :
    H i % 2 = p := by
  obtain ⟨x,hx⟩ := act
  have u := h i (Finset.mem_univ _) x hx
  have he := face_parity i x
  rw [u.1, u.2.1] at he
  omega

/-- If the endpoint is used on both sides it is a shared point. Otherwise
    the interval estimate of at least one of the sides saves an endpoint. -/
theorem corner_saving {U : Dir → Finset V} {H : Dir → ℕ} {p : ℕ} (h : Legal Finset.univ U H p) (i j : Dir) (a : Adj i j)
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

theorem capacity_pair {U : Dir → Finset V} {H : Dir → ℕ} {p : ℕ} (h : Legal Finset.univ U H p) (i j k l : Dir)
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

theorem capacity_triple {U : Dir → Finset V} {H : Dir → ℕ} {p : ℕ} (h : Legal Finset.univ U H p) (i j k l m : Dir)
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

theorem riseCharge_eq {U : Dir → Finset V} {H : Dir → ℕ} {p : ℕ} (h : Legal Finset.univ U H p) (i j k : Dir) (ui : (U i).Nonempty) :
    riseCharge H p i j k + cap2 H p i j k = 2 * (b i (H i - 1) : ℤ) := by
  have par := active_parity h i ui
  obtain ⟨x,hx⟩ := ui
  have pos := (h i (Finset.mem_univ _) x hx).2.2.1
  cases e : i.2 <;> simp [riseCharge, cap2, sign, b, e] <;> omega

theorem stallCharge_eq (H : Dir → ℕ) (i : Dir) :
    stallCharge H i = 2 * (b i (H i) : ℤ) := by
  cases e : i.2 <;> simp [stallCharge, sign, b, e] <;> omega

theorem riseCharge_le {U : Dir → Finset V} {H : Dir → ℕ} {p : ℕ} (h : Legal Finset.univ U H p) (i j k : Dir)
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

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

/-- Sum over stopping groups. A term counts only the union of newly burnt
    vertices among the directions that stop at that turn. -/
def paid (C : Finset V) (s : Dir → ℕ) (n : ℕ) (J : Finset Dir) : ℕ :=
  ∑ k ∈ Finset.range (n+1), due C J s k

/-- A lower bound on the net doubled projection contribution of J. -/
def Packet (C : Finset V) (s : Dir → ℕ) (n : ℕ) (J : Finset Dir) (z : ℤ) : Prop :=
  z + 2 * (paid C s n J : ℤ) ≤ 2 * ((∑ i ∈ J, b i (H C (s i) i) : ℕ) : ℤ)

theorem Packet.join {C : Finset V} {s : Dir → ℕ} {n : ℕ} {J : Finset Dir} {K : Finset Dir} {a : ℤ} {z : ℤ} (p : Packet C s n J a) (q : Packet C s n K z) (d : Disjoint J K) :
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

theorem Packet.budget {C : Finset V} {s : Dir → ℕ} {n : ℕ} {J : Finset Dir} {z : ℤ} (p : Packet C s n J z) {d : V → ℕ}
    (clock : Clock C d) (fit : Fits C d) (hs : ∀ i ∈ J, s i ≤ n) :
    2 * ((J.biUnion start).card : ℤ) + z ≤ 2 * ((n+1 : ℕ) : ℤ) := by
  have h := projection (expands C) J s n hs
  have g := (Finset.card_le_card (guard_spec clock n)).trans (fit _)
  unfold Packet paid at p
  omega

theorem Packet.budget_three {C : Finset V} {s : Dir → ℕ} {n : ℕ} {J : Finset Dir} {z : ℤ} (p : Packet C s n J z) {d : V → ℕ}
    (clock : Clock C d) (fit : Fits C d) (hs : ∀ i ∈ J, s i ≤ n)
    (size : 4 ≤ J.card ∨ ∃ t, ∀ i : Fin 3, (i,t) ∈ J) :
    6 + z ≤ 2 * ((n+1 : ℕ) : ℤ) := by
  have h := p.budget clock fit hs
  have init := Order.start_three size
  omega

theorem Packet.together {C : Finset V} {s : Dir → ℕ} {n : ℕ} {J : Finset Dir} {z : ℤ} {t : ℕ} (tn : t ≤ n) (ht : ∀ i ∈ J, s i = t)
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

/- Section 3. Return -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private theorem two_starts :
    ∀ i j : Dir, i ≠ j → 2 ≤ (({i,j} : Finset Dir).biUnion start).card := by
  decide

theorem first_five {C : Finset V} {d : V → ℕ} (s : Best C d) : 5 ≤ totalH C 1 := by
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

theorem first_return {C : Finset V} {d : V → ℕ} (s : Best C d) : ∃ n, FirstLow C n := by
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

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 4. Wheel -/

/-!
Cyclic labels for the six directions in either orientation. The coordinate
indices travel twice around a permutation of the three axes, with alternating
signs. Each charge below uses its two actual neighbors.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

structure Wheel where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  s : Bool
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

namespace Wheel

abbrev A (w : Wheel) : Dir := (w.i,w.s)
abbrev B (w : Wheel) : Dir := (w.j,!w.s)
abbrev C (w : Wheel) : Dir := (w.k,w.s)
abbrev D (w : Wheel) : Dir := (w.i,!w.s)
abbrev E (w : Wheel) : Dir := (w.j,w.s)
abbrev F (w : Wheel) : Dir := (w.k,!w.s)

theorem signs (w : Wheel) :
    w.A.2 = w.s ∧ w.B.2 = !w.s ∧ w.C.2 = w.s ∧
    w.D.2 = !w.s ∧ w.E.2 = w.s ∧ w.F.2 = !w.s := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ab (w : Wheel) : Adj w.A w.B := ⟨w.ij, by simp⟩
theorem bc (w : Wheel) : Adj w.B w.C := ⟨w.jk, by simp⟩
theorem cd (w : Wheel) : Adj w.C w.D := ⟨w.ik.symm, by simp⟩
theorem de (w : Wheel) : Adj w.D w.E := ⟨w.ij, by simp⟩
theorem ef (w : Wheel) : Adj w.E w.F := ⟨w.jk, by simp⟩
theorem fa (w : Wheel) : Adj w.F w.A := ⟨w.ik.symm, by simp⟩

theorem ne (w : Wheel) :
    w.A ≠ w.B ∧ w.A ≠ w.C ∧ w.A ≠ w.D ∧ w.A ≠ w.E ∧ w.A ≠ w.F ∧
    w.B ≠ w.A ∧ w.B ≠ w.C ∧ w.B ≠ w.D ∧ w.B ≠ w.E ∧ w.B ≠ w.F ∧
    w.C ≠ w.A ∧ w.C ≠ w.B ∧ w.C ≠ w.D ∧ w.C ≠ w.E ∧ w.C ≠ w.F ∧
    w.D ≠ w.A ∧ w.D ≠ w.B ∧ w.D ≠ w.C ∧ w.D ≠ w.E ∧ w.D ≠ w.F ∧
    w.E ≠ w.A ∧ w.E ≠ w.B ∧ w.E ≠ w.C ∧ w.E ≠ w.D ∧ w.E ≠ w.F ∧
    w.F ≠ w.A ∧ w.F ≠ w.B ∧ w.F ≠ w.C ∧ w.F ≠ w.D ∧ w.F ≠ w.E := by
  simp [A,B,C,D,E,F,w.ij,w.ik,w.jk,w.ij.symm,w.ik.symm,w.jk.symm]

theorem univ (w : Wheel) : (Finset.univ : Finset Dir) = {w.A,w.B,w.C,w.D,w.E,w.F} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [w.ne, Dir, Fintype.card_prod]

theorem total (w : Wheel) (C : Finset V) (m : ℕ) :
    totalH C m = H C m w.A + H C m w.B + H C m w.C + H C m w.D + H C m w.E + H C m w.F := by
  rw [totalH,w.univ]
  simp [w.ne, add_assoc]

theorem count (w : Wheel) (C : Finset V) (u : ℕ) :
    (Finset.univ.filter fun i => (U C u i).Nonempty).card =
      (if (U C u w.A).Nonempty then 1 else 0) + (if (U C u w.B).Nonempty then 1 else 0) +
      (if (U C u w.C).Nonempty then 1 else 0) + (if (U C u w.D).Nonempty then 1 else 0) +
      (if (U C u w.E).Nonempty then 1 else 0) + (if (U C u w.F).Nonempty then 1 else 0) := by
  rw [Finset.card_filter,w.univ]
  rw [Finset.sum_insert (by simp [w.ne]), Finset.sum_insert (by simp [w.ne]),
    Finset.sum_insert (by simp [w.ne]),Finset.sum_insert (by simp [w.ne]),
    Finset.sum_insert (by simp [w.ne]),Finset.sum_singleton]
  simp only [add_assoc]

theorem oneA (w : Wheel) (C : Finset V) (s : Dir → ℕ) {n : ℕ} (tn : s w.A ≤ n) :
    Packet C s n {w.A} (charge C (s w.A) w.A w.F w.B) :=
  Packet.one C s n _ _ _ tn w.fa.symm w.ab (by simp [w.ne])

theorem oneB (w : Wheel) (C : Finset V) (s : Dir → ℕ) {n : ℕ} (tn : s w.B ≤ n) :
    Packet C s n {w.B} (charge C (s w.B) w.B w.A w.C) :=
  Packet.one C s n _ _ _ tn w.ab.symm w.bc (by simp [w.ne])

theorem oneC (w : Wheel) (C : Finset V) (s : Dir → ℕ) {n : ℕ} (tn : s w.C ≤ n) :
    Packet C s n {w.C} (charge C (s w.C) w.C w.B w.D) :=
  Packet.one C s n _ _ _ tn w.bc.symm w.cd (by simp [w.ne])

theorem oneD (w : Wheel) (C : Finset V) (s : Dir → ℕ) {n : ℕ} (tn : s w.D ≤ n) :
    Packet C s n {w.D} (charge C (s w.D) w.D w.C w.E) :=
  Packet.one C s n _ _ _ tn w.cd.symm w.de (by simp [w.ne])

theorem oneE (w : Wheel) (C : Finset V) (s : Dir → ℕ) {n : ℕ} (tn : s w.E ≤ n) :
    Packet C s n {w.E} (charge C (s w.E) w.E w.D w.F) :=
  Packet.one C s n _ _ _ tn w.de.symm w.ef (by simp [w.ne])

theorem oneF (w : Wheel) (C : Finset V) (s : Dir → ℕ) {n : ℕ} (tn : s w.F ≤ n) :
    Packet C s n {w.F} (charge C (s w.F) w.F w.E w.A) :=
  Packet.one C s n _ _ _ tn w.ef.symm w.fa (by simp [w.ne])

theorem pairAB (w : Wheel) (C : Finset V) (s : Dir → ℕ) {n t : ℕ} (tn : t ≤ n)
    (si : s w.A = t) (sj : s w.B = t)
    (ui : (U C t w.A).Nonempty) (uj : (U C t w.B).Nonempty) :
    Packet C s n {w.A,w.B} (charge C t w.A w.B w.F + charge C t w.B w.A w.C + 2) :=
  Packet.pair C s tn _ _ _ _ si sj w.ab w.fa.symm w.bc
    (by simp [w.ne]) (by simp [w.ne]) ui uj

theorem pairBC (w : Wheel) (C : Finset V) (s : Dir → ℕ) {n t : ℕ} (tn : t ≤ n)
    (si : s w.B = t) (sj : s w.C = t)
    (ui : (U C t w.B).Nonempty) (uj : (U C t w.C).Nonempty) :
    Packet C s n {w.B,w.C} (charge C t w.B w.C w.A + charge C t w.C w.B w.D + 2) :=
  Packet.pair C s tn _ _ _ _ si sj w.bc w.ab.symm w.cd
    (by simp [w.ne]) (by simp [w.ne]) ui uj

theorem pairCD (w : Wheel) (C : Finset V) (s : Dir → ℕ) {n t : ℕ} (tn : t ≤ n)
    (si : s w.C = t) (sj : s w.D = t)
    (ui : (U C t w.C).Nonempty) (uj : (U C t w.D).Nonempty) :
    Packet C s n {w.C,w.D} (charge C t w.C w.D w.B + charge C t w.D w.C w.E + 2) :=
  Packet.pair C s tn _ _ _ _ si sj w.cd w.bc.symm w.de
    (by simp [w.ne]) (by simp [w.ne]) ui uj

theorem pairDE (w : Wheel) (C : Finset V) (s : Dir → ℕ) {n t : ℕ} (tn : t ≤ n)
    (si : s w.D = t) (sj : s w.E = t)
    (ui : (U C t w.D).Nonempty) (uj : (U C t w.E).Nonempty) :
    Packet C s n {w.D,w.E} (charge C t w.D w.E w.C + charge C t w.E w.D w.F + 2) :=
  Packet.pair C s tn _ _ _ _ si sj w.de w.cd.symm w.ef
    (by simp [w.ne]) (by simp [w.ne]) ui uj

theorem pairEF (w : Wheel) (C : Finset V) (s : Dir → ℕ) {n t : ℕ} (tn : t ≤ n)
    (si : s w.E = t) (sj : s w.F = t)
    (ui : (U C t w.E).Nonempty) (uj : (U C t w.F).Nonempty) :
    Packet C s n {w.E,w.F} (charge C t w.E w.F w.D + charge C t w.F w.E w.A + 2) :=
  Packet.pair C s tn _ _ _ _ si sj w.ef w.de.symm w.fa
    (by simp [w.ne]) (by simp [w.ne]) ui uj

theorem pairFA (w : Wheel) (C : Finset V) (s : Dir → ℕ) {n t : ℕ} (tn : t ≤ n)
    (si : s w.F = t) (sj : s w.A = t)
    (ui : (U C t w.F).Nonempty) (uj : (U C t w.A).Nonempty) :
    Packet C s n {w.F,w.A} (charge C t w.F w.A w.E + charge C t w.A w.F w.B + 2) :=
  Packet.pair C s tn _ _ _ _ si sj w.fa w.ef.symm w.ab
    (by simp [w.ne]) (by simp [w.ne]) ui uj

theorem tripleDEF (w : Wheel) (C : Finset V) (s : Dir → ℕ) {n t : ℕ} (tn : t ≤ n)
    (si : s w.D = t) (sj : s w.E = t) (sk : s w.F = t)
    (ui : (U C t w.D).Nonempty) (uj : (U C t w.E).Nonempty) (uk : (U C t w.F).Nonempty) :
    Packet C s n {w.D,w.E,w.F}
      (charge C t w.D w.E w.C + charge C t w.E w.D w.F + charge C t w.F w.E w.A + 4) :=
  Packet.triple C s tn _ _ _ _ _ si sj sk w.de w.ef w.cd.symm w.fa
    (by simp [w.ne]) (by simp [w.ne]) (by simp [w.ne]) ui uj uk

end Wheel

/-- At spread u+1 exactly D, E and F advance. -/
def ThreeRun (C : Finset V) (u : ℕ) (w : Wheel) : Prop :=
  ¬(U C u w.A).Nonempty ∧ ¬(U C u w.B).Nonempty ∧ ¬(U C u w.C).Nonempty ∧
    (U C u w.D).Nonempty ∧ (U C u w.E).Nonempty ∧ (U C u w.F).Nonempty

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 5. Parity -/

/-!
Arithmetic of the first-return argument in adjusted coordinates.
This file classifies the equality cases of the combined projection and
strip estimate. The geometric estimates enter as hypotheses.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.FirstReturn

/-- Mismatch between two parity bits. -/
def mismatch (x y : Int) : Int := if x = y then 0 else 1

/-- The three possible values of the surplus, the C-site discrepancy,
the adjusted parities of B and C at s, and the adjusted turn parity at s. -/
def ThreeCases (η ρ b c r : Int) : Prop :=
  (η = 1 ∧ ρ = 1 ∧ b = 1 ∧ c = 0 ∧ r = 0) ∨
  (η = 1 ∧ ρ = 2 ∧ b = 1 ∧ c = 0 ∧ r = 1) ∨
  (η = 2 ∧ ρ = 1 ∧ b = 1 ∧ c = 1 ∧ r = 1)

/-- The part of the doubled inequality before adding nonnegative errors.
Here e allows one exceptional split, v is the delay to the first B stall,
and α, β are the parities of the A, B heights at their respective first stalls. -/
def charge (η ρ g v α β r e : Int) : Int :=
  η + ρ + g + 2 * v - 2 + 2 * α - 2 * β - r - 2 * e

private theorem site_min {η ρ b c r : Int}
    (hη : 1 ≤ η)
    (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1)
    (hηp : η % 2 = (b + c) % 2) (hρp : ρ % 2 = (b + r - c) % 2)
    (hsite : c + mismatch b c + mismatch r c ≤ ρ) :
    r + 2 ≤ η + ρ := by
  unfold mismatch at hsite
  split at hsite <;> split at hsite <;> omega

/-- In particular the combined charge is nonnegative. Neither the number
of elapsed turns nor the discrepancy has any assumed upper bound. -/
theorem charge_nonneg {η ρ g v α β b c r e : Int}
    (hη : 1 ≤ η)
    (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1)
    (hηp : η % 2 = (b + c) % 2) (hρp : ρ % 2 = (b + r - c) % 2)
    (hsite : c + mismatch b c + mismatch r c ≤ ρ)
    (hg : 2 ≤ g) (hv : 1 ≤ v) (hα : 0 ≤ α) (hβ : β ≤ 1) (he : e ≤ 1) :
    0 ≤ charge η ρ g v α β r e := by
  have hm := site_min hη hb hc hr hηp hρp hsite
  unfold charge
  omega

/-- Rk is the accumulated slack at k. The other gaps in the strip,
occupied-width and terminal estimates may each be arbitrary nonnegative
integers. A nonpositive total forces every one of them to vanish. -/
theorem parity_classification
    {η ρ g v α β b c r e pk Rk strip width terminal : Int}
    (hη : 1 ≤ η)
    (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1)
    (hηp : η % 2 = (b + c) % 2) (hρp : ρ % 2 = (b + r - c) % 2)
    (hsite : c + mismatch b c + mismatch r c ≤ ρ)
    (hg : 2 ≤ g) (hv : 1 ≤ v) (hα : 0 ≤ α) (hβ : β = (b + v - 1) % 2)
    (he : e ≤ 1) (hpk : e = 1 → pk = 0)
    (hR : 0 ≤ Rk) (hs : 0 ≤ strip) (hw : 0 ≤ width) (ht : 0 ≤ terminal)
    (hbound : charge η ρ g v α β r e + 2 * Rk + strip + width + terminal ≤ 0) :
    charge η ρ g v α β r e = 0 ∧
    Rk = 0 ∧ strip = 0 ∧ width = 0 ∧ terminal = 0 ∧
    g = 2 ∧ v = 1 ∧ α = 0 ∧ β = 1 ∧ e = 1 ∧ pk = 0 ∧
    ρ = c + mismatch b c + mismatch r c ∧ ThreeCases η ρ b c r := by
  have hm := site_min hη hb hc hr hηp hρp hsite
  have hβ' : β ≤ 1 := by omega
  have hzero := charge_nonneg hη hb hc hr hηp hρp hsite hg hv hα hβ' he
  have htight : η + ρ = r + 2 ∧ b = 1 := by
    unfold charge at hbound
    omega
  have hcases : ρ = c + mismatch b c + mismatch r c ∧ ThreeCases η ρ b c r := by
    unfold mismatch ThreeCases at *
    split at hsite <;> split at hsite <;> simp_all <;> omega
  unfold charge at *
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, hpk (by omega), hcases⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.FirstReturn

/- Section 6. Charge -/

/-!
From the three geometric estimates to the first-return parity cases.
Heights are adjusted and can be negative. The input estimates are separate.
The layer estimate is required only at a horizon with enough C stalls.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.FirstReturn

/-- Number of odd-parity turns among the n turns strictly after a turn
with parity χ. The term added at a successor is the new parity bit. -/
def splitsAfter (χ : Int) : Nat → Int
  | 0 => 0
  | n + 1 => splitsAfter χ n + (χ + n + 1) % 2

theorem splitsAfter_eq (χ : Int) (n : Nat) :
    2 * splitsAfter χ n = (n : Int) + (χ + n) % 2 - χ % 2 := by
  induction n with
  | zero => simp [splitsAfter]
  | succ n ih => rw [splitsAfter]; omega

/-- Clock times, adjusted turn parity offset, inner heights, outer heights
at s, accumulated slack R, and the retained C width V at i. -/
structure ReturnData where
  s : Int
  k : Int
  i : Int
  t : Int
  v : Int
  ε : Int
  A : Int → Int
  B : Int → Int
  C : Int → Int
  d : Int
  e : Int
  f : Int
  R : Int → Int
  V : Int

namespace ReturnData

def p (x : ReturnData) (q : Int) := (q + x.ε) % 2
def a (x : ReturnData) := x.A x.s
def b (x : ReturnData) := x.B x.s
def c (x : ReturnData) := x.C x.s
def η (x : ReturnData) := x.a + x.b + x.c + x.d + x.e + x.f - 4*x.s
def ρ (x : ReturnData) := x.b + x.d - x.c
def M (x : ReturnData) := x.a + x.b + x.d + x.e - 2*x.s
def Bstar (x : ReturnData) := x.B (x.s + x.v)
def α (x : ReturnData) := x.A x.i % 2
def β (x : ReturnData) := x.Bstar % 2
def χ (x : ReturnData) := x.p (x.k + 1)
def N (x : ReturnData) := splitsAfter x.χ (x.i - x.k - 2).toNat
def nC (x : ReturnData) (q : Int) := q - x.s - (x.C q - x.c)
def Enough (x : ReturnData) (q : Int) := 2*x.N + 1 ≤ x.nC q - x.nC x.k
def Idle (x : ReturnData) (q : Int) :=
  x.A q = x.A (q-1) ∧ x.B q = x.B (q-1) ∧ x.C q = x.C (q-1)
def Horizon (x : ReturnData) (q : Int) := (q = x.t ∨ q = x.t-1) ∧ x.i < q ∧ x.Idle q
def K (x : ReturnData) (q : Int) :=
  x.A q % 2 - x.B q % 2 + x.C q % 2 +
    mismatch (x.A q % 2) (x.p q) + mismatch (x.C q % 2) (x.p q)
def g (x : ReturnData) (q : Int) := x.K q + x.B q % 2

/-- Only the stated consequences of chronology and the local height rules
are needed. The last field gives the two coordinates of a site attaining c. -/
structure Run (x : ReturnData) : Prop where
  gap : 2 ≤ x.i - x.k
  late : x.i + 2 ≤ x.t
  delay : 1 ≤ x.v
  riseA : x.i - x.s - 1 ≤ x.A x.t - x.a
  riseB : x.Bstar = x.b + x.v - 1
  monoB : x.Bstar ≤ x.B x.t
  monoC : x.c ≤ x.C x.k
  slack : 0 ≤ x.R (x.s+1) ∧ x.R (x.s+1) ≤ x.R x.k
  positive : 1 ≤ x.η
  back : x.A x.t + x.B x.t + x.C x.t + x.d + x.e + x.f + 3*(x.t-x.s) = 4*x.t
  parity : x.a % 2 = x.p x.s ∧ x.d % 2 = x.p x.s ∧
    x.e % 2 = x.p x.s ∧ x.f % 2 = x.p x.s
  stalls : x.Idle x.t
  fresh : ∀ J ∈ [x.A, x.B, x.C], J (x.t-1) ≠ J (x.t-1-1) →
    J (x.t-1) % 2 = x.p (x.t-1)
  site : ∃ u w : Int, u ≤ x.b ∧ w ≤ x.d ∧ u % 2 = x.c % 2 ∧
    w % 2 = x.c % 2 ∧ x.c = u + w - x.c % 2

/-- The independent stops, terminal projection, and retained layer bound.
The floors use Euclidean integer division for signed adjusted heights. -/
structure Estimates (x : ReturnData) : Prop where
  width : x.M + (x.Bstar - x.b) + 2*x.α - x.β - x.p x.s ≤ 2*x.V
  terminal : ∀ q, x.Horizon q →
    x.B q + x.d + x.f + 2*x.R q + x.K q ≤ 2*x.s
  layer : ∀ q, x.Horizon q → x.Enough q →
    x.V ≤ x.R q - x.R x.k + x.B q / 2 - x.Bstar / 2 + x.χ

theorem lag {x : ReturnData} (h : x.Run) :
    x.nC x.t = x.η + (x.A x.t - x.a) + (x.B x.t - x.b) ∧
    2*x.N + x.χ + (x.B x.t - x.b) + 1 ≤ x.nC x.t - x.nC x.k := by
  have hs := splitsAfter_eq x.χ (x.i - x.k - 2).toNat
  have hc : 0 ≤ x.χ ∧ x.χ ≤ 1 := by unfold χ p; omega
  have hi := h.gap
  have ha := h.riseA
  have hb := h.back
  have hm := h.monoC
  have hp := h.positive
  unfold N nC η a b c at *
  omega

private theorem site_cost {x : ReturnData} (h : x.Run) :
    x.c % 2 + mismatch (x.b % 2) (x.c % 2) + mismatch (x.p x.s) (x.c % 2) ≤ x.ρ := by
  obtain ⟨u,w,hu,hw,pu,pw,eq⟩ := h.site
  have pd := h.parity.2.1
  unfold ρ mismatch
  split <;> split <;> omega

private theorem bit_cost (a c p : Int) :
    2 ≤ a%2 + c%2 + mismatch (a%2) (p%2) + mismatch (c%2) (p%2) ∨
    a%2 = 0 ∧ c%2 = 0 ∧ p%2 = 0 := by
  unfold mismatch
  split <;> split <;> omega

private theorem previous_idle {x : ReturnData} (h : x.Run) (cost : x.g x.t < 2) :
    x.Idle (x.t-1) ∧ x.B x.t % 2 = 0 ∧ 2 ≤ x.g (x.t-1) := by
  have bits : x.A x.t % 2 = 0 ∧ x.C x.t % 2 = 0 ∧ x.p x.t = 0 := by
    rcases bit_cost (x.A x.t) (x.C x.t) (x.t+x.ε) with high | low
    · unfold g K p at cost; omega
    · exact low
  obtain ⟨ha,hc,hp⟩ := bits
  have hb : x.B x.t % 2 = 0 := by
    have endSum := h.back
    have par := h.parity
    unfold p at *
    omega
  obtain ⟨sa,sb,sc⟩ := h.stalls
  have prev : x.p (x.t-1) = 1 := by unfold p at *; omega
  have idle : x.Idle (x.t-1) := by
    unfold Idle
    have fa := h.fresh x.A (by simp)
    have fb := h.fresh x.B (by simp)
    have fc := h.fresh x.C (by simp)
    exact ⟨by apply Classical.byContradiction; intro hh; have := fa hh; omega,
           by apply Classical.byContradiction; intro hh; have := fb hh; omega,
           by apply Classical.byContradiction; intro hh; have := fc hh; omega⟩
  refine ⟨idle,hb,?_⟩
  unfold g K
  rw [← sa, ← sb, ← sc, ha, hb, hc, prev]
  simp [mismatch]

def stripGap (x : ReturnData) (q : Int) :=
  2*(x.R q - x.R x.k + x.B q / 2 - x.Bstar / 2 + x.χ - x.V)
def widthGap (x : ReturnData) := 2*x.V - (x.M + (x.Bstar-x.b) + 2*x.α - x.β - x.p x.s)
def terminalGap (x : ReturnData) (q : Int) := 2*x.s - (x.B q + x.d + x.f + 2*x.R q + x.K q)
def cost (x : ReturnData) (q : Int) := charge x.η x.ρ (x.g q) x.v x.α x.β (x.p x.s) x.χ

theorem cancellation {x : ReturnData} (h : x.Run) (q : Int) :
    x.cost q + 2*x.R x.k + x.stripGap q + x.widthGap + x.terminalGap q = 0 := by
  have hb := h.riseB
  unfold cost charge stripGap widthGap terminalGap η ρ M g β
  omega

private theorem gaps {x : ReturnData} (E : x.Estimates) {q : Int} (hq : x.Horizon q) (en : x.Enough q) :
    0 ≤ x.stripGap q ∧ 0 ≤ x.widthGap ∧ 0 ≤ x.terminalGap q := by
  have ls := E.layer q hq en
  have wd := E.width
  have tm := E.terminal q hq
  unfold stripGap widthGap terminalGap
  omega

private theorem parities {x : ReturnData} (h : x.Run) :
    x.η % 2 = (x.b % 2 + x.c % 2) % 2 ∧
    x.ρ % 2 = (x.b % 2 + x.p x.s - x.c % 2) % 2 := by
  have hp := h.parity
  unfold η ρ
  omega

private theorem minimum {x : ReturnData} (h : x.Run) : x.p x.s + 2 ≤ x.η + x.ρ := by
  obtain ⟨he,hr⟩ := parities h
  have z := charge_nonneg (g := 2) (v := 1) (α := 0) (β := 1) (e := 1)
    h.positive (b := x.b % 2) (c := x.c % 2) (r := x.p x.s)
    (by omega) (by omega) (by unfold p; omega)
    he hr (site_cost h) (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold charge at z
  omega

/-- Use t if its corner charge suffices. Otherwise the three stalls
persist at t-1. Since B ended even, a zero restart allowance forces at
least one B rise, providing the missing turn of lag. -/
theorem choose_horizon {x : ReturnData} (h : x.Run) (E : x.Estimates) :
    ∃ q, x.Horizon q ∧ x.Enough q ∧ 2 ≤ x.g q := by
  have hl := (lag h).2
  have hv := h.delay
  have hb := h.riseB
  have hm := h.monoB
  have hc : 0 ≤ x.χ := by unfold χ p; omega
  have ht := h.late
  have term : x.Horizon x.t := ⟨Or.inl rfl, by omega, h.stalls⟩
  have en : x.Enough x.t := by unfold Enough; omega
  by_cases good : 2 ≤ x.g x.t
  · exact ⟨x.t,term,en,good⟩
  obtain ⟨prev,even,cost⟩ := previous_idle h (by omega)
  refine ⟨x.t-1, ⟨Or.inr rfl, by omega, prev⟩, ?_, cost⟩
  have extra : 1 ≤ x.χ + (x.B x.t - x.b) := by
    have nz := gaps E term en
    have z := cancellation h x.t
    have nr := h.slack
    have mn := minimum h
    have nn : 0 ≤ x.g x.t := by
      unfold g K mismatch
      split <;> split <;> omega
    unfold ReturnData.cost charge α β at z
    omega
  have st := h.stalls.2.2
  unfold Enough nC
  unfold nC at hl
  omega

/-- The estimates become equalities at the chosen horizon. In particular
any stricter occupied-width estimate, such as one from a missing common
D,E endpoint, is impossible. -/
theorem classify {x : ReturnData} (h : x.Run) (E : x.Estimates) :
    x.R (x.s+1) = 0 ∧ x.R x.k = 0 ∧
    x.v = 1 ∧ x.α = 0 ∧ x.β = 1 ∧ x.χ = 1 ∧ x.p x.k = 0 ∧
    x.widthGap = 0 ∧ ThreeCases x.η x.ρ (x.b%2) (x.c%2) (x.p x.s) ∧
    ∃ q, x.Horizon q ∧ x.Enough q ∧ x.g q = 2 ∧
      x.stripGap q = 0 ∧ x.terminalGap q = 0 := by
  obtain ⟨q,hq,en,hg⟩ := choose_horizon h E
  obtain ⟨ls,wd,tm⟩ := gaps E hq en
  obtain ⟨he,hr⟩ := parities h
  have nr := h.slack
  have hb := h.riseB
  have z := parity_classification (b := x.b%2) (c := x.c%2) (r := x.p x.s)
    (v := x.v) (α := x.α) (β := x.β) (e := x.χ) (pk := x.p x.k)
    h.positive (by omega) (by omega) (by unfold p; omega)
    he hr (site_cost h) hg h.delay (by unfold α; omega)
    (by unfold β; omega) (by unfold χ p; omega) (by unfold χ p; omega)
    (Rk := x.R x.k) (by omega) ls wd tm (Int.le_of_eq (cancellation h q))
  obtain ⟨_,rk,sl,wi,te,gg,vv,aa,bb,cc,pk,_,cases⟩ := z
  exact ⟨by omega,rk,vv,aa,bb,cc,pk,wi,cases,q,hq,en,gg,sl,te⟩

/-- An absent common endpoint removes at least one site from the union.
This doubled loss is incompatible with the exact width just proved. -/
theorem endpoint_burns {x : ReturnData} (h : x.Run) (E : x.Estimates) {burns : Prop}
    (loss : ¬burns →
      x.M + (x.Bstar - x.b) + 2*x.α - x.β - x.p x.s + 2 ≤ 2*x.V) :
    burns := by
  obtain ⟨_,_,_,_,_,_,_,tight,_⟩ := classify h E
  apply Classical.byContradiction
  intro absent
  have strict := loss absent
  unfold widthGap at tight
  omega

end ReturnData

end Bio.hexagonal_grid_firefighter_one_per_turn.FirstReturn

/- Section 7. Chronology -/

/-!
Chronology after the last stall of the terminal three advancing directions.
Use adjusted heights throughout. The two stopping inequalities are inputs,
with the corner and parity terms displayed explicitly.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.FirstReturn.Chronology

abbrev Height := Int → Int
def idle (J : Height) (u : Int) : Prop := J u = J (u-1)
def up (J : Height) (u : Int) : Prop := J u = J (u-1) + 1
def bit (ε u : Int) : Int := (u+ε)%2

structure Steps (ε t : Int) (J : Height) : Prop where
  move : ∀ u, 0 < u → u ≤ t → idle J u ∨ up J u
  fresh : ∀ u, 0 < u → u ≤ t → up J u → J u % 2 = bit ε u

structure Frame where
  A : Height
  B : Height
  C : Height
  D : Height
  E : Height
  F : Height
  ε : Int
  s : Int
  t : Int

/-- The first stall of J strictly after s, up to and including t. -/
structure First (J : Height) (s t i : Int) : Prop where
  lo : s < i
  hi : i ≤ t
  stop : idle J i
  before : ∀ q, s < q → q < i → up J q

namespace Frame

def H (x : Frame) (q : Int) := x.A q + x.B q + x.C q + x.D q + x.E q + x.F q
def M (x : Frame) := x.A x.s + x.B x.s + x.D x.s + x.E x.s - 2*x.s
def p (x : Frame) (q : Int) := bit x.ε q
def Idle (x : Frame) (q : Int) := idle x.A q ∧ idle x.B q ∧ idle x.C q
def K (x : Frame) (q : Int) := x.A q % 2 - x.B q % 2 + x.C q % 2 +
  mismatch (x.A q % 2) (x.p q) + mismatch (x.C q % 2) (x.p q)
def nC (x : Frame) (q : Int) := q - x.s - (x.C q - x.C x.s)

structure Run (x : Frame) : Prop where
  eps : 0 ≤ x.ε ∧ x.ε ≤ 1
  pos : 0 < x.s
  lt : x.s < x.t
  stepA : Steps x.ε x.t x.A
  stepB : Steps x.ε x.t x.B
  stepC : Steps x.ε x.t x.C
  stepD : Steps x.ε x.t x.D
  stepE : Steps x.ε x.t x.E
  stepF : Steps x.ε x.t x.F
  baseC : x.C 0 = -x.ε
  baseF : x.F 0 = x.ε
  runD : ∀ q, x.s < q → q ≤ x.t → up x.D q
  runE : ∀ q, x.s < q → q ≤ x.t → up x.E q
  runF : ∀ q, x.s < q → q ≤ x.t → up x.F q
  stalls : x.Idle x.t
  high : 4*x.s < x.H x.s
  back : x.H x.t = 4*x.t
  site : ∃ u w : Int, u ≤ x.B x.s ∧ w ≤ x.D x.s ∧ u % 2 = x.C x.s % 2 ∧
    w % 2 = x.C x.s % 2 ∧ x.C x.s = u + w - x.C x.s % 2

/-- Final consecutive estimates, with slack allowed at the penultimate turn. -/
def Terminal (x : Frame) (R : Height) : Prop :=
  ∀ q, (q = x.t ∨ q = x.t-1) → x.Idle q →
    x.B q + x.D q + x.F q + x.K q + 2*R q ≤ 2*q

/-- Stop F at s, A and B at arbitrary stalls i and j. Stop C,D,E
together at k. In the second estimate k is the later of i,j. -/
structure Projections (x : Frame) : Prop where
  stopped : ∀ i j k, x.s < i → i ≤ x.t → x.s < j → j ≤ x.t →
    x.s < k → k ≤ x.t → idle x.A i → idle x.B j → idle x.C k →
    x.A i + x.B j + x.D x.s + x.E x.s + (k-x.s) +
      (2 + x.A i % 2 - x.B j % 2 + x.C k % 2 - x.p x.s +
        mismatch (x.C k % 2) (x.p k)) ≤ 2*max (max i j) k
  active : ∀ i j k, x.s < i → i ≤ x.t → x.s < j → j ≤ x.t →
    k = max i j → idle x.A i → idle x.B j → up x.C k →
    x.A i + x.B j + x.C k + x.E x.s - x.B k +
      (2 + x.A i % 2 - x.B j % 2 - x.p x.s +
        mismatch (x.B k % 2) (x.p k)) ≤ 2*k

/-- Write i,j,m for the first stalls of A,B,C. The last C stall before i
is k. Thus the run from k+1 through i includes at least two advances. -/
structure Timing (x : Frame) (i j m k : Int) : Prop where
  firstA : First x.A x.s x.t i
  firstB : First x.B x.s x.t j
  firstC : First x.C x.s x.t m
  order : max j m < i
  count : j - x.s ≤ x.nC i
  jk : j ≤ k
  ki : k < i
  lastC : idle x.C k
  runC : ∀ q, k < q → q ≤ i → up x.C q
  three : 3 ≤ x.M
  separation : x.M + (j-x.s) - 2 ≤ i-k
  gap : 2 ≤ i-k
  late : i+2 ≤ x.t

def data (x : Frame) (i j k : Int) (R : Height) (V : Int) : ReturnData where
  A := x.A
  B := x.B
  C := x.C
  d := x.D x.s
  e := x.E x.s
  f := x.F x.s
  ε := x.ε
  s := x.s
  k := k
  i := i
  t := x.t
  v := j-x.s
  R := R
  V := V

def flip (x : Frame) : Frame := {x with A := x.C, C := x.A, D := x.F, F := x.D}

/-- Projection inputs for an E stall at s. The mixed stops pair B
with whichever of A and C stalls earlier. The constants are lower bounds
after forgetting the parity terms. -/
structure Center (x : Frame) : Prop where
  same : ∀ i m, x.s < i → i ≤ x.t → x.s < m → m ≤ x.t →
    idle x.A i → idle x.C m →
    x.A i + x.C m + x.E x.s + 4 ≤ 2*max i m
  final : x.B x.t + 2*x.D x.s + 2*x.F x.s - x.E x.s - 3 ≤ 2*x.s
  tied : ∀ i j, x.s < j → j < i → i ≤ x.t → idle x.A i → idle x.B j → idle x.C i →
    x.A i + x.B j + x.C i + x.E x.s + 5 ≤ 2*i
  earlyA : ∀ i j q, x.s < i → i ≤ x.t → x.s < j → j ≤ x.t →
    q = max i j → idle x.A i → idle x.B j → up x.C q →
    x.A i + x.B j + x.E x.s + 2*x.C q - x.B q - x.D q + 3 ≤ 2*q
  earlyC : ∀ m j q, x.s < m → m ≤ x.t → x.s < j → j ≤ x.t →
    q = max m j → idle x.C m → idle x.B j → up x.A q →
    x.C m + x.B j + x.E x.s + 2*x.A q - x.B q - x.F q + 3 ≤ 2*q

end Frame

theorem Steps.bounds {J : Height} {ε : Int} {t : Int} (h : Steps ε t J) {l r : Int} (hl : 0 ≤ l)
    (lr : l ≤ r) (hr : r ≤ t) : J l ≤ J r ∧ J r ≤ J l + (r-l) := by
  induction n : (r-l).toNat generalizing r with
  | zero =>
    rw [show r = l by omega]
    omega
  | succ n ih =>
    have := ih (r := r-1) (by omega) (by omega) (by omega)
    have mov := h.move r (by omega) hr
    unfold idle up at mov
    omega

theorem advances {J : Height} {l r : Int} (lr : l ≤ r) (run : ∀ q, l < q → q ≤ r → up J q) :
    J r = J l + (r-l) := by
  induction n : (r-l).toNat generalizing r with
  | zero =>
    rw [show r = l by omega]
    omega
  | succ n ih =>
    have := ih (r := r-1) (by omega) (fun q lo hi => run q lo (by omega)) (by omega)
    have mov := run r (by omega) (by omega)
    unfold up at mov
    omega

theorem First.value {J : Height} {s : Int} {t : Int} {i : Int} (h : First J s t i) : J i = J s + (i-s) - 1 := by
  have lo := h.lo
  have := advances (J := J) (l := s) (r := i-1) (by omega)
    (fun q l r => h.before q l (by omega))
  rw [h.stop]
  omega

theorem First.prefix {J : Height} {s : Int} {t : Int} {i : Int} (h : First J s t i) {q : Int} (l : s ≤ q) (r : q < i) :
    J q = J s + (q-s) :=
  advances l (fun u lo hi => h.before u lo (by omega))

theorem First.unique {J : Height} {s : Int} {t : Int} {i : Int} {j : Int} (h : First J s t i) (g : First J s t j) : i = j := by
  by_cases lt : i < j
  · have := g.before i h.lo lt
    have := h.stop
    unfold up idle at *
    omega
  by_cases gt : j < i
  · have := h.before j g.lo gt
    have := g.stop
    unfold up idle at *
    omega
  omega

theorem Steps.first {J : Height} {ε : Int} {s : Int} {t : Int} (h : Steps ε t J) (hs : 0 ≤ s) (lt : s < t) (endJ : idle J t) :
    ∃ i, First J s t i := by
  have aux : ∀ l, 0 ≤ l → l < t → ∃ i, First J l t i := by
    intro l lo hi
    induction n : (t-l).toNat generalizing l with
    | zero => omega
    | succ n ih =>
      rcases h.move (l+1) (by omega) (by omega) with st|act
      · exact ⟨l+1,by omega,by omega,st,by intros; omega⟩
      have more : l+1 < t := by
        by_cases eq : l+1 = t
        · rw [eq] at act
          unfold idle up at *
          omega
        omega
      obtain ⟨i,g⟩ := ih (l+1) (by omega) more (by omega)
      have p := g.lo
      refine ⟨i,by omega,g.hi,g.stop,?_⟩
      intro q hq hq'
      by_cases eq : q = l+1
      · exact eq.symm ▸ act
      exact g.before q (by omega) hq'
  exact aux s hs lt

/-- Extract the last stall from a strict deficit in growth across an interval. -/
theorem Steps.last {J : Height} {ε : Int} {t : Int} (h : Steps ε t J) {l r : Int} (hl : 0 ≤ l) (lr : l ≤ r) (hr : r ≤ t)
    (small : J r < J l + (r-l)) :
    ∃ k, l < k ∧ k ≤ r ∧ idle J k ∧ ∀ q, k < q → q ≤ r → up J q := by
  induction n : (r-l).toNat generalizing r with
  | zero =>
    rw [show r = l by omega] at small
    omega
  | succ n ih =>
    rcases h.move r (by omega) hr with st|act
    · exact ⟨r,by omega,by omega,st,by intros; omega⟩
    obtain ⟨k,lk,kr,st,run⟩ := ih (r := r-1) (by omega) (by omega)
      (by unfold up at act; omega) (by omega)
    refine ⟨k,lk,by omega,st,?_⟩
    intro q lo hi
    by_cases eq : q = r
    · exact eq.symm ▸ act
    exact run q lo (by omega)

theorem Steps.prev_parity {J : Height} {ε : Int} {s : Int} {t : Int} (h : Steps ε t J) (hs : 0 ≤ s) (lt : s < t)
    (mov : up J (s+1)) : J s % 2 = bit ε s := by
  have fresh := h.fresh (s+1) (by omega) (by omega) mov
  unfold up at mov
  rw [show s+1-1 = s by omega] at mov
  unfold bit at *
  omega

theorem Steps.restart_cap {J : Height} {ε : Int} {s : Int} {t : Int} (h : Steps ε t J) (hs : 0 < s) (lt : s < t)
    (st : idle J s) (mov : up J (s+1)) (base : J 0 = ε) : J s ≤ s+ε-2 := by
  have pre := h.bounds (l := 0) (r := s-1) (by omega) (by omega) (by omega)
  have par := h.prev_parity (by omega) lt mov
  unfold idle at st
  unfold bit at par
  omega

theorem Steps.prev_idle {J : Height} {ε : Int} {t : Int} (h : Steps ε t J) (ht : 2 ≤ t) (st : idle J t)
    (par : J t % 2 = bit ε t) : idle J (t-1) := by
  rcases h.move (t-1) (by omega) (by omega) with st'|act
  · exact st'
  have := h.fresh (t-1) (by omega) (by omega) act
  unfold idle bit at *
  omega

namespace Frame

/-- The last step of the three advancing trajectories gives the parity relation
needed by the consecutive estimate. -/
private theorem terminal_bits {x : Frame} (h : x.Run) :
    1 ≤ x.K x.t ∨
      (x.A x.t % 2 = 0 ∧ x.B x.t % 2 = 0 ∧ x.C x.t % 2 = 0 ∧ x.p x.t = 0) := by
  have lo := h.pos
  have hi := h.lt
  have pd := h.stepD.fresh x.t (by omega) (by omega) (h.runD x.t hi (by omega))
  have pe := h.stepE.fresh x.t (by omega) (by omega) (h.runE x.t hi (by omega))
  have pf := h.stepF.fresh x.t (by omega) (by omega) (h.runF x.t hi (by omega))
  have hh := h.back
  unfold H at hh
  unfold K mismatch p
  split <;> split <;> omega

theorem Run.outer {x : Frame} (h : x.Run) {q : Int} (lo : x.s ≤ q) (hi : q ≤ x.t) :
    x.D q = x.D x.s + (q-x.s) ∧
    x.E q = x.E x.s + (q-x.s) ∧
    x.F q = x.F x.s + (q-x.s) :=
  ⟨advances lo (fun u l r => h.runD u l (by omega)),
   advances lo (fun u l r => h.runE u l (by omega)),
   advances lo (fun u l r => h.runF u l (by omega))⟩

/-- In adjusted coordinates this is G' ≥ 1 + (B_t-b) + 2 R(t−1).
The only low charge forces a second simultaneous stall on the previous turn. -/
theorem terminal_bound {x : Frame} {R : Height} (h : x.Run) (term : x.Terminal R) (mono : R (x.t-1) ≤ R x.t) :
    x.B x.t + x.D x.s + x.F x.s + 1 + 2*R (x.t-1) ≤ 2*x.s := by
  have lo := h.pos
  have hi := h.lt
  rcases terminal_bits h with good|⟨a,b,c,p0⟩
  · have bound := term x.t (Or.inl rfl) h.stalls
    have := h.outer (q := x.t) (by omega) (by omega)
    omega
  obtain ⟨sa,sb,sc⟩ := h.stalls
  have prev : x.Idle (x.t-1) :=
    ⟨h.stepA.prev_idle (by omega) sa (a.trans p0.symm),
     h.stepB.prev_idle (by omega) sb (b.trans p0.symm),
     h.stepC.prev_idle (by omega) sc (c.trans p0.symm)⟩
  have p1 : x.p (x.t-1) = 1 := by unfold p bit at *; omega
  have now : x.K (x.t-1) = 2 := by
    unfold K
    rw [← sa, ← sb, ← sc, a, b, c, p1]
    decide
  have bound := term (x.t-1) (Or.inr rfl) prev
  have := h.outer (q := x.t-1) (by omega) (by omega)
  unfold idle at sb
  omega

theorem Run.three {x : Frame} (h : x.Run) (f : idle x.F x.s) : 3 ≤ x.M := by
  have pos := h.pos
  have lt := h.lt
  have high := h.high
  have base := h.baseC
  have capF := h.stepF.restart_cap pos lt f (h.runF _ (by omega) (by omega)) h.baseF
  have capC := h.stepC.bounds (l := 0) (r := x.s) (by omega) (by omega) (by omega)
  unfold M
  unfold H at high
  omega

private theorem clean_stopped {i : Int} {j : Int} {k : Int} {x : Frame} (p : x.Projections)
    (li : x.s < i) (hi : i ≤ x.t) (lj : x.s < j) (hj : j ≤ x.t)
    (lk : x.s < k) (hk : k ≤ x.t)
    (a : idle x.A i) (b : idle x.B j) (c : idle x.C k) :
    x.A i + x.B j + x.D x.s + x.E x.s + (k-x.s) ≤ 2*max (max i j) k := by
  have bound := p.stopped i j k li hi lj hj lk hk a b c
  unfold Frame.p bit mismatch at bound
  split at bound <;> omega

private theorem clean_active {i : Int} {j : Int} {k : Int} {x : Frame} (p : x.Projections) (a : First x.A x.s x.t i)
    (b : First x.B x.s x.t j) (kmax : k = max i j) (c : up x.C k) :
    x.A i + x.B j + x.C k + x.E x.s - x.B k ≤ 2*k := by
  have bound := p.active i j k a.lo a.hi b.lo b.hi kmax a.stop b.stop c
  unfold Frame.p bit mismatch at bound
  split at bound <;> omega

/-- Applying the three stalled stops with k = max i j would already cost
more than the budget, whatever the order. -/
theorem active_at_max {i : Int} {j : Int} {x : Frame} (h : x.Run) (p : x.Projections) (three : 3 ≤ x.M)
    (a : First x.A x.s x.t i) (b : First x.B x.s x.t j) :
    up x.C (max i j) := by
  have pos := h.pos
  have ai := a.lo
  have bi := b.lo
  have ah := a.hi
  have bh := b.hi
  rcases h.stepC.move (max i j) (by omega) (by omega) with st|act
  · have bound := clean_stopped p ai ah bi bh (by omega) (by omega) a.stop b.stop st
    have va := a.value
    have vb := b.value
    unfold M at three
    omega
  exact act

private theorem enough_stalls {i : Int} {j : Int} {x : Frame} (h : x.Run) (p : x.Projections)
    (bound : x.B x.t + x.D x.s + x.F x.s + 1 ≤ 2*x.s)
    (a : First x.A x.s x.t i) (b : First x.B x.s x.t j) (act : up x.C (max i j)) :
    min i j - x.s ≤ x.nC (max i j) := by
  have high := h.high
  have pos := h.pos
  have ai := a.lo
  have ah := a.hi
  have bh := b.hi
  have va := a.value
  have vb := b.value
  have proj := clean_active p a b rfl act
  have mono := h.stepB.bounds (l := max i j) (r := x.t) (by omega) (by omega) (by omega)
  unfold nC
  unfold H at high
  omega

/-- The last stall is extracted by a strict deficit over the interval
from min i j through max i j − 1. -/
private theorem choose_last {i : Int} {j : Int} {x : Frame} (h : x.Run) (a : First x.A x.s x.t i) (b : First x.B x.s x.t j)
    (act : up x.C (max i j)) (en : min i j - x.s ≤ x.nC (max i j)) :
    ∃ k, min i j ≤ k ∧ k < max i j ∧ idle x.C k ∧
      ∀ q, k < q → q ≤ max i j → up x.C q := by
  have pos := h.pos
  have ai := a.lo
  have bi := b.lo
  have ah := a.hi
  have bh := b.hi
  have mono := h.stepC.bounds (l := x.s) (r := min i j - 1) (by omega) (by omega) (by omega)
  have deficit : x.C (max i j - 1) < x.C (min i j - 1) + (max i j - 1 - (min i j - 1)) := by
    unfold nC at en
    unfold up at act
    omega
  obtain ⟨k,lo,hi,st,run⟩ := h.stepC.last (by omega) (by omega) (by omega) deficit
  refine ⟨k,by omega,by omega,st,?_⟩
  intro q l r
  by_cases eq : q = max i j
  · exact eq.symm ▸ act
  exact run q l (by omega)

theorem Run.M_delay {j : Int} {x : Frame} (h : x.Run)
    (bound : x.B x.t + x.D x.s + x.F x.s + 1 ≤ 2*x.s)
    (b : First x.B x.s x.t j) : 1+(j-x.s) ≤ x.M := by
  have pos := h.pos
  have lo := b.lo
  have hi := b.hi
  have mono := h.stepB.bounds (l := j) (r := x.t) (by omega) hi (by omega)
  have vb := b.value
  have high := h.high
  obtain ⟨u,w,hu,hw,_,_,eq⟩ := h.site
  unfold H at high
  unfold M
  omega

private theorem order_and_gap {i : Int} {j : Int} {k : Int} {x : Frame} (p : x.Projections) (bound : 1+(j-x.s) ≤ x.M)
    (a : First x.A x.s x.t i) (b : First x.B x.s x.t j)
    (lo : min i j ≤ k) (hi : k < max i j) (st : idle x.C k) :
    j < i ∧ x.M + (j-x.s) - 2 ≤ i-k := by
  have ai := a.lo
  have bi := b.lo
  have ah := a.hi
  have bh := b.hi
  have va := a.value
  have vb := b.value
  have proj := clean_stopped p ai ah bi bh (by omega) (by omega) a.stop b.stop st
  unfold M at *
  omega

theorem late {i : Int} {x : Frame} (h : x.Run) (p : x.Projections) (three : 3 ≤ x.M) (a : First x.A x.s x.t i) :
    i + 2 ≤ x.t := by
  have pos := h.pos
  have lt := h.lt
  have ai := a.lo
  have ah := a.hi
  have va := a.value
  have monoA := h.stepA.bounds (l := i) (r := x.t) (by omega) ah (by omega)
  have monoB := h.stepB.bounds (l := x.s) (r := x.t) (by omega) (by omega) (by omega)
  obtain ⟨at',bt,ct⟩ := h.stalls
  have proj := clean_stopped p lt (by omega) lt (by omega) lt (by omega) at' bt ct
  unfold M at three
  omega

theorem chronology {x : Frame} {R : Height} (h : x.Run) (term : x.Terminal R) (mono : R (x.t-1) ≤ R x.t)
    (nonneg : 0 ≤ R (x.t-1)) (p : x.Projections) (f : idle x.F x.s) :
    ∃ i j m k : Int, x.Timing i j m k := by
  have pos := h.pos
  have lt := h.lt
  obtain ⟨stA,stB,stC⟩ := h.stalls
  obtain ⟨i,a⟩ := h.stepA.first (by omega) lt stA
  obtain ⟨j,b⟩ := h.stepB.first (by omega) lt stB
  obtain ⟨m,c⟩ := h.stepC.first (by omega) lt stC
  have three := h.three f
  have bound : x.B x.t + x.D x.s + x.F x.s + 1 ≤ 2*x.s := by
    have := terminal_bound h term mono
    omega
  have act := active_at_max h p three a b
  have en := enough_stalls h p bound a b act
  obtain ⟨k,lo,hi,st,run⟩ := choose_last h a b act en
  obtain ⟨ji,sep⟩ := order_and_gap p (h.M_delay bound b) a b lo hi st
  rw [show min i j = j by omega] at lo en
  rw [show max i j = i by omega] at hi en run
  have bj := b.lo
  have mk : m ≤ k := by
    by_cases le : m ≤ k
    · exact le
    have := c.before k (by omega) (by omega)
    unfold up idle at *
    omega
  exact ⟨i,j,m,k,a,b,c,by omega,en,lo,hi,st,run,three,sep,by omega,late h p three a⟩

theorem no_tie {i : Int} {j : Int} {k : Int} {x : Frame} {m : Int} (times : x.Timing i j m k) {i' j' m' k' : Int}
    (other : x.flip.Timing i' j' m' k') : False := by
  have ai := times.firstA.unique (j := m') other.firstC
  have cm := times.firstC.unique (j := i') other.firstA
  have one := times.order
  have two := other.order
  omega

theorem timing_run {i : Int} {j : Int} {k : Int} {x : Frame} {R : Height} {m : Int} (h : x.Run) (times : x.Timing i j m k)
    (slack : 0 ≤ R (x.s+1) ∧ R (x.s+1) ≤ R k) (V : Int) :
    (x.data i j k R V).Run := by
  have pos := h.pos
  have lt := h.lt
  have ai := times.firstA.lo
  have ah := times.firstA.hi
  have bi := times.firstB.lo
  have bh := times.firstB.hi
  have ji := times.order
  have jk := times.jk
  have ki := times.ki
  have actA := times.firstA.before (x.s+1) (by omega) (by omega)
  have pa := h.stepA.prev_parity (by omega) lt actA
  have pd := h.stepD.prev_parity (by omega) lt (h.runD _ (by omega) (by omega))
  have pe := h.stepE.prev_parity (by omega) lt (h.runE _ (by omega) (by omega))
  have pf := h.stepF.prev_parity (by omega) lt (h.runF _ (by omega) (by omega))
  refine ⟨times.gap, times.late, ?_, ?_, ?_, ?_, ?_, slack, ?_, ?_,
    ⟨pa,pd,pe,pf⟩, h.stalls, ?_, h.site⟩
  · change 1 ≤ j-x.s
    omega
  · have val := times.firstA.value
    have := h.stepA.bounds (l := i) (r := x.t) (by omega) ah (by omega)
    change i - x.s - 1 ≤ x.A x.t - x.A x.s
    omega
  · change x.B (x.s + (j-x.s)) = x.B x.s + (j-x.s) - 1
    rw [show x.s + (j-x.s) = j by omega]
    exact times.firstB.value
  · change x.B (x.s + (j-x.s)) ≤ x.B x.t
    rw [show x.s + (j-x.s) = j by omega]
    exact (h.stepB.bounds (by omega) bh (by omega)).1
  · exact (h.stepC.bounds (l := x.s) (r := k) (by omega) (by omega) (by omega)).1
  · change 1 ≤ x.H x.s - 4*x.s
    have := h.high
    omega
  · change x.A x.t + x.B x.t + x.C x.t + x.D x.s + x.E x.s + x.F x.s +
      3*(x.t-x.s) = 4*x.t
    have hh := h.back
    have := h.outer (q := x.t) (by omega) (by omega)
    unfold H at hh
    omega
  · intro J mem diff
    have step : Steps x.ε x.t J := by
      change J ∈ [x.A,x.B,x.C] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl|rfl|rfl
      · exact h.stepA
      · exact h.stepB
      · exact h.stepC
    rcases step.move (x.t-1) (by omega) (by omega) with st|act
    · exact False.elim (diff st)
    exact step.fresh (x.t-1) (by omega) (by omega) act

/-- If E has a last stall at s, either A and C are the first two stops
or one of their two rows can be charged as active at the later of the
other two stops. Both orientations include all possible ties. -/
theorem no_center {x : Frame} {R : Height} (h : x.Run) (term : x.Terminal R) (mono : R (x.t-1) ≤ R x.t)
    (nonneg : 0 ≤ R (x.t-1)) (p : x.Center) (baseE : x.E 0 = x.ε)
    (ad : x.s ≤ x.A x.s + x.D x.s) (cf : x.s ≤ x.C x.s + x.F x.s)
    (e : idle x.E x.s) : False := by
  have pos := h.pos
  have lt := h.lt
  have eps := h.eps
  have cap := h.stepE.restart_cap pos lt e (h.runE _ (by omega) (by omega)) baseE
  obtain ⟨stA,stB,stC⟩ := h.stalls
  obtain ⟨i,a⟩ := h.stepA.first (by omega) lt stA
  obtain ⟨j,b⟩ := h.stepB.first (by omega) lt stB
  obtain ⟨m,c⟩ := h.stepC.first (by omega) lt stC
  have ai := a.lo
  have bi := b.lo
  have ci := c.lo
  have ah := a.hi
  have bh := b.hi
  have ch := c.hi
  have va := a.value
  have vb := b.value
  have vc := c.value
  have high := h.high
  unfold H at high
  by_cases both : max i m ≤ j
  · have bound := p.same i m ai ah ci ch a.stop c.stop
    have gb := terminal_bound h term mono
    have mb := h.stepB.bounds (l := j) (r := x.t) (by omega) bh (by omega)
    omega
  have last := p.final
  by_cases first : max i j < m
  · have rise := c.prefix (q := max i j) (by omega) first
    have early := p.earlyA i j (max i j) ai ah bi bh rfl a.stop b.stop
      (c.before _ (by omega) first)
    have d := (h.outer (q := max i j) (by omega) (by omega)).1
    have mb := h.stepB.bounds (l := max i j) (r := x.t) (by omega) (by omega) (by omega)
    omega
  by_cases tied : i = m
  · subst m
    have bound := p.tied i j bi (by omega) ah a.stop b.stop c.stop
    have mb := h.stepB.bounds (l := x.s) (r := x.t) (by omega) (by omega) (by omega)
    obtain ⟨u,w,hu,hw,_,_,eq⟩ := h.site
    omega
  have later : max m j < i := by omega
  have rise := a.prefix (q := max m j) (by omega) later
  have early := p.earlyC m j (max m j) ci ch bi bh rfl c.stop b.stop
    (a.before _ (by omega) later)
  have f := (h.outer (q := max m j) (by omega) (by omega)).2.2
  have mb := h.stepB.bounds (l := max m j) (r := x.t) (by omega) (by omega) (by omega)
  omega

end Frame
end Bio.hexagonal_grid_firefighter_one_per_turn.FirstReturn.Chronology

/- Section 8. Views -/

/-!
# Signed trajectories of the actual six fronts

Turns here are integers so the later counting proof can take differences
without truncation. Only nonnegative times enter any projection.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open FirstReturn FirstReturn.Chronology

def line (R : Finset V) (j : Dir) (a q : ℤ) : ℤ := H R q.toNat j + a

theorem pos_turn {q : ℤ} (pos : 0 < q) : ∃ n : ℕ, q = (n:ℤ)+1 :=
  ⟨(q-1).toNat, by omega⟩

theorem idle_line {R : Finset V} {j : Dir} {a : ℤ} {n : ℕ} :
    idle (line R j a) ((n:ℤ)+1) ↔ ¬(U R n j).Nonempty := by
  simp only [idle, line, Int.add_sub_cancel, Int.toNat_natCast, show ((n:ℤ)+1).toNat = n+1 by omega]
  rw [H_move]
  split <;> simp_all

theorem up_line {R : Finset V} {j : Dir} {a : ℤ} {n : ℕ} :
    up (line R j a) ((n:ℤ)+1) ↔ (U R n j).Nonempty := by
  simp only [up, line, Int.add_sub_cancel, Int.toNat_natCast, show ((n:ℤ)+1).toNat = n+1 by omega]
  rw [H_move]
  split <;> simp_all
  omega

theorem line_steps (R : Finset V) (j : Dir) (a ε t : ℤ) (e : a % 2 = ε % 2) :
    Steps ε t (line R j a) := by
  constructor
  · intro q pos _
    obtain ⟨n,rfl⟩ := pos_turn pos
    rw [idle_line,up_line]
    exact or_iff_not_imp_left.mpr Classical.not_not.mp
  · intro q pos _ h
    obtain ⟨n,rfl⟩ := pos_turn pos
    have hp := active_parity (wave_legal R n Finset.univ) j (up_line.mp h)
    unfold line bit
    rw [show ((n:ℤ)+1).toNat = n+1 by omega]
    omega

theorem realized (R : Finset V) (n : ℕ) (i : Dir) :
    ∃ x ∈ burn R n, ht i x = H R n i := by
  by_cases e : H R n i = 0
  · refine ⟨origin,root _ _,?_⟩
    simp [e,ht,TwoSite.ht]
  obtain ⟨x,hx,h⟩ := Finset.exists_mem_eq_sup (burn R n)
    (show (burn R n).Nonempty from ⟨_,root _ _⟩) (fun x => (ht i x).toNat)
  change H R n i = (ht i x).toNat at h
  exact ⟨x,hx,by omega⟩

namespace Wheel

/-- Reflect across the B,E axis. -/
def revW (w : Wheel) : Wheel := ⟨w.k,w.j,w.i,w.s,w.jk.symm,w.ik.symm,w.ij.symm⟩

def eps (w : Wheel) : ℤ := if w.s then 0 else 1

def frame (w : Wheel) (R : Finset V) (s t : ℤ) : Frame where
  A := line R w.A (-w.eps)
  B := line R w.B (-w.eps)
  C := line R w.C (-w.eps)
  D := line R w.D w.eps
  E := line R w.E w.eps
  F := line R w.F w.eps
  ε := w.eps
  s := s
  t := t

theorem total_frame (w : Wheel) (R : Finset V) (s t q : ℤ) :
    (w.frame R s t).H q = (totalH R q.toNat : ℤ) := by
  simp only [Frame.H,frame,line,w.total]
  omega

theorem site_frame (w : Wheel) (R : Finset V) (s t : ℤ) :
    let x := w.frame R s t
    ∃ u v : ℤ, u ≤ x.B s ∧ v ≤ x.D s ∧ u % 2 = x.C s % 2 ∧
      v % 2 = x.C s % 2 ∧ x.C s = u + v - x.C s % 2 := by
  obtain ⟨y,hy,ey⟩ := realized R s.toNat w.C
  have h := face_identity w.bc.symm w.cd (by simp [w.ne]) y
  have hb := max_le hy w.B
  have hd := max_le hy w.D
  have pb := face_parity w.B y
  have pd := face_parity w.D y
  have pc := face_parity w.C y
  refine ⟨ht w.B y - w.eps,ht w.D y + w.eps,?_⟩
  simp only [frame,line]
  cases he : w.s <;> simp only [eps, sign, he,
    Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] at * <;> omega

theorem frame_run {R : Finset V} (w : Wheel) {s : ℤ} {n : ℕ} (low : FirstLow R n)
    (pos : 0 < s) (lt : s < (n:ℤ)+1) (tri : ThreeRun R n w)
    (go : ∀ v : ℕ, s ≤ v → v ≤ n →
      (U R v w.D).Nonempty ∧ (U R v w.E).Nonempty ∧ (U R v w.F).Nonempty) :
    (w.frame R s ((n:ℤ)+1)).Run := by
  have ea : -w.eps % 2 = w.eps % 2 := by omega
  refine ⟨?_,pos,lt,line_steps _ _ _ _ _ ea,line_steps _ _ _ _ _ ea,
    line_steps _ _ _ _ _ ea,line_steps _ _ _ _ _ rfl,line_steps _ _ _ _ _ rfl,
    line_steps _ _ _ _ _ rfl,?_,?_,?_,?_,?_,?_,?_,?_,w.site_frame _ _ _⟩
  · simp only [frame,eps]; split <;> omega
  · simp [frame,line,H_zero]
  · simp [frame,line,H_zero]
  · intro q h l
    change s < q at h
    change q ≤ (n:ℤ)+1 at l
    obtain ⟨v,rfl⟩ := pos_turn (show 0 < q by omega)
    exact up_line.mpr (go v (by omega) (by omega)).1
  · intro q h l
    change s < q at h
    change q ≤ (n:ℤ)+1 at l
    obtain ⟨v,rfl⟩ := pos_turn (show 0 < q by omega)
    exact up_line.mpr (go v (by omega) (by omega)).2.1
  · intro q h l
    change s < q at h
    change q ≤ (n:ℤ)+1 at l
    obtain ⟨v,rfl⟩ := pos_turn (show 0 < q by omega)
    exact up_line.mpr (go v (by omega) (by omega)).2.2
  · exact ⟨idle_line.mpr tri.1,idle_line.mpr tri.2.1,idle_line.mpr tri.2.2.1⟩
  · change 4*s < (w.frame _ _ _).H s
    rw [total_frame]
    have := low.before s.toNat (by omega) (by omega)
    omega
  · change (w.frame _ _ _).H ((n:ℤ)+1) = 4*((n:ℤ)+1)
    rw [total_frame,show ((n:ℤ)+1).toNat = n+1 by omega,low.equal]
    omega

end Wheel
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 9. Paths -/

/-!
Delayed paths on the honeycomb in adjusted coordinates, for the C-row argument.
Heights, coordinates and turn numbers use signed integers. A site is (X,Y,Z).
The fire dynamics here enter through local predecessor and spread rules and
row bounds. The final injection is conditional on these rules, the run and
the available time. No assumption of disjointness of paths is needed.
-/

namespace Honeycomb.Paths

abbrev Site := Int × Int × Int

def X (q : Site) := q.1
def Y (q : Site) := q.2.1
def Z (q : Site) := q.2.2
def parity (q : Site) := X q + Y q + Z q
def A (q : Site) := 2 * X q - parity q
def C (q : Site) := 2 * Z q - parity q
def D (q : Site) := - A q

/-- Allowed honeycomb edges in the adjusted coordinates. -/
def Edge (p q : Site) : Prop :=
  (parity p = 0 ∧
    (q = (X p + 1, Y p, Z p) ∨ q = (X p, Y p + 1, Z p) ∨ q = (X p, Y p, Z p + 1))) ∨
  (parity p = 1 ∧
    (q = (X p - 1, Y p, Z p) ∨ q = (X p, Y p - 1, Z p) ∨ q = (X p, Y p, Z p - 1)))

/-- An edge gaining one unit of C cannot increase X. If the child is odd,
its parent has parity zero and the step is the positive Z step. -/
theorem edge_bounds {p q : Site} (e : Edge p q) :
    C q ≤ C p + 1 ∧
    (C q = C p + 1 → X q ≤ X p ∧ (C q % 2 = 1 → 2 * X q = A p)) := by
  rcases e with ⟨h,rfl|rfl|rfl⟩ | ⟨h,rfl|rfl|rfl⟩ <;>
    simp only [C, A, parity, X, Y, Z] at * <;> omega

/-- Starting at a splitting site (x,1-x-m,m), take j pairs of steps
in directions -Y,+X, followed by pairs in directions -Y,+Z.
The argument n counts steps elapsed, so n = 0 gives the starting site. -/
def route (x m j n : Int) : Site :=
  (x + min j (n / 2), 1 - x - m - (n + 1) / 2, m + max 0 (n / 2 - j))

theorem route_edge (x m j n : Int) : Edge (route x m j n) (route x m j (n+1)) := by
  simp only [Edge, parity, route, X, Y, Z, Prod.mk.injEq]
  by_cases h : n % 2 = 0
  · right; exact ⟨by omega, Or.inr (Or.inl (by omega))⟩
  · left
    refine ⟨by omega, ?_⟩
    by_cases h : n / 2 < j
    · left; omega
    · right; right; omega

theorem route_start {x m j : Int} (hj : 0 ≤ j) :
    route x m j 0 = (x, 1 - x - m, m) := by
  simp only [route, Prod.mk.injEq]
  omega

theorem route_first {x m j : Int} (hj : 0 ≤ j) :
    route x m j 1 = (x, -x - m, m) := by
  simp only [route, Prod.mk.injEq]
  omega

/-- The first segment stays at Z = m. Above that level the route stays
at X = x+j. This describes the whole path, independently of its clock. -/
theorem route_shape {x m j n : Int} (hj : 1 ≤ j) (hn : 0 ≤ n) :
    x ≤ X (route x m j n) ∧ X (route x m j n) ≤ x+j ∧
    m ≤ Z (route x m j n) ∧
    (m < Z (route x m j n) → X (route x m j n) = x+j) ∧
    (2 ≤ n → x < X (route x m j n)) ∧
    (1 ≤ n → Y (route x m j n) < 1 - x - m) := by
  simp only [route, X, Y, Z]
  omega

/-- This compares arbitrary elapsed times, including visits on different turns. -/
theorem route_disjoint {x m j n y w k t : Int}
    (hm : m < w) (hx : y ≤ x) (hk : 1 ≤ k) (hj : k < j)
    (hn : 0 ≤ n) (ht : 0 ≤ t) : route x m j n ≠ route y w k t := by
  obtain ⟨_, _, _, right, _⟩ :=
    route_shape (x := x) (m := m) (j := j) (Int.le_trans hk (Int.le_of_lt hj)) hn
  obtain ⟨_, cap, low, _⟩ := route_shape (x := y) (m := w) hk ht
  intro eq
  rw [eq] at right
  omega

/-- The walk covers exactly the height gap d after its 2j-step detour. -/
theorem route_heights {x m j n d : Int} (hd : 1 ≤ d) (stop : n ≤ d + 2*j) :
    2*m - 1 ≤ C (route x m j n) ∧ C (route x m j n) ≤ 2*m - 1 + d ∧
    (C (route x m j n) = 2*m - 1 → Z (route x m j n) = m) ∧
    (n = d + 2*j → C (route x m j n) = 2*m - 1 + d) := by
  simp only [C, parity, route, X, Y, Z]
  omega

/-- Rank j is one-based, with smaller ranks belonging to later splits.
The parity condition and strict order alone give the spacing estimate. -/
theorem rank_bound {L : Nat} {u : Fin L → Int} {i c : Int}
    (order : ∀ a b, a.val < b.val → u b < u a)
    (odd : ∀ a, (c + u a - i) % 2 = 1)
    (before : ∀ a, u a < i) (a : Fin L) :
    2 * ((a.val : Int) + 1) ≤ i - u a + 1 := by
  obtain ⟨n,hn⟩ := a
  induction n with
  | zero => have := before ⟨0,hn⟩; simp only at *; omega
  | succ n ih =>
    have h : n < L := by omega
    have hu := order ⟨n,h⟩ ⟨n+1,hn⟩ (Nat.lt_succ_self n)
    have h₁ := odd ⟨n,h⟩
    have h₂ := odd ⟨n+1,hn⟩
    have := ih h
    simp only at *
    omega

/-- Local facts about the run. The C maximum on [l-1,i] is Ci+v-i,
and earlier burns have height at most that of turn l-1. The A bound
on [l,i) reflects its final stall at i. "burn q v" means burned by v,
whereas "due q v" means first exposed as a guard at v. -/
structure Run where
  l : Int
  r : Int
  i : Int
  T : Int
  Ai : Int
  Ci : Int
  CT : Int
  yD : Int
  x : Int → Int
  burn : Site → Int → Prop
  due : Site → Int → Prop
  restart : l ≤ r ∧ r ≤ l+1
  horizon : i ≤ T ∧ Ci ≤ CT
  grow : ∀ {q v w}, burn q v → v ≤ w → burn q w
  pred : ∀ {q v}, l ≤ v → burn q v → ¬ burn q (v-1) →
    ∃ p, burn p (v-1) ∧ Edge p q
  threat : ∀ {q v}, due q v → ∃ p, burn p (v-1) ∧ Edge p q
  spread : ∀ {p q v}, burn p v → Edge p q →
    burn q (v+1) ∨ ∃ w, w ≤ v+1 ∧ due q w
  capC : ∀ {q v}, burn q v → C q ≤ Ci + max (l-1) v - i
  capA : ∀ {q v}, l ≤ v → v < i → burn q v → A q ≤ Ai + v - i + 1
  capD : ∀ {q v}, l ≤ v → v ≤ i → burn q v → D q ≤ Ci + v - i + 2*yD
  row : ∀ v, l ≤ v → v ≤ i →
    (∃ q, burn q v ∧ C q = Ci + v - i ∧ X q = x v) ∧
      ∀ q, burn q v → C q = Ci + v - i → X q ≤ x v

namespace Run

/-- Linear C height during the run. -/
def c (b : Run) (u : Int) := b.Ci + u - b.i
def m (b : Run) (u : Int) := (b.c u + 1) / 2
def deadline (b : Run) := b.T - (b.CT + 1 - b.Ci)

def P (b : Run) (q : Site) : Prop :=
  Y q < b.yD ∧ X q ≤ (b.Ai + 1)/2 ∧ 2 * Z q ≥ b.c b.r + 1

/-- Useful splitting turns after the restart, excluding the restart itself. -/
structure Useful (b : Run) (u : Int) : Prop where
  afterRestart : b.l < u
  beforeEnd : u < b.i
  split : b.c u % 2 = 1
  child : b.burn (b.x u, -b.x u - b.m u, b.m u) (u+1)
  clear : ∀ q, Z q = b.m u → b.x u < X q → ¬ b.due q u

def path (b : Run) (u j n : Int) := route (b.x u) (b.m u) j n

/-- Each site on an advancing row beyond the restart has a parent
on the previous row. -/
theorem row_pred (b : Run) {v : Int} {q : Site} (lo : b.l < v)
    (fire : b.burn q v) (top : C q = b.c v) :
    ∃ p, b.burn p (v-1) ∧ C p = b.c (v-1) ∧ Edge p q := by
  have old : ¬ b.burn q (v-1) := by
    intro was
    have := b.capC was
    unfold c at top
    omega
  obtain ⟨p,hp,e⟩ := b.pred (by omega) fire old
  have cap := b.capC hp
  have lim := (edge_bounds e).1
  refine ⟨p,hp,?_,e⟩
  unfold c at *
  omega

theorem step_x (b : Run) {v : Int} (lo : b.l < v) (hi : v ≤ b.i) :
    b.x v ≤ b.x (v-1) := by
  obtain ⟨q,hq,hc,hx⟩ := (b.row v (by omega) hi).1
  obtain ⟨p,hp,hc',e⟩ := b.row_pred lo hq hc
  have bound := (b.row (v-1) (by omega) (by omega)).2 p hp hc'
  have eq : C q = C p + 1 := by unfold c at hc'; omega
  have := ((edge_bounds e).2 eq).1
  omega

/-- C-forward steps never move to the right. -/
theorem x_anti (b : Run) {u v : Int} (lo : b.l ≤ u) (ord : u ≤ v) (hi : v ≤ b.i) :
    b.x v ≤ b.x u := by
  suffices h : ∀ n : Nat, ∀ t : Int, t = u + n → t ≤ b.i → b.x t ≤ b.x u by
    exact h (v-u).toNat v (by omega) hi
  intro n
  induction n with
  | zero =>
    intro t ht _
    rw [show t = u by omega]
  | succ n ih =>
    intro t ht hit
    exact Int.le_trans (b.step_x (by omega) hit) (ih (t-1) (by omega) (by omega))

/-- The top C site at an odd splitting turn arrived by a positive Z step.
The parent's A height bounds twice the child's X. -/
theorem split_x (b : Run) {u : Int} (h : b.Useful u) :
    2 * b.x u ≤ b.Ai + u - b.i := by
  have lo := h.afterRestart
  have hi := h.beforeEnd
  obtain ⟨q,hq,hc,hx⟩ := (b.row u (by omega) (by omega)).1
  obtain ⟨p,hp,hc',e⟩ := b.row_pred lo hq hc
  have bound := b.capA (by omega) (by omega) hp
  have eq : C q = C p + 1 := by unfold c at hc'; omega
  have odd : C q % 2 = 1 := by rw [hc]; exact h.split
  have := ((edge_bounds e).2 eq).2 odd
  omega

theorem split_y (b : Run) {u : Int} (h : b.Useful u) :
    1 - b.x u - b.m u ≤ b.yD := by
  have lo := h.afterRestart
  have hi := h.beforeEnd
  have odd := h.split
  obtain ⟨q,hq,hc,hx⟩ := (b.row u (by omega) (by omega)).1
  have bound := b.capD (by omega) (by omega) hq
  have e := b.row_pred lo hq hc
  obtain ⟨p,_,hc',edge⟩ := e
  have hp : parity q = 1 := by
    unfold c at odd
    rcases edge with ⟨_,rfl|rfl|rfl⟩ | ⟨_,rfl|rfl|rfl⟩ <;>
      simp only [parity, C, X, Y, Z] at * <;> omega
  unfold m c D A C at *
  omega

/-- Every visited site after the start, including the first child, stays
in the strip P. The only rank restriction needed is the spacing bound. -/
theorem path_mem (b : Run) {u j n : Int} (h : b.Useful u) (hj : 1 ≤ j)
    (rank : 2*j ≤ b.i - u + 1) (hn : 1 ≤ n) : b.P (b.path u j n) := by
  have lo := h.afterRestart
  have range := b.restart
  have odd := h.split
  have y := b.split_y h
  have x := b.split_x h
  obtain ⟨_,hX,hZ,_,_,hY⟩ :=
    route_shape (x := b.x u) (m := b.m u) (n := n) hj (by omega)
  have y' := hY hn
  unfold P path
  unfold m c at *
  omega

/-- On the physical path, not just at the scheduled arrival times, C
stays between the two promised heights. -/
theorem path_range (b : Run) {u j n : Int} (h : b.Useful u) (stop : n ≤ b.i-u+2*j) :
    b.c u ≤ C (b.path u j n) ∧ C (b.path u j n) ≤ b.Ci ∧
    (C (b.path u j n) = b.c u → Z (b.path u j n) = b.m u) ∧
    (n = b.i-u+2*j → C (b.path u j n) = b.Ci) := by
  have hi := h.beforeEnd
  have split := h.split
  have eq : 2 * b.m u - 1 = b.c u := by unfold m; omega
  have bound := route_heights (m := b.m u) (x := b.x u) (by omega) stop
  rw [eq, show b.c u + (b.i-u) = b.Ci by unfold c; omega] at bound
  exact bound

theorem path_right (b : Run) {u j n : Int} (hj : 1 ≤ j) (hn : 2 ≤ n) :
    b.x u < X (b.path u j n) :=
  (route_shape (x := b.x u) (m := b.m u) (n := n) hj (by omega)).2.2.2.2.1 hn

/-- Ordinary guards arising from the early C steps have this property. -/
def G₀ (b : Run) (q : Site) : Prop :=
  ∃ v, b.r < v ∧ v ≤ b.i ∧ b.due q v ∧ C q = b.c v

/-- Extra guards avoid G₀ by definition. The height bound separates them
from all later-layer guards, which have strictly greater C than Ci. -/
def G₂ (b : Run) (q : Site) : Prop :=
  b.P q ∧ C q ≤ b.Ci ∧ (∃ v, b.r < v ∧ v ≤ b.T ∧ b.due q v) ∧ ¬ b.G₀ q

def S (b : Run) (q : Site) : Prop := b.P q ∧ C q = b.Ci ∧ b.burn q b.deadline
def V (b : Run) (q : Site) : Prop := b.P q ∧ C q = b.Ci ∧ b.burn q b.i

/-- A guard on or above the starting height was not due before the split.
This uses the C bound through the turn preceding the restart. -/
theorem due_lower (b : Run) {u v : Int} {q : Site} (h : b.Useful u) (high : b.c u ≤ C q)
    (guard : b.due q v) : u ≤ v := by
  have lo := h.afterRestart
  obtain ⟨p,hp,e⟩ := b.threat guard
  have cap := b.capC hp
  have step := (edge_bounds e).1
  unfold c at high
  omega

/-- No path site after the first child can be an ordinary guard.
At the split itself, use the clear endpoint. Later, the parent would be
on a C row whose largest X is already too small. -/
theorem avoid_ordinary (b : Run) {u j n : Int} (h : b.Useful u) (hj : 1 ≤ j)
    (hn : 2 ≤ n) (stop : n ≤ b.i-u+2*j) : ¬ b.G₀ (b.path u j n) := by
  rintro ⟨v,_,hi,guard,top⟩
  have lo := h.afterRestart
  obtain ⟨low,_,atStart,_⟩ := b.path_range h stop
  have right := b.path_right (u := u) hj hn
  have bound := b.due_lower h low guard
  by_cases eq : u = v
  · subst v
    exact h.clear _ (atStart top) right guard
  obtain ⟨p,hp,e⟩ := b.threat guard
  have cap := b.capC hp
  have step := (edge_bounds e).1
  have pre : C p = b.c (v-1) := by unfold c at *; omega
  have inc : C (b.path u j n) = C p + 1 := by unfold c at *; omega
  have parent := ((edge_bounds e).2 inc).1
  have rowX := (b.row (v-1) (by omega) (by omega)).2 p hp pre
  have anti := b.x_anti (u := u) (v := v-1) (by omega) (by omega) (by omega)
  omega

/-- At any later step a guard reached by its scheduled time is available
as an extra guard, even if it was placed before the split. -/
theorem guard_extra (b : Run) {u j n v : Int} (h : b.Useful u) (hj : 1 ≤ j)
    (rank : 2*j ≤ b.i-u+1) (clock : b.i+2*j ≤ b.deadline)
    (hn : 2 ≤ n) (stop : n ≤ b.i-u+2*j)
    (guard : b.due (b.path u j n) v) (byThen : v ≤ u+n) :
    b.G₂ (b.path u j n) := by
  obtain ⟨low,cap,atStart,_⟩ := b.path_range h stop
  have lower := b.due_lower h low guard
  have lo := h.afterRestart
  have restart := b.restart
  have horizon := b.horizon
  have strict : u < v := by
    by_cases eq : u = v
    · subst v
      obtain ⟨p,hp,e⟩ := b.threat guard
      have cap := b.capC hp
      have step := (edge_bounds e).1
      have eq : C (b.path u j n) = b.c u := by unfold c at *; omega
      exact False.elim (h.clear _ (atStart eq) (b.path_right hj hn) guard)
    omega
  refine ⟨b.path_mem h hj rank (by omega),cap,⟨v,by omega,?_,guard⟩,
    b.avoid_ordinary h hj hn stop⟩
  unfold deadline at clock
  omega

/-- If a path is unblocked then its endpoint is a new burn in S. -/
theorem endpoint_extra (b : Run) {u j : Int} (h : b.Useful u) (hj : 1 ≤ j)
    (rank : 2*j ≤ b.i-u+1) (clock : b.i+2*j ≤ b.deadline)
    (burning : b.burn (b.path u j (b.i-u+2*j)) (b.i+2*j)) :
    b.S (b.path u j (b.i-u+2*j)) ∧ ¬ b.V (b.path u j (b.i-u+2*j)) := by
  have lo := h.afterRestart
  have hi := h.beforeEnd
  have top := (b.path_range (j := j) h (Int.le_refl (b.i-u+2*j))).2.2.2 rfl
  refine ⟨⟨b.path_mem h hj rank (by omega),top,b.grow burning clock⟩,?_⟩
  rintro ⟨_,_,old⟩
  have right := b.path_right (u := u) (n := b.i-u+2*j) hj (by omega)
  have cap := (b.row b.i (by omega) (Int.le_refl _)).2 _ old (by omega)
  have anti := b.x_anti (u := u) (v := b.i) (by omega) (by omega) (by omega)
  omega

/-- One useful split supplies a guard or an extra endpoint on the path.
After the first child, spread follows the actual edges. A guard exposed
earlier than its scheduled encounter is counted using its actual due time. -/
theorem path_witness (b : Run) {u j : Int} (h : b.Useful u) (hj : 1 ≤ j)
    (rank : 2*j ≤ b.i-u+1) (clock : b.i+2*j ≤ b.deadline) :
    ∃ n : Int, 1 ≤ n ∧ n ≤ b.i-u+2*j ∧
      (b.G₂ (b.path u j n) ∨ b.S (b.path u j n) ∧ ¬ b.V (b.path u j n)) := by
  by_cases hit : ∃ n : Int, 2 ≤ n ∧ n ≤ b.i-u+2*j ∧ b.G₂ (b.path u j n)
  · obtain ⟨n,hn,stop,guard⟩ := hit
    exact ⟨n,by omega,stop,Or.inl guard⟩
  have through : ∀ n : Nat, ∀ k : Int, k = n+1 → k ≤ b.i-u+2*j →
      b.burn (b.path u j k) (u+k) := by
    intro n
    induction n with
    | zero =>
      intro k hk _
      rw [show k = 1 by omega, path, route_first (by omega)]
      exact h.child
    | succ n ih =>
      intro k hk stop
      have fire := ih (k-1) (by omega) (by omega)
      have e := route_edge (b.x u) (b.m u) j (k-1)
      rw [show k-1+1 = k by omega] at e
      have next := b.spread fire e
      rw [show u+(k-1)+1 = u+k by omega] at next
      rcases next with hq | ⟨v,byThen,guard⟩
      · exact hq
      · exact False.elim (hit ⟨k,by omega,stop,
          b.guard_extra h hj rank clock (by omega) stop guard byThen⟩)
  have hi := h.beforeEnd
  have fire := through (b.i-u+2*j-1).toNat (b.i-u+2*j) (by omega) (by omega)
  rw [show u+(b.i-u+2*j) = b.i+2*j by omega] at fire
  exact ⟨_,by omega,Int.le_refl _,Or.inr (b.endpoint_extra h hj rank clock fire)⟩

/-- An earlier useful split has smaller initial Z, starts weakly farther
right, and receives strictly larger rank. -/
theorem disjoint_paths (b : Run) {u v j k n t : Int} (hu : b.Useful u) (hv : b.Useful v)
    (order : u < v) (hk : 1 ≤ k) (hj : k < j) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    b.path u j n ≠ b.path v k t := by
  have lo := hu.afterRestart
  have hi := hv.beforeEnd
  have cu := hu.split
  have cv := hv.split
  have hm : b.m u < b.m v := by unfold m c at *; omega
  exact route_disjoint hm (b.x_anti (by omega) (Int.le_of_lt order) (by omega)) hk hj hn ht

/-- A list of L useful splits in reverse chronological order produces
L distinct charges. The deadline premise is the output of the stall
calculation. There is no bound on L or on the length of any path. -/
theorem path_injection (b : Run) {L : Nat} {u : Fin L → Int}
    (useful : ∀ a, b.Useful (u a))
    (order : ∀ a d, a.val < d.val → u d < u a)
    (clock : ∀ j : Int, 1 ≤ j → j ≤ L → b.i + 2*j ≤ b.deadline) :
    ∃ f : Fin L → Site, (∀ a, b.G₂ (f a) ∨ b.S (f a) ∧ ¬ b.V (f a)) ∧
      Function.Injective f := by
  let j (a : Fin L) := (a.val : Int) + 1
  have witness (a : Fin L) := b.path_witness (useful a) (j := j a)
    (by unfold j; omega)
    (rank_bound (i := b.i) (c := b.Ci) order
      (fun d => (useful d).split) (fun d => (useful d).beforeEnd) a)
    (clock (j a) (by unfold j; omega) (by unfold j; omega))
  let n (a : Fin L) := Classical.choose (witness a)
  have lower (a : Fin L) : 0 ≤ n a :=
    Int.le_trans (by decide : (0 : Int) ≤ 1) (Classical.choose_spec (witness a)).1
  let f (a : Fin L) := b.path (u a) (j a) (n a)
  have distinct (a d : Fin L) (lt : a.val < d.val) : f d ≠ f a :=
    b.disjoint_paths (useful d) (useful a) (order a d lt)
      (by unfold j; omega) (by unfold j; omega) (lower d) (lower a)
  refine ⟨f,fun a => (Classical.choose_spec (witness a)).2.2,?_⟩
  intro a d eq
  apply Fin.ext
  have ad : ¬ a.val < d.val := fun lt => distinct a d lt eq.symm
  have da : ¬ d.val < a.val := fun lt => distinct d a lt eq
  omega

end Run

end Honeycomb.Paths

/- Section 10. Singleton -/

/-!
The delayed A path for a one-site restart. All heights are adjusted.
The predicate `fire q u` means burned by u and `due q u` means a guard
first exposed at u. The six functions a through f bound the corresponding
signed heights A through F. Only A needs to be an actual maximum on a
specified interval. The argument uses no count of possible paths.
-/
namespace Honeycomb.Paths

def B (q : Site) := parity q - 2 * Y q
def E (q : Site) := - B q
def F (q : Site) := - C q

structure LocalFire (a b c d e f : Int → Int) (fire due : Site → Int → Prop)
    (ε : Int) : Prop where
  grow : ∀ {q u v}, fire q u → u ≤ v → fire q v
  pred : ∀ {q u}, 0 < u → fire q u → ¬ fire q (u-1) →
    ∃ p, fire p (u-1) ∧ Edge p q
  threat : ∀ {q u}, due q u → 0 < u ∧ ∃ p, fire p (u-1) ∧ Edge p q
  spread : ∀ {p q u}, 0 ≤ u → fire p u → Edge p q →
    fire q (u+1) ∨ ∃ v, v ≤ u+1 ∧ due q v
  cap : ∀ {q u}, 0 ≤ u → fire q u → (parity q = 0 ∨ parity q = 1) ∧
    A q ≤ a u ∧ B q ≤ b u ∧ C q ≤ c u ∧ D q ≤ d u ∧ E q ≤ e u ∧ F q ≤ f u
  fresh : ∀ {q u}, 0 < u → fire q u → ¬ fire q (u-1) → parity q = (u+ε)%2
  guard : ∀ {q u}, due q u → parity q = (u+ε)%2

/-- A necessary height condition for membership in a forward output.
At least one height advances at the preceding turn and the point is
above that new maximum. -/
def Output (a b c d e f : Int → Int) (q : Site) (u : Int) : Prop :=
  (a (u-2) < a (u-1) ∧ a (u-1) < A q) ∨
  (b (u-2) < b (u-1) ∧ b (u-1) < B q) ∨
  (c (u-2) < c (u-1) ∧ c (u-1) < C q) ∨
  (d (u-2) < d (u-1) ∧ d (u-1) < D q) ∨
  (e (u-2) < e (u-1) ∧ e (u-1) < E q) ∨
  (f (u-2) < f (u-1) ∧ f (u-1) < F q)

/-- The local implication of zero accumulated slack. From turn two,
every newly exposed guard and every advancing burn is covered. -/
def NoLoss (a b c d e f : Int → Int) (fire due : Site → Int → Prop) (T : Int) : Prop :=
  ∀ {q u}, 2 ≤ u → u ≤ T → due q u ∨ (fire q u ∧
    (a (u-1) < A q ∨ b (u-1) < B q ∨ c (u-1) < C q ∨
     d (u-1) < D q ∨ e (u-1) < E q ∨ f (u-1) < F q)) →
    Output a b c d e f q u

/-- A step up in A preserves Y or decreases it by one. The second
case is possible only on the negative Y edge of an odd parent. -/
theorem edge_A {p q : Site} (edge : Edge p q) :
    A q ≤ A p + 1 ∧ B q ≤ B p + 1 ∧
    (A q = A p + 1 →
      Y q ≤ Y p ∧ Y p - parity p ≤ Y q ∧
      (Y q < Y p → parity p = 1 ∧ q = (X p, Y p - 1, Z p))) := by
  rcases edge with ⟨h,rfl|rfl|rfl⟩ | ⟨h,rfl|rfl|rfl⟩ <;>
    simp only [A, B, parity, X, Y, Z, Prod.mk.injEq, and_true] at * <;> omega

theorem LocalFire.parent_A {a : Int → Int} {b : Int → Int} {c : Int → Int} {d : Int → Int} {e : Int → Int} {f : Int → Int} {fire : Site → Int → Prop} {due : Site → Int → Prop} {ε : Int} (h : LocalFire a b c d e f fire due ε)
    {u : Int} {q : Site} (pos : 0 < u) (rise : a u = a (u-1)+1)
    (burn : fire q u) (top : A q = a u) :
    ∃ p, fire p (u-1) ∧ A p = a (u-1) ∧ Edge p q := by
  have fresh : ¬fire q (u-1) := by
    intro old
    have := (h.cap (by omega) old).2.1
    omega
  obtain ⟨p,hp,edge⟩ := h.pred pos burn fresh
  have cap := (h.cap (by omega) hp).2.1
  have bound := (edge_A edge).1
  exact ⟨p,hp,by omega,edge⟩

theorem site_ext_A {p q : Site} (hp : parity p = 0 ∨ parity p = 1)
    (hq : parity q = 0 ∨ parity q = 1) (eqA : A p = A q) (eqY : Y p = Y q) :
    p = q := by
  apply Prod.ext
  · change X p = X q
    unfold A at *
    omega
  · apply Prod.ext
    · exact eqY
    · change Z p = Z q
      unfold A parity at *
      omega

private structure Drop (a : Int → Int) (fire : Site → Int → Prop)
    (s i w r : Int) (p : Site) : Prop where
  range : s ≤ r ∧ r < i
  fireAt : fire p r
  atTop : A p = a r
  split : parity p = 1
  first : Y p = w
  child : fire (X p, Y p - 1, Z p) (r+1)
  prev : ∀ q, fire q (r-1) → A q = a (r-1) → w ≤ Y q

/-- Until an odd split takes the negative Y edge all occupied A rows
are singletons. Keep a bound for the preceding row as well, to rule out
an earlier exposure of the first site of the detour. -/
private theorem first_drop {a : Int → Int} {b : Int → Int} {c : Int → Int} {d : Int → Int} {e : Int → Int} {f : Int → Int} {fire : Site → Int → Prop} {due : Site → Int → Prop} {ε : Int} {s : Int} {k : Int} {i : Int} {w : Int} (h : LocalFire a b c d e f fire due ε)
    (times : 2 ≤ s ∧ s < k ∧ k < i)
    (one : ∀ q, fire q s → A q = a s → Y q = w)
    (wide : ∃ p q, fire p k ∧ A p = a k ∧ fire q k ∧ A q = a k ∧ p ≠ q)
    (prev : ∀ q, fire q (s-1) → A q = a (s-1) → w ≤ Y q)
    (runA : ∀ u, s-2 ≤ u → u < i → a u = a s + (u-s)) :
    ∃ r p, Drop a fire s i w r p := by
  apply Classical.byContradiction
  intro absent
  have same (n : Nat) : ∀ u : Int, u = s+n → u ≤ k →
      (∀ q, fire q u → A q = a u → Y q = w) ∧
      (∀ q, fire q (u-1) → A q = a (u-1) → w ≤ Y q) := by
    induction n with
    | zero =>
      intro u eq _
      rw [show u = s by omega]
      exact ⟨one,prev⟩
    | succ n ih =>
      intro u eq hi
      obtain ⟨lastY,prevY⟩ := ih (u-1) (by omega) (by omega)
      refine ⟨?_,fun q hq top => Int.le_of_eq (lastY q hq top).symm⟩
      intro q hq top
      have rise : a u = a (u-1)+1 := by
        have := runA u (by omega) (by omega)
        have := runA (u-1) (by omega) (by omega)
        omega
      obtain ⟨p,hp,old,edge⟩ := h.parent_A (by omega) rise hq top
      have yp := lastY p hp old
      obtain ⟨le,_,dec⟩ := (edge_A edge).2.2 (by omega)
      by_cases lt : Y q < Y p
      · obtain ⟨odd,child⟩ := dec lt
        have hc : fire (X p,Y p-1,Z p) (u-1+1) := by
          rw [← child, show u-1+1 = u by omega]
          exact hq
        exact False.elim (absent ⟨u-1,p,⟨by omega,hp,old,odd,yp,hc,prevY⟩⟩)
      · omega
  have row := (same (k-s).toNat k (by omega) (by omega)).1
  obtain ⟨p,q,hp,ap,hq,aq,ne⟩ := wide
  exact ne (site_ext_A (h.cap (by omega) hp).1 (h.cap (by omega) hq).1
    (ap.trans aq.symm) ((row p hp ap).trans (row q hq aq).symm))

/-- After taking -Y,+Z from p, alternate -Y,+X. The index n counts
steps *after* the first two. At time r+n+2, the A height is a r+n. -/
def detour (p : Site) (n : Int) : Site :=
  (X p + n/2, Y p - 1 - (n+1)/2, Z p + 1)

theorem detour_first {p : Site} (odd : parity p = 1) :
    Edge (X p, Y p-1, Z p) (detour p 0) := by
  left
  refine ⟨?_,Or.inr (Or.inr ?_)⟩
  · simp only [parity,X,Y,Z] at *; omega
  · simp [detour,X,Y,Z]

theorem detour_edge {p : Site} (odd : parity p = 1) (n : Int) :
    Edge (detour p n) (detour p (n+1)) := by
  simp only [Edge,detour,parity,X,Y,Z,Prod.mk.injEq,and_true] at *
  by_cases h : n % 2 = 0
  · right
    exact ⟨by omega,Or.inr (Or.inl (by omega))⟩
  · left
    exact ⟨by omega,Or.inl (by omega)⟩

theorem detour_shape {p : Site} (odd : parity p = 1) {n : Int} (hn : 0 ≤ n) :
    parity (detour p n) = 1-n%2 ∧ A (detour p n) = A p+n ∧
    Y (detour p n) = Y p-1-(n+1)/2 ∧ X p ≤ X (detour p n) ∧
    D (detour p n) ≤ D p ∧ E (detour p n) ≤ E p ∧ F (detour p n) ≤ F p := by
  simp only [D,E,F,A,B,C,detour,parity,X,Y,Z,true_and] at *
  omega

private theorem lower_Y_step {w : Int} {p : Site} {q z : Site} {n : Int} (edge : Edge z q)
    (advance : A q = A z + 1) (odd : A p % 2 = 1)
    (level : A q = A p + n) (lower : w - n/2 ≤ Y z) :
    w - (n+1)/2 ≤ Y q := by
  have le := ((edge_A edge).2.2 advance).2.1
  have bit : parity z = 0 ∨ parity z = 1 := edge.imp And.left And.left
  unfold A at advance odd level
  omega

/-- Starting one turn before the split, Y can decrease at most once per
pair of A steps. The same inequality holds for a threatened site as for
a burn, since only the last edge is needed. -/
private theorem lower_Y {a : Int → Int} {b : Int → Int} {c : Int → Int} {d : Int → Int} {e : Int → Int} {f : Int → Int} {fire : Site → Int → Prop} {due : Site → Int → Prop} {ε : Int} {s : Int} {i : Int} {w : Int} {r : Int} {p : Site} (h : LocalFire a b c d e f fire due ε)
    (time : 2 ≤ s) (split : Drop a fire s i w r p)
    (runA : ∀ u, s-2 ≤ u → u < i → a u = a s + (u-s))
    {n : Int} (hn : 0 ≤ n) (stop : r+n ≤ i)
    {q z : Site} (old : fire z (r+n-1)) (edge : Edge z q)
    (level : A q = A p + n) : w - (n+1)/2 ≤ Y q := by
  have ord := split.range
  have ar := runA r (by omega) (by omega)
  have ap := split.atTop
  have odd : A p % 2 = 1 := by have := split.split; unfold A; omega
  have row (m : Nat) : ∀ u : Int, u = r+m-1 → u < i →
      ∀ y, fire y u → A y = a u → w - (m : Int)/2 ≤ Y y := by
    induction m with
    | zero =>
      intro u eq _ y hy above
      rw [show u = r-1 by omega] at hy above
      simpa using split.prev y hy above
    | succ m ih =>
      intro u eq hi y hy above
      have au := runA u (by omega) hi
      have ax := runA (u-1) (by omega) (by omega)
      obtain ⟨x,hx,top,e⟩ := h.parent_A (by omega) (by omega) hy above
      have lower := ih (u-1) (by omega) (by omega) x hx top
      have := lower_Y_step (n := (m : Int)) e (by omega) odd (by omega) lower
      omega
  have before := runA (r+n-1) (by omega) (by omega)
  have az := (h.cap (by omega) old).2.1
  have aq := (edge_A edge).1
  have lower := row n.toNat (r+n-1) (by omega) (by omega) z old (by omega)
  exact lower_Y_step edge (by omega) odd level (by omega)

/-- A guard on the detour cannot have been exposed before the walk
gets there. One turn early has the wrong parity. Two or more turns
early would put the guard one unit below the bound on Y. -/
private theorem not_early {a : Int → Int} {b : Int → Int} {c : Int → Int} {d : Int → Int} {e : Int → Int} {f : Int → Int} {fire : Site → Int → Prop} {due : Site → Int → Prop} {ε : Int} {s : Int} {i : Int} {w : Int} {r : Int} {p : Site} (h : LocalFire a b c d e f fire due ε)
    (time : 2 ≤ s) (split : Drop a fire s i w r p)
    (runA : ∀ u, s-2 ≤ u → u < i → a u = a s + (u-s))
    {n u : Int} (hn : 0 ≤ n) (stop : r+n ≤ i)
    (guard : due (detour p n) u) (byThen : u ≤ r+n+2) : u = r+n+2 := by
  have ord := split.range
  have ap := split.atTop
  have turn : parity p = (r+ε)%2 := by
    apply h.fresh (by omega) split.fireAt
    intro old
    have pre := (h.cap (by omega) old).2.1
    have ar := runA r (by omega) (by omega)
    have ax := runA (r-1) (by omega) (by omega)
    omega
  have odd := split.split
  have gu := h.guard guard
  obtain ⟨par,level,y,_⟩ := detour_shape odd hn
  apply Classical.byContradiction
  intro ne
  have early : u ≤ r+n := by omega
  obtain ⟨_,z,hz,edge⟩ := h.threat guard
  have old : fire z (r+n-1) := h.grow hz (by omega)
  have low := lower_Y h time split runA hn stop old edge level
  have := split.first
  omega

/-- At the scheduled turn no detour site, through the endpoint, can
belong to a preceding forward output. For B one uses stationarity,
for C the cap on B at the preceding site, and for D,E,F one can
compare to the split site itself. At the endpoint A has just stalled. -/
private theorem outside {a : Int → Int} {b : Int → Int} {c : Int → Int} {d : Int → Int} {e : Int → Int} {f : Int → Int} {fire : Site → Int → Prop} {due : Site → Int → Prop} {ε : Int} {s : Int} {i : Int} {w : Int} {r : Int} {p : Site} (h : LocalFire a b c d e f fire due ε)
    (time : 2 ≤ s) (split : Drop a fire s i w r p)
    (start : 3 ≤ a s)
    (runA : ∀ u, s-2 ≤ u → u < i → a u = a s + (u-s))
    (stall : a i = a (i-1) ∧ a (i+1) = a i)
    (stayB : ∀ u, s ≤ u → u ≤ i+2 → b u = b s)
    (lowC : ∀ u, s ≤ u → u ≤ i+2 → b s-1 ≤ c u)
    {n : Int} (hn : 0 ≤ n) (stop : r+n ≤ i)
    (capB : B (detour p n) ≤ b s + 1) : ¬ Output a b c d e f (detour p n) (r+n+2) := by
  have ord := split.range
  have ar := runA r (by omega) (by omega)
  have ap := split.atTop
  obtain ⟨_,level,_,right,leD,leE,leF⟩ := detour_shape split.split hn
  have two : 2 ≤ X p := by have := split.split; unfold A at ap; omega
  have topC : C (detour p n) ≤ b s-1 := by
    unfold C B parity at *
    omega
  have height : r+n < i → A (detour p n) = a (r+n) := by
    intro lt
    have := runA (r+n) (by omega) lt
    omega
  have same := stayB (r+n) (by omega) (by omega)
  have next := stayB (r+n+1) (by omega) (by omega)
  have lim := lowC (r+n+1) (by omega) (by omega)
  have old : fire p (r+n+1) := h.grow split.fireAt (by omega)
  obtain ⟨_,_,_,_,dCap,eCap,fCap⟩ := h.cap (by omega) old
  unfold Output
  rw [show r+n+2-2 = r+n by omega, show r+n+2-1 = r+n+1 by omega]
  by_cases eq : r+n = i
  · rw [eq] at next lim dCap eCap fCap same ⊢
    omega
  · have := height (by omega)
    omega

/-- The row at s cannot be a singleton with the stated bound on its
predecessors. The two distinct sites at k force a negative Y child.
If the walk from that child avoids all guards, it reaches a new A height
at i+2, after two stalls. Both a guard and that endpoint violate NoLoss. -/
theorem no_singleton {a : Int → Int} {b : Int → Int} {c : Int → Int} {d : Int → Int} {e : Int → Int} {f : Int → Int} {fire : Site → Int → Prop} {due : Site → Int → Prop} {ε : Int} {s : Int} {k : Int} {i : Int} {w : Int} (h : LocalFire a b c d e f fire due ε)
    (zero : NoLoss a b c d e f fire due (i+2))
    (times : 2 ≤ s ∧ s < k ∧ k < i)
    (start : 3 ≤ a s ∧ a s % 2 = 1)
    (one : ∀ q, fire q s → A q = a s → Y q = w)
    (wide : ∃ p q, fire p k ∧ A p = a k ∧ fire q k ∧ A q = a k ∧ p ≠ q)
    (prev : ∀ q, fire q (s-1) → A q = a (s-1) → w ≤ Y q)
    (runA : ∀ u, s-2 ≤ u → u < i → a u = a s + (u-s))
    (stall : a i = a (i-1) ∧ a (i+1) = a i)
    (stayB : ∀ u, s ≤ u → u ≤ i+2 → b u = b s)
    (lowC : ∀ u, s ≤ u → u ≤ i+2 → b s-1 ≤ c u) : False := by
  obtain ⟨r,p,split⟩ := first_drop h times one wide prev runA
  have ord := split.range
  have avoid (n : Int) := outside (n := n) h times.1 split start.1 runA stall stayB lowC
  have step (n : Int) (hn : 0 ≤ n) (stop : r+n ≤ i) (z : Site)
      (hz : fire z (r+n+1)) (edge : Edge z (detour p n)) :
      fire (detour p n) (r+n+2) := by
    rcases h.spread (by omega) hz edge with burn | ⟨u,time,guard⟩
    · rwa [show r+n+1+1 = r+n+2 by omega] at burn
    · have eq := not_early h times.1 split runA hn stop guard (by omega)
      subst u
      have bound := (h.cap (by omega) hz).2.2.1
      have stay := stayB (r+n+1) (by omega) (by omega)
      have along := (edge_A edge).2.1
      have output := zero (by omega) (by omega) (Or.inl guard)
      exact False.elim (avoid n hn stop (by omega) output)
  have walk (m : Nat) : ∀ n : Int, n = m → r+n ≤ i → fire (detour p n) (r+n+2) := by
    induction m with
    | zero =>
      intro n eq stop
      rw [show n = 0 by omega]
      apply step 0 (by omega) (by omega) _ _ (detour_first split.split)
      simpa using split.child
    | succ m ih =>
      intro n eq stop
      have old := ih (n-1) (by omega) (by omega)
      have edge := detour_edge split.split (n-1)
      rw [show n-1+1 = n by omega] at edge
      rw [show r+(n-1)+2 = r+n+1 by omega] at old
      exact step n (by omega) stop _ old edge
  have fireEnd := walk (i-r).toNat (i-r) (by omega) (by omega)
  have capB := (h.cap (by omega) fireEnd).2.2.1
  have still := stayB (r+(i-r)+2) (by omega) (by omega)
  apply avoid (i-r) (by omega) (by omega) (by omega)
  apply zero (by omega) (by omega)
  refine Or.inr ⟨fireEnd,Or.inl ?_⟩
  rw [show r+(i-r)+2-1 = i+1 by omega]
  have level := (detour_shape (n := i-r) split.split (by omega)).2.1
  have top := split.atTop
  have ar := runA r (by omega) (by omega)
  have ai := runA (i-1) (by omega) (by omega)
  omega

end Honeycomb.Paths

/- Section 11. Slack -/

/-!
# Slack of the six fronts

The clock in `slack C t` is the actual spread turn. As in Heights, `U C n`
and `guards C n` refer to turn n+1. Thus `excess C n` is charged when
passing from turn n+1 to turn n+2. All estimates apply to each finite C,
before imposing the bound on how many guards can be placed.

We retain the full growth of each forward row in the overlap argument.
This leaves separate charges for excess row growth, fresh guard exposures
outside the forward union and new advancing sites outside that union.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

open Finset TwoFan

/-- Guard and advancing-site count in excess of the six-direction projection. -/
def slack (C : Finset V) : ℕ → ℤ
  | 0 => 0
  | n+1 => ((guards C n).card : ℤ) + (bulk (U C n) univ).card - 3 -
      (∑ i, b i (H C n i) : ℕ)

theorem slack_zero (C : Finset V) : slack C 0 = 0 := rfl

theorem slack_succ (C : Finset V) (n : ℕ) :
    slack C (n+1) = ((guards C n).card : ℤ) + (bulk (U C n) univ).card - 3 -
      (∑ i, b i (H C n i) : ℕ) := rfl

/-- Sites in the advancing union belong to C even if C omits the origin. -/
theorem advancing_subset (C : Finset V) (n : ℕ) (J : Finset Dir) :
    bulk (U C n) J ⊆ C := by
  intro y hy
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hy
  obtain ⟨m,e⟩ := mem_filter.mp h
  rw [burn] at m
  rcases mem_union.mp m with m|m
  · have := max_le m i
    omega
  · exact (mem_inter.mp m).2

theorem slack_one (C : Finset V) : slack C 1 = 0 := by
  have lo := (Order.start_three (J := univ) (Or.inr ⟨true,fun _ => mem_univ _⟩)).trans
    (initial C univ)
  have dj : Disjoint (guards C 0) (bulk (U C 0) univ) := by
    exact disjoint_left.mpr fun _ hg hu => (mem_sdiff.mp hg).2 (advancing_subset _ _ _ hu)
  have sub : guards C 0 ∪ bulk (U C 0) univ ⊆ nbrs origin := by
    intro y hy
    rcases mem_union.mp hy with hg|hu
    · simpa [burn] using (mem_sdiff.mp hg).1
    obtain ⟨i,_,hu⟩ := mem_biUnion.mp hu
    obtain ⟨m,e⟩ := mem_filter.mp hu
    rw [burn] at m
    rcases mem_union.mp m with m|m
    · have := max_le m i
      omega
    simpa [burn] using (mem_inter.mp m).1
  have hi := card_le_card sub
  rw [card_union_of_disjoint dj, show (nbrs origin).card = 3 by decide] at hi
  have s : (∑ i, b i (H C 0 i) : ℕ) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [H_zero]
    unfold b
    split <;> rfl
  rw [slack_succ, s]
  omega

/-- Growth above the single branching unit allowed for this row. -/
def excess (C : Finset V) (n : ℕ) (i : Dir) : ℕ :=
  (images (U C n) i).card - ((U C n i).card + gains C n i)

theorem excess_spec (C : Finset V) (n : ℕ) (i : Dir) :
    (U C n i).card + gains C n i + excess C n i = (images (U C n) i).card := by
  have h : (U C n i).card + gains C n i ≤ (images (U C n) i).card :=
    single_growth (wave_legal C n univ) i (mem_univ _)
  exact Nat.add_sub_of_le h

/-- The overlap estimate also pays the actual excess, for any set of fronts. -/
theorem expands_excess (C : Finset V) (n : ℕ) (J : Finset Dir) :
    (bulk (U C n) J).card + (∑ i ∈ J, gains C n i) + (∑ i ∈ J, excess C n i) ≤
      (bulk (images (U C n)) J).card := by
  have legal := wave_legal C n J
  rw [Nat.add_assoc, ← sum_add_distrib]
  exact overlap J (U C n) (fun i => gains C n i + excess C n i)
    (fun i _ => by rw [← Nat.add_assoc, excess_spec]) (shared legal) (sparse legal)

/-- The forward outputs from a single row are either newly exposed guards
or sites of the next advancing row in that same direction. -/
theorem output_cases {C : Finset V} {n : ℕ} {i : Dir} {y : V}
    (hy : y ∈ images (U C n) i) :
    y ∈ guards C (n+1) \ guards C n ∨ y ∈ U C (n+1) i := by
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
  obtain ⟨m,e⟩ := mem_filter.mp hx
  obtain ⟨ed,l⟩ := mem_filter.mp hy
  have nb : y ∈ (burn C (n+1)).biUnion nbrs := mem_biUnion.mpr ⟨_,m,ed⟩
  by_cases h : y ∈ C
  · have mv := H_move C n i
    rw [if_pos (show (U C n i).Nonempty from ⟨x,hx⟩)] at mv
    right
    refine mem_filter.mpr ⟨?_,by omega⟩
    exact mem_union_right _ (mem_inter.mpr ⟨nb,h⟩)
  · left
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨nb,h⟩,?_⟩
    intro old
    obtain ⟨z,hz,ey⟩ := mem_biUnion.mp (mem_sdiff.mp old).1
    have za := ht_step i ey
    have zb := max_le hz i
    omega

def outputs (C : Finset V) (n : ℕ) := bulk (images (U C n)) univ
def newGuards (C : Finset V) (n : ℕ) := guards C (n+1) \ guards C n
def outsideGuards (C : Finset V) (n : ℕ) := newGuards C n \ outputs C n
def outsideBurns (C : Finset V) (n : ℕ) := bulk (U C (n+1)) univ \ outputs C n

theorem outputs_subset (C : Finset V) (n : ℕ) :
    outputs C n ⊆ newGuards C n ∪ bulk (U C (n+1)) univ := by
  intro y hy
  obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
  exact mem_union.mpr ((output_cases hy).imp_right fun h => mem_biUnion.mpr ⟨i,hi,h⟩)

theorem newGuards_disjoint (C : Finset V) (n : ℕ) :
    Disjoint (newGuards C n) (bulk (U C (n+1)) univ) := by
  exact disjoint_left.mpr fun _ hg hu =>
    (mem_sdiff.mp (mem_sdiff.mp hg).1).2 (advancing_subset _ _ _ hu)

private theorem outside_partition (C : Finset V) (n : ℕ) :
    (outputs C n).card + (outsideGuards C n).card + (outsideBurns C n).card +
      (guards C n).card = (guards C (n+1)).card + (bulk (U C (n+1)) univ).card := by
  have dj := newGuards_disjoint C n
  have d : Disjoint (outsideGuards C n) (outsideBurns C n) :=
    disjoint_left.mpr fun _ h₁ h₂ =>
      disjoint_left.mp dj (mem_sdiff.mp h₁).1 (mem_sdiff.mp h₂).1
  have eq : outsideGuards C n ∪ outsideBurns C n =
      (newGuards C n ∪ bulk (U C (n+1)) univ) \ outputs C n := by
    ext y
    simp only [outsideGuards, outsideBurns, mem_union, mem_sdiff, or_and_right]
  have diff := congrArg Finset.card eq
  rw [card_union_of_disjoint d, card_sdiff_of_subset (outputs_subset C n),
    card_union_of_disjoint dj] at diff
  have le := card_le_card (outputs_subset C n)
  rw [card_union_of_disjoint dj] at le
  have mono : guards C n ⊆ guards C (n+1) := guard_mono C (Nat.le_succ n)
  have sub : (newGuards C n).card = (guards C (n+1)).card - (guards C n).card :=
    card_sdiff_of_subset mono
  have := card_le_card mono
  omega

/-- One step pays simultaneously for both sorts of missed sites and all
extra growth, including multiple separated pieces of the same row. -/
theorem slack_step (C : Finset V) (n : ℕ) :
    ((outsideGuards C n).card : ℤ) + (outsideBurns C n).card + (∑ i, excess C n i : ℕ)
      ≤ slack C (n+2) - slack C (n+1) := by
  have grow := expands_excess C n univ
  have part := outside_partition C n
  unfold outputs at part
  have gains_eq := sum_congr (rfl : (univ : Finset Dir) = univ) (fun i _ => gain_spec C n i)
  rw [sum_add_distrib] at gains_eq
  rw [slack_succ, slack_succ]
  omega

theorem slack_mono (C : Finset V) : Monotone (slack C) := by
  apply monotone_nat_of_le_succ
  intro t
  cases t with
  | zero => rw [slack_zero, slack_one]
  | succ n =>
    change slack C (n+1) ≤ slack C (n+2)
    have := slack_step C n
    omega

theorem slack_nonneg (C : Finset V) (t : ℕ) : 0 ≤ slack C t :=
  slack_mono C (Nat.zero_le t)

/-- Total charges between two positive turns. -/
theorem slack_sum (C : Finset V) {a b : ℕ} (h : a ≤ b) :
    (∑ n ∈ Ico a b, (((outsideGuards C n).card : ℤ) + (outsideBurns C n).card +
      (∑ i, excess C n i : ℕ))) ≤ slack C (b+1) - slack C (a+1) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top h]
    rw [show b+1+1=b+2 by rfl]
    have := slack_step C b
    omega

/-- A local version for any retained region P. The directions outside J
must have no outputs in P. Their inputs may still meet P. -/
theorem slack_local (C : Finset V) (n : ℕ) (J : Finset Dir)
    (P : V → Prop) [DecidablePred P]
    (exclude : ∀ i ∉ J, ∀ y ∈ images (U C n) i, ¬P y) :
    (((bulk (U C (n+1)) J).filter P).card : ℤ) + ((newGuards C n).filter P).card +
      (∑ i ∈ J, excess C n i : ℕ) ≤
      ((bulk (images (U C n)) J).filter P).card + slack C (n+2) - slack C (n+1) := by
  let A := (bulk (U C (n+1)) J).filter P
  let B := (newGuards C n).filter P
  let W := (bulk (images (U C n)) J).filter P
  have aa : A ⊆ bulk (U C (n+1)) univ := by
    intro y hy
    obtain ⟨i,_,h⟩ := mem_biUnion.mp (mem_filter.mp hy).1
    exact mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  have d : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
    disjoint_left.mp (newGuards_disjoint C n) (mem_filter.mp hb).1 (aa ha)
  have sub : A ∪ B ⊆ W ∪ (outsideGuards C n ∪ outsideBurns C n) := by
    intro y hy
    by_cases out : y ∈ outputs C n
    · obtain ⟨i,_,m⟩ := mem_biUnion.mp out
      have p : P y := (mem_union.mp hy).elim
        (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
      have hi : i ∈ J := by
        by_contra bad
        exact exclude i bad y m p
      exact mem_union_left _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,m⟩,p⟩)
    · apply mem_union_right
      rcases mem_union.mp hy with h|h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨aa h,out⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp h).1,out⟩)
  have bd := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint d] at bd
  have outside := card_union_le (outsideGuards C n) (outsideBurns C n)
  have total := slack_step C n
  have part : (∑ i ∈ J, excess C n i) ≤ ∑ i, excess C n i :=
    sum_le_sum_of_subset (subset_univ _)
  change (A.card : ℤ) + B.card + (∑ i ∈ J, excess C n i : ℕ) ≤
    W.card + slack C (n+2) - slack C (n+1)
  omega

/-- The two-direction version used in the strip guard count. -/
theorem slack_pair (C : Finset V) (n : ℕ) {i j : Dir} (ne : i ≠ j)
    (P : V → Prop) [DecidablePred P]
    (exclude : ∀ k, k ≠ i → k ≠ j → ∀ y ∈ images (U C n) k, ¬P y) :
    (((U C (n+1) i).filter P ∪ (U C (n+1) j).filter P).card : ℤ) +
      ((newGuards C n).filter P).card + excess C n i + excess C n j ≤
      ((images (U C n) i).filter P ∪ (images (U C n) j).filter P).card +
      slack C (n+2) - slack C (n+1) := by
  have h := slack_local C n {i,j} P (by
    intro k hk
    simp only [mem_insert, mem_singleton, not_or] at hk
    exact exclude k hk.1 hk.2)
  simpa [bulk, ne, filter_union, add_assoc] using h

theorem zero_slack_outputs {C : Finset V} {n : ℕ} (zero : slack C (n+2) = 0) :
    outputs C n = newGuards C n ∪ bulk (U C (n+1)) univ := by
  have step := slack_step C n
  have prev := slack_nonneg C (n+1)
  refine Subset.antisymm (outputs_subset C n) ?_
  intro y hy
  by_contra miss
  rcases mem_union.mp hy with g|u
  · have : 0 < (outsideGuards C n).card := card_pos.mpr ⟨y,mem_sdiff.mpr ⟨g,miss⟩⟩
    omega
  · have : 0 < (outsideBurns C n).card := card_pos.mpr ⟨y,mem_sdiff.mpr ⟨u,miss⟩⟩
    omega

theorem zero_slack_excess {C : Finset V} {n : ℕ} (zero : slack C (n+2) = 0) (i : Dir) :
    excess C n i = 0 := by
  have step := slack_step C n
  have prev := slack_nonneg C (n+1)
  have part : excess C n i ≤ ∑ j, excess C n j :=
    single_le_sum (f := excess C n) (fun _ _ => Nat.zero_le _) (mem_univ _)
  omega

/-! A restart with no additional charge can only occupy corners. -/

theorem mem_advancing_iff {C : Finset V} {n : ℕ} {y : V}
    (hy : y ∈ burn C (n+1)) (i : Dir) :
    y ∈ U C n i ↔ ∀ x ∈ burn C n, ht i x < ht i y := by
  constructor
  · intro h x hx
    have := (mem_filter.mp h).2
    have := max_le hx i
    omega
  intro h
  have pos := h origin (root C n)
  rw [show ht i origin = 0 by simp [ht,TwoSite.ht]] at pos
  have up : H C n i ≤ (ht i y - 1).toNat := by
    apply Finset.sup_le
    intro x hx
    have := h x hx
    omega
  have := max_le hy i
  have := H_le C n i
  exact mem_filter.mpr ⟨hy,by omega⟩

private theorem third_axis (a b : Fin 3) : ∃ k : Fin 3, k ≠ a ∧ k ≠ b :=
  (show ∀ a b : Fin 3, ∃ k : Fin 3, k ≠ a ∧ k ≠ b by decide) a b

/-- If two distinct directions advance at the same site, then one
of the two cyclic neighbors of the first direction advances there too.
For two equal signs the intervening height gains at least 2 - 1. -/
theorem joint_advance {C : Finset V} {n : ℕ} {i j : Dir} {y : V}
    (hi : y ∈ U C n i) (hj : y ∈ U C n j) (ne : i ≠ j) :
    ∃ k : Dir, k.1 ≠ i.1 ∧ k.2 ≠ i.2 ∧ y ∈ U C n k := by
  obtain ⟨a,s⟩ := i
  obtain ⟨b,t⟩ := j
  have ab : a ≠ b := by
    rintro rfl
    have u := (mem_filter.mp hi).2
    have v := (mem_filter.mp hj).2
    cases s <;> cases t <;> simp [ht] at u v ne <;> omega
  by_cases e : s = t
  · subst t
    obtain ⟨k,ka,kb⟩ := third_axis a b
    refine ⟨(k,!s),ka,by simp,?_⟩
    have hy := (mem_filter.mp hi).1
    rw [mem_advancing_iff hy]
    intro x hx
    have h₁ := (mem_advancing_iff hy _).mp hi x hx
    have h₂ := (mem_advancing_iff hy _).mp hj x hx
    have h₃ := face_identity (i := (k,!s)) (j := (a,s)) (k := (b,s))
      ⟨ka,by simp⟩ ⟨kb,by simp⟩ (by simp [ab])
    have ux := h₃ x
    have uy := h₃ y
    cases s <;> simp [sign] at ux uy ⊢ <;> omega
  · exact ⟨(b,t),ab.symm,Ne.symm e,hj⟩

/-- A site on a restarted row either consumes a unit for an outside burn
or belongs to an advancing row in one of the two neighboring directions. -/
theorem restart_cases {C : Finset V} {n : ℕ} {i : Dir} {y : V}
    (stall : U C n i = ∅) (hy : y ∈ U C (n+1) i) :
    y ∈ outsideBurns C n ∨ ∃ j : Dir, j.1 ≠ i.1 ∧ j.2 ≠ i.2 ∧ y ∈ U C (n+1) j := by
  have m : y ∈ bulk (U C (n+1)) univ := mem_biUnion.mpr ⟨i,mem_univ _,hy⟩
  by_cases out : y ∈ outputs C n
  · right
    obtain ⟨j,_,h⟩ := mem_biUnion.mp out
    have ne : i ≠ j := by
      rintro rfl
      simp [images,stall] at h
    have hj := (output_cases h).resolve_left fun hg =>
      disjoint_left.mp (newGuards_disjoint C n) hg m
    exact joint_advance hy hj ne
  · exact Or.inl (mem_sdiff.mpr ⟨m,out⟩)

theorem zero_slack_restart {C : Finset V} {n : ℕ} {i : Dir} {y : V}
    (zero : slack C (n+2) = 0) (stall : U C n i = ∅) (hy : y ∈ U C (n+1) i) :
    ∃ j : Dir, j.1 ≠ i.1 ∧ j.2 ≠ i.2 ∧ y ∈ U C (n+1) j := by
  refine (restart_cases stall hy).resolve_left ?_
  intro m
  obtain ⟨active,miss⟩ := mem_sdiff.mp m
  rw [zero_slack_outputs zero] at miss
  exact miss (mem_union_right _ active)

/-! A row can be read in either transverse coordinate. At a split its
forward image is the union of the coordinate set and its unit shift.
The new sites count exactly the ends of its consecutive intervals. -/

/-- A projection to any other axis preserves the size of a fixed-height row. -/
theorem transverse_card {i : Dir} {j : Fin 3} (hne : j ≠ i.1)
    {S : Finset V} {h : ℤ} (height : ∀ x ∈ S, ht i x = h) :
    (S.image (axis j)).card = S.card := by
  refine card_image_iff.mpr ?_
  intro x hx y hy eq
  have he := (height x hx).trans (height y hy).symm
  have p : x.2.2.val = y.2.2.val := by
    have a := face_parity i x
    have b := face_parity i y
    omega
  refine corner_unique (j := (j,!i.2)) ⟨hne.symm,by simp⟩ p he ?_
  simp only [ht, Wedge.proj, eq, p]

theorem advancing_axis_card (C : Finset V) (n : ℕ) {i : Dir} {j : Fin 3} (hne : j ≠ i.1) :
    ((U C n i).image (axis j)).card = (U C n i).card :=
  transverse_card (i := i) (h := (H C n i : ℤ) + 1) hne fun _ hx => (mem_filter.mp hx).2

theorem output_axis_card (C : Finset V) (n : ℕ) {i : Dir} {j : Fin 3} (hne : j ≠ i.1) :
    ((images (U C n) i).image (axis j)).card = (images (U C n) i).card := by
  refine transverse_card (i := i) (h := (H C n i : ℤ) + 2) hne ?_
  intro y hy
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hy
  have := (mem_filter.mp hx).2
  have := (mem_filter.mp h).2
  omega

/-- The shift vanishes on nonbranching steps. -/
def rowShift (p : ℕ) (i : Dir) : ℤ :=
  if p = i.2.toNat then (if p = 0 then 1 else -1) else 0

private theorem row_colors (x : V) (i : Dir) (k : Fin 3) :
    e x k ∈ reaches i x ↔ if x.2.2.val = i.2.toNat then k ≠ i.1 else k = i.1 := by
  rw [reaches, mem_filter, and_iff_right (edge _ _)]
  have m := move x k i.1
  obtain ⟨j,q⟩ := i
  obtain ⟨a,b,c⟩ := x
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;> cases q <;>
    by_cases h : k = j <;> simp [ht,h,tilt,e] at m ⊢ <;> omega

private theorem row_move {x y : V} (h : y ∈ nbrs x) : ∃ k : Fin 3, y = e x k := by
  obtain ⟨a,b,c⟩ := x
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;>
    simp [nbrs] at h <;> rcases h with rfl | rfl | rfl
  · exact ⟨2, by simp [e]⟩
  · exact ⟨0, by simp [e,sub_eq_add_neg]⟩
  · exact ⟨1, by simp [e,sub_eq_add_neg]⟩
  · exact ⟨2, by simp [e]⟩
  · exact ⟨0, by simp [e]⟩
  · exact ⟨1, by simp [e]⟩

theorem reaches_axis {i : Dir} {j : Fin 3} (hne : j ≠ i.1) (x : V) :
    (reaches i x).image (axis j) = {axis j x, axis j x + rowShift x.2.2.val i} := by
  have zero : x.2.2.val = 0 ↔ x.2.2 = 0 := by omega
  ext t
  simp only [mem_image, mem_insert, mem_singleton]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨k,rfl⟩ := row_move (mem_filter.mp hy).1
    rw [row_colors] at hy
    rw [Wedge.edge_axis]
    by_cases eq : k = j
    · subst k
      have p : x.2.2.val = i.2.toNat := by
        split at hy
        · assumption
        · contradiction
      right
      simp [rowShift,p,← zero]
    · left
      simp [eq]
  · intro h
    by_cases p : x.2.2.val = i.2.toNat
    · obtain ⟨k,ki,kj⟩ := third_axis i.1 j
      rcases h with rfl|rfl
      · exact ⟨e x k,by rw [row_colors,if_pos p]; exact ki,by simp [Wedge.edge_axis,kj]⟩
      · exact ⟨e x j,by rw [row_colors,if_pos p]; exact hne,
          by simp [Wedge.edge_axis,rowShift,p,← zero]⟩
    · exact ⟨e x i.1,by rw [row_colors,if_neg p],
        by simpa [Wedge.edge_axis,hne.symm,rowShift,p,eq_comm] using h⟩

theorem outputs_axis (C : Finset V) (n : ℕ) {i : Dir} {j : Fin 3} (hne : j ≠ i.1) :
    ((images (U C n) i).image (axis j)) =
      (U C n i).image (axis j) ∪
        ((U C n i).image (axis j)).image (fun m => m + rowShift ((n+1)%2) i) := by
  have row (x : V) (hx : x ∈ U C n i) (t : ℤ) :
      (∃ y ∈ reaches i x, axis j y = t) ↔
        axis j x = t ∨ axis j x + rowShift ((n+1)%2) i = t := by
    rw [← mem_image, reaches_axis hne, (wave_legal C n univ i (mem_univ _) x hx).1]
    simp [eq_comm]
  ext t
  simp only [images, mem_image, mem_biUnion, mem_union]
  constructor
  · rintro ⟨y,⟨x,hx,hy⟩,rfl⟩
    rcases (row x hx _).mp ⟨_,hy,rfl⟩ with h|h
    · exact Or.inl ⟨x,hx,h⟩
    · exact Or.inr ⟨_,⟨x,hx,rfl⟩,h⟩
  · rintro (⟨x,hx,h⟩|⟨_,⟨x,hx,rfl⟩,h⟩)
    · obtain ⟨y,m,e⟩ := (row x hx t).mpr (Or.inl h)
      exact ⟨y,⟨x,hx,m⟩,e⟩
    · obtain ⟨y,m,e⟩ := (row x hx t).mpr (Or.inr h)
      exact ⟨y,⟨x,hx,m⟩,e⟩

/-- For a unit shift, exactly one endpoint of each maximal consecutive
interval. For shift zero the set is empty. -/
def intervalEnds (S : Finset ℤ) (δ : ℤ) := S.filter fun z => z + δ ∉ S

theorem shift_card (S : Finset ℤ) (δ : ℤ) :
    (S ∪ S.image (fun m => m + δ)).card = S.card + (intervalEnds S δ).card := by
  have eq : S.image (fun m => m + δ) \ S = (intervalEnds S δ).image (fun m => m + δ) := by
    ext t
    simp only [mem_sdiff, mem_image, intervalEnds, mem_filter]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hn⟩
      exact ⟨x,⟨hx,hn⟩,rfl⟩
    · rintro ⟨x,⟨hx,hn⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hn⟩
  rw [union_comm, ← card_sdiff_add_card, eq,
    card_image_of_injective _ (show Function.Injective (fun m : ℤ => m + δ) from
      fun _ _ h => add_right_cancel h), Nat.add_comm]

theorem gains_branch (C : Finset V) (n : ℕ) (i : Dir) (active : (U C n i).Nonempty) :
    gains C n i = if (n+1)%2 = i.2.toNat then 1 else 0 := by
  have p := active_parity (wave_legal C n univ) i active
  have mv := H_move C n i
  rw [if_pos active] at mv
  rw [gains, if_pos active]
  unfold boost b
  cases e : i.2 <;> simp <;> split <;> omega

/-- For every row the growth charges, including the ordinary branch,
equal the number of interval ends in the direction of the shift. -/
theorem row_growth (C : Finset V) (n : ℕ) {i : Dir} {j : Fin 3} (hne : j ≠ i.1) :
    gains C n i + excess C n i =
      (intervalEnds ((U C n i).image (axis j)) (rowShift ((n+1)%2) i)).card := by
  have h := output_axis_card C n hne
  rw [outputs_axis C n hne, shift_card, advancing_axis_card C n hne] at h
  have := excess_spec C n i
  omega

theorem nonsplit_growth (C : Finset V) (n : ℕ) {i : Dir} (ns : (n+1)%2 ≠ i.2.toNat) :
    gains C n i = 0 ∧ excess C n i = 0 := by
  obtain ⟨_,ne,_⟩ := third_axis i.1 i.1
  have h := row_growth C n ne
  rw [rowShift, if_neg ns] at h
  have z (S : Finset ℤ) : intervalEnds S 0 = ∅ := by
    ext x
    simp [intervalEnds]
  rw [z, card_empty] at h
  omega

theorem split_excess (C : Finset V) (n : ℕ) {i : Dir} {j : Fin 3}
    (hne : j ≠ i.1) (sp : (n+1)%2 = i.2.toNat) (active : (U C n i).Nonempty) :
    1 + excess C n i =
      (intervalEnds ((U C n i).image (axis j)) (if (n+1)%2 = 0 then 1 else -1)).card := by
  have h := row_growth C n hne
  rw [gains_branch C n i active, if_pos sp, rowShift, if_pos sp] at h
  exact h

/-- An omitted integer between two occupied sites forces two distinct
interval ends, whichever direction the unit shift takes. -/
theorem gap_ends {S : Finset ℤ} {a b m δ : ℤ} (ha : a ∈ S) (hb : b ∈ S)
    (lo : a ≤ m) (hi : m ≤ b) (gap : m ∉ S) (unit : δ = 1 ∨ δ = -1) :
    1 < (intervalEnds S δ).card := by
  have lower : (S.filter (· ≤ m)).Nonempty := ⟨a,mem_filter.mpr ⟨ha,lo⟩⟩
  have upper : (S.filter (m ≤ ·)).Nonempty := ⟨b,mem_filter.mpr ⟨hb,hi⟩⟩
  obtain ⟨x,hx,mx⟩ := exists_max_image _ (fun z => z*δ) lower
  obtain ⟨y,hy,my⟩ := exists_max_image _ (fun z => z*δ) upper
  obtain ⟨hx,l⟩ := mem_filter.mp hx
  obtain ⟨hy,r⟩ := mem_filter.mp hy
  have l' : x ≠ m := fun e => gap (e ▸ hx)
  have r' : y ≠ m := fun e => gap (e ▸ hy)
  refine one_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,y,mem_filter.mpr ⟨hy,?_⟩,by omega⟩
  · intro mem
    have := mx (x+δ) (mem_filter.mpr ⟨mem,by omega⟩)
    rcases unit with rfl|rfl <;> simp at this
  · intro mem
    have := my (y+δ) (mem_filter.mpr ⟨mem,by omega⟩)
    rcases unit with rfl|rfl <;> simp at this

/-- A row splitting before a zero-slack turn is a full interval between
any two of its members, in either transverse coordinate. -/
theorem zero_slack_interval {C : Finset V} {n : ℕ} {i : Dir} {x y : V}
    (zero : slack C (n+2) = 0) (split : (n+1)%2 = i.2.toNat)
    (hx : x ∈ U C n i) (hy : y ∈ U C n i) {j : Fin 3} (hne : j ≠ i.1)
    (m : ℤ) (lo : axis j x ≤ m) (hi : m ≤ axis j y) : ∃ z ∈ U C n i, axis j z = m := by
  rw [← mem_image]
  by_contra gap
  have h := split_excess C n hne split ⟨x,hx⟩
  rw [zero_slack_excess zero i] at h
  have bad := gap_ends (mem_image_of_mem (axis j) hx) (mem_image_of_mem (axis j) hy)
    lo hi gap (δ := if (n+1)%2 = 0 then 1 else -1) (by split <;> simp)
  omega

/-- A burn above the former maximum necessarily advances this front. -/
theorem mem_advancing_of_lt {C : Finset V} {n : ℕ} {i : Dir} {y : V}
    (m : y ∈ burn C (n+1)) (lt : (H C n i : ℤ) < ht i y) : y ∈ U C n i :=
  (mem_advancing_iff m _).mpr fun _ h => (max_le h _).trans_lt lt

theorem output_height {C : Finset V} {n : ℕ} {y : V} (h : y ∈ outputs C n) :
    ∃ i, H C n i < H C (n+1) i ∧ (H C (n+1) i : ℤ) < ht i y := by
  obtain ⟨i,_,h⟩ := mem_biUnion.mp h
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp h
  have mv := H_move C n i
  rw [if_pos (show (U C n i).Nonempty from ⟨x,hx⟩)] at mv
  have := (mem_filter.mp hx).2
  have := (mem_filter.mp hy).2
  exact ⟨i,by omega,by omega⟩

/-- Up to the last zero-slack turn, every first exposure and every
advancing burn must have an output witness. -/
theorem no_loss {C : Finset V} {n t : ℕ} {y : V} (le : n+2 ≤ t) (zero : slack C t = 0)
    (hy : y ∈ newGuards C n ∨ (y ∈ burn C (n+2) ∧ ∃ i, (H C (n+1) i : ℤ) < ht i y)) :
    ∃ i, H C n i < H C (n+1) i ∧ (H C (n+1) i : ℤ) < ht i y := by
  have h : slack C (n+2) = 0 :=
    le_antisymm ((slack_mono C le).trans zero.le) (slack_nonneg C _)
  apply output_height
  rw [zero_slack_outputs h, mem_union]
  exact hy.imp_right fun ⟨m,i,e⟩ => mem_biUnion.mpr ⟨i,mem_univ _,mem_advancing_of_lt m e⟩

theorem advancing_corner_card (C : Finset V) (n : ℕ) {i j : Dir} (adj : Adj i j) :
    (U C n i ∩ U C n j).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨xi,xj⟩ := mem_inter.mp hx
  obtain ⟨yi,yj⟩ := mem_inter.mp hy
  have a := (mem_filter.mp xi).2.trans (mem_filter.mp yi).2.symm
  have b := (mem_filter.mp xj).2.trans (mem_filter.mp yj).2.symm
  have px := face_parity i x
  have py := face_parity i y
  exact corner_unique adj (by omega) a b

private theorem adjacent_choice {i j k m : Dir} (a : Adj i j) (b : Adj i k) (ne : j ≠ k)
    (c : Adj i m) : m = j ∨ m = k := by
  have opp (u : Dir) (h : Adj i u) : u.2 = !i.2 := by
    have hn := h.2
    cases hi : i.2 <;> cases hu : u.2 <;> simp_all
  have neq : j.1 ≠ k.1 := fun h => ne (Prod.ext h ((opp j a).trans (opp k b).symm))
  have := a.1
  have := b.1
  have := c.1
  rcases (show m.1 = j.1 ∨ m.1 = k.1 by omega) with h|h
  · exact Or.inl (Prod.ext h ((opp m c).trans (opp j a).symm))
  · exact Or.inr (Prod.ext h ((opp m c).trans (opp k b).symm))

/-- On a nonsplitting step the common output has to come from an
adjacent direction itself, since there is only one raising edge. -/
private theorem nonsplit_restart {C : Finset V} {n : ℕ} {i : Dir} {y : V}
    (stall : U C n i = ∅) (hy : y ∈ U C (n+1) i)
    (out : y ∈ outputs C n) (ns : (n+1)%2 ≠ i.2.toNat) :
    ∃ j, Adj i j ∧ y ∈ U C (n+1) j ∧ (U C n j).Nonempty := by
  obtain ⟨j,_,h⟩ := mem_biUnion.mp out
  have m : y ∈ bulk (U C (n+1)) univ := mem_biUnion.mpr ⟨i,mem_univ _,hy⟩
  have hj := (output_cases h).resolve_left fun hg =>
    disjoint_left.mp (newGuards_disjoint C n) hg m
  obtain ⟨x,hx,child⟩ := mem_biUnion.mp h
  have ne : i ≠ j := by
    rintro rfl
    simp [stall] at hx
  have ij : i.1 ≠ j.1 := by
    obtain ⟨a,s⟩ := i
    obtain ⟨b,t⟩ := j
    change a ≠ b
    rintro rfl
    have u := (mem_filter.mp hy).2
    have v := (mem_filter.mp hj).2
    cases s <;> cases t <;> simp [ht] at u v ne <;> omega
  refine ⟨j,⟨ij,?_⟩,hj,⟨x,hx⟩⟩
  intro same
  have ed := (mem_filter.mp child).1
  have top := max_le (mem_filter.mp hx).1 i
  have up := ht_step i ed
  have height := (mem_filter.mp hy).2
  have ch : y ∈ reaches i x := mem_filter.mpr ⟨ed,by omega⟩
  have p := (wave_legal C n univ j (mem_univ _) x hx).1
  obtain ⟨k,rfl⟩ := row_move ed
  rw [row_colors, p, if_neg ns] at ch
  rw [row_colors, p, ← same, if_neg ns] at child
  exact ij (ch.symm.trans child)

/-- Retain a restarted row except for the corner with j. There is at
most one exception to payment from slack. It requires the other neighbor
k to advance, and on a nonsplitting step k must have advanced before too. -/
theorem restart_charge {C : Finset V} {n : ℕ} {i j k : Dir}
    (a : Adj i j) (b : Adj i k) (ne : j ≠ k) (stall : U C n i = ∅) :
    let v : ℤ := (U C (n+1) i \ U C (n+1) j).card
    v ≤ slack C (n+2) - slack C (n+1) + 1 ∧
      (slack C (n+2) - slack C (n+1) < v →
        (U C (n+1) k).Nonempty ∧ ((n+1)%2 ≠ i.2.toNat → (U C n k).Nonempty)) := by
  let S := U C (n+1) i \ U C (n+1) j
  have sub : S ⊆ outsideBurns C n ∪ (U C (n+1) i ∩ U C (n+1) k) := by
    intro y hy
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hy
    rcases restart_cases stall hi with h|⟨m,u,v,hm⟩
    · exact mem_union_left _ h
    rcases adjacent_choice a b ne (m := m) ⟨u.symm,v.symm⟩ with rfl|rfl
    · contradiction
    · exact mem_union_right _ (mem_inter.mpr ⟨hi,hm⟩)
  have bd := (card_le_card sub).trans (card_union_le _ _)
  have ex := advancing_corner_card C (n+1) b
  have st := slack_step C n
  dsimp only
  change (S.card : ℤ) ≤ _ ∧ (slack C (n+2) - slack C (n+1) < (S.card : ℤ) → _)
  refine ⟨by omega,fun lt => ?_⟩
  have nsub : ¬S ⊆ outsideBurns C n := fun h => by
    have := card_le_card h
    omega
  obtain ⟨y,hy,miss⟩ := not_subset.mp nsub
  obtain ⟨hi,hk⟩ := mem_inter.mp ((mem_union.mp (sub hy)).resolve_left miss)
  refine ⟨⟨y,hk⟩,fun ns => ?_⟩
  have out : y ∈ outputs C n := by
    by_contra m
    exact miss (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hi⟩,m⟩)
  obtain ⟨m,adj,hm,act⟩ := nonsplit_restart stall hi out ns
  rcases adjacent_choice a b ne adj with rfl|rfl
  · exact ((mem_sdiff.mp hy).2 hm).elim
  · exact act

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 12. Sites4 -/

/-!
# Actual sites in the adjusted coordinates

The coordinate permutation is the one specified by the wheel. For the
second orientation we negate all coordinates and translate the middle
coordinate by one. This interchanges the two possible coordinate sums.
We use the actual burn sets and the *first* exposure of each guard.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Wheel
open Honeycomb.Paths (Site Edge X Y Z parity LocalFire)
open TwoFan

def site (w : Wheel) (x : V) : Site :=
  if w.s then (axis w.i x, axis w.j x, axis w.k x)
  else (-axis w.i x, 1-axis w.j x, -axis w.k x)

def fire (w : Wheel) (R : Finset V) (p : Site) (u : ℤ) : Prop :=
  ∃ x ∈ burn R u.toNat, w.site x = p

def due (w : Wheel) (R : Finset V) (p : Site) (u : ℤ) : Prop :=
  0 < u ∧ ∃ y ∈ guards R (u.toNat-1), (∀ n, n < u.toNat-1 → y ∉ guards R n) ∧ w.site y = p

private theorem sum_axes (w : Wheel) (x : V) :
    axis w.i x + axis w.j x + axis w.k x = (x.2.2.val : ℤ) := by
  have h := face_identity w.ab w.fa.symm (by simp [w.ne]) x
  cases he : w.s <;> simp [ht,sign,Wedge.proj,he] at h <;> omega

theorem site_parity (w : Wheel) (x : V) :
    parity (w.site x) = ((x.2.2.val : ℤ) + w.eps)%2 := by
  have := w.sum_axes x
  cases he : w.s <;> simp [parity,X,Y,Z,site,eps,he] <;> omega

theorem site_A (w : Wheel) (x : V) : Honeycomb.Paths.A (w.site x) = ht w.A x - w.eps := by
  unfold Honeycomb.Paths.A
  rw [site_parity]
  cases he : w.s <;> simp [site,X,ht,Wedge.proj,eps,he] <;> omega

theorem site_B (w : Wheel) (x : V) : Honeycomb.Paths.B (w.site x) = ht w.B x - w.eps := by
  unfold Honeycomb.Paths.B
  rw [site_parity]
  cases he : w.s <;> simp [site,Y,ht,Wedge.proj,eps,he] <;> omega

theorem site_C (w : Wheel) (x : V) : Honeycomb.Paths.C (w.site x) = ht w.C x - w.eps := by
  unfold Honeycomb.Paths.C
  rw [site_parity]
  cases he : w.s <;> simp [site,Z,ht,Wedge.proj,eps,he] <;> omega

theorem site_D (w : Wheel) (x : V) : Honeycomb.Paths.D (w.site x) = ht w.D x + w.eps := by
  unfold Honeycomb.Paths.D
  rw [site_A]
  cases he : w.s <;> simp [ht,he] <;> omega

theorem site_E (w : Wheel) (x : V) : Honeycomb.Paths.E (w.site x) = ht w.E x + w.eps := by
  unfold Honeycomb.Paths.E
  rw [site_B]
  cases he : w.s <;> simp [ht,he] <;> omega

theorem site_F (w : Wheel) (x : V) : Honeycomb.Paths.F (w.site x) = ht w.F x + w.eps := by
  unfold Honeycomb.Paths.F
  rw [site_C]
  cases he : w.s <;> simp [ht,he] <;> omega

theorem site_injective (w : Wheel) : Function.Injective w.site := by
  intro x y eq
  have ax := w.site_A x
  have bx := w.site_B x
  rw [eq,site_A] at ax
  rw [eq,site_B] at bx
  have px := face_parity w.A x
  have py := face_parity w.A y
  exact corner_unique w.ab (by omega) (by omega) (by omega)

private theorem site_moves (w : Wheel) (x : V) :
    let δ := if parity (w.site x) = 0 then (1:ℤ) else -1
    w.site (e x w.i) = (X (w.site x)+δ, Y (w.site x), Z (w.site x)) ∧
    w.site (e x w.j) = (X (w.site x), Y (w.site x)+δ, Z (w.site x)) ∧
    w.site (e x w.k) = (X (w.site x), Y (w.site x), Z (w.site x)+δ) := by
  rw [site_parity]
  cases he : w.s <;> rcases (show x.2.2 = 0 ∨ x.2.2 = 1 by omega) with h|h <;>
    simp [site,eps,he,h,X,Y,Z,Wedge.edge_axis,w.ij,w.ik,w.jk,w.ij.symm,w.ik.symm,w.jk.symm]
      <;> omega

private theorem nbrs_eq (w : Wheel) (x : V) :
    nbrs x = {e x w.i, e x w.j, e x w.k} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff,TwoFan.edge]
  · rw [Finset.card_insert_of_notMem (by simp [TwoFan.ne x w.ij,TwoFan.ne x w.ik]),
        Finset.card_insert_of_notMem (by simp [TwoFan.ne x w.jk]), Finset.card_singleton]
    unfold nbrs
    split <;> exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))

/-- Every adjusted step corresponds to a legal game move and conversely. -/
theorem site_edge (w : Wheel) (x : V) (q : Site) :
    Edge (w.site x) q ↔ ∃ y ∈ nbrs x, w.site y = q := by
  have bit := w.site_parity x
  have moves := w.site_moves x
  rw [w.nbrs_eq]
  rcases (show parity (w.site x) = 0 ∨ parity (w.site x) = 1 by omega) with h|h <;>
    simp [h] at moves <;>
    simp [h,Edge,moves,eq_comm,sub_eq_add_neg]

theorem fire_site (w : Wheel) (R : Finset V) (x : V) (u : ℤ) :
    w.fire R (w.site x) u ↔ x ∈ burn R u.toNat := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact (w.site_injective e) ▸ hy
  exact fun h => ⟨x,h,rfl⟩

theorem due_site (w : Wheel) (R : Finset V) (x : V) (u : ℤ) :
    w.due R (w.site x) u ↔
      0 < u ∧ x ∈ guards R (u.toNat-1) ∧ (∀ n, n < u.toNat-1 → x ∉ guards R n) := by
  constructor
  · rintro ⟨pos,y,hy,m,e⟩
    obtain rfl := w.site_injective e
    exact ⟨pos,hy,m⟩
  exact fun ⟨pos,h,m⟩ => ⟨pos,x,h,m,rfl⟩

/-- A guard can be counted on many turns by `guards`, but has just one
first exposure. Select that turn even if the guard was placed earlier. -/
theorem due_by (w : Wheel) {R : Finset V} {x : V} {n : ℕ} (hg : x ∈ guards R n) :
    ∃ v : ℤ, v ≤ (n:ℤ)+1 ∧ w.due R (w.site x) v := by
  have ex : ∃ k : ℕ, x ∈ guards R k := ⟨n,hg⟩
  have le := Nat.find_min' ex hg
  refine ⟨(Nat.find ex:ℤ)+1,by omega,?_⟩
  rw [due_site,show ((Nat.find ex:ℤ)+1).toNat-1 = Nat.find ex by omega]
  exact ⟨by omega,Nat.find_spec ex,fun _ h => Nat.find_min ex h⟩

theorem due_unique (w : Wheel) {R : Finset V} {p : Site} {u v : ℤ}
    (hu : w.due R p u) (hv : w.due R p v) : u = v := by
  obtain ⟨up,x,hx,ux,rfl⟩ := hu
  obtain ⟨vp,hy,vy⟩ := (w.due_site _ _ _).mp hv
  have vu : ¬ v.toNat-1 < u.toNat-1 := fun h => ux _ h hy
  have uv : ¬ u.toNat-1 < v.toNat-1 := fun h => vy _ h hx
  omega

private theorem guard_parity {R : Finset V} {x : V} {n : ℕ}
    (hg : x ∈ guards R n) (minimal : ∀ k, k < n → x ∉ guards R k) :
    x.2.2.val = (n+1)%2 := by
  obtain ⟨nb,out⟩ := Finset.mem_sdiff.mp hg
  obtain ⟨y,hy,edge⟩ := Finset.mem_biUnion.mp nb
  have eq := edge_parity edge
  cases n with
  | zero =>
    obtain rfl : y = origin := by simpa [burn] using hy
    have : origin.2.2.val = 0 := rfl
    omega
  | succ n =>
    have fresh : y ∉ burn R n := by
      intro old
      exact minimal n (by omega)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨y,old,edge⟩,out⟩)
    have := fresh_parity R n hy fresh
    omega

/-- The local rules of the delayed-path proof hold for every region.
No budget, containment assumption or finite time limit is needed here. -/
theorem localFire (w : Wheel) (R : Finset V) (s t : ℤ) :
    let z := w.frame R s t
    LocalFire z.A z.B z.C z.D z.E z.F (w.fire R) (w.due R) z.ε := by
  constructor
  · rintro _ u v ⟨x,hx,rfl⟩ le
    exact ⟨x,burn_mono R (show u.toNat ≤ v.toNat by omega) hx,rfl⟩
  · rintro _ u pos ⟨x,hx,rfl⟩ fresh
    rw [fire_site] at fresh
    rw [show u.toNat = (u-1).toNat+1 by omega,burn] at hx
    obtain ⟨nb,_⟩ := Finset.mem_inter.mp ((Finset.mem_union.mp hx).resolve_left fresh)
    obtain ⟨y,hy,edge⟩ := Finset.mem_biUnion.mp nb
    exact ⟨w.site y,⟨y,hy,rfl⟩,(w.site_edge _ _).mpr ⟨x,edge,rfl⟩⟩
  · rintro _ u ⟨pos,x,hx,_,rfl⟩
    obtain ⟨y,hy,edge⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1
    rw [show u.toNat-1 = (u-1).toNat by omega] at hy
    exact ⟨pos,w.site y,⟨y,hy,rfl⟩,(w.site_edge _ _).mpr ⟨x,edge,rfl⟩⟩
  · rintro _ q u nn ⟨x,hx,rfl⟩ edge
    obtain ⟨y,hy,rfl⟩ := (w.site_edge _ _).mp edge
    have nb : y ∈ (burn R u.toNat).biUnion nbrs := Finset.mem_biUnion.mpr ⟨x,hx,hy⟩
    by_cases m : y ∈ R
    · left
      rw [fire_site,show (u+1).toNat = u.toNat+1 by omega,burn]
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨nb,m⟩)
    · obtain ⟨v,hv,due⟩ := w.due_by (R := R) (n := u.toNat) (x := y)
        (Finset.mem_sdiff.mpr ⟨nb,m⟩)
      exact Or.inr ⟨v,by omega,due⟩
  · rintro _ u _ ⟨x,hx,rfl⟩
    simp only [site_parity,site_A,site_B,site_C,site_D,site_E,site_F,frame,line]
    have := max_le hx w.A
    have := max_le hx w.B
    have := max_le hx w.C
    have := max_le hx w.D
    have := max_le hx w.E
    have := max_le hx w.F
    omega
  · rintro _ u pos ⟨x,hx,rfl⟩ fresh
    rw [fire_site] at fresh
    rw [show u.toNat = (u-1).toNat+1 by omega] at hx
    have := fresh_parity _ _ hx fresh
    simp only [site_parity,frame]
    omega
  · rintro _ u ⟨pos,x,hx,m,rfl⟩
    have := guard_parity hx m
    simp only [site_parity,frame]
    omega

theorem maxima (w : Wheel) (R : Finset V) (s t : ℤ) :
    let z := w.frame R s t
    ∀ u, 0 ≤ u → u ≤ z.t →
    (∃ p, w.fire R p u ∧ Honeycomb.Paths.A p = z.A u) ∧
    (∃ p, w.fire R p u ∧ Honeycomb.Paths.B p = z.B u) ∧
    (∃ p, w.fire R p u ∧ Honeycomb.Paths.C p = z.C u) ∧
    (∃ p, w.fire R p u ∧ Honeycomb.Paths.E p = z.E u) ∧
    (∃ p, w.fire R p u ∧ Honeycomb.Paths.F p = z.F u) := by
  intro z u _ _
  obtain ⟨a,ha,ea⟩ := realized R u.toNat w.A
  obtain ⟨b,hb,eb⟩ := realized R u.toNat w.B
  obtain ⟨c,hc,ec⟩ := realized R u.toNat w.C
  obtain ⟨e,he,ee⟩ := realized R u.toNat w.E
  obtain ⟨f,hf,ef⟩ := realized R u.toNat w.F
  refine ⟨⟨w.site a,⟨a,ha,rfl⟩,?_⟩,⟨w.site b,⟨b,hb,rfl⟩,?_⟩,⟨w.site c,⟨c,hc,rfl⟩,?_⟩,
    ⟨w.site e,⟨e,he,rfl⟩,?_⟩,⟨w.site f,⟨f,hf,rfl⟩,?_⟩⟩
  · rw [site_A,ea]; rfl
  · rw [site_B,eb]; rfl
  · rw [site_C,ec]; rfl
  · rw [site_E,ee]; rfl
  · rw [site_F,ef]; rfl

/-- A zero at any later horizon covers every relevant exposure in
adjusted coordinates, including a burn on an advancing row. -/
theorem noLoss (w : Wheel) (R : Finset V) (s t u : ℤ) (zero : slack R u.toNat = 0) :
    let z := w.frame R s t
    Honeycomb.Paths.NoLoss z.A z.B z.C z.D z.E z.F (w.fire R) (w.due R) u := by
  intro z q v lo hi event
  let n := (v-2).toNat
  have nv : n+2 = v.toNat := by unfold n; omega
  have prev : (v-1).toNat = n+1 := by omega
  have hit : ∃ y, w.site y = q ∧
      (y ∈ newGuards R n ∨ (y ∈ burn R (n+2) ∧ ∃ i, (H R (n+1) i : ℤ) < ht i y)) := by
    rcases event with ⟨_,y,hy,m,eq⟩ | ⟨⟨y,hy,eq⟩,rise⟩
    · rw [show v.toNat-1 = n+1 by omega] at m hy
      exact ⟨y,eq,Or.inl (Finset.mem_sdiff.mpr ⟨hy,m n (by omega)⟩)⟩
    · refine ⟨y,eq,Or.inr ⟨nv.symm ▸ hy,?_⟩⟩
      rw [← eq] at rise
      simp only [site_A,site_B,site_C,site_D,site_E,site_F,z,frame,line,prev] at rise
      rcases rise with a|b|c|d|e|f
      · exact ⟨w.A,by omega⟩
      · exact ⟨w.B,by omega⟩
      · exact ⟨w.C,by omega⟩
      · exact ⟨w.D,by omega⟩
      · exact ⟨w.E,by omega⟩
      · exact ⟨w.F,by omega⟩
  obtain ⟨y,rfl,hy⟩ := hit
  obtain ⟨j,rise,step⟩ := no_loss (by omega) zero hy
  have mem : j ∈ ({w.A,w.B,w.C,w.D,w.E,w.F} : Finset Dir) := w.univ ▸ Finset.mem_univ j
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  simp only [Honeycomb.Paths.Output,z,frame,line,site_A,site_B,site_C,site_D,site_E,site_F,prev]
  unfold n at rise step ⊢
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Wheel

/- Section 13. Terminal -/

/-!
Terminal estimate for the actual finite region. The two corner savings
and the full slack occur in the same inequality, at each eligible horizon.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open FirstReturn FirstReturn.Chronology

def reserve (R : Finset V) (q : ℤ) : ℤ := slack R q.toNat

theorem reserve_mono (R : Finset V) : Monotone (reserve R) :=
  fun _ _ h => slack_mono R (Int.toNat_le_toNat h)

theorem reserve_nonneg (R : Finset V) (q : ℤ) : 0 ≤ reserve R q :=
  slack_nonneg _ _

theorem still_cost {R : Finset V} {n : ℕ} {i : Dir} (h : ¬(U R n i).Nonempty) :
    stallCharge (H R (n+1)) i = 2 * (b i (H R n i) : ℤ) := by
  rw [stallCharge_eq,H_move,if_neg h,Nat.add_zero]

theorem mismatch_eq (h : Dir → ℕ) (n : ℕ) (i : Dir) (a ε : ℤ) (e : a%2 = ε%2) :
    mismatch (((h i : ℤ) + a) % 2) (((n:ℤ) + ε)%2) = miss h (n%2) i := by
  unfold mismatch miss
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
theorem terminal_cost {R : Finset V} {d : V → ℕ} {n : ℕ} {w : Wheel} (g : Best R d) (tri : ThreeRun R n w) :
    6 + stallCharge (H R (n+1)) w.A + stallCharge (H R (n+1)) w.B +
    stallCharge (H R (n+1)) w.C + riseCharge (H R (n+1)) ((n+1)%2) w.D w.E w.C +
    riseCharge (H R (n+1)) ((n+1)%2) w.E w.D w.F +
    riseCharge (H R (n+1)) ((n+1)%2) w.F w.E w.A + 4 +
    2 * slack R (n+1) ≤ 2*((n:ℤ)+1) := by
  obtain ⟨a,b',c,d',e,f⟩ := tri
  have cap := capacity_triple (wave_legal R n Finset.univ) _ _ _ _ _ w.de w.ef
    w.cd.symm w.fa (by simp [w.ne]) (by simp [w.ne]) (by simp [w.ne]) d' e f
  have rd := charge_active R n w.D w.E w.C d'
  have re := charge_active R n w.E w.D w.F e
  have rf := charge_active R n w.F w.E w.A f
  simp only [charge, if_pos d', if_pos e, if_pos f] at rd re rf
  have bound := (Finset.card_le_card (guard_spec g.toClock n)).trans (g.budget _)
  rw [still_cost a,still_cost b',still_cost c,slack_succ,w.univ]
  simp [bulk,w.ne,Finset.not_nonempty_iff_eq_empty.mp a,Finset.not_nonempty_iff_eq_empty.mp b',
    Finset.not_nonempty_iff_eq_empty.mp c,← Finset.union_assoc]
  omega

set_option maxHeartbeats 600000 in
theorem terminal_at {R : Finset V} {d : V → ℕ} {n : ℕ} {w : Wheel} (g : Best R d) (tri : ThreeRun R n w) (s t : ℤ) :
    let x := w.frame R s t
    let q := (n:ℤ)+1
    x.B q + x.D q + x.F q + x.K q + 2*reserve R q ≤ 2*q := by
  have z := terminal_cost g tri
  have e : -w.eps % 2 = w.eps % 2 := by omega
  have a := mismatch_eq (H R (n+1)) (n+1) w.A _ _ e
  have c := mismatch_eq (H R (n+1)) (n+1) w.C _ _ e
  have nn (i : Dir) : 0 ≤ miss (H R (n+1)) ((n+1)%2) i := by unfold miss; split <;> omega
  have md := nn w.D
  have me := nn w.E
  have mf := nn w.F
  simp only [Wheel.frame,line,Frame.K,Frame.p,bit,reserve,
    show ((n:ℤ)+1).toNat = n+1 by omega]
  rw [Nat.cast_add, Nat.cast_one] at a c
  rw [a,c]
  cases eq : w.s <;>
    simp [stallCharge,riseCharge,sign,Wheel.eps,eq] at z ⊢ <;> omega

theorem idle_three {R : Finset V} {w : Wheel} {s : ℤ} {t : ℤ} {u : ℕ} (speed : 3 ≤ (Finset.univ.filter fun i => (U R u i).Nonempty).card)
    (st : (w.frame R s t).Idle ((u:ℤ)+1)) : ThreeRun R u w := by
  have a := idle_line.mp st.1
  have b := idle_line.mp st.2.1
  have c := idle_line.mp st.2.2
  refine ⟨a,b,c,?_⟩
  rw [w.count, if_neg a, if_neg b, if_neg c] at speed
  split_ifs at speed <;> first | omega | exact ⟨by assumption, by assumption, by assumption⟩

theorem terminal {R : Finset V} {d : V → ℕ} {n : ℕ} (g : Best R d) (low : FirstLow R n) (w : Wheel) (s : ℤ)
    (speed : ∀ u ≤ n, 3 ≤ (Finset.univ.filter fun i => (U R u i).Nonempty).card) :
    (w.frame R s ((n:ℤ)+1)).Terminal (reserve R) := by
  intro q hh st
  change q = (n:ℤ)+1 ∨ q = (n:ℤ)+1-1 at hh
  obtain ⟨u,rfl⟩ := pos_turn (show 0 < q by have := low.pos; omega)
  exact terminal_at g (idle_three (speed u (by omega)) st) s ((n:ℤ)+1)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 14. LayerCount -/

/-!
# Counting guards by turn and by layer

Formalization of the counting step in layers.md. The time horizon and all
row sizes are unbounded. The local geometric hypotheses are grouped below
in `Restart`, `Run` and `Strip`. The path hypothesis supplies distinct
witnesses, conditional on meeting the layer deadline.

Time is natural. Adjusted heights and all differences use integers, so that
e.g. the half-height term works across zero. A row at time u has outputs
at time u + 1. Its level is C u, and its output level is C u + 1.
-/

namespace Honeycomb.LayerCount

open Finset

/-- Counts as integers to allow signed changes of size. -/
def size {α : Type*} (s : Finset α) : ℤ := s.card

/-- Members whose label is at most h. -/
def through {α : Type*} (s : Finset α) (label : α → ℤ) (h : ℤ) : ℤ :=
  size (s.filter fun x => label x ≤ h)

/-- Members with label exactly h. -/
def slice {α : Type*} (s : Finset α) (label : α → ℤ) (h : ℤ) : ℤ :=
  size (s.filter fun x => label x = h)

theorem through_step {α : Type*} [DecidableEq α] (s : Finset α) (label : α → ℤ) (h : ℤ) :
    through s label (h + 1) = through s label h + slice s label (h + 1) := by
  have eq : (s.filter fun x => label x ≤ h + 1) =
      (s.filter fun x => label x ≤ h) ∪ (s.filter fun x => label x = h + 1) := by
    ext x
    simp only [mem_filter, mem_union]
    rw [← and_or_left]
    apply and_congr_right
    intro _
    omega
  have dj : Disjoint (s.filter fun x => label x ≤ h)
      (s.filter fun x => label x = h + 1) := by
    simp only [disjoint_left, mem_filter]
    intros
    omega
  unfold through slice size
  rw [eq, card_union_of_disjoint dj, Int.natCast_add]

/-- The common summation rule for the budget and both guard counts. -/
theorem telescope {a b : ℕ} (hab : a ≤ b) (stock cost : ℕ → ℤ)
    (step : ∀ u, a ≤ u → u < b → stock (u+1) ≤ stock u + cost u) :
    stock b ≤ stock a + ∑ u ∈ Ico a b, cost u := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab]
    have h := step b hab (by omega)
    have h' := ih (fun u x y => step u x (by omega))
    omega

/-- A B advance branches at even adjusted height. -/
def bSplit (B : ℕ → ℤ) (u : ℕ) : ℤ :=
  if B u = B (u-1)+1 then 1 - B u % 2 else 0

theorem bSplit_eq {B : ℕ → ℤ} {u : ℕ}
    (hb : B u = B (u-1) ∨ B u = B (u-1)+1) :
    bSplit B u = B u / 2 - B (u-1) / 2 := by
  unfold bSplit
  split <;> omega

theorem count_bSplits {B : ℕ → ℤ} {r T : ℕ} (hrt : r ≤ T)
    (step : ∀ u, r ≤ u → u < T → B u = B (u-1) ∨ B u = B (u-1)+1) :
    ∑ u ∈ Ico r T, bSplit B u = B (T-1) / 2 - B (r-1) / 2 := by
  induction T, hrt using Nat.le_induction with
  | base => simp
  | succ T hrt ih =>
    rw [sum_Ico_succ_top hrt, ih (fun u x y => step u x (by omega)),
      bSplit_eq (step T hrt (by omega)), Nat.add_sub_cancel]
    omega

/-- Times strictly after the restart and strictly before i when C branches. -/
def splits (C : ℕ → ℤ) (l i : ℕ) : Finset ℕ :=
  (Ico (l+1) i).filter fun u => C u % 2 = 1

/-- Exact count including the effect of omitting the restart. -/
theorem count_splits {C : ℕ → ℤ} {l i : ℕ} (hli : l < i)
    (rise : ∀ u, l ≤ u → u ≤ i → C u = C l + u - l) :
    size (splits C l i) = ((i : ℤ) - l - C l % 2) / 2 := by
  induction i, hli using Nat.le_induction with
  | base => simp [splits, size]; omega
  | succ i hli ih =>
    have a := rise i (by omega) (by omega)
    have b := ih (fun u x y => rise u x (by omega))
    unfold splits size at b ⊢
    rw [Nat.Ico_succ_right_eq_insert_Ico hli, filter_insert]
    simp only [Nat.succ_eq_add_one]
    have ni : i ∉ (Ico (l+1) i).filter fun u => C u % 2 = 1 := by simp
    split
    · rw [card_insert_of_notMem ni]
      omega
    · omega

/-- A clock with one C rise at every step from k+1 to i. Stall counts
are measured as elapsed time less distance advanced. -/
def stalls (C : ℕ → ℤ) (k T : ℕ) : ℤ := (T : ℤ) - k - (C T - C k)

def InTime (C : ℕ → ℤ) (i T L : ℕ) : Prop :=
  ∀ j : ℤ, 1 ≤ j → j ≤ (L : ℤ) → (i : ℤ) + 2*j ≤ T - (C T + 1 - C i)

theorem deadline {C : ℕ → ℤ} {k l i T : ℕ} {useful : Finset ℕ}
    (run : C i = C k + i - k)
    (good : useful ⊆ splits C l i)
    (time : 2 * size (splits C l i) + 1 ≤ stalls C k T) :
    InTime C i T useful.card := by
  have n := card_le_card good
  unfold stalls size at time
  intro j hj hj'
  omega

/-- Basic data for the layer argument. V is the row excluding the corner,
S the layers with a common deadline, U and W the restricted inputs and
outputs. G is the guard set in P. Extra guards are reserved for paths.
`blocked` records the preceding nonsplitting losses. -/
structure Data (α : Type*) where
  k : ℕ
  l : ℕ
  r : ℕ
  i : ℕ
  T : ℕ
  Bstar : ℤ
  B : ℕ → ℤ
  C : ℕ → ℤ
  R : ℕ → ℤ
  V : ℕ → Finset α
  S : ℤ → Finset α
  UB : ℕ → Finset α
  UC : ℕ → Finset α
  WB : ℕ → Finset α
  WC : ℕ → Finset α
  eB : ℕ → ℤ
  eC : ℕ → ℤ
  G : Finset α
  extra : Finset α
  due : α → ℤ
  level : α → ℤ
  useful : Finset ℕ
  blocked : Finset ℕ

namespace Data

def v {α : Type*} (d : Data α) (u : ℕ) := size (d.V u)
def gB {α : Type*} (d : Data α) (u : ℕ) := size (d.WB u) - size (d.UB u)
def gC {α : Type*} (d : Data α) (u : ℕ) := size (d.WC u) - size (d.UC u)
def net {α : Type*} (d : Data α) (u : ℕ) := d.gC u - d.eC u
def active {α : Type*} [DecidableEq α] (d : Data α) (u : ℕ) := size (d.UB u ∪ d.UC u)
def output {α : Type*} [DecidableEq α] (d : Data α) (u : ℕ) := size (d.WB u ∪ d.WC u)
def regular {α : Type*} [DecidableEq α] (d : Data α) := d.G \ d.extra
def layer {α : Type*} [DecidableEq α] (d : Data α) (h : ℤ) := slice d.regular d.level h
def splitTimes {α : Type*} (d : Data α) := splits d.C d.l d.i
def χ {α : Type*} (d : Data α) := d.C d.l % 2
def excess {α : Type*} (d : Data α) := ∑ u ∈ Ico d.r d.i, d.eC u

/-- The restart cost is paid from the slack increase, with at most one
exception. Any exception forces a strictly larger even B height. -/
structure Restart {α : Type*} (d : Data α) : Prop where
  start : d.l = d.k + 1
  early : d.l < d.i
  late : d.i < d.T
  first : d.r = d.l ∧ d.χ = 1 ∨ d.r = d.l+1 ∧ d.χ = 0
  initial : d.v d.l ≤ d.R d.l - d.R d.k + 1
  exception : d.R d.l - d.R d.k < d.v d.l →
    d.Bstar < d.B (d.r-1) ∧ d.B (d.r-1) % 2 = 0
  baseline : d.Bstar ≤ d.B (d.r-1)
  slack : d.R d.l ≤ d.R d.r ∧ d.R d.r ≤ d.R d.T
  middle : d.B (d.r-1) ≤ d.B d.T

/-- During the C run, a non-useful split loses its extra child, unless
a guard was already counted in the previous nonsplitting step. -/
structure Run {α : Type*} (d : Data α) : Prop where
  rises : ∀ u, d.l ≤ u → u ≤ d.i → d.C u = d.C d.k + u - d.k
  useful : d.useful ⊆ d.splitTimes
  blocked : d.blocked ⊆ d.splitTimes
  even : ∀ u, d.l ≤ u → u < d.i → d.C u % 2 = 0 → d.eC u = 0
  growth : ∀ u, d.l ≤ u → u < d.i →
    d.v (u+1) ≤ d.v u + d.C u % 2 + d.eC u
  previous : ∀ u, u ∈ d.blocked → d.v u < d.v (u-1)
  endpoint : ∀ u, u ∈ d.splitTimes → u ∉ d.useful → u ∉ d.blocked →
    d.v (u+1) ≤ d.v u + d.eC u

/-- Local geometric and cardinal assumptions used only when r < i.
The guard counts at level C u + 1 exclude all path guards. `slack`
accounts for one time step, `early` and `expanded` for one height step.
An inactive C row has zero net growth. -/
structure Strip {α : Type*} [DecidableEq α] (d : Data α) : Prop where
  extra : d.extra ⊆ d.G
  dates : ∀ x ∈ d.G, (d.r : ℤ) < d.due x ∧ d.due x ≤ d.T
  start : d.active d.r = d.v d.r
  stopB : d.B d.T = d.B (d.T-1)
  stopC : d.C d.T = d.C (d.T-1)
  stopS : d.S (d.C d.T + 1) = ∅
  initialS : d.V d.i ⊆ d.S (d.C d.i)
  moveB : ∀ u, d.r ≤ u → u < d.T → d.B u = d.B (u-1) ∨ d.B u = d.B (u-1)+1
  growthB : ∀ u, d.r ≤ u → u < d.T → d.gB u ≤ bSplit d.B u + d.eB u
  overlap : ∀ u, d.r ≤ u → u < d.T →
    size (d.UB u ∩ d.UC u) ≤ size (d.WB u ∩ d.WC u)
  slack : ∀ u, d.r ≤ u → u < d.T →
    d.active (u+1) + slice d.G d.due ((u : ℤ)+1) + d.eB u + d.eC u ≤
      d.output u + d.R (u+1) - d.R u
  early : ∀ u, d.r ≤ u → u < d.i →
    d.v u + d.gC u ≤ d.v (u+1) + d.layer (d.C u+1)
  moveC : ∀ u, d.i ≤ u → u < d.T →
    (d.C u = d.C (u-1) ∧ d.net u = 0) ∨ d.C u = d.C (u-1)+1
  growthC : ∀ u, d.i ≤ u → u < d.T →
    d.gC u ≤ d.C u % 2 + d.eC u ∧ 0 ≤ d.eC u
  contained : ∀ u, d.i ≤ u → u < d.T → d.UC u ⊆ d.S (d.C u)
  ordinary : ∀ u, d.i ≤ u → u < d.T →
    size (d.WC u) ≤ size (d.S (d.C u+1)) + d.layer (d.C u+1)
  expanded : ∀ u, d.i ≤ u → u < d.T → (d.S (d.C u)).Nonempty →
    size (d.S (d.C u)) + d.C u % 2 ≤ size (d.S (d.C u+1)) + d.layer (d.C u+1)

/-- Conditional interface to the route argument. A path either hits a
reserved guard or ends at a burn outside the ordinary row. -/
def Paths {α : Type*} (d : Data α) : Prop :=
  InTime d.C d.i d.T d.useful.card →
    ∃ f : Fin d.useful.card → α,
      (∀ a, f a ∈ d.extra ∨ f a ∈ d.S (d.C d.i) ∧ f a ∉ d.V d.i) ∧
      Function.Injective f

theorem Restart.range {α : Type*} {d : Data α} (h : d.Restart) : d.l ≤ d.r ∧ d.r ≤ d.i ∧ d.r ≤ d.T := by
  have := h.first
  have := h.early
  have := h.late
  omega

theorem Restart.paid {α : Type*} {d : Data α} (h : d.Restart) :
    d.v d.l ≤ d.R d.r - d.R d.k + d.B (d.r-1) / 2 - d.Bstar / 2 := by
  have hs := h.slack
  have hb := h.baseline
  have hv := h.initial
  by_cases e : d.R d.l - d.R d.k < d.v d.l
  · have := h.exception e
    omega
  · omega

theorem path_count {α : Type*} [DecidableEq α] {d : Data α} (a : d.Restart) (b : d.Run) (c : d.Strip) (paths : d.Paths)
    (time : 2 * size d.splitTimes + 1 ≤ stalls d.C d.k d.T) :
    size d.useful ≤ size d.extra + size (d.S (d.C d.i)) - d.v d.i := by
  obtain ⟨f, hx, hf⟩ := paths (deadline (b.rises d.i a.early.le (by omega)) b.useful time)
  have inj : (univ : Finset (Fin d.useful.card)).card ≤
      (d.extra ∪ (d.S (d.C d.i) \ d.V d.i)).card :=
    card_le_card_of_injOn f (fun x _ => mem_union.mpr ((hx x).imp_right mem_sdiff.mpr))
      hf.injOn
  rw [card_univ, Fintype.card_fin] at inj
  have n := inj.trans (card_union_le _ _)
  rw [card_sdiff_of_subset c.initialS] at n
  have := card_le_card c.initialS
  unfold v size
  omega

/-- The union of two rows gains at most the sum of their individual
gains, because all common inputs give common outputs. -/
theorem output_growth {α : Type*} [DecidableEq α] {d : Data α} (c : d.Strip) {u : ℕ} (lo : d.r ≤ u) (hi : u < d.T) :
    d.output u ≤ d.active u + d.gB u + d.gC u := by
  have common := c.overlap u lo hi
  have h := card_union_add_card_inter (d.UB u) (d.UC u)
  have h' := card_union_add_card_inter (d.WB u) (d.WC u)
  unfold output active gB gC size
  unfold size at common
  omega

/-- Global guard budget in P, obtained by summation over turns. -/
theorem guard_budget {α : Type*} [DecidableEq α] {d : Data α} (a : d.Restart) (c : d.Strip) :
    size d.G ≤ d.v d.r + (∑ u ∈ Ico d.r d.T, d.net u) +
      d.B d.T / 2 - d.B (d.r-1) / 2 + d.R d.T - d.R d.r := by
  have z : through d.G d.due d.r = 0 := by
    have : (d.G.filter fun x => d.due x ≤ d.r) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx, h⟩ := mem_filter.mp hx
      exact (c.dates x hx).1.not_ge h
    simp [through, this, size]
  have z' : through d.G d.due d.T = size d.G := by
    unfold through
    rw [filter_eq_self.mpr (fun x hx => (c.dates x hx).2)]
  have h := telescope a.range.2.2
    (fun u => d.active u + through d.G d.due u - d.R u)
    (fun u => d.net u + bSplit d.B u) (by
      intro u h₁ h₂
      simp only [Int.natCast_succ, through_step, net]
      have hb := c.growthB u h₁ h₂
      have gs := c.slack u h₁ h₂
      have go := output_growth c h₁ h₂
      omega)
  rw [z, z', c.start, sum_add_distrib, count_bSplits a.range.2.2 c.moveB,
    ← c.stopB] at h
  have nonneg : 0 ≤ d.active d.T := by unfold active size; omega
  omega

/-- Early guards counted by height. -/
theorem early_guards {α : Type*} [DecidableEq α] {d : Data α} (a : d.Restart) (b : d.Run) (c : d.Strip) :
    d.v d.r + (∑ u ∈ Ico d.r d.i, d.net u) + d.excess - d.v d.i ≤
      through d.regular d.level (d.C d.i) := by
  have h := telescope a.range.2.1
    (fun u => - (d.v u + through d.regular d.level (d.C u)))
    (fun u => - (d.net u + d.eC u)) (by
      intro u h₁ h₂
      have cap := c.early u h₁ h₂
      have rise : d.C (u+1) = d.C u + 1 := by
        have lo := a.range.1
        have x := b.rises u (by omega) (by omega)
        have y := b.rises (u+1) (by omega) (by omega)
        omega
      rw [rise, through_step]
      unfold layer at cap
      unfold net
      omega)
  rw [sum_neg_distrib, sum_add_distrib] at h
  have nonneg : 0 ≤ through d.regular d.level (d.C d.r) := by
    unfold through size; omega
  unfold excess
  omega

/-- The debit on passing from a nonempty layer to the next uses only
the single parity increment. An empty layer uses the ordinary outputs. -/
theorem layer_step {α : Type*} [DecidableEq α] {d : Data α} (c : d.Strip) {u : ℕ} (lo : d.i ≤ u) (hi : u < d.T) :
    size (d.S (d.C u)) + d.net u ≤ size (d.S (d.C u+1)) + d.layer (d.C u+1) := by
  have gc := c.growthC u lo hi
  unfold net
  rcases eq_empty_or_nonempty (d.S (d.C u)) with emp | occ
  · have zero : size (d.S (d.C u)) = 0 := by simp [emp, size]
    have ordinary := c.ordinary u lo hi
    have nm : 0 ≤ size (d.UC u) := by unfold size; omega
    unfold gC
    omega
  · have := c.expanded u lo hi occ
    omega

/-- In the later sum, C(u-1)+1 is the next unprocessed layer. A stalled
turn leaves that height unchanged and contributes zero net growth. -/
theorem late_guards {α : Type*} [DecidableEq α] {d : Data α} (a : d.Restart) (b : d.Run) (c : d.Strip) :
    size (d.S (d.C d.i)) + (∑ u ∈ Ico d.i d.T, d.net u) +
      through d.regular d.level (d.C d.i) ≤ size d.regular := by
  have h := telescope a.late.le
    (fun u => - (size (d.S (d.C (u-1)+1)) + through d.regular d.level (d.C (u-1)+1)))
    (fun u => -d.net u) (by
      intro u h₁ h₂
      rw [Nat.add_sub_cancel]
      rcases c.moveC u h₁ h₂ with ⟨stay, z⟩ | rise
      · rw [stay, z]
        omega
      · rw [← rise, through_step d.regular d.level (d.C u)]
        have := layer_step c h₁ h₂
        unfold layer at this
        omega)
  have eq : d.C (d.i-1) + 1 = d.C d.i := by
    have lt := a.early
    have x := b.rises (d.i-1) (by omega) (by omega)
    have y := b.rises d.i lt.le (by omega)
    omega
  rw [eq, ← c.stopC, c.stopS, sum_neg_distrib] at h
  have emp : size (∅ : Finset α) = 0 := by simp [size]
  have small : through d.regular d.level (d.C d.T+1) ≤ size d.regular :=
    Int.ofNat_le.mpr (card_filter_le _ _)
  omega

/-- Inequality (2). Guard capacity left over after paying both row sums. -/
theorem remaining {α : Type*} [DecidableEq α] {d : Data α} (a : d.Restart) (b : d.Run) (c : d.Strip) :
    size d.extra + size (d.S (d.C d.i)) - d.v d.i ≤
      d.R d.T - d.R d.r + d.B d.T / 2 - d.B (d.r-1) / 2 - d.excess := by
  have cap := guard_budget a c
  have early := early_guards a b c
  have late := late_guards a b c
  have eq : size d.regular + size d.extra = size d.G := by
    unfold regular size
    rw [card_sdiff_of_subset c.extra]
    have := card_le_card c.extra
    omega
  rw [← sum_Ico_consecutive d.net a.range.2.1 a.late.le] at cap
  omega

theorem Run.alternate {α : Type*} {d : Data α} (b : d.Run) {u : ℕ} (lo : d.l ≤ u) (hi : u < d.i) :
    d.C (u+1) % 2 = 1 - d.C u % 2 := by
  have := b.rises u lo hi.le
  have := b.rises (u+1) (by omega) hi
  omega

/-- A unit in this potential at turn u > l has already been lost on
the preceding step. Carry it forward to pay for a blocked split. -/
def carry {α : Type*} (d : Data α) (u : ℕ) : ℤ := if u ∈ d.blocked then 1 else 0

theorem Run.next {α : Type*} {d : Data α} (b : d.Run) {u : ℕ} (lo : d.l ≤ u) (hi : u < d.i) :
    d.v (u+1) + d.carry (u+1) ≤ d.v u + d.C u % 2 + d.eC u := by
  unfold carry
  split
  next m =>
    have bl := b.blocked m
    have p := (mem_filter.mp bl).2
    have q := b.alternate lo hi
    have ev := b.even u lo hi (by omega)
    have gr := b.previous (u+1) m
    rw [Nat.add_sub_cancel] at gr
    omega
  next =>
    have := b.growth u lo hi
    omega

theorem Run.useful_step {α : Type*} {d : Data α} (b : d.Run) {u : ℕ} (lo : d.l+1 ≤ u) (hi : u < d.i) :
    d.v (u+1) + d.carry (u+1) ≤ d.v u + d.carry u +
      (d.eC u + if u ∈ d.useful then 1 else 0) := by
  have h := b.next (by omega) hi
  have cp : 0 ≤ d.carry u := by unfold carry; split <;> omega
  by_cases odd : d.C u % 2 = 1
  · have no : u+1 ∉ d.blocked := by
      intro m
      have := (mem_filter.mp (b.blocked m)).2
      have := b.alternate (by omega) hi
      omega
    have z : d.carry (u+1) = 0 := if_neg no
    have mem : u ∈ d.splitTimes := mem_filter.mpr ⟨mem_Ico.mpr ⟨lo, hi⟩, odd⟩
    by_cases y : u ∈ d.useful
    · rw [if_pos y]
      omega
    rw [if_neg y]
    by_cases x : u ∈ d.blocked
    · have : d.carry u = 1 := if_pos x
      omega
    have := b.endpoint u mem y x
    omega
  · split <;> omega

theorem Run.sum_useful {α : Type*} {d : Data α} (b : d.Run) :
    (∑ u ∈ Ico (d.l+1) d.i, (if u ∈ d.useful then (1 : ℤ) else 0)) = size d.useful := by
  have eq : (Ico (d.l+1) d.i).filter (fun u => u ∈ d.useful) = d.useful := by
    ext u
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨(mem_filter.mp (b.useful h)).1, h⟩⟩
  rw [← sum_filter, eq]
  simp [size]

theorem excess_eq {α : Type*} {d : Data α} (a : d.Restart) (b : d.Run) :
    d.excess = d.eC d.l + ∑ u ∈ Ico (d.l+1) d.i, d.eC u := by
  unfold excess
  rcases a.first with ⟨r, p⟩ | ⟨r, p⟩
  · rw [r, ← sum_Ico_consecutive d.eC (show d.l ≤ d.l+1 by omega) a.early]
    simp
  · rw [r, b.even d.l le_rfl a.early p, zero_add]

/-- Inequality (3), including the case in which the first step is a
nonsplitting loss. -/
theorem growth {α : Type*} {d : Data α} (a : d.Restart) (b : d.Run) :
    d.v d.i ≤ d.v d.l + d.χ + size d.useful + d.excess := by
  have h := telescope (show d.l+1 ≤ d.i from a.early)
    (fun u => d.v u + d.carry u)
    (fun u => d.eC u + if u ∈ d.useful then 1 else 0)
    (fun _ lo hi => b.useful_step lo hi)
  rw [sum_add_distrib, b.sum_useful] at h
  have cp : 0 ≤ d.carry d.i := by unfold carry; split <;> omega
  have h' := b.next (le_refl _) a.early
  rw [excess_eq a b]
  unfold χ
  omega

/-- Inequality (1) of layers.md from one-step bounds and distinct path
witnesses. If the only step is nonsplitting no strip is needed. -/
theorem layer_bound {α : Type*} [DecidableEq α] {d : Data α} (a : d.Restart) (b : d.Run)
    (strip : d.r < d.i → d.Strip) (paths : d.r < d.i → d.Paths)
    (time : 2 * size d.splitTimes + 1 ≤ stalls d.C d.k d.T) :
    d.v d.i ≤ d.R d.T - d.R d.k + d.B d.T / 2 - d.Bstar / 2 + d.χ := by
  have start := a.paid
  by_cases hi : d.r < d.i
  · have c := strip hi
    have guard := remaining a b c
    have witness := path_count a b c (paths hi) time
    have run := growth a b
    omega
  · have lt := a.early
    have first := a.first
    have parity : d.χ = 0 := by omega
    have hs := a.slack
    have hb := a.middle
    have row := b.growth d.l (le_refl _) lt
    rw [b.even d.l (le_refl _) lt parity, show d.l+1 = d.i by omega] at row
    unfold χ at parity ⊢
    omega

end Data
end Honeycomb.LayerCount

/- Section 15. PathCount -/

/-!
# From physical paths to the layer count

Identify the counting data with the adjusted-coordinate geometry. Sort the
useful splitting turns, obtain the witnesses for each actual route, and
apply the guard estimate. The time condition uses the total number of
splits, including the ones that are not useful.
-/

namespace Honeycomb.LayerCount.Data

open Honeycomb.Paths (Site X Z)

/-- Identifications at the interface of the two models. The reserved
guards are the ones at or below Ci that are not early ordinary guards.
The last two hypotheses are precisely the two tests for usefulness. -/
structure Match (d : Data Site) (b : Honeycomb.Paths.Run) : Prop where
  l : b.l = d.l
  r : b.r = d.r
  i : b.i = d.i
  T : b.T = d.T
  Ci : b.Ci = d.C d.i
  CT : b.CT = d.C d.T
  guards : ∀ q, q ∈ d.G ↔ b.P q ∧ ∃ v, (d.r : ℤ) < v ∧ v ≤ d.T ∧ b.due q v
  extra : ∀ q, q ∈ d.extra ↔ q ∈ d.G ∧ Honeycomb.Paths.C q ≤ d.C d.i ∧ ¬ b.G₀ q
  V : ∀ q, q ∈ d.V d.i ↔ b.V q
  S : ∀ q, q ∈ d.S (d.C d.i) ↔ b.S q
  child : ∀ u ∈ d.useful, b.burn (b.x u, -b.x u - b.m u, b.m u) ((u : ℤ)+1)
  clear : ∀ u ∈ d.useful, ∀ q, Z q = b.m u → b.x u < X q → ¬ b.due q u

/-- The odd splitting parity comes from the finite set of split times. -/
theorem Match.useful {d : Data Site} {b : Honeycomb.Paths.Run} (h : d.Match b) (run : d.Run) {u : ℕ} (hu : u ∈ d.useful) :
    b.Useful u := by
  obtain ⟨bounds,odd⟩ := Finset.mem_filter.mp (run.useful hu)
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp bounds
  have cu := run.rises u (by omega) (by omega)
  have ci := run.rises d.i (by omega) (by omega)
  refine ⟨?_,?_,?_,h.child u hu,h.clear u hu⟩
  · rw [h.l]; omega
  · rw [h.i]; omega
  · rw [Honeycomb.Paths.Run.c, h.Ci, h.i]
    omega

theorem Match.guard {d : Data Site} {b : Honeycomb.Paths.Run} (h : d.Match b) {q : Site} (hq : b.G₂ q) : q ∈ d.extra := by
  obtain ⟨inside,cap,whenDue,notEarly⟩ := hq
  rw [h.r,h.T] at whenDue
  rw [h.Ci] at cap
  exact (h.extra q).mpr ⟨(h.guards q).mpr ⟨inside,whenDue⟩,cap,notEarly⟩

/-- Enumerate the useful turns in decreasing order. The geometry supplies
the injective map required by the counting argument. -/
theorem Match.paths {d : Data Site} {b : Honeycomb.Paths.Run} (h : d.Match b) (run : d.Run) : d.Paths := by
  intro clock
  let u (a : Fin d.useful.card) := d.useful.orderEmbOfFin rfl a.rev
  have useful (a : Fin d.useful.card) : b.Useful (u a) :=
    h.useful run (d.useful.orderEmbOfFin_mem rfl a.rev)
  have order (a k : Fin d.useful.card) (lt : a.val < k.val) :
      (u k : ℤ) < u a :=
    Int.ofNat_lt.mpr ((d.useful.orderEmbOfFin rfl).strictMono
      (Fin.rev_lt_rev.mpr (Fin.lt_def.mpr lt)))
  have ready (j : ℤ) (hj : 1 ≤ j) (stop : j ≤ d.useful.card) :
      b.i + 2*j ≤ b.deadline := by
    rw [Honeycomb.Paths.Run.deadline,h.i,h.T,h.CT,h.Ci]
    exact clock j hj stop
  obtain ⟨f,good,inj⟩ := b.path_injection (u := fun a => (u a : ℤ)) useful order ready
  refine ⟨f,?_,inj⟩
  intro a
  rcases good a with guard | ⟨burn,late⟩
  · exact Or.inl (h.guard guard)
  · exact Or.inr ⟨(h.S _).mpr burn,fun early => late ((h.V _).mp early)⟩

/-- Useful splits are paid for by the residual guard budget. -/
theorem useful_bound {d : Data Site} {b : Honeycomb.Paths.Run} (a : d.Restart) (run : d.Run) (strip : d.Strip)
    (h : d.Match b) (time : 2 * size d.splitTimes + 1 ≤ stalls d.C d.k d.T) :
    size d.useful ≤
      d.R d.T - d.R d.r + d.B d.T / 2 - d.B (d.r-1) / 2 - d.excess :=
  (path_count a run strip (h.paths run) time).trans (remaining a run strip)

/-- The C-row estimate with all path witnesses constructed. The local
restart, growth and strip facts remain hypotheses. In the case of a lone
nonsplitting step no strip or path data are required. -/
theorem geometric_layer_bound {d : Data Site} (a : d.Restart) (run : d.Run)
    (strip : d.r < d.i → d.Strip)
    (geometry : d.r < d.i → ∃ b : Honeycomb.Paths.Run, d.Match b)
    (time : 2 * size d.splitTimes + 1 ≤ stalls d.C d.k d.T) :
    d.v d.i ≤ d.R d.T - d.R d.k + d.B d.T / 2 - d.Bstar / 2 + d.χ := by
  apply layer_bound a run strip _ time
  intro lt
  obtain ⟨_,h⟩ := geometry lt
  exact h.paths run

end Honeycomb.LayerCount.Data

/- Section 16. Band -/

/-! The local counting data for a C run and a final horizon. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

open FirstReturn.Chronology Honeycomb.Paths Honeycomb.LayerCount
open scoped Classical
noncomputable section

structure Band where
  w : Wheel
  R : Finset V
  s : ℤ
  t : ℤ
  i : ℤ
  j : ℤ
  m : ℤ
  k : ℤ
  T : ℤ
  run : (w.frame R s t).Run
  tim : (w.frame R s t).Timing i j m k
  lo : i < T
  hi : T ≤ t
  stopB : idle (w.frame R s t).B T
  stopC : idle (w.frame R s t).C T

namespace Band

abbrev x (a : Band) := a.w.frame a.R a.s a.t
def l (a : Band) := a.k.toNat + 1
def r (a : Band) := if a.x.C a.l % 2 = 1 then a.l else a.l + 1
def yD (a : Band) := (a.x.D a.i - a.x.C a.i) / 2
def c (a : Band) (v : ℤ) := a.x.C a.i + v - a.i
def z (a : Band) (v : ℤ) := (a.c v + 1) / 2
def P (a : Band) (p : Site) := Y p < a.yD ∧ X p ≤ (a.x.A a.i + 1)/2 ∧ 2 * Z p ≥ a.c a.r + 1

def row (a : Band) (j : Dir) (u : ℕ) := (U a.R (u-1) j).image a.w.site
def out (a : Band) (j : Dir) (u : ℕ) := (images (U a.R (u-1)) j).image a.w.site
def kept (a : Band) (u : ℕ) := ((U a.R (u-1) a.w.C).filter
  fun y => ht a.w.D y ≠ (H a.R u a.w.D : ℤ)).image a.w.site
def right (a : Band) (v : ℤ) : ℤ :=
  if h : (a.row a.w.C v.toNat).Nonempty then (a.row a.w.C v.toNat).sup' h X else 0

def clear (a : Band) (v : ℤ) := ∀ q, Z q = a.z v → a.right v < X q → ¬ a.w.due a.R q v
def child (a : Band) (v : ℤ) := a.w.fire a.R (a.right v,-a.right v - a.z v,a.z v) (v+1)
def times (a : Band) := Honeycomb.LayerCount.splits (fun u => a.x.C u) a.l a.i.toNat
def exposed (a : Band) (p : Site) := ∃ v, (a.r : ℤ) < v ∧ v ≤ a.T ∧ a.w.due a.R p v
def G (a : Band) := ((guards a.R (a.T.toNat-1)).image a.w.site).filter
    (fun p => a.P p ∧ a.exposed p)
def earlyDue (a : Band) (p : Site) := ∃ v, (a.r : ℤ) < v ∧ v ≤ a.i ∧ a.w.due a.R p v ∧ C p = a.c v
def date (a : Band) (p : Site) : ℤ :=
  if h : ∃ v, a.w.due a.R p v then h.choose else 0
def deadline (a : Band) (h : ℤ) := a.T - (a.x.C a.T + 1 - h)
def layerSites (a : Band) (h : ℤ) := ((burn a.R (a.deadline h).toNat).image a.w.site).filter
  (fun p => a.P p ∧ C p = h)

def data (a : Band) : Data Site where
  k := a.k.toNat
  l := a.l
  r := a.r
  i := a.i.toNat
  T := a.T.toNat
  Bstar := a.x.B a.j
  B u := a.x.B u
  C u := a.x.C u
  R := slack a.R
  V := a.kept
  S := a.layerSites
  UB u := (a.row a.w.B u).filter a.P
  UC u := (a.row a.w.C u).filter a.P
  WB u := (a.out a.w.B u).filter a.P
  WC u := (a.out a.w.C u).filter a.P
  eB u := excess a.R (u-1) a.w.B
  eC u := excess a.R (u-1) a.w.C
  G := a.G
  extra := a.G.filter (fun p => C p ≤ a.x.C a.i ∧ ¬ a.earlyDue p)
  due := a.date
  level := C
  useful := a.times.filter (fun u => a.child u ∧ a.clear u)
  blocked := a.times.filter (fun u => ¬ a.clear u)

theorem pos (a : Band) : 0 < a.s := a.run.pos
theorem sj (a : Band) : a.s < a.j := a.tim.firstB.lo
theorem jk (a : Band) : a.j ≤ a.k := a.tim.jk
theorem gap (a : Band) : a.k + 2 ≤ a.i := by have := a.tim.gap; omega
theorem kp (a : Band) : 0 < a.k := by have := a.pos; have := a.sj; have := a.jk; omega
theorem ip (a : Band) : 0 < a.i := by have := a.kp; have := a.gap; omega
theorem tp (a : Band) : 0 < a.T := by have := a.ip; have := a.lo; omega
theorem l_eq (a : Band) : (a.l:ℤ) = a.k+1 := by have := a.kp; unfold l; omega
theorem lr (a : Band) : a.l ≤ a.r := by unfold r; split <;> omega
theorem ri (a : Band) : (a.r:ℤ) ≤ a.i := by have := a.l_eq; have := a.gap; unfold r; split <;> omega

end Band
end
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 17. Stops4 -/

/-!
# Four observation times on the actual game

A, B, F can stop separately. C, D, E are kept together at k.
Their actual union is retained, so either a cardinality estimate or
a sharpened corner count can subsequently be used.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

set_option maxHeartbeats 900000 in
theorem stops_open {R : Finset V} {w : Wheel} {d : V → ℕ} {s : ℕ} {i : ℕ} {j : ℕ} {k : ℕ} {n : ℕ} (g : Best R d) (sn : s ≤ n) (a : i ≤ n) (b' : j ≤ n) (c : k ≤ n)
    (fa : ¬(U R s w.F).Nonempty) (bb : ¬(U R j w.B).Nonempty) :
    6 + stallCharge (H R (s+1)) w.F + 2 * (b w.A (H R i w.A) : ℤ) +
      stallCharge (H R (j+1)) w.B + 2 * (b w.C (H R k w.C) : ℤ) +
      2 * (b w.D (H R k w.D) : ℤ) + 2 * (b w.E (H R k w.E) : ℤ) ≤
      2*((n:ℤ)+1) + 2*((U R k w.C ∪ U R k w.D ∪ U R k w.E).card : ℤ) +
      2*((U R i w.A).card : ℤ) := by
  let τ := fun x => if x = w.F then s else if x = w.A then i else if x = w.B then j else k
  have lim (x : Dir) : τ x ≤ n := by unfold τ; split_ifs <;> omega
  have pf := w.oneF R τ (lim w.F)
  have pb := w.oneB R τ (lim w.B)
  rw [show τ w.F = s by simp [τ], charge,if_neg fa] at pf
  rw [show τ w.B = j by simp [τ,w.ne], charge,if_neg bb] at pb
  have pa : Packet R τ n {w.A} (2 * (b w.A (H R i w.A) : ℤ) -
      2*((U R i w.A).card : ℤ)) := by
    apply Packet.together a (by simp [τ,w.ne])
    simp
  have pc : Packet R τ n {w.C,w.D,w.E} (2 * (b w.C (H R k w.C) : ℤ) +
      2 * (b w.D (H R k w.D) : ℤ) + 2 * (b w.E (H R k w.E) : ℤ) -
      2*((U R k w.C ∪ U R k w.D ∪ U R k w.E).card : ℤ)) := by
    apply Packet.together c (by simp [τ,w.ne])
    simp [w.ne,← Finset.union_assoc]
    omega
  have all := ((pf.join pa (by simp [w.ne])).join pb (by simp [w.ne])).join pc (by simp [w.ne])
  have bd := all.budget_three g.toClock g.budget (fun x _ => lim x) (Or.inl (by simp [w.ne]))
  omega

theorem stops_game {R : Finset V} {w : Wheel} {d : V → ℕ} {s : ℕ} {i : ℕ} {j : ℕ} {k : ℕ} {n : ℕ} (g : Best R d) (sn : s ≤ n) (a : i ≤ n) (b' : j ≤ n) (c : k ≤ n)
    (fa : ¬(U R s w.F).Nonempty) (aa : ¬(U R i w.A).Nonempty) (bb : ¬(U R j w.B).Nonempty) :
    6 + stallCharge (H R (s+1)) w.F + stallCharge (H R (i+1)) w.A +
      stallCharge (H R (j+1)) w.B + 2 * (b w.C (H R k w.C) : ℤ) +
      2 * (b w.D (H R k w.D) : ℤ) + 2 * (b w.E (H R k w.E) : ℤ) ≤
      2*((n:ℤ)+1) + 2*((U R k w.C ∪ U R k w.D ∪ U R k w.E).card : ℤ) := by
  have h := stops_open g sn a b' c fa bb
  rw [stallCharge_eq _ w.A, H_move R i w.A, if_neg aa, Nat.add_zero]
  simpa [Finset.not_nonempty_iff_eq_empty.mp aa] using h

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 18. WidthI -/

/-!
# The occupied part of the C row at the first stall of A

Charge C only away from D. The rest of C belongs to the actual D row,
which is active. When the D,E corner is absent, both rows lose an endpoint
in their capacity bounds, saving one more site than the usual union bound.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

open FirstReturn FirstReturn.Chronology

def retained (R : Finset V) (w : Wheel) (i : ℤ) : ℕ :=
  ((U R (i.toNat-1) w.C).filter (fun y => ht w.D y ≠ (H R i.toNat w.D : ℤ))).card

def endpointDE (R : Finset V) (w : Wheel) (i : ℤ) : Prop :=
  ∃ y ∈ burn R i.toNat, ht w.D y = (H R i.toNat w.D : ℤ) ∧ ht w.E y = (H R i.toNat w.E : ℤ)

theorem retained_union {R : Finset V} {w : Wheel} {n : ℕ} (go : (U R n w.D).Nonempty) :
    (U R n w.C ∪ U R n w.D ∪ U R n w.E).card ≤
      retained R w ((n:ℤ)+1) + (U R n w.D ∪ U R n w.E).card := by
  unfold retained
  rw [show ((n:ℤ)+1).toNat = n+1 by omega, Nat.add_sub_cancel]
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro y hy
  rcases Finset.mem_union.mp hy with h|h
  · rcases Finset.mem_union.mp h with c|d'
    · by_cases right : ht w.D y = (H R (n+1) w.D : ℤ)
      · apply Finset.mem_union_right
        apply Finset.mem_union_left
        apply Finset.mem_filter.mpr
        refine ⟨(Finset.mem_filter.mp c).1,?_⟩
        rw [H_move, if_pos go] at right
        omega
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨c,right⟩)
    exact Finset.mem_union_right _ (Finset.mem_union_left _ d')
  exact Finset.mem_union_right _ (Finset.mem_union_right _ h)

theorem capacity_DE {R : Finset V} {w : Wheel} {n : ℕ} {δ : ℤ} (ud : (U R n w.D).Nonempty) (ue : (U R n w.E).Nonempty)
    (loss : δ = 0 ∨ δ = 2 ∧ ¬ endpointDE R w ((n:ℤ)+1)) :
    2 * ((U R n w.D ∪ U R n w.E).card : ℤ) + 2 + δ ≤
      cap2 (H R (n+1)) ((n+1)%2) w.D w.E w.C +
      cap2 (H R (n+1)) ((n+1)%2) w.E w.D w.F := by
  have legal := wave_legal R n Finset.univ
  rcases loss with rfl|⟨rfl,absent⟩
  · exact capacity_pair legal _ _ _ _ w.de w.cd.symm w.ef
      (by simp [w.ne]) (by simp [w.ne]) ud ue
  unfold endpointDE at absent
  rw [show ((n:ℤ)+1).toNat = n+1 by omega] at absent
  have vd : vacant (U R n) (H R (n+1)) ((n+1)%2) w.D w.E = 1 := by
    unfold vacant
    apply if_pos
    refine ⟨active_parity legal w.E ue,?_⟩
    rintro ⟨y,hy,eq⟩
    exact absent ⟨y,(Finset.mem_filter.mp hy).1,(legal _ (Finset.mem_univ _) y hy).2.1,eq⟩
  have ve : vacant (U R n) (H R (n+1)) ((n+1)%2) w.E w.D = 1 := by
    unfold vacant
    apply if_pos
    refine ⟨active_parity legal w.D ud,?_⟩
    rintro ⟨y,hy,eq⟩
    exact absent ⟨y,(Finset.mem_filter.mp hy).1,eq,(legal _ (Finset.mem_univ _) y hy).2.1⟩
  have bd := capacity_with_endpoints legal _ _ _ w.de w.cd.symm (by simp [w.ne]) ud
  have be := capacity_with_endpoints legal _ _ _ w.de.symm w.ef (by simp [w.ne]) ue
  have vc := vacant_nonneg (U R n) (H R (n+1)) ((n+1)%2) w.D w.C
  have vf := vacant_nonneg (U R n) (H R (n+1)) ((n+1)%2) w.E w.F
  have := Finset.card_union_le (U R n w.D) (U R n w.E)
  omega

theorem widthI_charge {R : Finset V} {w : Wheel} {d : V → ℕ} {n : ℕ} {δ : ℤ} {p q : ℕ} (g : Best R d) (pn : p ≤ n) (qn : q ≤ n)
    (stF : ¬(U R p w.F).Nonempty) (stA : ¬(U R n w.A).Nonempty)
    (stB : ¬(U R q w.B).Nonempty) (ud : (U R n w.D).Nonempty)
    (ue : (U R n w.E).Nonempty) (loss : δ = 0 ∨ δ = 2 ∧ ¬ endpointDE R w ((n:ℤ)+1)) :
    6 + stallCharge (H R (p+1)) w.F + stallCharge (H R (n+1)) w.A +
      stallCharge (H R (q+1)) w.B + 2 * (b w.C (H R n w.C) : ℤ) +
      riseCharge (H R (n+1)) ((n+1)%2) w.D w.E w.C +
      riseCharge (H R (n+1)) ((n+1)%2) w.E w.D w.F + 2 + δ ≤
      2*((n:ℤ)+1) + 2*(retained R w ((n:ℤ)+1) : ℤ) := by
  have bd := stops_game g pn le_rfl qn le_rfl stF stA stB
  have count := retained_union ud
  have cap := capacity_DE ud ue loss
  have rd := charge_active R n w.D w.E w.C ud
  have re := charge_active R n w.E w.D w.F ue
  simp only [charge, if_pos ud, if_pos ue] at rd re
  omega

set_option maxHeartbeats 600000 in
private theorem adjusted {R : Finset V} {w : Wheel} {d : V → ℕ} {n : ℕ} {t : ℤ} {δ : ℤ} {p q : ℕ} (g : Best R d) (pn : p ≤ n) (qn : q ≤ n)
    (stF : ¬(U R p w.F).Nonempty) (stA : ¬(U R n w.A).Nonempty)
    (stB : ¬(U R q w.B).Nonempty) (uc : (U R n w.C).Nonempty)
    (ud : (U R n w.D).Nonempty) (ue : (U R n w.E).Nonempty)
    (loss : δ = 0 ∨ δ = 2 ∧ ¬ endpointDE R w ((n:ℤ)+1))
    (par : let x := w.frame R ((p:ℤ)+1) t
           x.A ((n:ℤ)+1)%2 = 1 - x.p ((n:ℤ)+1)) :
    let x := w.frame R ((p:ℤ)+1) t
    let r := (n:ℤ)+1
    let u := (q:ℤ)+1
    x.F x.s - x.F x.s % 2 + x.A r + 2*(x.A r%2) + x.B u - x.B u%2 +
      x.D r + x.E r - x.F r + 1 + δ ≤ 2*r + 2*(retained R w r : ℤ) := by
  have charge := widthI_charge g pn qn stF stA stB ud ue loss
  have hc := H_move R n w.C
  rw [if_pos uc] at hc
  have pc := active_parity (wave_legal R n Finset.univ) w.C uc
  have nn (a : Dir) : 0 ≤ miss (H R (n+1)) ((n+1)%2) a := by unfold miss; split <;> omega
  have mc := nn w.C
  have md := nn w.D
  have me := nn w.E
  have mf := nn w.F
  simp only [Wheel.frame,line,Frame.p,bit,
    show ((p:ℤ)+1).toNat = p+1 by omega,
    show ((q:ℤ)+1).toNat = q+1 by omega,
    show ((n:ℤ)+1).toNat = n+1 by omega] at par ⊢
  cases eq : w.s <;>
    simp [stallCharge,b,riseCharge,sign,Wheel.eps,eq] at charge par ⊢ <;> omega

private theorem widthI_aux {R : Finset V} {w : Wheel} {d : V → ℕ} {s : ℤ} {t : ℤ} {i : ℤ} {j : ℤ} {m : ℤ} {k : ℤ} {δ : ℤ} (g : Best R d)
    (h : (w.frame R s t).Run) (times : (w.frame R s t).Timing i j m k)
    (f : idle (w.frame R s t).F s) (loss : δ = 0 ∨ δ = 2 ∧ ¬ endpointDE R w i) :
    let x := w.frame R s t
    x.M + (x.B j - x.B x.s) + 2*(x.A i%2) - x.B j%2 - x.p x.s + δ ≤
      2*(retained R w i : ℤ) := by
  have pos : 0 < s := h.pos
  have bj : s < j := times.firstB.lo
  have ji : j < i := by have := times.order; omega
  obtain ⟨p,rfl⟩ := pos_turn pos
  obtain ⟨q,rfl⟩ := pos_turn (show 0 < j by omega)
  obtain ⟨n,rfl⟩ := pos_turn (show 0 < i by omega)
  let x := w.frame R ((p:ℤ)+1) t
  change x.Run at h
  have a : First x.A x.s x.t ((n:ℤ)+1) := times.firstA
  have ai := a.lo
  have ah := a.hi
  have one : x.s < (n:ℤ)+1-1 := by change (p:ℤ)+1 < _; omega
  have ps : 0 < x.s := h.pos
  have ua := a.before _ one (by omega)
  have pa := h.stepA.fresh _ (by omega) (by omega) ua
  have par : x.A ((n:ℤ)+1)%2 = 1 - x.p ((n:ℤ)+1) := by
    rw [a.stop]
    change x.A ((n:ℤ)+1-1)%2 = bit x.ε ((n:ℤ)+1-1) at pa
    unfold Frame.p bit at *
    omega
  have uc := times.runC _ times.ki le_rfl
  have ud := h.runD _ ai ah
  have ue := h.runE _ ai ah
  have bound := adjusted (n := n) (p := p) (q := q) (t := t) (w := w) g
    (by omega) (by omega) (idle_line.mp f) (idle_line.mp a.stop)
    (idle_line.mp times.firstB.stop) (up_line.mp uc) (up_line.mp ud) (up_line.mp ue) loss par
  obtain ⟨d',e',f'⟩ := h.outer (Int.le_of_lt ai) ah
  have pf : x.F x.s % 2 = x.p x.s := h.stepF.prev_parity (by omega) h.lt
    (h.runF _ (by omega) (by omega))
  have av := a.value
  dsimp only [Frame.M] at bound ⊢
  unfold x at *
  omega

/-- The independent-stop bound on the retained C row. -/
theorem widthI {R : Finset V} {w : Wheel} {d : V → ℕ} {s : ℤ} {t : ℤ} {i : ℤ} {j : ℤ} {m : ℤ} {k : ℤ} (g : Best R d)
    (h : (w.frame R s t).Run) (times : (w.frame R s t).Timing i j m k)
    (f : idle (w.frame R s t).F s) :
    let x := w.frame R s t
    x.M + (x.B j - x.B x.s) + 2*(x.A i%2) - x.B j%2 - x.p x.s ≤
      2*(retained R w i : ℤ) :=
  by simpa only [add_zero] using widthI_aux (δ := 0) g h times f (Or.inl rfl)

/-- Missing the D,E endpoint would require one additional retained C site. -/
theorem widthI_loss {R : Finset V} {w : Wheel} {d : V → ℕ} {s : ℤ} {t : ℤ} {i : ℤ} {j : ℤ} {m : ℤ} {k : ℤ} (g : Best R d)
    (h : (w.frame R s t).Run) (times : (w.frame R s t).Timing i j m k)
    (f : idle (w.frame R s t).F s) (absent : ¬ endpointDE R w i) :
    let x := w.frame R s t
    x.M + (x.B j - x.B x.s) + 2*(x.A i%2) - x.B j%2 - x.p x.s + 2 ≤
      2*(retained R w i : ℤ) :=
  widthI_aux g h times f (Or.inr ⟨rfl,absent⟩)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 19. Layer4 -/

/-!
# From the geometric count to the layer estimate at each admissible horizon

The finite set of splitting turns omits the restart. Its cardinality agrees
exactly with the parity count used to choose a horizon. The row measured
in adjusted coordinates also has exactly the cardinality charged in the
independent stopping estimate, by injectivity of the coordinate change.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

open FirstReturn FirstReturn.Chronology Honeycomb.LayerCount

namespace Band

abbrev returnView (a : Band) :=
  a.x.data a.i a.j a.k (reserve a.R) (retained a.R a.w a.i)

theorem restart_parity (a : Band) : a.data.χ = a.returnView.χ := by
  have l := a.l_eq
  have kp := a.kp
  have g := a.gap
  have lo := a.lo
  have hi : a.T ≤ (a.w.frame a.R a.s a.t).t := a.hi
  have p := a.run.stepC.fresh a.l (by omega) (by omega) (a.tim.runC _ (by omega) (by omega))
  change a.x.C a.l % 2 = bit a.x.ε a.l at p
  change a.x.C a.l % 2 = bit a.x.ε (a.k+1)
  rwa [← l]

/-- Exact agreement of the arithmetic count with the finite set of splits. -/
theorem split_count (a : Band) : size a.data.splitTimes = a.returnView.N := by
  have l := a.l_eq
  have i := a.ip
  have g := a.gap
  have early : a.l < a.i.toNat := by omega
  have run (u : ℕ) (lo : a.l ≤ u) (hi : u ≤ a.i.toNat) :
      a.data.C u = a.data.C a.l + u - a.l := by
    change a.x.C u = a.x.C a.l + u - a.l
    have h := advances (J := a.x.C) (l := a.l) (r := u) (by omega)
      (fun q lq hq => a.tim.runC q (by omega) (by omega))
    omega
  have count := count_splits early run
  have chi : a.data.C a.l % 2 = a.returnView.χ := a.restart_parity
  rw [chi] at count
  have arith := splitsAfter_eq a.returnView.χ (a.i - a.k - 2).toNat
  change size (Honeycomb.LayerCount.splits a.data.C a.l a.i.toNat) = splitsAfter a.returnView.χ (a.i - a.k - 2).toNat
  omega

theorem clock_agrees (a : Band) :
    stalls a.data.C a.data.k a.data.T = a.returnView.nC a.T - a.returnView.nC a.k := by
  change (a.T.toNat : ℤ) - a.k.toNat - (a.x.C a.T.toNat - a.x.C a.k.toNat) =
    a.T - a.s - (a.x.C a.T - a.x.C a.s) - (a.k - a.s - (a.x.C a.k - a.x.C a.s))
  rw [Int.toNat_of_nonneg a.tp.le,Int.toNat_of_nonneg a.kp.le]
  omega

theorem retained_size (a : Band) : a.data.v a.data.i = (retained a.R a.w a.i : ℤ) := by
  change ((a.kept a.i.toNat).card : ℤ) = _
  rw [kept,Finset.card_image_of_injective _ a.w.site_injective]
  rfl

private theorem transfer (a : Band)
    (layer : 2 * size a.data.splitTimes + 1 ≤ stalls a.data.C a.data.k a.data.T →
      a.data.v a.data.i ≤ a.data.R a.data.T - a.data.R a.data.k + a.data.B a.data.T / 2 -
        a.data.Bstar / 2 + a.data.χ)
    (enough : a.returnView.Enough a.T) :
    a.returnView.V ≤ a.returnView.R a.T - a.returnView.R a.returnView.k +
      a.returnView.B a.T / 2 - a.returnView.Bstar / 2 + a.returnView.χ := by
  have h := layer (by rw [a.split_count,a.clock_agrees]; exact enough)
  rw [a.restart_parity,a.retained_size] at h
  change (retained a.R a.w a.i : ℤ) ≤ reserve a.R a.T - reserve a.R a.k +
    a.x.B a.T.toNat / 2 - a.x.B a.j / 2 + a.returnView.χ at h
  rw [Int.toNat_of_nonneg a.tp.le] at h
  have star : a.returnView.Bstar = a.x.B a.j := by
    change a.x.B (a.s+(a.j-a.s)) = a.x.B a.j
    rw [show a.s+(a.j-a.s) = a.j by omega]
  rw [star]
  exact h

end Band

/-- Instantiate the C-strip estimate at either of the two possible horizons. -/
theorem layer_actual
    (layer : ∀ a : Band, 2 * size a.data.splitTimes + 1 ≤ stalls a.data.C a.data.k a.data.T →
      a.data.v a.data.i ≤ a.data.R a.data.T - a.data.R a.data.k + a.data.B a.data.T / 2 -
        a.data.Bstar / 2 + a.data.χ)
    {R : Finset V} {w : Wheel} {s t i j m k : ℤ}
    (h : (w.frame R s t).Run) (times : (w.frame R s t).Timing i j m k) :
    let x := w.frame R s t
    let y := x.data i j k (reserve R) (retained R w i)
    ∀ q, y.Horizon q → y.Enough q → y.V ≤ y.R q - y.R y.k + y.B q / 2 - y.Bstar / 2 + y.χ := by
  intro x y q horizon enough
  obtain ⟨last,lo,_,b,c⟩ := horizon
  change q = t ∨ q = t-1 at last
  let a : Band := ⟨w,R,s,t,i,j,m,k,q,h,times,lo,by omega,b,c⟩
  exact a.transfer (layer a) enough

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 20. Growth4 -/

/-!
# Growth of the two retained rows

For B and C separately we inject *discarded* inputs into discarded
outputs. Hence a restricted row can grow no more than the complete row.
For B use the positive X step at even parity and negative Y at odd parity.
For C at odd parity the negative Y step preserves an X violation, and
the negative X step preserves a Y violation when X is within bounds.
The output X coordinate distinguishes these choices. The two rows also
share an injective forward step preserving the retained region.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

open FirstReturn.Chronology Honeycomb.Paths Honeycomb.LayerCount Finset
open scoped Classical

noncomputable section

private theorem positive_turn (a : Band) {u : ℕ} (lo : a.r ≤ u) : 1 ≤ u := by
  have := a.lr
  have := a.l_eq
  have := a.kp
  omega

private theorem parity_bit (a : Band) {j : Dir} {u : ℕ} {p : Site} (hp : p ∈ a.row j u) :
    parity p = 0 ∨ parity p = 1 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hp
  rw [a.w.site_parity]
  omega

/-- The image of any forward row edge is in the corresponding output. -/
theorem out_of_edge (a : Band) {j : Dir} {u : ℕ} {p q : Site} {f : Site → ℤ}
    (height : ∀ y, f (a.w.site y) = ht j y - a.w.eps)
    (hp : p ∈ a.row j u) (edge : Edge p q) (step : f q = f p + 1) :
    q ∈ a.out j u := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := (a.w.site_edge x q).mp edge
  rw [height,height] at step
  exact mem_image.mpr ⟨y,mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,by omega⟩⟩,rfl⟩

/-- A forward edge shared by both directions. -/
private def common (p : Site) : Site :=
  if parity p = 0 then (X p,Y p,Z p+1) else (X p,Y p-1,Z p)

private theorem common_spec (a : Band) (p : Site) (bit : parity p = 0 ∨ parity p = 1) :
    Edge p (common p) ∧ B (common p) = B p + 1 ∧ C (common p) = C p + 1 ∧
    (a.P p → a.P (common p)) := by
  rcases bit with e|e <;> simp [common, Edge, e] <;>
    simp only [B,C,P,parity,X,Y,Z] at * <;> omega

private theorem common_inj {p q : Site} (bp : parity p = 0 ∨ parity p = 1)
    (bq : parity q = 0 ∨ parity q = 1) (e : common p = common q) : p = q := by
  rcases bp with h|h <;> rcases bq with h'|h' <;>
    simp [common,h,h'] at e <;> apply Prod.ext <;>
    simp only [parity,X,Y,Z,Prod.ext_iff] at * <;> omega

theorem overlap (a : Band) :
    ∀ u, a.data.r ≤ u → u < a.data.T →
      size (a.data.UB u ∩ a.data.UC u) ≤ size (a.data.WB u ∩ a.data.WC u) := by
  intro u _ _
  apply Int.ofNat_le.mpr
  refine card_le_card_of_injOn common ?_ ?_
  · intro p hp
    obtain ⟨b,c⟩ := mem_inter.mp hp
    obtain ⟨hb,hp⟩ := mem_filter.mp b
    have hc := (mem_filter.mp c).1
    obtain ⟨edge,ib,ic,ok⟩ := a.common_spec p (a.parity_bit hb)
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨a.out_of_edge a.w.site_B hb edge ib,ok hp⟩,
      mem_filter.mpr ⟨a.out_of_edge a.w.site_C hc edge ic,ok hp⟩⟩
  · intro p hp q hq eq
    exact common_inj (a.parity_bit (mem_filter.mp (mem_inter.mp hp).1).1)
      (a.parity_bit (mem_filter.mp (mem_inter.mp hq).1).1) eq

private def leaveB (p : Site) : Site :=
  if parity p = 0 then (X p+1,Y p,Z p) else (X p,Y p-1,Z p)

private theorem leaveB_spec (a : Band) {p : Site} (bit : parity p = 0 ∨ parity p = 1)
    (y : Y p < a.yD) (bad : ¬a.P p) :
    Edge p (leaveB p) ∧ B (leaveB p) = B p + 1 ∧ ¬ a.P (leaveB p) := by
  rcases bit with e|e <;> simp [leaveB,Edge,e] <;>
    simp only [B,P,parity,X,Y,Z] at * <;> omega

private theorem leaveB_inj {p q : Site} (bp : parity p = 0 ∨ parity p = 1)
    (bq : parity q = 0 ∨ parity q = 1) (e : leaveB p = leaveB q) : p = q := by
  rcases bp with h|h <;> rcases bq with h'|h' <;>
    simp [leaveB,h,h'] at e <;> apply Prod.ext <;>
    simp only [parity,X,Y,Z,Prod.ext_iff] at * <;> omega

private def leaveC (a : Band) (p : Site) : Site :=
  if parity p = 0 then (X p,Y p,Z p+1)
  else if X p ≤ (a.x.A a.i+1)/2 then (X p-1,Y p,Z p)
  else (X p,Y p-1,Z p)

private theorem leaveC_spec (a : Band) {p : Site} (bit : parity p = 0 ∨ parity p = 1)
    (z : a.c a.r + 1 ≤ 2*Z p) (bad : ¬a.P p) :
    Edge p (a.leaveC p) ∧ C (a.leaveC p) = C p + 1 ∧ ¬ a.P (a.leaveC p) := by
  rcases bit with e|e <;> simp [leaveC,Edge,e] <;> (try split_ifs) <;>
    simp only [C,P,parity,X,Y,Z,Prod.mk.injEq] at * <;> omega

private theorem leaveC_inj (a : Band) {p q : Site} (bp : parity p = 0 ∨ parity p = 1)
    (bq : parity q = 0 ∨ parity q = 1) (e : a.leaveC p = a.leaveC q) : p = q := by
  rcases bp with h|h <;> rcases bq with h'|h' <;>
    simp [leaveC,h,h'] at e <;> (try split_ifs at e) <;> apply Prod.ext <;>
    simp only [parity,X,Y,Z,Prod.ext_iff] at * <;> omega

/-- An injection of discarded inputs into discarded outputs suffices for
a bound on the retained change of cardinality. -/
private theorem filtered_growth (a : Band) {j : Dir} {u : ℕ} (f : Site → Site)
    (out : ∀ p ∈ a.row j u, ¬a.P p → f p ∈ a.out j u ∧ ¬a.P (f p))
    (inj : ∀ {p q}, (parity p = 0 ∨ parity p = 1) →
      (parity q = 0 ∨ parity q = 1) → f p = f q → p = q) :
    size ((a.out j u).filter a.P) - size ((a.row j u).filter a.P) ≤
      (gains a.R (u-1) j : ℤ) + excess a.R (u-1) j := by
  have sub : ((a.row j u).filter fun p => ¬a.P p).card ≤
      ((a.out j u).filter fun p => ¬a.P p).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro p hp
      obtain ⟨m,n⟩ := mem_filter.mp hp
      exact mem_filter.mpr (out p m n)
    · intro p hp q hq e
      exact inj (a.parity_bit (mem_filter.mp hp).1) (a.parity_bit (mem_filter.mp hq).1) e
  have r := card_filter_add_card_filter_not (s := a.row j u) a.P
  have w := card_filter_add_card_filter_not (s := a.out j u) a.P
  have full : (a.row j u).card + gains a.R (u-1) j + excess a.R (u-1) j =
      (a.out j u).card := by
    unfold row Band.out
    rw [card_image_of_injective _ a.w.site_injective,card_image_of_injective _ a.w.site_injective]
    exact excess_spec _ _ _
  unfold size
  omega

private theorem B_move (a : Band) (u : ℕ) (pos : 1 ≤ u) :
    a.data.B u = a.data.B (u-1) ∨ a.data.B u = a.data.B (u-1)+1 := by
  have h := H_move a.R (u-1) a.w.B
  rw [Nat.sub_add_cancel pos] at h
  simp only [data, x, Wheel.frame, line, Int.toNat_natCast]
  split at h <;> omega

theorem moveB (a : Band) :
    ∀ u, a.data.r ≤ u → u < a.data.T →
      a.data.B u = a.data.B (u-1) ∨ a.data.B u = a.data.B (u-1)+1 :=
  fun u lo _ => a.B_move u (a.positive_turn lo)

theorem moveC (a : Band) :
    ∀ u, a.data.i ≤ u → u < a.data.T →
      (a.data.C u = a.data.C (u-1) ∧ a.data.net u = 0) ∨
      a.data.C u = a.data.C (u-1)+1 := by
  intro u lo _
  have pos : 1 ≤ u := by
    change a.i.toNat ≤ u at lo
    have := a.ip
    omega
  have h := H_move a.R (u-1) a.w.C
  rw [Nat.sub_add_cancel pos] at h
  split at h
  · right
    simp only [data, x, Wheel.frame, line, Int.toNat_natCast]
    omega
  · rename_i stalled
    have eq := not_nonempty_iff_eq_empty.mp stalled
    left
    constructor
    · simp only [data, x, Wheel.frame, line, Int.toNat_natCast]
      omega
    · simp [Data.net, Data.gC, size, data, row, out, excess, images, eq]

private theorem B_gain (a : Band) (u : ℕ) (pos : 1 ≤ u) :
    (gains a.R (u-1) a.w.B : ℤ) = bSplit a.data.B u := by
  have h := gain_spec a.R (u-1) a.w.B
  rw [Nat.sub_add_cancel pos] at h
  rw [bSplit_eq (a.B_move u pos)]
  simp only [data, x, Wheel.frame, line, Int.toNat_natCast]
  cases e : a.w.s <;> simp [b,Wheel.B,Wheel.eps,e] at h ⊢ <;> omega

private theorem C_gain (a : Band) (u : ℕ) (pos : 1 ≤ u) :
    (gains a.R (u-1) a.w.C : ℤ) ≤ a.data.C u % 2 := by
  have h := gain_spec a.R (u-1) a.w.C
  have mv := H_move a.R (u-1) a.w.C
  rw [Nat.sub_add_cancel pos] at h mv
  simp only [data, x, Wheel.frame, line, Int.toNat_natCast]
  cases e : a.w.s <;> simp [b,Wheel.C,Wheel.eps,e] at h mv ⊢ <;> split at mv <;> omega

theorem growthB (a : Band)
    (yB : ∀ u, a.r ≤ u → u < a.T.toNat → ∀ p ∈ a.row a.w.B u, Y p < a.yD) :
    ∀ u, a.data.r ≤ u → u < a.data.T →
      a.data.gB u ≤ bSplit a.data.B u + a.data.eB u := by
  intro u lo hi
  rw [← a.B_gain u (a.positive_turn lo)]
  refine a.filtered_growth (j := a.w.B) (u := u) leaveB ?_ leaveB_inj
  intro p hp bad
  obtain ⟨edge,step,miss⟩ := a.leaveB_spec (a.parity_bit hp) (yB u lo hi _ hp) bad
  exact ⟨a.out_of_edge a.w.site_B hp edge step,miss⟩

theorem growthC (a : Band)
    (zC : ∀ u, a.r ≤ u → u < a.T.toNat → ∀ p ∈ a.row a.w.C u, a.c a.r + 1 ≤ 2 * Z p) :
    ∀ u, a.data.r ≤ u → u < a.data.T →
      a.data.gC u ≤ a.data.C u % 2 + a.data.eC u ∧ 0 ≤ a.data.eC u := by
  intro u lo hi
  refine ⟨?_, Int.natCast_nonneg _⟩
  refine le_trans ?_ (add_le_add_left (a.C_gain u (a.positive_turn lo)) _)
  refine a.filtered_growth (j := a.w.C) (u := u) a.leaveC ?_ a.leaveC_inj
  intro p hp bad
  obtain ⟨edge,step,miss⟩ := a.leaveC_spec (a.parity_bit hp) (zC u lo hi _ hp) bad
  exact ⟨a.out_of_edge a.w.site_C hp edge step,miss⟩

end
end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

/- Section 21. Restart4 -/

/-!
# The initial charge on the restarted C row

We omit the corner with D. At most one remaining site can be absent from
the slack increment. An exception forces a B advance on the even turn
immediately preceding the start of the strip count.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

open Honeycomb.LayerCount
open FirstReturn.Chronology

/-- The retained sites inject into the row difference appearing in the
slack estimate. For odd adjusted C the preceding step was nonsplitting,
so an exceptional corner requires a B advance on the previous turn too. -/
private theorem initial_row {R : Finset V} (w : Wheel) {n : ℕ}
    (stall : ¬(U R n w.C).Nonempty) (rise : (U R (n+1) w.C).Nonempty) :
    let v := size (((U R (n+1) w.C).filter fun y =>
      ht w.D y ≠ (H R (n+2) w.D : ℤ)).image w.site)
    v ≤ slack R (n+2) - slack R (n+1) + 1 ∧
    (slack R (n+2) - slack R (n+1) < v →
      (U R (n+1) w.B).Nonempty ∧
      (line R w.C (-w.eps) ((n:ℤ)+2) % 2 = 1 → (U R n w.B).Nonempty)) := by
  have sub : ((U R (n+1) w.C).filter fun y => ht w.D y ≠ (H R (n+2) w.D : ℤ)) ⊆
      (U R (n+1) w.C \ U R (n+1) w.D) := by
    intro y hy
    obtain ⟨c,no⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_sdiff.mpr ⟨c,fun d =>
      no (wave_legal R (n+1) Finset.univ w.D (Finset.mem_univ _) y d).2.1⟩
  have card := (Finset.card_image_le (f := w.site)).trans (Finset.card_le_card sub)
  obtain ⟨bd,except⟩ := restart_charge w.cd w.bc.symm (by simp [w.ne])
    (Finset.not_nonempty_iff_eq_empty.mp stall)
  dsimp only [size]
  refine ⟨by omega,fun gap => ?_⟩
  obtain ⟨b,prev⟩ := except (by omega)
  refine ⟨b,fun odd => prev ?_⟩
  have pc := active_parity (wave_legal R (n+1) Finset.univ) w.C rise
  change H R (n+2) w.C % 2 = (n+2)%2 at pc
  unfold line at odd
  rw [show ((n:ℤ)+2).toNat = n+2 by omega] at odd
  cases e : w.s <;> simp [Wheel.C,Wheel.eps,e] at odd pc ⊢ <;> omega

private theorem initial_bound (a : Band) :
    size (a.kept a.l) ≤ slack a.R a.l - slack a.R a.k.toNat + 1 ∧
    (slack a.R a.l - slack a.R a.k.toNat < size (a.kept a.l) →
      up a.x.B a.l ∧ (a.x.C a.l % 2 = 1 → up a.x.B a.k)) := by
  obtain ⟨n,hn⟩ := pos_turn a.kp
  have hl := a.l_eq
  have hn' : a.l = n+2 := by omega
  have rise : up (line a.R a.w.C (-a.w.eps)) a.l :=
    a.tim.runC _ (by omega) (by have := a.gap; omega)
  have st : idle (line a.R a.w.C (-a.w.eps)) a.k := a.tim.lastC
  rw [hn,idle_line] at st
  have lt : (a.l:ℤ) = ((n+1:ℕ):ℤ)+1 := by omega
  rw [lt,up_line] at rise
  obtain ⟨bound,ex⟩ := initial_row a.w st rise
  have num : a.k.toNat = n+1 := by omega
  refine ⟨?_,fun gap => ?_⟩
  · rw [hn',num]
    exact bound
  · rw [hn',num] at gap
    obtain ⟨b,prev⟩ := ex gap
    change up (line a.R a.w.B (-a.w.eps)) a.l ∧
      (line a.R a.w.C (-a.w.eps) a.l % 2 = 1 → up (line a.R a.w.B (-a.w.eps)) a.k)
    refine ⟨?_,fun odd => ?_⟩
    · rw [lt,up_line]
      exact b
    · rw [hn,up_line]
      rw [show (a.l:ℤ) = (n:ℤ)+2 by omega] at odd
      exact prev odd

/-- If slack alone cannot pay for the retained restart row, the last B
height before the strip count is even and strictly above the B stop. -/
private theorem exception_bound (a : Band)
    (gap : slack a.R a.l - slack a.R a.k.toNat < size (a.kept a.l)) :
    a.x.B a.j < a.x.B (↑(a.r-1 : ℕ)) ∧ a.x.B (↑(a.r-1 : ℕ)) % 2 = 0 := by
  obtain ⟨bl,bk⟩ := a.initial_bound.2 gap
  have p := a.pos
  have j := a.sj
  have k := a.jk
  have l := a.l_eq
  have ri := a.ri
  have g := a.gap
  have lo := a.lo
  have hi : a.T ≤ (a.w.frame a.R a.s a.t).t := a.hi
  have cp := a.run.stepC.fresh a.l (by omega) (by omega) (a.tim.runC _ (by omega) (by omega))
  have bp := a.run.stepB.fresh a.l (by omega) (by omega) bl
  change a.x.C a.l % 2 = _ at cp
  change a.x.B a.l % 2 = _ at bp
  have ep : a.x.C a.l % 2 = a.x.B a.l % 2 := cp.trans bp.symm
  unfold up at bl
  rw [show (a.l:ℤ) - 1 = a.k by omega] at bl
  unfold r
  split
  next odd =>
    have b := bk odd
    have ne : a.j ≠ a.k := by
      intro eq
      have off : idle a.x.B a.j := a.tim.firstB.stop
      rw [eq] at off
      unfold idle up at *
      omega
    have mono : a.x.B a.j ≤ a.x.B (a.k-1) :=
      (a.run.stepB.bounds (by omega) (by omega) (by omega)).1
    unfold up at b
    rw [show ((a.l-1:ℕ):ℤ) = a.k by omega]
    omega
  next even =>
    have mono : a.x.B a.j ≤ a.x.B a.k :=
      (a.run.stepB.bounds (by omega) (by omega) (by omega)).1
    rw [Nat.add_sub_cancel]
    omega

theorem restart (a : Band) : a.data.Restart := by
  have p := a.pos
  have j := a.sj
  have k := a.jk
  have l := a.l_eq
  have lr := a.lr
  have ri := a.ri
  have g := a.gap
  have lo := a.lo
  have hi : a.T ≤ (a.w.frame a.R a.s a.t).t := a.hi
  refine ⟨rfl,?_,?_,?_,a.initial_bound.1,a.exception_bound,?_,?_,?_⟩
  · change a.l < a.i.toNat
    omega
  · change a.i.toNat < a.T.toNat
    omega
  · change a.r = a.l ∧ a.x.C a.l % 2 = 1 ∨ a.r = a.l+1 ∧ a.x.C a.l % 2 = 0
    unfold r
    split <;> omega
  · change a.x.B a.j ≤ a.x.B (↑(a.r-1 : ℕ))
    exact (a.run.stepB.bounds (by omega) (by omega) (by omega)).1
  · exact ⟨slack_mono a.R lr,slack_mono a.R (show a.r ≤ a.T.toNat by omega)⟩
  · change a.x.B (↑(a.r-1 : ℕ)) ≤ a.x.B a.T.toNat
    exact (a.run.stepB.bounds (by omega) (by omega) (by omega)).1

end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

/- Section 22. Guards4 -/

/-! First exposures in the strip. The dates assigned to guard sites are
their unique physical exposure times. No defender can contribute twice. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band
open Honeycomb.Paths Honeycomb.LayerCount
open scoped Classical

theorem guard_iff (a : Band) (p : Site) : p ∈ a.G ↔ a.P p ∧ a.exposed p := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨v,_,hi,_,y,hy,_,e⟩ := h.2
  exact Finset.mem_image.mpr ⟨y,guard_mono _ (show v.toNat-1 ≤ a.T.toNat-1 by omega) hy,e⟩

theorem date_eq (a : Band) {p : Site} {v : ℤ} (h : a.w.due a.R p v) : a.date p = v := by
  unfold date
  have ex : ∃ u, a.w.due a.R p u := ⟨v,h⟩
  rw [dif_pos ex]
  exact a.w.due_unique ex.choose_spec h

theorem guard_dates (a : Band) : ∀ p ∈ a.data.G,
    (a.data.r:ℤ) < a.data.due p ∧ a.data.due p ≤ a.data.T := by
  intro p hp
  obtain ⟨v,lo,hi,h⟩ := ((a.guard_iff p).mp hp).2
  change (a.r:ℤ) < a.date p ∧ a.date p ≤ a.T.toNat
  rw [a.date_eq h]
  omega

theorem guard_slice (a : Band) (u : ℕ) (lo : a.r ≤ u) (_hi : u < a.T.toNat) :
    slice a.G a.date ((u:ℤ)+1) ≤
      (((newGuards a.R (u-1)).filter (fun y => a.P (a.w.site y))).card : ℤ) := by
  have up : 1 ≤ u := by have := a.lr; unfold l at *; omega
  have sub : (a.G.filter (fun p => a.date p = (u:ℤ)+1)) ⊆
      ((newGuards a.R (u-1)).filter (fun y => a.P (a.w.site y))).image a.w.site := by
    intro p hp
    obtain ⟨gp,eq⟩ := Finset.mem_filter.mp hp
    obtain ⟨cut,v,_,_,h⟩ := (a.guard_iff p).mp gp
    rw [a.date_eq h] at eq
    subst v
    obtain ⟨_,y,hy,first,rfl⟩ := h
    refine Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_,?_⟩,cut⟩,rfl⟩
    · rwa [show u-1+1 = ((u:ℤ)+1).toNat-1 by omega]
    · exact first _ (by omega)
  exact Int.ofNat_le.mpr ((Finset.card_le_card sub).trans Finset.card_image_le)

private theorem filter_size (w : Wheel) (P : Site → Prop) [DecidablePred P]
    (X Y : Finset V) :
    size ((X.image w.site).filter P ∪ (Y.image w.site).filter P) =
      (((X.filter (fun y => P (w.site y))) ∪ (Y.filter (fun y => P (w.site y)))).card : ℤ) := by
  have eq : (X.image w.site).filter P ∪ (Y.image w.site).filter P =
      ((X.filter (fun y => P (w.site y))) ∪ (Y.filter (fun y => P (w.site y)))).image w.site := by
    ext q
    simp only [Finset.image_union,Finset.mem_union,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro (⟨⟨x,h,rfl⟩,p⟩|⟨⟨y,h,rfl⟩,p⟩)
      · exact Or.inl ⟨x,⟨h,p⟩,rfl⟩
      · exact Or.inr ⟨y,⟨h,p⟩,rfl⟩
    · rintro (⟨x,⟨h,p⟩,rfl⟩|⟨y,⟨h,p⟩,rfl⟩)
      · exact Or.inl ⟨⟨x,h,rfl⟩,p⟩
      · exact Or.inr ⟨⟨y,h,rfl⟩,p⟩
  rw [eq,size,Finset.card_image_of_injective _ w.site_injective]

theorem guard_step (a : Band)
    (onlyBC : ∀ u, a.r ≤ u → u < a.T.toNat → ∀ j p, p ∈ a.out j u →
       a.P p → j = a.w.B ∨ j = a.w.C)
    (u : ℕ) (lo : a.r ≤ u) (hi : u < a.T.toNat) :
    a.data.active (u+1) + slice a.data.G a.data.due ((u:ℤ)+1) + a.data.eB u + a.data.eC u ≤
      a.data.output u + a.data.R (u+1) - a.data.R u := by
  have up : 1 ≤ u := by have := a.lr; unfold l at *; omega
  have hd := a.guard_slice u lo hi
  have hs := slack_pair a.R (u-1) (i := a.w.B) (j := a.w.C) (by simp [a.w.ne])
    (fun y => a.P (a.w.site y)) (by
      intro j jb jc y hy cut
      exact (onlyBC u lo hi j _ (Finset.mem_image.mpr ⟨y,hy,rfl⟩) cut).elim jb jc)
  rw [show u-1+2 = u+1 by omega,show u-1+1 = u by omega] at hs
  simp only [Data.active,Data.output,data,row,out,Nat.add_sub_cancel,filter_size]
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

/- Section 23. Path4 -/

/-!
# The physical C routes for a band

The running maximum determines the rightmost occupied X at each turn.
The same coordinates identify the off-corner row, deadline layer and
reserved guards in the count with the sets used by the path injection.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

open FirstReturn.Chronology Honeycomb.Paths Honeycomb.LayerCount
open scoped Classical
noncomputable section

/-- C grows by one per turn on the entire interval after the last stall. -/
theorem c_eq (a : Band) {v : ℤ} (lo : a.k ≤ v) (hi : v ≤ a.i) : a.x.C v = a.c v := by
  have := advances (J := a.x.C) hi (fun u l h => a.tim.runC u (by omega) h)
  unfold c
  omega

/-- Both D and C rise on this interval, so their difference is the
same even number at every turn. -/
theorem d_eq (a : Band) {v : ℤ} (lo : a.k ≤ v) (hi : v ≤ a.i) : a.x.D v = a.c v + 2*a.yD := by
  have sk := a.sj
  have jk := a.jk
  have ip := a.ip
  have gap := a.gap
  have lt := a.lo
  have ht := a.hi
  have it : a.i ≤ a.x.t := by change a.i ≤ a.t; omega
  have rise := advances (J := a.x.D) hi (fun u l h => a.run.runD u (show a.s < u by omega) (show u ≤ a.t by omega))
  have pc := a.run.stepC.fresh a.i ip it (a.tim.runC _ (by omega) (by omega))
  have pd := a.run.stepD.fresh a.i ip it (a.run.runD _ (show a.s < a.i by omega) it)
  change a.x.C a.i % 2 = bit a.x.ε a.i at pc
  change a.x.D a.i % 2 = bit a.x.ε a.i at pd
  unfold c yD
  omega

theorem row_iff (a : Band) {v : ℤ} (lo : a.k < v) (hi : v ≤ a.i) (q : Site) :
    q ∈ a.row a.w.C v.toNat ↔ a.w.fire a.R q v ∧ C q = a.c v := by
  have kp := a.kp
  have rise : up a.x.C v := a.tim.runC v lo hi
  unfold up at rise
  rw [← a.c_eq lo.le hi]
  have pos : v.toNat-1+1 = v.toNat := by omega
  change line a.R a.w.C (-a.w.eps) v = line a.R a.w.C (-a.w.eps) (v-1)+1 at rise
  unfold line at rise
  rw [show (v-1).toNat = v.toNat-1 by omega] at rise
  simp only [row,Finset.mem_image,U,Finset.mem_filter,pos]
  constructor
  · rintro ⟨p,⟨burn,level⟩,rfl⟩
    refine ⟨⟨p,burn,rfl⟩,?_⟩
    rw [Wheel.site_C]
    simp only [x,Wheel.frame,line]
    omega
  · rintro ⟨⟨p,burn,rfl⟩,level⟩
    rw [Wheel.site_C] at level
    simp only [x,Wheel.frame,line] at level
    exact ⟨p,⟨burn,by omega⟩,rfl⟩

/-- The extremal X used by the route construction is attained by a
real burn and bounds every other site on the row. -/
theorem right_row (a : Band) {v : ℤ} (lo : a.k < v) (hi : v ≤ a.i) :
    (∃ q ∈ a.row a.w.C v.toNat, X q = a.right v) ∧
    ∀ q ∈ a.row a.w.C v.toNat, X q ≤ a.right v := by
  have nonempty : (a.row a.w.C v.toNat).Nonempty := by
    obtain ⟨p,hp,level⟩ := realized a.R v.toNat a.w.C
    refine ⟨a.w.site p,(a.row_iff lo hi _).mpr ⟨⟨p,hp,rfl⟩,?_⟩⟩
    rw [Wheel.site_C,level,← a.c_eq lo.le hi]
    rfl
  rw [right,dif_pos nonempty]
  obtain ⟨q,m,eq⟩ := Finset.exists_mem_eq_sup' nonempty X
  exact ⟨⟨q,m,eq.symm⟩,fun p hp => Finset.le_sup' X hp⟩

theorem kept_iff (a : Band) {v : ℤ} (lo : a.k < v) (hi : v ≤ a.i) (q : Site) :
    q ∈ a.kept v.toNat ↔ q ∈ a.row a.w.C v.toNat ∧ Y q < a.yD := by
  have kp := a.kp
  have key (p : V) (hp : p ∈ U a.R (v.toNat-1) a.w.C) :
      ht a.w.D p ≠ (H a.R v.toNat a.w.D : ℤ) ↔ Y (a.w.site p) < a.yD := by
    obtain ⟨burn,level⟩ := (a.row_iff lo hi (a.w.site p)).mp (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
    have cap := (a.w.localFire a.R a.s a.t).cap (by omega) burn
    have bound : D (a.w.site p) ≤ a.x.D v := cap.2.2.2.2.1
    have id : D (a.w.site p) - C (a.w.site p) = 2*Y (a.w.site p) := by
      simp only [D,A,C,parity]
      omega
    rw [a.d_eq lo.le hi] at bound
    have eq := a.d_eq lo.le hi
    simp only [x,Wheel.frame,line] at eq
    rw [Wheel.site_D] at bound id
    omega
  constructor
  · intro mem
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨m,ne⟩ := Finset.mem_filter.mp hp
    exact ⟨Finset.mem_image.mpr ⟨p,m,rfl⟩,(key p m).mp ne⟩
  · rintro ⟨row,lt⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp row
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,(key p hp).mpr lt⟩,rfl⟩

theorem r_odd (a : Band) : a.c a.r % 2 = 1 := by
  have l := a.l_eq
  have gap := a.gap
  have eq := a.c_eq (v := a.l) (by omega) (by omega)
  unfold r
  split <;> unfold c at * <;> omega

/-- From the first odd C row onwards, the strip cuts off precisely
the D corner. In particular this is valid when r and i coincide. -/
theorem kept_P (a : Band) {v : ℤ} (lo : (a.r:ℤ) ≤ v) (hi : v ≤ a.i) (q : Site) :
    q ∈ a.kept v.toNat ↔ q ∈ a.row a.w.C v.toNat ∧ a.P q := by
  have kp := a.kp
  have l := a.l_eq
  have lr := a.lr
  have lt := a.lo
  have ht := a.hi
  have kv : a.k < v := by omega
  rw [a.kept_iff kv hi]
  refine and_congr_right fun row => ⟨fun low => ⟨low,?_⟩,fun h => h.1⟩
  obtain ⟨burn,level⟩ := (a.row_iff kv hi q).mp row
  have cap := (a.w.localFire a.R a.s a.t).cap (by omega) burn
  have bit := cap.1
  have bound : A q ≤ a.x.A v := cap.2.1
  have mono : a.x.A v ≤ a.x.A a.i :=
    (a.run.stepA.bounds (by omega) hi (show a.i ≤ a.t by omega)).1
  have odd := a.r_odd
  unfold A at bound
  unfold C c at level
  unfold c at odd ⊢
  omega

/-- The C bound on a delayed route may be queried at an arbitrary
turn. Use monotonicity before k, the exact run through i, then speed. -/
theorem path_capC (a : Band) {v : ℤ} {p : Site} (nn : 0 ≤ v) (burn : a.w.fire a.R p v) :
    C p ≤ a.x.C a.i + max ((a.l:ℤ)-1) v - a.i := by
  have gap := a.gap
  have l := a.l_eq
  have localF := a.w.localFire a.R a.s a.t
  by_cases before : v ≤ a.k
  · have bk := localF.grow burn before
    have le : C p ≤ a.x.C a.k := (localF.cap (by omega) bk).2.2.2.1
    rw [a.c_eq (by omega) (by omega)] at le
    unfold c at le
    omega
  have le : C p ≤ a.x.C v := (localF.cap nn burn).2.2.2.1
  by_cases during : v ≤ a.i
  · rw [a.c_eq (by omega) during] at le
    unfold c at le
    omega
  have step : Steps a.x.ε v a.x.C :=
    line_steps _ _ _ _ _ (by change -a.w.eps % 2 = a.w.eps % 2; omega)
  have ip := a.ip
  have := step.bounds (l := a.i) (r := v) (by omega) (by omega) (by omega)
  omega

private theorem path_capA (a : Band) {v : ℤ} {p : Site} (lo : (a.l:ℤ) ≤ v) (hi : v < a.i)
    (burn : a.w.fire a.R p v) : A p ≤ a.x.A a.i + v - a.i + 1 := by
  have l := a.l_eq
  have sj := a.sj
  have jk := a.jk
  have le : A p ≤ a.x.A v := ((a.w.localFire a.R a.s a.t).cap (by omega) burn).2.1
  have pre : a.x.A v = a.x.A a.s + (v-a.s) :=
    a.tim.firstA.prefix (show a.s ≤ v by omega) hi
  have atI : a.x.A a.i = a.x.A a.s + (a.i-a.s)-1 := a.tim.firstA.value
  omega

theorem deadline_i (a : Band) : a.i ≤ a.deadline (a.x.C a.i) := by
  have ip := a.ip
  have lt := a.lo
  have ht := a.hi
  have bound : a.x.C (a.T-1) ≤ a.x.C a.i + (a.T-1-a.i) :=
    (a.run.stepC.bounds (by omega) (show a.i ≤ a.T-1 by omega)
      (show a.T-1 ≤ a.t by omega)).2
  have endC : a.x.C a.T = a.x.C (a.T-1) := a.stopC
  unfold deadline
  omega

/-- Instantiate the delayed paths. The extra nonnegative time condition
prevents treating the origin as burning before time zero. -/
def pathRun (a : Band) : Honeycomb.Paths.Run where
  l := a.l
  r := a.r
  i := a.i
  T := a.T
  Ai := a.x.A a.i
  Ci := a.x.C a.i
  CT := a.x.C a.T
  yD := a.yD
  x := a.right
  burn q v := 0 ≤ v ∧ a.w.fire a.R q v
  due := a.w.due a.R
  restart := by unfold r; split <;> omega
  horizon := ⟨a.lo.le,(a.run.stepC.bounds a.ip.le a.lo.le a.hi).1⟩
  grow := by
    rintro q v u ⟨nn,burn⟩ le
    exact ⟨nn.trans le,(a.w.localFire a.R a.s a.t).grow burn le⟩
  pred := by
    rintro q v after ⟨_,burn⟩ fresh
    have l := a.l_eq
    have kp := a.kp
    have pos : 0 < v := by omega
    have old : ¬a.w.fire a.R q (v-1) := fun h => fresh ⟨by omega,h⟩
    obtain ⟨p,hp,edge⟩ := (a.w.localFire a.R a.s a.t).pred pos burn old
    exact ⟨p,⟨by omega,hp⟩,edge⟩
  threat := by
    intro q v due
    obtain ⟨pos,p,hp,edge⟩ := (a.w.localFire a.R a.s a.t).threat due
    exact ⟨p,⟨by omega,hp⟩,edge⟩
  spread := by
    rintro p q v ⟨nn,burn⟩ edge
    exact ((a.w.localFire a.R a.s a.t).spread nn burn edge).imp_left (fun h => ⟨by omega,h⟩)
  capC := fun h => a.path_capC h.1 h.2
  capA := fun lo hi h => a.path_capA lo hi h.2
  capD := by
    rintro p v lo hi ⟨nn,burn⟩
    have l := a.l_eq
    have bound : D p ≤ a.x.D v := ((a.w.localFire a.R a.s a.t).cap nn burn).2.2.2.2.1
    rw [a.d_eq (by omega) hi] at bound
    exact bound
  row := by
    intro v lo hi
    have l := a.l_eq
    have range : a.k < v := by omega
    obtain ⟨⟨p,mp,eq⟩,largest⟩ := a.right_row range hi
    obtain ⟨burn,level⟩ := (a.row_iff range hi p).mp mp
    refine ⟨⟨p,⟨by omega,burn⟩,level,eq⟩,?_⟩
    exact fun q h top => largest q ((a.row_iff range hi q).mpr ⟨h.2,top⟩)

private theorem path_V (a : Band) (q : Site) : q ∈ a.data.V a.data.i ↔ a.pathRun.V q := by
  have ip := a.ip
  have gap := a.gap
  change q ∈ a.kept a.i.toNat ↔ a.P q ∧ C q = a.x.C a.i ∧
    0 ≤ a.i ∧ a.w.fire a.R q a.i
  rw [a.kept_P a.ri (by omega),a.row_iff (by omega) (by omega)]
  rw [show a.c a.i = a.x.C a.i by unfold c; omega]
  exact ⟨fun h => ⟨h.2,h.1.2,ip.le,h.1.1⟩,fun h => ⟨⟨h.2.2.2,h.2.1⟩,h.1⟩⟩

private theorem path_S (a : Band) (q : Site) : q ∈ a.data.S (a.data.C a.data.i) ↔ a.pathRun.S q := by
  have ip := a.ip
  have reach := a.deadline_i
  change q ∈ a.layerSites (a.x.C a.i.toNat) ↔ a.P q ∧ C q = a.x.C a.i ∧
    0 ≤ a.deadline (a.x.C a.i) ∧ a.w.fire a.R q (a.deadline (a.x.C a.i))
  rw [Int.toNat_of_nonneg ip.le,layerSites,Finset.mem_filter,Finset.mem_image]
  exact ⟨fun h => ⟨h.2.1,h.2.2,ip.le.trans reach,h.1⟩,fun h => ⟨h.2.2.2,h.1,h.2.1⟩⟩

/-- The same guard, burn and deadline sets occur on both sides of the
injection. The child and clear-endpoint tests are the actual predicates
used when choosing useful turns. -/
theorem pathMatch (a : Band) : a.data.Match a.pathRun := by
  have ip := a.ip
  have tp := a.tp
  have ic : a.data.C a.data.i = a.x.C a.i := by
    change a.x.C a.i.toNat = _
    rw [Int.toNat_of_nonneg ip.le]
  refine ⟨rfl,rfl,(Int.toNat_of_nonneg ip.le).symm,(Int.toNat_of_nonneg tp.le).symm,
    ic.symm,?_,?_,?_,a.path_V,a.path_S,?_,?_⟩
  · change a.x.C a.T = a.x.C a.T.toNat
    rw [Int.toNat_of_nonneg tp.le]
  · intro q
    change q ∈ a.G ↔ a.P q ∧ ∃ v, (a.r:ℤ) < v ∧ v ≤ a.T.toNat ∧ a.w.due a.R q v
    rw [Int.toNat_of_nonneg tp.le]
    exact a.guard_iff q
  · intro q
    rw [ic]
    exact Finset.mem_filter
  · intro u hu
    exact ⟨by omega,(Finset.mem_filter.mp hu).2.1⟩
  · intro u hu
    exact (Finset.mem_filter.mp hu).2.2

end
end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

/- Section 24. Run4 -/

/-!
The ordinary C run. Compare full rows and their forward sets first. When
the C,D corner is removed from the input it also has a forward image at
the next corner. A missing retained output therefore makes the upper
bound on the size of the next retained row strict.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band
open FirstReturn.Chronology Honeycomb.Paths Honeycomb.LayerCount

/-- A vertex exposed one level above a rising front is one of its outputs. -/
private theorem from_row {R : Finset V} {n : ℕ} {i : Dir} {y : V} (act : (U R n i).Nonempty)
    (near : y ∈ (burn R (n+1)).biUnion nbrs) (height : ht i y = (H R (n+1) i : ℤ)+1) :
    y ∈ images (U R n) i := by
  obtain ⟨x,hx,edge⟩ := Finset.mem_biUnion.mp near
  have ub := max_le hx i
  have step := ht_step i edge
  have mv := H_move R n i
  rw [if_pos act] at mv
  exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,by omega⟩,
    Finset.mem_filter.mpr ⟨edge,by omega⟩⟩

private theorem next_row {R : Finset V} {n : ℕ} {i : Dir} (act : (U R n i).Nonempty) :
    U R (n+1) i ⊆ images (U R n) i := by
  intro y hy
  obtain ⟨m,height⟩ := Finset.mem_filter.mp hy
  apply from_row act _ height
  rw [burn] at m
  rcases Finset.mem_union.mp m with old | new
  · have := max_le old i
    omega
  · exact (Finset.mem_inter.mp new).1

private theorem corner_image {n : ℕ} (w : Wheel) (R : Finset V) {p : V}
    (hp : p ∈ U R n w.C) (eq : ht w.D p = (H R (n+1) w.D : ℤ))
    (dd : (U R (n+1) w.D).Nonempty) :
    ∃ y ∈ images (U R n) w.C, ht w.D y = (H R (n+2) w.D : ℤ) := by
  have edge (x : Site) (bit : parity x = 0 ∨ parity x = 1) :
      ∃ y, Edge x y ∧ C y = C x + 1 ∧ D y = D x + 1 := by
    rcases bit with h | h
    · refine ⟨(X x,Y x,Z x + 1),Or.inl ⟨h,Or.inr (Or.inr rfl)⟩,?_⟩
      simp only [D,A,C,parity,X,Y,Z]
      omega
    · refine ⟨(X x - 1,Y x,Z x),Or.inr ⟨h,Or.inl rfl⟩,?_⟩
      simp only [D,A,C,parity,X,Y,Z]
      omega
  obtain ⟨y,hy,cy,dy⟩ := edge (w.site p) (by rw [w.site_parity]; omega)
  obtain ⟨q,hq,rfl⟩ := (w.site_edge _ _).mp hy
  rw [w.site_C,w.site_C] at cy
  rw [w.site_D,w.site_D] at dy
  have mv := H_move R (n+1) w.D
  rw [if_pos dd] at mv
  rw [show n+1+1 = n+2 by omega] at mv
  exact ⟨q,Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hq,by omega⟩⟩,by omega⟩

private def loss (a : Band) (n : ℕ) : Prop :=
  ∃ y ∈ images (U a.R n) a.w.C, ht a.w.D y ≠ (H a.R (n+2) a.w.D : ℤ) ∧
    y ∉ U a.R (n+1) a.w.C

/-- Full growth less the deleted corner and any missing output. -/
private theorem retained (a : Band) (n : ℕ)
    (act : (U a.R n a.w.C).Nonempty) (dd : (U a.R (n+1) a.w.D).Nonempty) :
    let budget := a.data.v (n+1) + gains a.R n a.w.C + a.data.eC (n+1)
    a.data.v (n+2) ≤ budget ∧ (a.loss n → a.data.v (n+2) < budget) := by
  let S := U a.R n a.w.C
  let W := images (U a.R n) a.w.C
  let T := U a.R (n+1) a.w.C
  let p := fun x => ht a.w.D x ≠ (H a.R (n+1) a.w.D : ℤ)
  let q := fun x => ht a.w.D x ≠ (H a.R (n+2) a.w.D : ℤ)
  have corner : (S.filter fun x => ¬p x).card ≤ (W.filter fun x => ¬q x).card := by
    by_cases emp : S.filter (fun x => ¬p x) = ∅
    · rw [emp, Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr emp
    obtain ⟨hz,ez⟩ := Finset.mem_filter.mp hz
    obtain ⟨y,hy,ey⟩ := corner_image a.w a.R hz (not_not.mp ez) dd
    have pos : 0 < (W.filter fun x => ¬q x).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy,not_not.mpr ey⟩⟩
    refine le_trans (Finset.card_le_one.mpr ?_) pos
    intro x hx y hy
    obtain ⟨hx,dx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,dy⟩ := Finset.mem_filter.mp hy
    have cx := (wave_legal a.R n Finset.univ a.w.C (Finset.mem_univ _) x hx)
    have cy := (wave_legal a.R n Finset.univ a.w.C (Finset.mem_univ _) y hy)
    exact corner_unique a.w.cd (cx.1.trans cy.1.symm) (cx.2.1.trans cy.2.1.symm)
      ((not_not.mp dx).trans (not_not.mp dy).symm)
  have sub : T.filter q ⊆ W.filter q := Finset.filter_subset_filter q (next_row act)
  have kept (m : ℕ) : a.data.v (m+1) =
      (((U a.R m a.w.C).filter fun y => ht a.w.D y ≠ (H a.R (m+1) a.w.D : ℤ)).card : ℤ) := by
    simp only [Data.v,data,size,Band.kept,Nat.add_sub_cancel,
      Finset.card_image_of_injective _ a.w.site_injective]
  have full : S.card + gains a.R n a.w.C + excess a.R n a.w.C = W.card :=
    excess_spec _ _ _
  have input := Finset.card_filter_add_card_filter_not (s := S) p
  have output := Finset.card_filter_add_card_filter_not (s := W) q
  have keptOut : (W.filter q).card ≤ (S.filter p).card + gains a.R n a.w.C +
      excess a.R n a.w.C := by omega
  dsimp only
  rw [kept n,kept (n+1)]
  change ((T.filter q).card : ℤ) ≤ ((S.filter p).card : ℤ) + gains a.R n a.w.C +
    excess a.R n a.w.C ∧ (a.loss n → ((T.filter q).card : ℤ) <
    ((S.filter p).card : ℤ) + gains a.R n a.w.C + excess a.R n a.w.C)
  constructor
  · have := Finset.card_le_card sub
    omega
  rintro ⟨y,hy,hq,out⟩
  have strict : (T.filter q).card < (W.filter q).card := by
    apply Finset.card_lt_card
    refine ⟨sub,fun bad => out ?_⟩
    exact (Finset.mem_filter.mp (bad (Finset.mem_filter.mpr ⟨hy,hq⟩))).1
  omega

private theorem c_active (a : Band) (n : ℕ) (lo : a.k < (n:ℤ)+1) (hi : (n:ℤ)+1 ≤ a.i) :
    (U a.R n a.w.C).Nonempty := up_line.mp (a.tim.runC _ lo hi)

/-- The rightmost site at an odd split has fixed Z, and parity fixes Y. -/
private theorem right_odd (a : Band) {v : ℤ} (lo : a.k < v) (hi : v ≤ a.i)
    (odd : a.x.C v % 2 = 1) :
    (a.right v,1-a.right v-a.z v,a.z v) ∈ a.row a.w.C v.toNat := by
  obtain ⟨p,hp,xp⟩ := (a.right_row lo hi).1
  obtain ⟨fire,cp⟩ := (a.row_iff lo hi p).mp hp
  have pp := ((a.w.localFire a.R a.s a.t).cap (by have := a.kp; omega) fire).1
  rw [a.c_eq lo.le hi] at odd
  have eq : p = (a.right v,1-a.right v-a.z v,a.z v) := by
    obtain ⟨x,y,z⟩ := p
    simp only [C,parity,X,Y,Z,Band.z,Prod.mk.injEq] at cp pp xp ⊢
    omega
  exact eq ▸ hp

/-- A failed negative Y child at the rightmost X loses an output off
the D corner. Its D height decreases while the maximum is nondecreasing. -/
private theorem child_loss (a : Band) (n : ℕ) (lo : a.k < (n:ℤ)+1) (hi : (n:ℤ)+1 ≤ a.i)
    (odd : a.x.C ((n:ℤ)+1) % 2 = 1) (absent : ¬a.child ((n:ℤ)+1)) : a.loss n := by
  let v := (n:ℤ)+1
  let x := a.right v
  let z := a.z v
  let q : Site := (x,-x-z,z)
  have top := a.right_odd lo hi odd
  rw [show ((n:ℤ)+1).toNat = n+1 by omega] at top
  obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp top
  change p ∈ U a.R n a.w.C at hp
  change a.w.site p = (x,1-x-z,z) at ep
  have e : Edge (a.w.site p) q := by
    rw [ep]
    refine Or.inr ⟨?_,Or.inr (Or.inl ?_)⟩ <;>
      simp only [parity,q,X,Y,Z,Prod.mk.injEq,true_and,and_true] <;> omega
  obtain ⟨y,hy,ey⟩ := (a.w.site_edge p q).mp e
  have moves : C (a.w.site y) = C (a.w.site p) + 1 ∧
      D (a.w.site y) = D (a.w.site p) - 1 := by
    rw [ep,ey]
    simp only [C,D,A,parity,q,X,Y,Z]
    omega
  rw [a.w.site_C,a.w.site_C,a.w.site_D,a.w.site_D] at moves
  refine ⟨y,Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hy,by omega⟩⟩,?_,?_⟩
  · have old := (Finset.mem_filter.mp hp).1
    have bound := max_le (burn_mono a.R (show n+1 ≤ n+2 by omega) old) a.w.D
    omega
  · intro fresh
    apply absent
    change a.w.fire a.R q (v+1)
    refine ⟨y,?_,ey⟩
    rw [show (v+1).toNat = n+2 by unfold v; omega]
    exact (Finset.mem_filter.mp fresh).1

/-- A guard beyond the right endpoint at a later split was a C output
on the preceding step. Larger X puts it strictly below the D maximum. -/
private theorem blocked_loss (a : Band) (n : ℕ) (lo : a.k < (n:ℤ)+1) (hi : (n:ℤ)+2 ≤ a.i)
    (odd : a.x.C ((n:ℤ)+2) % 2 = 1) (blocked : ¬a.clear ((n:ℤ)+2)) : a.loss n := by
  by_contra no
  apply blocked
  intro q zq xq due
  let v := (n:ℤ)+2
  have lv : a.k < v := by unfold v; omega
  have hv : v ≤ a.i := hi
  have top := a.right_odd lv hv odd
  have bd := ((a.w.localFire a.R a.s a.t).cap (by unfold v; omega)
    ((a.row_iff lv hv _).mp top).1).2.2.2.2.1
  have par := (a.w.localFire a.R a.s a.t).guard due
  have hiT : v ≤ a.x.t := by
    have := a.lo
    have := a.hi
    change v ≤ a.t
    omega
  have act := a.tim.runC v lv hv
  have bit := a.run.stepC.fresh v (by unfold v; omega) hiT act
  change a.x.C v % 2 = (v+a.w.eps)%2 at bit
  change parity q = (v+a.w.eps)%2 at par
  change a.x.C v % 2 = 1 at odd
  change Z q = a.z v at zq
  change a.right v < X q at xq
  have topC : C q = a.x.C v := by
    have cv := a.c_eq lv.le hv
    unfold C
    unfold z at zq
    omega
  have below : D q < a.x.D v := by
    change D (a.right v,1-a.right v-a.z v,a.z v) ≤ a.x.D v at bd
    simp only [D,A,parity,X,Y,Z] at bd par xq ⊢
    omega
  obtain ⟨_,y,near,_,rfl⟩ := due
  rw [show (((n:ℤ)+2).toNat-1) = n+1 by omega] at near
  rw [a.w.site_C] at topC
  rw [a.w.site_D] at below
  simp only [x,Wheel.frame,line,show v.toNat = n+2 by unfold v; omega] at topC below
  have rise := H_move a.R (n+1) a.w.C
  rw [show n+1+1 = n+2 by omega,if_pos (a.c_active (n+1) (by omega) (by omega))] at rise
  have row := from_row (a.c_active n lo (by omega)) (Finset.mem_sdiff.mp near).1
    (show ht a.w.C y = (H a.R (n+1) a.w.C : ℤ)+1 by omega)
  apply no
  refine ⟨y,row,by omega,?_⟩
  intro hy
  apply xq.not_ge
  apply (a.right_row lv hv).2
  rw [show v.toNat = n+2 by unfold v; omega]
  exact Finset.mem_image.mpr ⟨y,hy,rfl⟩

private theorem retained_step (a : Band) (n : ℕ) (lo : a.k < (n:ℤ)+1) (hi : (n:ℤ)+2 ≤ a.i) :
    let p := a.x.C ((n:ℤ)+1) % 2
    let bound := a.data.v (n+1) + p + a.data.eC (n+1)
    (p = 0 → a.data.eC (n+1) = 0) ∧ a.data.v (n+2) ≤ bound ∧
      (a.loss n → a.data.v (n+2) < bound) := by
  have act := a.c_active n lo (by omega)
  have ds : a.s < ((n+1:ℕ):ℤ)+1 := by have := a.sj; have := a.jk; omega
  have dt : ((n+1:ℕ):ℤ)+1 ≤ a.t := by have := a.lo; have := a.hi; omega
  have dd := up_line.mp (a.run.runD _ ds dt)
  have pair := a.retained n act dd
  have pp := active_parity (wave_legal a.R n Finset.univ) a.w.C act
  have branch := gains_branch a.R n a.w.C act
  have turn : ((n:ℤ)+1).toNat = n+1 := by omega
  have alt : a.x.C ((n:ℤ)+1) % 2 = 1 ↔ (n+1)%2 = a.w.C.2.toNat := by
    cases he : a.w.s <;> simp [x,Wheel.frame,line,Wheel.C,Wheel.eps,turn,he] at pp ⊢ <;> omega
  have coins : (gains a.R n a.w.C : ℤ) = a.x.C ((n:ℤ)+1) % 2 := by
    simp only [branch, ← alt]
    split <;> omega
  dsimp only at pair ⊢
  rw [coins] at pair
  refine ⟨fun ev => ?_,pair⟩
  have ns : (n+1)%2 ≠ a.w.C.2.toNat := fun eq => by have := alt.mpr eq; omega
  have z := (nonsplit_growth a.R n ns).2
  change (excess a.R n a.w.C : ℤ) = 0
  rw [z,Nat.cast_zero]

private theorem run_rise (a : Band) (u : ℕ) (lo : a.l ≤ u) (hi : u ≤ a.i.toNat) :
    a.data.C u = a.data.C a.data.k + u - a.data.k := by
  have := a.kp
  have := a.l_eq
  have ku : a.k < (u:ℤ) := by omega
  have ui : (u:ℤ) ≤ a.i := by omega
  have rise := advances (J := a.x.C) ku.le
    (fun v kv vu => a.tim.runC v kv (vu.trans ui))
  change a.x.C u = a.x.C (a.k.toNat:ℤ) + u - (a.k.toNat:ℤ)
  rw [Int.toNat_of_nonneg a.kp.le]
  omega

/-- The retained C row grows by at most the ordinary split and the excess.
A blocked split was paid on the preceding even step. If there is no block
and the split is not useful, the endpoint child is missing at the next turn. -/
theorem run4 (a : Band) : a.data.Run := by
  classical
  have l := a.l_eq
  have kp := a.kp
  have ip := a.ip
  constructor
  · exact a.run_rise
  · exact Finset.filter_subset _ _
  · exact Finset.filter_subset _ _
  · intro u lo hi ev
    change a.l ≤ u at lo
    change u < a.i.toNat at hi
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
    apply (a.retained_step n (by omega) (by omega)).1
    simpa only [data,Nat.cast_succ] using ev
  · intro u lo hi
    change a.l ≤ u at lo
    change u < a.i.toNat at hi
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
    have bd := (a.retained_step n (by omega) (by omega)).2.1
    change a.data.v (n+2) ≤ a.data.v (n+1) + a.x.C (↑(n+1:ℕ)) % 2 + a.data.eC (n+1)
    rw [Nat.cast_add,Nat.cast_one]
    exact bd
  · intro u isBlocked
    obtain ⟨uTimes,bad⟩ := Finset.mem_filter.mp isBlocked
    obtain ⟨range,odd⟩ := Finset.mem_filter.mp uTimes
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp range
    let n := u - 2
    have eq : u = n+2 := by unfold n; omega
    rw [eq] at odd bad ⊢
    change a.x.C (↑(n+2:ℕ)) % 2 = 1 at odd
    rw [Nat.cast_add,Nat.cast_ofNat] at odd bad
    have nl : a.k < (n:ℤ)+1 := by omega
    have nh : (n:ℤ)+2 ≤ a.i := by omega
    have miss := a.blocked_loss n nl nh odd bad
    have rise := a.tim.runC ((n:ℤ)+2) (by omega) nh
    change a.x.C ((n:ℤ)+2) = a.x.C ((n:ℤ)+2-1)+1 at rise
    rw [show (n:ℤ)+2-1 = (n:ℤ)+1 by omega] at rise
    have ev : a.x.C ((n:ℤ)+1) % 2 = 0 := by omega
    obtain ⟨even,_,loss⟩ := a.retained_step n nl nh
    have bd := loss miss
    rw [even ev,ev,add_zero,add_zero] at bd
    exact bd
  · intro u splitTime notUseful notBlocked
    obtain ⟨range,odd⟩ := Finset.mem_filter.mp splitTime
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp range
    change a.l+1 ≤ u at lo
    change u < a.i.toNat at hi
    have clear : a.clear u := by
      by_contra bad
      exact notBlocked (Finset.mem_filter.mpr ⟨splitTime,bad⟩)
    have absent : ¬a.child u := fun child =>
      notUseful (Finset.mem_filter.mpr ⟨splitTime,child,clear⟩)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
    change a.x.C (↑(n+1:ℕ)) % 2 = 1 at odd
    rw [Nat.cast_add,Nat.cast_one] at odd
    rw [Nat.cast_succ] at absent
    have nl : a.k < (n:ℤ)+1 := by omega
    have nh : (n:ℤ)+2 ≤ a.i := by omega
    have miss := a.child_loss n nl (by omega) odd absent
    have bd := (a.retained_step n nl nh).2.2 miss
    change a.data.v (n+2) ≤ a.data.v (n+1) + a.data.eC (n+1)
    omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

/- Section 25. Kept4 -/

/-! Between the first odd turn and i, cutting the C front by the strip
removes precisely the possible common maximum with D. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band
open Honeycomb.Paths
open scoped Classical

theorem odd_c_r (a : Band) : a.c a.r % 2 = 1 := a.r_odd

theorem kept_uc (a : Band) (u : ℕ) (lo : a.r ≤ u) (hi : (u:ℤ) ≤ a.i) :
    a.kept u = a.data.UC u := by
  ext p
  change p ∈ a.kept u ↔ p ∈ (a.row a.w.C u).filter a.P
  rw [Finset.mem_filter]
  simpa only [Int.toNat_natCast] using a.kept_P (v := u) (by omega) hi p

end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

/- Section 26. Sides4 -/

/-!
# The two sides of the restricted strip

An output inside the strip can come only from B or C. The first odd
C height after the restart is also the first height at which the whole
retained row can be counted by the strip.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

open FirstReturn.Chronology Honeycomb.Paths Honeycomb.LayerCount
open scoped Classical
noncomputable section

private theorem side_limits (a : Band) : a.s < a.k ∧ a.k < (a.r:ℤ) ∧ (a.r:ℤ) ≤ a.i ∧
    a.i < a.T ∧ a.T ≤ a.t ∧ 0 < a.s := by
  have := a.sj
  have := a.jk
  have := a.l_eq
  have := a.lr
  exact ⟨by omega, by omega, a.ri, a.lo, a.hi, a.pos⟩

private theorem side_local (a : Band) :
    LocalFire a.x.A a.x.B a.x.C a.x.D a.x.E a.x.F (a.w.fire a.R) (a.w.due a.R) a.x.ε :=
  a.w.localFire a.R a.s a.t

private theorem side_coords (p : Site) : B p = A p + C p + parity p ∧
    D p = C p + 2*Y p ∧ B p = A p + 2*Z p := by
  unfold B D A C parity
  omega

private theorem side_row (a : Band) {j : Dir} {u : ℕ} {p : Site} (pos : 0 < u)
    (h : p ∈ a.row j u) :
    ∃ y, a.w.site y = p ∧ a.w.fire a.R p u ∧ ht j y = (H a.R u j : ℤ) ∧
      (U a.R (u-1) j).Nonempty := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
  have hit := wave_legal a.R (u-1) Finset.univ j (Finset.mem_univ _) y hy
  have fire := (Finset.mem_filter.mp hy).1
  rw [Nat.sub_add_cancel pos] at hit fire
  exact ⟨y,rfl,⟨y,by simpa using fire,rfl⟩,hit.2.1,y,hy⟩

private theorem side_out (a : Band) {j : Dir} {u : ℕ} {p : Site} (pos : 0 < u)
    (h : p ∈ a.out j u) :
    ∃ y, a.w.site y = p ∧ ht j y = (H a.R u j : ℤ)+1 ∧ (U a.R (u-1) j).Nonempty ∧
      B p ≤ a.x.B u + 1 ∧ C p ≤ a.x.C u + 1 ∧ (parity p = 0 ∨ parity p = 1) := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨z,hz,edge⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨step,eq⟩ := Finset.mem_filter.mp edge
  have hit := wave_legal a.R (u-1) Finset.univ j (Finset.mem_univ _) z hz
  rw [Nat.sub_add_cancel pos] at hit
  refine ⟨y,rfl,eq.trans (congrArg (· + 1) hit.2.1),⟨z,hz⟩,?_⟩
  have hb := ht_step a.w.B step
  have hc := ht_step a.w.C step
  have mb := hit.2.2.2 a.w.B (Finset.mem_univ _)
  have mc := hit.2.2.2 a.w.C (Finset.mem_univ _)
  simp only [Wheel.site_B,Wheel.site_C,Wheel.site_parity,x,Wheel.frame,line,Int.toNat_natCast]
  omega

private theorem side_up (a : Band) {j : Dir} {u : ℕ} (pos : 0 < u)
    (active : (U a.R (u-1) j).Nonempty) (off : ℤ) :
    up (line a.R j off) u := by
  rw [show (u:ℤ) = ((u-1:ℕ):ℤ)+1 by omega]
  exact up_line.mpr active

private theorem side_parity (a : Band) (p : Site) {u : ℤ} (hi : a.w.fire a.R p u) (hu : 0 ≤ u) :
    parity p = 0 ∨ parity p = 1 := (a.side_local.cap hu hi).1

/-- The k stall gives an extra unit in D−C after the restart. -/
private theorem side_gap (a : Band) : 1 - a.x.B a.s ≤ 2*a.yD := by
  have h := a.side_limits
  have step : Steps a.x.ε a.t a.x.C := a.run.stepC
  have stall : idle a.x.C a.k := a.tim.lastC
  have upper := step.bounds (l := a.s) (r := a.k-1) (by omega) (by omega) (by omega)
  have rise : a.x.D a.k = a.x.D a.s + (a.k-a.s) :=
    advances (by omega) (fun q lo hi => a.run.runD q lo (show q ≤ a.t by omega))
  have site : a.x.C a.s ≤ a.x.B a.s + a.x.D a.s := by
    obtain ⟨u,v,hu,hv,_,_,eq⟩ := a.run.site
    change u ≤ a.x.B a.s at hu
    change v ≤ a.x.D a.s at hv
    change a.x.C a.s = u + v - a.x.C a.s % 2 at eq
    omega
  have c := a.c_eq (v := a.k) (by omega) (by omega)
  have d := a.d_eq (v := a.k) (by omega) (by omega)
  unfold idle at stall
  omega

theorem yB (a : Band) (u : ℕ) (lo : a.r ≤ u) (hi : u < a.T.toNat) (p : Site)
    (hp : p ∈ a.row a.w.B u) : Y p < a.yD := by
  have h := a.side_limits
  obtain ⟨y,rfl,fire,eq,act⟩ := a.side_row (by omega) hp
  have head : B (a.w.site y) = a.x.B u := by
    simp only [Wheel.site_B,x,Wheel.frame,line,Int.toNat_natCast,eq]
    omega
  have rise : up a.x.B u := a.side_up (by omega) act _
  have parity := a.side_parity _ fire (by omega)
  have step : Steps a.x.ε a.t a.x.B := a.run.stepB
  have mono := step.bounds (l := a.s) (r := (u:ℤ)-1) (by omega) (by omega) (by omega)
  have gap := a.side_gap
  unfold up at rise
  unfold B at head
  omega

theorem zC (a : Band) (u : ℕ) (lo : a.r ≤ u) (hi : u < a.T.toNat) (p : Site)
    (hp : p ∈ a.row a.w.C u) : a.c a.r + 1 ≤ 2 * Z p := by
  have h := a.side_limits
  obtain ⟨y,rfl,fire,eq,_⟩ := a.side_row (by omega) hp
  have head : C (a.w.site y) = a.x.C u := by
    simp only [Wheel.site_C,x,Wheel.frame,line,Int.toNat_natCast,eq]
    omega
  have par := a.side_parity _ fire (by omega)
  have step : Steps a.x.ε a.t a.x.C := a.run.stepC
  have mono := step.bounds (l := a.r) (r := u) (by omega) (by omega) (by omega)
  have start := a.c_eq (v := a.r) (by omega) a.ri
  have odd := a.odd_c_r
  unfold C at head
  omega

/-- At the first odd height the Z restriction requires every retained B
site to attain the C maximum. -/
theorem strip_start (a : Band) : a.data.active a.data.r = a.data.v a.data.r := by
  have h := a.side_limits
  have sub : a.data.UB a.r ⊆ a.data.UC a.r := by
    intro p hp
    obtain ⟨b,cut⟩ := Finset.mem_filter.mp hp
    change p ∈ a.row a.w.B a.r at b
    change a.P p at cut
    obtain ⟨y,rfl,fire,_,_⟩ := a.side_row (by omega) b
    have entry := a.side_local.cap (by omega) fire
    have cap := entry.2.2.2.1
    have par := entry.1
    have z := cut.2.2
    have row := a.row_iff (v := a.r) (by omega) a.ri (a.w.site y)
    rw [Int.toNat_natCast] at row
    rw [a.c_eq (by omega) a.ri] at cap
    have eq : C (a.w.site y) = a.c a.r := by unfold C at cap ⊢; omega
    exact Finset.mem_filter.mpr ⟨row.mpr ⟨fire,eq⟩,cut⟩
  change size (a.data.UB a.r ∪ a.data.UC a.r) = size (a.kept a.r)
  rw [Finset.union_eq_right.mpr sub, a.kept_uc a.r le_rfl a.ri]

private theorem side_D (a : Band) {u : ℕ} (lo : a.r ≤ u) (hi : u < a.T.toNat)
    {p : Site} (cut : a.P p) (cap : C p ≤ a.x.C u + 1) : D p < a.x.D u + 1 := by
  have h := a.side_limits
  have step : Steps a.x.ε a.t a.x.C := a.run.stepC
  have mono := step.bounds (l := a.r) (r := u) (by omega) (by omega) (by omega)
  have rise : a.x.D u = a.x.D a.r + ((u:ℤ)-a.r) :=
    advances (by omega) (fun q l r => a.run.runD q (show a.s < q by omega) (show q ≤ a.t by omega))
  have head := a.d_eq (v := a.r) (by omega) a.ri
  have start := a.c_eq (v := a.r) (by omega) a.ri
  have id := (side_coords p).2.1
  have side := cut.1
  omega

/-- A site attaining D at r lies on the far side of the cut.
It controls E and F throughout the rest of the strip. -/
private theorem side_EF (a : Band) {u : ℕ} (lo : a.r ≤ u) (hi : u < a.T.toNat)
    {p : Site} (cut : a.P p) (par : parity p = 0 ∨ parity p = 1) :
    E p < a.x.E u + 1 ∧ F p < a.x.F u + 1 := by
  have h := a.side_limits
  obtain ⟨y,hy,eq⟩ := realized a.R a.r a.w.D
  have head : D (a.w.site y) = a.x.D a.r := by
    simp only [Wheel.site_D,x,Wheel.frame,line,Int.toNat_natCast,eq]
  have fire : a.w.fire a.R (a.w.site y) a.r := ⟨y,by simpa using hy,rfl⟩
  have caps := a.side_local.cap (by omega) fire
  have par' := caps.1
  have cap := caps.2.2.2.1
  have e := caps.2.2.2.2.2.1
  have f := caps.2.2.2.2.2.2
  have id := (side_coords (a.w.site y)).2.1
  have stepE : Steps a.x.ε a.t a.x.E := a.run.stepE
  have stepF : Steps a.x.ε a.t a.x.F := a.run.stepF
  have me := stepE.bounds (l := a.r) (r := u) (by omega) (by omega) (by omega)
  have mf := stepF.bounds (l := a.r) (r := u) (by omega) (by omega) (by omega)
  rw [a.d_eq (by omega) a.ri] at head
  rw [a.c_eq (by omega) a.ri] at cap
  have side := cut.1
  have z := cut.2.2
  constructor
  · unfold E B at e ⊢
    omega
  · unfold F C at f ⊢
    unfold C at cap
    omega

/-- When A and C rise together at the odd turn r, either B stays
at its old bound or it rises to an odd value below the even sum. -/
private theorem side_B_bound (a : Band) (lt : (a.r:ℤ) < a.i) :
    a.x.B a.r ≤ a.x.A a.r + a.c a.r - 1 := by
  have h := a.side_limits
  obtain ⟨_,⟨p,fire,top⟩,_⟩ :=
    a.w.maxima a.R a.s a.t (↑a.r-1) (by omega) (show (↑a.r-1:ℤ) ≤ a.t by omega)
  change B p = a.x.B (↑a.r-1) at top
  have caps := a.side_local.cap (by omega) fire
  have id := (side_coords p).1
  have prev : a.x.B (↑a.r-1) ≤ a.x.A (↑a.r-1) + a.x.C (↑a.r-1) + 1 := by
    have par := caps.1
    have ca := caps.2.1
    have cc := caps.2.2.2.1
    omega
  have aa : up a.x.A a.r := a.tim.firstA.before _ (show a.s < (a.r:ℤ) by omega) lt
  have cc : up a.x.C a.r := a.tim.runC _ (by omega) a.ri
  have stepA : Steps a.x.ε a.t a.x.A := a.run.stepA
  have stepB : Steps a.x.ε a.t a.x.B := a.run.stepB
  have stepC : Steps a.x.ε a.t a.x.C := a.run.stepC
  have pa := stepA.fresh _ (by omega) (by omega) aa
  have pc := stepC.fresh _ (by omega) (by omega) cc
  have odd := a.odd_c_r
  have eq := a.c_eq (v := a.r) (by omega) a.ri
  unfold up at aa cc
  rcases stepB.move a.r (by omega) (by omega) with still|act
  · unfold idle at still
    omega
  have pb := stepB.fresh _ (by omega) (by omega) act
  unfold up at act
  omega

private theorem side_A (a : Band) {u : ℕ} (lo : a.r ≤ u) (hi : u < a.T.toNat)
    {p : Site} (cut : a.P p) (par : parity p = 0 ∨ parity p = 1)
    (cap : B p ≤ a.x.B u + 1) (act : up a.x.A u) : A p < a.x.A u + 1 := by
  have h := a.side_limits
  by_cases early : (u:ℤ) < a.i
  · have start := a.side_B_bound (by omega)
    have stepB : Steps a.x.ε a.t a.x.B := a.run.stepB
    have mono := stepB.bounds (l := a.r) (r := u) (by omega) (by omega) (by omega)
    have rise : a.x.A u = a.x.A a.r + ((u:ℤ)-a.r) :=
      advances (by omega) (fun q l r => a.tim.firstA.before q
        (show a.s < q by omega) (by omega))
    have id := (side_coords p).2.2
    have z := cut.2.2
    omega
  have stall : idle a.x.A a.i := a.tim.firstA.stop
  have stepA : Steps a.x.ε a.t a.x.A := a.run.stepA
  have mono := stepA.bounds (l := a.i-1) (r := (u:ℤ)-1) (by omega) (by omega) (by omega)
  have xcut := cut.2.1
  unfold up at act
  unfold idle at stall
  unfold A
  omega

/-- All forward outputs in the restricted strip originate from B or C. -/
theorem onlyBC (a : Band) (u : ℕ) (lo : a.r ≤ u) (hi : u < a.T.toNat) (j : Dir)
    (p : Site) (hp : p ∈ a.out j u) (cut : a.P p) : j = a.w.B ∨ j = a.w.C := by
  have h := a.side_limits
  obtain ⟨y,rfl,head,active,mb,mc,par⟩ := a.side_out (by omega) hp
  have hj : j ∈ ({a.w.A,a.w.B,a.w.C,a.w.D,a.w.E,a.w.F} : Finset Dir) :=
    a.w.univ ▸ Finset.mem_univ j
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  · have act : up a.x.A u := a.side_up (by omega) active _
    have no := a.side_A lo hi cut par mb act
    simp only [Wheel.site_A,x,Wheel.frame,line,Int.toNat_natCast] at no
    omega
  · exact Or.inl rfl
  · exact Or.inr rfl
  · have no := a.side_D lo hi cut mc
    simp only [Wheel.site_D,x,Wheel.frame,line,Int.toNat_natCast] at no
    omega
  · have no := (a.side_EF lo hi cut par).1
    simp only [Wheel.site_E,x,Wheel.frame,line,Int.toNat_natCast] at no
    omega
  · have no := (a.side_EF lo hi cut par).2
    simp only [Wheel.site_F,x,Wheel.frame,line,Int.toNat_natCast] at no
    omega

end
end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

/- Section 27. LayerStart -/

/-!
# The ordinary C row is in the layer with the common deadline

The terminal C stall leaves time for each ordinary row to be counted at
its own height. One level beyond the final maximum the layer is empty.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

open Honeycomb.LayerCount Honeycomb.Paths FirstReturn.Chronology
open scoped Classical

theorem deadline_ge (a : Band) (u : ℕ) (lo : a.data.i ≤ u) (hi : u < a.data.T) :
    (u : ℤ) ≤ a.deadline (a.x.C u) := by
  change a.i.toNat ≤ u at lo
  change u < a.T.toNat at hi
  have t := a.hi
  have grow : a.x.C (a.T-1) ≤ a.x.C u + (a.T-1-u) :=
    (a.run.stepC.bounds (by omega) (by omega) (show a.T-1 ≤ a.t by omega)).2
  have off : a.x.C a.T = a.x.C (a.T-1) := a.stopC
  unfold deadline
  omega

/-- The C level rises by exactly one on every output, which is
either a retained burn on the next row or a guard first exposed there. -/
theorem wc_step (a : Band) (u : ℕ) (hu : 1 ≤ u) {p : Site} (mem : p ∈ a.data.WC u) :
    a.P p ∧ C p = a.x.C u + 1 ∧ (p ∈ a.data.UC (u+1) ∨ a.w.due a.R p ((u:ℤ)+1)) := by
  obtain ⟨m,cut⟩ := Finset.mem_filter.mp mem
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp m
  refine ⟨cut,?_,?_⟩
  · obtain ⟨x,hx,forward⟩ := Finset.mem_biUnion.mp hy
    have height := (wave_legal a.R (u-1) Finset.univ _ (Finset.mem_univ _) x hx).2.1
    rw [Nat.sub_add_cancel hu] at height
    have := (Finset.mem_filter.mp forward).2
    rw [Wheel.site_C]
    simp only [Band.x,Wheel.frame,line,Int.toNat_natCast]
    omega
  · rcases output_cases hy with guard | fire
    · right
      obtain ⟨g,old⟩ := Finset.mem_sdiff.mp guard
      rw [Nat.sub_add_cancel hu] at g
      rw [Wheel.due_site,show ((u:ℤ)+1).toNat-1 = u by omega]
      exact ⟨by omega,g,fun n lt h => old (guard_mono _ (show n ≤ u-1 by omega) h)⟩
    · left
      rw [Nat.sub_add_cancel hu] at fire
      change a.w.site y ∈ (a.row a.w.C (u+1)).filter a.P
      rw [row,Nat.add_sub_cancel]
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y,fire,rfl⟩,cut⟩

theorem stopS (a : Band) : a.data.S (a.data.C a.data.T + 1) = ∅ := by
  change a.layerSites (a.x.C a.T.toNat + 1) = ∅
  have t := a.tp
  rw [show (a.T.toNat:ℤ) = a.T by omega]
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨fire,_,lev⟩ := Finset.mem_filter.mp hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp fire
  rw [show a.deadline (a.x.C a.T + 1) = a.T by unfold deadline; omega] at hx
  have := max_le hx a.w.C
  rw [Wheel.site_C] at lev
  simp only [Band.x,Wheel.frame,line] at lev
  omega

theorem contained (a : Band) (u : ℕ) (lo : a.data.i ≤ u) (hi : u < a.data.T) :
    a.data.UC u ⊆ a.data.S (a.data.C u) := by
  have dl := a.deadline_ge u lo hi
  have pos : 1 ≤ u := by have := a.ip; change a.i.toNat ≤ u at lo; omega
  intro p hp
  obtain ⟨fire,cut⟩ := Finset.mem_filter.mp hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp fire
  have burn := (Finset.mem_filter.mp hx).1
  have height := (wave_legal a.R (u-1) Finset.univ _ (Finset.mem_univ _) x hx).2.1
  rw [Nat.sub_add_cancel pos] at height burn
  change a.w.site x ∈ a.layerSites (a.x.C u)
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,?_,rfl⟩,cut,?_⟩
  · exact burn_mono a.R (show u ≤ (a.deadline (a.x.C u)).toNat by omega) burn
  · rw [Wheel.site_C,height]
    simp [Band.x,Wheel.frame,line,sub_eq_add_neg]

theorem initialS (a : Band) : a.data.V a.data.i ⊆ a.data.S (a.data.C a.data.i) := by
  have ri := a.ri
  have lo := a.lo
  have ip := a.ip
  change a.kept a.i.toNat ⊆ _
  rw [a.kept_uc _ (by omega) (by omega)]
  exact a.contained _ le_rfl (show a.i.toNat < a.T.toNat by omega)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

/- Section 28. Early4 -/

/-!
# The C outputs before the first stall of A

On the uninterrupted C run, each retained output either belongs to the
next retained row or has a unique exposure at its own ordinary height.
Those exposures are regular guards, disjoint from the reserved path guards.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

open Honeycomb.LayerCount Honeycomb.Paths
open scoped Classical

theorem early (a : Band) (u : ℕ) (lo : a.data.r ≤ u) (hi : u < a.data.i) :
    a.data.v u + a.data.gC u ≤ a.data.v (u+1) + a.data.layer (a.data.C u + 1) := by
  change a.r ≤ u at lo
  change u < a.i.toNat at hi
  have l := a.l_eq
  have kp := a.kp
  have lr := a.lr
  have it := a.lo
  have level := a.c_eq (v := (u:ℤ)) (by omega) (by omega)
  let guards := a.data.regular.filter (fun p => a.data.level p = a.data.C u + 1)
  have sub : a.data.WC u ⊆ a.data.UC (u+1) ∪ guards := by
    intro p hp
    obtain ⟨cut,eq,fire|due⟩ := a.wc_step u (by omega) hp
    · exact Finset.mem_union_left _ fire
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨?_,eq⟩
    have mem : p ∈ a.G := (a.guard_iff p).mpr ⟨cut,(u:ℤ)+1,by omega,by omega,due⟩
    have atHeight : C p = a.c ((u:ℤ)+1) := by unfold c at level ⊢; omega
    have used : a.earlyDue p := ⟨(u:ℤ)+1,by omega,by omega,due,atHeight⟩
    exact Finset.mem_sdiff.mpr ⟨mem,fun h => (Finset.mem_filter.mp h).2.2 used⟩
  have card := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  change size (a.kept u) + (size (a.data.WC u) - size (a.data.UC u)) ≤
    size (a.kept (u+1)) + size guards
  rw [a.kept_uc u lo (by omega),a.kept_uc (u+1) (by omega) (by omega)]
  unfold size
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

/- Section 29. Late4 -/

/-!
# Ordinary and delayed advances after the C run

Use all burns on a level by its deadline. Their forward neighbors that
stay in P either burn by the next deadline or cost guards on the next
level. Every such guard is above C(i), so none is reserved for paths.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band
open Honeycomb.Paths Honeycomb.LayerCount FirstReturn.Chronology Finset
open scoped Classical
noncomputable section

private def nextLevel (a : Band) (h : ℤ) :=
  a.data.S (h+1) ∪ (a.data.regular.filter fun p => a.data.level p = h+1)

private theorem next_count (a : Band) (h : ℤ) :
    size (a.nextLevel h) ≤ size (a.data.S (h+1)) + a.data.layer (h+1) := by
  unfold nextLevel Data.layer Honeycomb.LayerCount.slice size
  rw [← Int.natCast_add]
  exact Int.ofNat_le.mpr (card_union_le _ _)

private theorem after_i (a : Band) {p : Site} {v : ℤ} (high : a.x.C a.i < C p)
    (due : a.w.due a.R p v) : a.i < v := by
  have rules := a.w.localFire a.R a.s a.t
  obtain ⟨pos,q,hq,edge⟩ := rules.threat due
  have lim : C q ≤ a.x.C (v-1) := (rules.cap (by omega) hq).2.2.2.1
  have ed := (edge_bounds edge).1
  by_contra! early
  have step := a.run.stepC.bounds (l := v-1) (r := a.i-1) (by omega) (by omega)
    (show a.i-1 ≤ a.t by have := a.lo; have := a.hi; omega)
  change a.x.C (v-1) ≤ a.x.C (a.i-1) ∧ _ at step
  have rise : up a.x.C a.i := a.tim.runC _ (by have := a.gap; omega) le_rfl
  unfold up at rise
  omega

/-- A common rule for a current row output and a delayed layer output. -/
private theorem push (a : Band) {h : ℤ} (high : a.x.C a.i ≤ h) (low : h ≤ a.x.C a.T)
    {p q : Site} (pos : 0 ≤ a.deadline h) (atLevel : a.w.fire a.R p (a.deadline h))
    (edge : Edge p q) (cut : a.P q) (height : C q = h+1) : q ∈ a.nextLevel h := by
  have rules := a.w.localFire a.R a.s a.t
  rcases rules.spread pos atLevel edge with burn | ⟨v,byThen,due⟩
  · apply mem_union_left
    have step : a.deadline h + 1 = a.deadline (h+1) := by unfold deadline; omega
    rw [step] at burn
    exact mem_filter.mpr ⟨mem_image.mpr burn,cut,height⟩
  · have late := a.after_i (by omega) due
    have ri := a.ri
    have time : v ≤ a.T := by unfold deadline at byThen; omega
    have guard := (a.guard_iff q).mpr ⟨cut,v,by omega,time,due⟩
    have free : q ∉ a.data.extra := by
      intro extra
      have hh : C q ≤ a.x.C a.i := (mem_filter.mp extra).2.1
      omega
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨guard,free⟩,height⟩)

private theorem late_bounds (a : Band) {u : ℕ} (lo : a.data.i ≤ u) (hi : u < a.data.T) :
    1 ≤ u ∧ a.x.C a.i ≤ a.x.C u ∧ a.x.C u ≤ a.x.C a.T := by
  change a.i.toNat ≤ u at lo
  change u < a.T.toNat at hi
  have ip := a.ip
  have ht := a.hi
  exact ⟨by omega,
    (a.run.stepC.bounds (l := a.i) (r := u) (by omega) (by omega) (show (u:ℤ) ≤ a.t by omega)).1,
    (a.run.stepC.bounds (l := u) (r := a.T) (by omega) (by omega) ht).1⟩

/-- An output in P is counted even if the generating row site was
outside P. The final C stall guarantees a deadline at least u. -/
theorem ordinary (a : Band) (u : ℕ) (lo : a.data.i ≤ u) (hi : u < a.data.T) :
    size (a.data.WC u) ≤ size (a.data.S (a.data.C u+1)) + a.data.layer (a.data.C u+1) := by
  obtain ⟨pos,high,low⟩ := a.late_bounds lo hi
  have clock := a.deadline_ge u lo hi
  refine le_trans (b := size (a.nextLevel (a.x.C u))) ?_ (a.next_count _)
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨out,cut⟩ := mem_filter.mp hq
  obtain ⟨y,hy,rfl⟩ := mem_image.mp out
  obtain ⟨z,hz,yz⟩ := mem_biUnion.mp hy
  obtain ⟨edge,height⟩ := mem_filter.mp yz
  have h := (wave_legal a.R (u-1) univ _ (mem_univ _) z hz).2.1
  have burn := (mem_filter.mp hz).1
  rw [Nat.sub_add_cancel pos] at burn h
  have fire : a.w.fire a.R (a.w.site z) u := (a.w.fire_site _ _ _).mpr (by simpa using burn)
  have fire' := (a.w.localFire a.R a.s a.t).grow fire clock
  refine a.push high low (by omega) fire' ((a.w.site_edge _ _).mpr ⟨y,edge,rfl⟩) cut ?_
  rw [a.w.site_C,height,h]
  simp only [x,Wheel.frame,line,Int.toNat_natCast]
  omega

/-- The forward step keeps X fixed. It is +Z from parity zero and
−Y from parity one. -/
private def advanceC (p : Site) : Site :=
  (X p, Y p - parity p, Z p + 1 - parity p)

private theorem advanceC_inj : Function.Injective advanceC := by
  intro p q eq
  apply Prod.ext <;> simp only [advanceC,Prod.ext_iff,parity,X,Y,Z] at * <;> omega

private theorem level_mem (a : Band) {p : Site} {h : ℤ} (hp : p ∈ a.data.S h) :
    a.w.fire a.R p (a.deadline h) ∧ a.P p ∧ C p = h ∧ (parity p = 0 ∨ parity p = 1) := by
  obtain ⟨m,cut,height⟩ := mem_filter.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp m
  exact ⟨⟨y,hy,rfl⟩,cut,height,by rw [a.w.site_parity]; omega⟩

/-- All deadline sites give distinct outputs. At an odd level the
negative X step from the leftmost site gives one additional output. -/
theorem expanded (a : Band) (u : ℕ) (lo : a.data.i ≤ u) (hi : u < a.data.T)
    (nonempty : (a.data.S (a.data.C u)).Nonempty) :
    size (a.data.S (a.data.C u)) + a.data.C u % 2 ≤
      size (a.data.S (a.data.C u+1)) + a.data.layer (a.data.C u+1) := by
  let h := a.x.C u
  let S := a.data.S h
  have clock := a.deadline_ge u lo hi
  obtain ⟨_,high,low⟩ := a.late_bounds lo hi
  have sub : S.image advanceC ⊆ a.nextLevel h := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨burn,cut,height,bit⟩ := a.level_mem hp
    refine a.push high low (by omega) burn ?_ ?_ ?_
    · rcases bit with e | e <;> simp [advanceC,Edge,e]
    · unfold P at *
      simp only [advanceC,X,Y,Z] at *
      omega
    · simp only [advanceC,C,parity,X,Y,Z] at *
      omega
  refine le_trans (b := size (a.nextLevel h)) ?_ (a.next_count _)
  change (S.card : ℤ) + h % 2 ≤ ((a.nextLevel h).card : ℤ)
  have card := card_image_of_injective S advanceC_inj
  by_cases even : h % 2 = 0
  · have := card_le_card sub
    omega
  obtain ⟨p,hp,minX⟩ := exists_min_image S X nonempty
  obtain ⟨burn,cut,height,bit⟩ := a.level_mem hp
  have odd : parity p = 1 := by unfold C at height; omega
  let q : Site := (X p - 1,Y p,Z p)
  have extra : q ∈ a.nextLevel h := by
    refine a.push high low (by omega) burn (.inr ⟨odd,.inl rfl⟩) ?_ ?_
    · simp only [q,P,X,Y,Z] at cut ⊢
      omega
    · simp only [q,C,parity,X,Y,Z] at odd height ⊢
      omega
  have fresh : q ∉ S.image advanceC := by
    intro m
    obtain ⟨z,hz,eq⟩ := mem_image.mp m
    have le := minX z hz
    have eqx : X z = X p - 1 := congrArg X eq
    omega
  have more := card_le_card (insert_subset extra sub)
  rw [card_insert_of_notMem fresh] at more
  omega

end
end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Band

/- Section 30. Mixed4 -/

/-!
Exclusion of a mixed triple of advances with cyclic gaps 1, 2 and 3.
The last joint run starts just after the last stall of C, E or F.
The projection bounds use independent stops, including the common EF
corner whenever both E and F are stopped at the current turn.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
namespace Mixed

private def fixed (w : Wheel) (h : Dir → ℕ) : ℤ :=
  stallCharge h w.A + stallCharge h w.B + stallCharge h w.D

private def pair (w : Wheel) (h : Dir → ℕ) (p : ℕ) : ℤ :=
  riseCharge h p w.E w.F w.D + riseCharge h p w.F w.E w.A + 2

private theorem mismatch (h : Dir → ℕ) (t : ℕ) (i : Dir) :
    0 ≤ miss h (t%2) i ∧
    (h i % 2 : ℕ) ≤ ((t % 2 : ℕ) : ℤ) + miss h (t%2) i ∧
    (t % 2 : ℕ) ≤ ((h i % 2 : ℕ) : ℤ) + miss h (t%2) i := by
  unfold miss
  split <;> omega

private theorem calcC (w : Wheel) (h v : Dir → ℕ) (t : ℕ)
    (bd : 6 + (fixed w h + pair w h (t%2) + stallCharge v w.C) ≤ 2 * (t : ℤ)) :
    h w.B + v w.C + h w.E + h w.F + 1 ≤ 2*t := by
  have ma := mismatch h t w.A
  have md := mismatch h t w.D
  have me := (mismatch h t w.E).1
  have mf := (mismatch h t w.F).1
  cases hs : w.s <;>
    simp [fixed, pair, stallCharge, riseCharge, sign, Wheel.A, Wheel.B,
      Wheel.C, Wheel.D, Wheel.E, Wheel.F, hs] at * <;> omega

private theorem calcE (w : Wheel) (h v : Dir → ℕ) (t : ℕ)
    (bd : 6 + (fixed w h + stallCharge v w.E +
       (riseCharge h (t%2) w.C w.B w.D + riseCharge h (t%2) w.F w.E w.A)) ≤ 2 * (t : ℤ))
    (four : 6 + (fixed w h + stallCharge v w.E) ≤ 2 * (t : ℤ)) :
    2*h w.C + 2*h w.F + v w.E ≤ 2*t + h w.E + 1 ∧
    h w.A + h w.B + h w.D + v w.E + 4 ≤ 2*t := by
  have ma := mismatch h t w.A
  have mb := mismatch h t w.B
  have md := mismatch h t w.D
  have me := (mismatch h t w.E).1
  cases hs : w.s <;>
    simp [fixed, stallCharge, riseCharge, sign, Wheel.A, Wheel.B,
      Wheel.C, Wheel.D, Wheel.E, Wheel.F, hs] at * <;> omega

private theorem calcF (w : Wheel) (h v : Dir → ℕ) (t : ℕ)
    (bd : 6 + (fixed w h + pair w h (t%2) + riseCharge h (t%2) w.C w.B w.D) ≤ 2 * (t : ℤ))
    (four : 6 + (fixed w h + stallCharge v w.F) ≤ 2 * (t : ℤ)) :
    h w.A + h w.B + 2*h w.C + h w.E + h w.F + v w.F + 1 ≤ 4*t := by
  have ma := (mismatch h t w.A).1
  have mb := (mismatch h t w.B).1
  have md := (mismatch h t w.D).1
  have me := (mismatch h t w.E).1
  have mf := (mismatch h t w.F).1
  cases hs : w.s <;>
    simp [fixed, pair, stallCharge, riseCharge, sign, Wheel.A, Wheel.B,
      Wheel.C, Wheel.D, Wheel.E, Wheel.F, hs] at * <;> omega

private structure Pattern (C : Finset V) (u : ℕ) (w : Wheel) : Prop where
  a : ¬(U C u w.A).Nonempty
  b : ¬(U C u w.B).Nonempty
  c : (U C u w.C).Nonempty
  d : ¬(U C u w.D).Nonempty
  e : (U C u w.E).Nonempty
  f : (U C u w.F).Nonempty

private theorem Pattern.three {C : Finset V} {u : ℕ} {w : Wheel} (q : Pattern C u w) (τ : Dir → ℕ)
    (a : τ w.A = u) (b : τ w.B = u) (d : τ w.D = u) :
    Packet C τ u {w.A,w.B,w.D} (fixed w (H C (u+1))) := by
  have pa := w.oneA C τ a.le
  have pb := w.oneB C τ b.le
  have pd := w.oneD C τ d.le
  rw [a, charge, if_neg q.a] at pa
  rw [b, charge, if_neg q.b] at pb
  rw [d, charge, if_neg q.d] at pd
  have pab := pa.join pb (by simp [w.ne])
  simpa [fixed] using pab.join pd (by simp [w.ne])

private theorem Pattern.five {C : Finset V} {u : ℕ} {w : Wheel} (q : Pattern C u w) (τ : Dir → ℕ)
    (a : τ w.A = u) (b : τ w.B = u) (d : τ w.D = u) (e : τ w.E = u) (f : τ w.F = u) :
    Packet C τ u {w.A,w.B,w.D,w.E,w.F}
      (fixed w (H C (u+1)) + pair w (H C (u+1)) ((u+1)%2)) := by
  have p := q.three τ a b d
  have ef := w.pairEF C τ (n := u) le_rfl e f q.e q.f
  simp only [charge, if_pos q.e, if_pos q.f] at ef
  have joined := p.join ef (by simp [w.ne])
  rw [show ({w.A,w.B,w.D} : Finset Dir) ∪ {w.E,w.F} = {w.A,w.B,w.D,w.E,w.F} by
    ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto] at joined
  exact joined

/-- The C stop can be omitted if all three moving directions have risen
since the first turn. In that case its height at time zero contributes zero. -/
private theorem Pattern.stopC {C : Finset V} {d : V → ℕ} {u : ℕ} {w : Wheel} (q : Pattern C u w) (g : Best C d) {m : ℕ}
    (le : m ≤ u) (hc : m = 0 ∨ ¬(U C (m-1) w.C).Nonempty) :
    H C (u+1) w.B + H C m w.C + H C (u+1) w.E + H C (u+1) w.F + 1 ≤ 2*(u+1) := by
  apply calcC w (H C (u+1)) (H C m) (u+1)
  let τ := fun i => if i = w.C then m-1 else u
  have lim (i : Dir) : τ i ≤ u := by unfold τ; split <;> omega
  have p := q.five τ (by simp [τ,w.ne]) (by simp [τ,w.ne])
    (by simp [τ,w.ne]) (by simp [τ,w.ne]) (by simp [τ,w.ne])
  by_cases z : m = 0
  · have bd := p.budget_three g.toClock g.budget (fun i _ => lim i) (Or.inl (by simp [w.ne]))
    simpa [z,stallCharge,H_zero] using bd
  · have pc := w.oneC C τ (lim w.C)
    rw [show τ w.C = m-1 by simp [τ], charge, if_neg (hc.resolve_left z),
      Nat.sub_add_cancel (by omega : 1 ≤ m)] at pc
    have all := p.join pc (by simp [w.ne])
    exact all.budget_three g.toClock g.budget (fun i _ => lim i) (Or.inl (by simp [w.ne]))

/-- Stop E at its last stall. Use the other five current charges, and
separately the three stationary ones. -/
private theorem Pattern.stopE {C : Finset V} {d : V → ℕ} {u : ℕ} {w : Wheel} (q : Pattern C u w) (g : Best C d) {m : ℕ}
    (pos : 0 < m) (le : m ≤ u) (he : ¬(U C (m-1) w.E).Nonempty) :
    2*H C (u+1) w.C + 2*H C (u+1) w.F + H C m w.E ≤ 2*(u+1) + H C (u+1) w.E + 1 ∧
    H C (u+1) w.A + H C (u+1) w.B + H C (u+1) w.D + H C m w.E + 4 ≤ 2*(u+1) := by
  let τ := fun i => if i = w.E then m-1 else u
  have lim (i : Dir) : τ i ≤ u := by unfold τ; split <;> omega
  have p := q.three τ (by simp [τ,w.ne]) (by simp [τ,w.ne]) (by simp [τ,w.ne])
  have pe := w.oneE C τ (lim w.E)
  rw [show τ w.E = m-1 by simp [τ], charge, if_neg he, Nat.sub_add_cancel pos] at pe
  have four := p.join pe (by simp [w.ne])
  have pc := w.oneC C τ (lim w.C)
  have pf := w.oneF C τ (lim w.F)
  rw [show τ w.C = u by simp [τ,w.ne], charge, if_pos q.c] at pc
  rw [show τ w.F = u by simp [τ,w.ne], charge, if_pos q.f] at pf
  have cf := pc.join pf (by simp [w.ne])
  have all := four.join cf (by simp [w.ne])
  apply calcE w (H C (u+1)) (H C m) (u+1)
  · exact all.budget_three g.toClock g.budget (fun i _ => lim i) (Or.inl (by simp [w.ne]))
  · exact four.budget_three g.toClock g.budget (fun i _ => lim i) (Or.inl (by simp [w.ne]))

/-- Add the six current charges with the EF corner to the four stalls
at their separate times. -/
private theorem Pattern.stopF {C : Finset V} {d : V → ℕ} {u : ℕ} {w : Wheel} (q : Pattern C u w) (g : Best C d) {m : ℕ}
    (pos : 0 < m) (le : m ≤ u) (hf : ¬(U C (m-1) w.F).Nonempty) :
    H C (u+1) w.A + H C (u+1) w.B + 2*H C (u+1) w.C + H C (u+1) w.E +
      H C (u+1) w.F + H C m w.F + 1 ≤ 4*(u+1) := by
  apply calcF w (H C (u+1)) (H C m) (u+1)
  · have p := q.five (fun _ => u) rfl rfl rfl rfl rfl
    have pc := w.oneC C (fun _ => u) (n := u) le_rfl
    rw [charge, if_pos q.c] at pc
    have all := p.join pc (by simp [w.ne])
    exact all.budget_three g.toClock g.budget (fun _ _ => le_rfl) (Or.inl (by simp [w.ne]))
  · let τ := fun i => if i = w.F then m-1 else u
    have lim (i : Dir) : τ i ≤ u := by unfold τ; split <;> omega
    have p := q.three τ (by simp [τ,w.ne]) (by simp [τ,w.ne]) (by simp [τ,w.ne])
    have pf := w.oneF C τ (lim w.F)
    rw [show τ w.F = m-1 by simp [τ], charge, if_neg hf, Nat.sub_add_cancel pos] at pf
    have four := p.join pf (by simp [w.ne])
    exact four.budget_three g.toClock g.budget (fun i _ => lim i) (Or.inl (by simp [w.ne]))

end Mixed

/-- Last stall of any of three currently advancing directions, or zero.
The times indexing U are one less than the corresponding turns. -/
theorem latestRun (C : Finset V) (i j k : Dir) (u : ℕ)
    (hi : (U C u i).Nonempty) (hj : (U C u j).Nonempty) (hk : (U C u k).Nonempty) :
    ∃ m, m ≤ u ∧ (m = 0 ∨ ¬(U C (m-1) i).Nonempty ∨ ¬(U C (m-1) j).Nonempty ∨
      ¬(U C (m-1) k).Nonempty) ∧ ∀ v, m ≤ v → v ≤ u →
        (U C v i).Nonempty ∧ (U C v j).Nonempty ∧ (U C v k).Nonempty := by
  induction u with
  | zero =>
    refine ⟨0,le_rfl,Or.inl rfl,?_⟩
    intro v _ hv
    rw [show v = 0 by omega]
    exact ⟨hi,hj,hk⟩
  | succ u ih =>
    by_cases prev : (U C u i).Nonempty ∧ (U C u j).Nonempty ∧ (U C u k).Nonempty
    · obtain ⟨m,le,last,run⟩ := ih prev.1 prev.2.1 prev.2.2
      refine ⟨m,by omega,last,?_⟩
      intro v mv vu
      rcases Nat.eq_or_lt_of_le vu with rfl | lt
      · exact ⟨hi,hj,hk⟩
      · exact run v mv (by omega)
    · refine ⟨u+1,le_rfl,Or.inr ?_,?_⟩
      · simp only [Nat.add_sub_cancel]
        tauto
      · intro v mv vu
        rw [show v = u+1 by omega]
        exact ⟨hi,hj,hk⟩

theorem H_run {C : Finset V} {i : Dir} {m u : ℕ} (le : m ≤ u)
    (run : ∀ v, m ≤ v → v ≤ u → (U C v i).Nonempty) :
    H C (u+1) i + m = H C m i + (u+1) := by
  induction u, le using Nat.le_induction with
  | base => rw [H_move, if_pos (run m le_rfl le_rfl)]; omega
  | succ u le ih =>
    have h := ih (fun v mv vu => run v mv (by omega))
    rw [H_move, if_pos (run (u+1) (by omega) le_rfl)]
    omega

theorem H_time (C : Finset V) (u : ℕ) (i : Dir) : H C u i ≤ u := by
  induction u with
  | zero => exact (H_zero C i).le
  | succ u ih => exact (H_le C u i).trans (Nat.succ_le_succ ih)

theorem H_mono {C : Finset V} {m u : ℕ} (le : m ≤ u) (i : Dir) :
    H C m i ≤ H C u i :=
  Finset.sup_mono (burn_mono C le)

theorem H_adj (C : Finset V) (m : ℕ) {i j k : Dir}
    (ij : Adj i j) (ik : Adj i k) (jk : j ≠ k) :
    H C m i ≤ H C m j + H C m k + (if i.2 then 0 else 1) := by
  apply Finset.sup_le
  intro x hx
  have ej := max_le hx j
  have ek := max_le hx k
  have eq := face_identity ij ik jk x
  unfold sign at eq
  cases hs : i.2 <;> simp [hs] at eq ⊢ <;> omega

open Mixed in
/-- A mixed triple cannot occur through the first return. The induction
only needs opposite width inequalities for strictly earlier turns. -/
theorem no_mixed {C : Finset V} {d : V → ℕ} {n u : ℕ}
    (h : FirstLow C n) (g : Best C d) (hu : u ≤ n)
    (prior : ∀ m, m ≤ u → ∀ i : Fin 3, m ≤ H C m (i,true) + H C m (i,false))
    (w : Wheel)
    (sa : ¬(U C u w.A).Nonempty) (sb : ¬(U C u w.B).Nonempty) (sc : (U C u w.C).Nonempty)
    (sd : ¬(U C u w.D).Nonempty) (se : (U C u w.E).Nonempty) (sf : (U C u w.F).Nonempty) :
    False := by
  have q : Pattern C u w := ⟨sa,sb,sc,sd,se,sf⟩
  obtain ⟨m,le,last,run⟩ := latestRun C w.C w.E w.F u sc se sf
  have rc := H_run le (fun v mv vu => (run v mv vu).1)
  have re := H_run le (fun v mv vu => (run v mv vu).2.1)
  have rf := H_run le (fun v mv vu => (run v mv vu).2.2)
  have mb := H_mono (C := C) (show m ≤ u+1 by omega) w.B
  by_cases z : m = 0
  · have bd := q.stopC g le (Or.inl z)
    omega
  have pos : 0 < m := by omega
  have old := h.before m pos (le.trans hu)
  rw [w.total] at old
  have width : m ≤ H C m w.C + H C m w.F := by
    have hm := prior m le w.k
    cases e : w.s <;> simp [Wheel.C, Wheel.F, e] <;> omega
  rcases last.resolve_left z with c|e|f
  · have bd := q.stopC g le (Or.inr c)
    have a := H_adj C m w.ab w.fa.symm (by simp [w.ne])
    have d := H_adj C m w.cd.symm w.de (by simp [w.ne])
    cases s : w.s <;> simp [Wheel.A, Wheel.D, s] at a d old <;> omega
  · obtain ⟨bd, four⟩ := q.stopE g pos le e
    have ma := H_mono (C := C) (show m ≤ u+1 by omega) w.A
    have md := H_mono (C := C) (show m ≤ u+1 by omega) w.D
    omega
  · have bd := q.stopF g pos le f
    have curr : 4*(u+1) ≤ totalH C (u+1) := by
      rcases Nat.eq_or_lt_of_le hu with rfl | lt
      · exact h.equal.ge
      · exact (h.before _ (by omega) (by omega)).le
    rw [w.total] at curr
    have md := H_time C (u+1) w.D
    omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 31. Order4 -/

/-!
Direction patterns through the first return. Only the earlier total heights
are assumed large. Earlier turns with three advances are allowed.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

theorem FirstLow.speed {C : Finset V} {d : V → ℕ} {n : ℕ} {u : ℕ} (h : FirstLow C n) (g : Best C d) (hu : u ≤ n) :
    3 ≤ (Finset.univ.filter fun i => (U C u i).Nonempty).card := by
  have step := totalH_step C u
  obtain rfl | pos := Nat.eq_zero_or_pos u
  · have := first_five g
    simp [totalH,H_zero] at step
    unfold totalH at this
    omega
  have before := h.before u pos hu
  by_contra! slow
  have bd := totalH_budget g u (by omega)
  rcases (show totalH C (u+1) - totalH C u = 0 ∨
     totalH C (u+1) - totalH C u = 1 ∨
     totalH C (u+1) - totalH C u = 2 by omega) with e|e|e <;>
    rw [e] at bd <;> omega

private theorem through {C : Finset V} {n : ℕ} {u : ℕ} (h : FirstLow C n) (hu : u ≤ n) : 4*(u+1) ≤ totalH C (u+1) := by
  rcases hu.eq_or_lt with rfl | earlier
  · exact h.equal.ge
  · exact (h.before (u+1) (by omega) earlier).le

private theorem miss_nn (f : Dir → ℕ) (p : ℕ) (i : Dir) : 0 ≤ miss f p i := by
  unfold miss
  split <;> omega

/-- The two stalled, opposite signs cancel after charging their mismatches. -/
private theorem opposite_rounding (f : Dir → ℕ) (p : ℕ) (w : Wheel) :
    (f w.A : ℤ) + f w.D ≤ stallCharge f w.A + stallCharge f w.D +
      2 * miss f (p%2) w.A + 2 * miss f (p%2) w.D := by
  cases hs : w.s <;> simp [stallCharge,sign,hs,miss] <;>
    split_ifs <;> omega

/-- Both adjacent pairs give corner savings when the opposite pair stalls. -/
private theorem four_width {C : Finset V} {d : V → ℕ} {n : ℕ} {u : ℕ} (h : FirstLow C n) (g : Best C d) (hu : u ≤ n)
    (w : Wheel) (sa : ¬(U C u w.A).Nonempty) (sd : ¬(U C u w.D).Nonempty)
    (ub : (U C u w.B).Nonempty) (uc : (U C u w.C).Nonempty)
    (ue : (U C u w.E).Nonempty) (uf : (U C u w.F).Nonempty) :
    u+1 ≤ H C (u+1) w.A + H C (u+1) w.D := by
  have step := totalH_step C u
  simp [w.count,sa,sd,ub,uc,ue,uf] at step
  have high : 4*(u+1) < totalH C (u+1) := by
    obtain rfl | pos := Nat.eq_zero_or_pos u
    · exact first_five g
    · have := h.before u pos hu
      omega
  rw [w.total] at high
  let t : Dir → ℕ := fun _ => u
  have ad := (w.oneA C t (n := u) le_rfl).join (w.oneD C t le_rfl) (by simp [w.ne])
  have bc := w.pairBC C t (n := u) (t := u) le_rfl rfl rfl ub uc
  have ef := w.pairEF C t (n := u) (t := u) le_rfl rfl rfl ue uf
  have active := bc.join ef (by simp [w.ne])
  have all := ad.join active (by simp [w.ne])
  have bd := all.budget_three g.toClock g.budget (fun _ _ => le_rfl)
    (Or.inl (by simp [w.ne]))
  have round := opposite_rounding (H C (u+1)) (u+1) w
  have mb := miss_nn (H C (u+1)) ((u+1)%2) w.B
  have mc := miss_nn (H C (u+1)) ((u+1)%2) w.C
  have me := miss_nn (H C (u+1)) ((u+1)%2) w.E
  have mf := miss_nn (H C (u+1)) ((u+1)%2) w.F
  cases hs : w.s <;> simp [t,charge,sa,sd,ub,uc,ue,uf,riseCharge,hs] at bd <;>
    omega

/-- Three alternating advances violate a weighted sum of two projections.
Use all directions once and the three stalled directions three more times. -/
private theorem no_alternating {C : Finset V} {d : V → ℕ} {n : ℕ} {u : ℕ} (h : FirstLow C n) (g : Best C d) (hu : u ≤ n)
    (w : Wheel) (ua : (U C u w.A).Nonempty) (uc : (U C u w.C).Nonempty)
    (ue : (U C u w.E).Nonempty) (sb : ¬(U C u w.B).Nonempty)
    (sd : ¬(U C u w.D).Nonempty) (sf : ¬(U C u w.F).Nonempty) : False := by
  have high := through h hu
  rw [w.total] at high
  let t : Dir → ℕ := fun _ => u
  have bd := (w.oneB C t (n := u) le_rfl).join (w.oneD C t le_rfl) (by simp [w.ne])
  have ac := (w.oneA C t (n := u) le_rfl).join (w.oneC C t le_rfl) (by simp [w.ne])
  have stalled := bd.join (w.oneF C t le_rfl) (by simp [w.ne])
  have active := ac.join (w.oneE C t le_rfl) (by simp [w.ne])
  have all := stalled.join active (by simp [w.ne])
  have onlyStalls := stalled.budget_three g.toClock g.budget (fun _ _ => le_rfl)
    (Or.inr ⟨!w.s,by
      intro i
      have := w.ij
      have := w.ik
      have := w.jk
      have cases : i = w.i ∨ i = w.j ∨ i = w.k := by omega
      rcases cases with rfl | rfl | rfl <;> simp [Wheel.B,Wheel.D,Wheel.F]⟩)
  have both := all.budget_three g.toClock g.budget (fun _ _ => le_rfl)
    (Or.inl (by simp [w.ne]))
  have mb := miss_nn (H C (u+1)) ((u+1)%2) w.B
  have md := miss_nn (H C (u+1)) ((u+1)%2) w.D
  have mf := miss_nn (H C (u+1)) ((u+1)%2) w.F
  cases hs : w.s <;>
    simp [t,charge,ua,uc,ue,sb,sd,sf,stallCharge,riseCharge,sign,hs]
      at onlyStalls both <;> omega

/-- A pair of opposite stalls forces the other four advances. Indeed if B
also stalled, the other three would form the forbidden mixed triple. -/
private theorem forceB {C : Finset V} {d : V → ℕ} {n : ℕ} {u : ℕ} (h : FirstLow C n) (g : Best C d) (hu : u ≤ n)
    (prior : ∀ m, m ≤ u → ∀ i : Fin 3, m ≤ H C m (i,true) + H C m (i,false))
    (w : Wheel) (sa : ¬(U C u w.A).Nonempty) (sd : ¬(U C u w.D).Nonempty) :
    (U C u w.B).Nonempty := by
  by_contra sb
  have speed := h.speed g hu
  rw [w.count, if_neg sa, if_neg sb, if_neg sd] at speed
  split_ifs at speed with uc ue uf
  · exact no_mixed h g hu prior w sa sb uc sd ue uf
  all_goals omega

private theorem both_stall {C : Finset V} {d : V → ℕ} {n : ℕ} {u : ℕ} (h : FirstLow C n) (g : Best C d) (hu : u ≤ n)
    (prior : ∀ m, m ≤ u → ∀ i : Fin 3, m ≤ H C m (i,true) + H C m (i,false))
    (i : Fin 3) (sa : ¬(U C u (i,true)).Nonempty) (sd : ¬(U C u (i,false)).Nonempty) :
    (Finset.univ.filter fun j => (U C u j).Nonempty).card = 4 ∧
    u+1 ≤ H C (u+1) (i,true) + H C (u+1) (i,false) := by
  obtain ⟨j,k,ij,ik,jk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    suffices ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k from this i
    decide
  let w : Wheel := ⟨i,j,k,true,ij,ik,jk⟩
  have ub : (U C u w.B).Nonempty := forceB h g hu prior w sa sd
  have uc : (U C u w.C).Nonempty :=
    forceB h g hu prior ⟨i,k,j,false,ik,ij,jk.symm⟩ sd sa
  have ue : (U C u w.E).Nonempty :=
    forceB h g hu prior ⟨i,j,k,false,ij,ik,jk⟩ sd sa
  have uf : (U C u w.F).Nonempty :=
    forceB h g hu prior ⟨i,k,j,true,ik,ij,jk.symm⟩ sa sd
  refine ⟨?_,four_width h g hu w sa sd ub uc ue uf⟩
  have a : ¬(U C u w.A).Nonempty := sa
  have d : ¬(U C u w.D).Nonempty := sd
  rw [w.count, if_neg a, if_pos ub, if_pos uc, if_neg d, if_pos ue, if_pos uf]

/-- The width induction uses the previous widths in the mixed case only.
At a simultaneous stall the two corner savings suffice to bound the width. -/
theorem FirstLow.width {C : Finset V} {d : V → ℕ} {n : ℕ} {u : ℕ} (h : FirstLow C n) (g : Best C d) (hu : u ≤ n+1) (i : Fin 3) :
    u ≤ H C u (i,true) + H C u (i,false) := by
  induction u using Nat.strong_induction_on generalizing i with
  | h u ih =>
    cases u with
    | zero => exact Nat.zero_le _
    | succ u =>
      have prior (m : ℕ) (hm : m ≤ u) := ih m (by omega) (by omega)
      have old := prior u le_rfl i
      by_cases a : (U C u (i,true)).Nonempty
      · rw [H_move,if_pos a]
        have := H_mono (C := C) (u := u+1) (Nat.le_succ u) (i,false)
        omega
      by_cases d : (U C u (i,false)).Nonempty
      · rw [H_move C u (i,false),if_pos d]
        have := H_mono (C := C) (u := u+1) (Nat.le_succ u) (i,true)
        omega
      exact (both_stall h g (by omega) prior i a d).2

theorem FirstLow.opposite_stalls {C : Finset V} {d : V → ℕ} {n : ℕ} {u : ℕ} (h : FirstLow C n) (g : Best C d) (hu : u ≤ n)
    (i : Fin 3) (s : Bool) (a : ¬(U C u (i,s)).Nonempty) (b : ¬(U C u (i,!s)).Nonempty) :
    (Finset.univ.filter fun j => (U C u j).Nonempty).card = 4 := by
  have prior (m : ℕ) (hm : m ≤ u) (j : Fin 3) := h.width g (u := m) (by omega) j
  cases s
  · exact (both_stall h g hu prior i b a).1
  · exact (both_stall h g hu prior i a b).1

theorem FirstLow.separated_stalls {C : Finset V} {d : V → ℕ} {n : ℕ} {u : ℕ} (h : FirstLow C n) (g : Best C d) (hu : u ≤ n)
    (w : Wheel) (sb : ¬(U C u w.B).Nonempty) (sf : ¬(U C u w.F).Nonempty) :
    (U C u w.D).Nonempty := by
  by_contra sd
  have speed := h.speed g hu
  rw [w.count,if_neg sb,if_neg sd,if_neg sf] at speed
  split_ifs at speed with a c e
  · exact no_alternating h g hu w a c e sb sd sf
  all_goals omega

/-- Select one signed direction per axis. Equal signs alternate around the
hexagon. Otherwise the unique different sign is the middle of a run. -/
private theorem three_signs (P : Dir → Prop) (each : ∀ i : Fin 3, P (i,true) ∨ P (i,false)) :
    (∃ w : Wheel, P w.A ∧ P w.C ∧ P w.E) ∨ (∃ w : Wheel, P w.D ∧ P w.E ∧ P w.F) := by
  rcases each 0 with a|a <;> rcases each 1 with b|b <;> rcases each 2 with c|c
  · exact Or.inl ⟨⟨0,1,2,true,by decide,by decide,by decide⟩,a,c,b⟩
  · exact Or.inr ⟨⟨0,2,1,false,by decide,by decide,by decide⟩,a,c,b⟩
  · exact Or.inr ⟨⟨0,1,2,false,by decide,by decide,by decide⟩,a,b,c⟩
  · exact Or.inr ⟨⟨1,0,2,true,by decide,by decide,by decide⟩,b,a,c⟩
  · exact Or.inr ⟨⟨1,0,2,false,by decide,by decide,by decide⟩,b,a,c⟩
  · exact Or.inr ⟨⟨0,1,2,true,by decide,by decide,by decide⟩,a,b,c⟩
  · exact Or.inr ⟨⟨0,2,1,true,by decide,by decide,by decide⟩,a,c,b⟩
  · exact Or.inl ⟨⟨0,1,2,false,by decide,by decide,by decide⟩,a,c,b⟩

/-- Every three-advance turn through the first return has a consecutive run,
even if the game has had other three-advance turns. -/
theorem FirstLow.consecutive {C : Finset V} {d : V → ℕ} {n : ℕ} {u : ℕ} (h : FirstLow C n) (g : Best C d) (hu : u ≤ n)
    (three : (Finset.univ.filter fun i => (U C u i).Nonempty).card = 3) :
    ∃ w, ThreeRun C u w := by
  have prior (m : ℕ) (hm : m ≤ u) (i : Fin 3) := h.width g (u := m) (by omega) i
  have each (i : Fin 3) : (U C u (i,true)).Nonempty ∨ (U C u (i,false)).Nonempty := by
    by_contra neither
    rw [not_or] at neither
    have := (both_stall h g hu prior i neither.1 neither.2).1
    omega
  rcases three_signs (fun i => (U C u i).Nonempty) each with ⟨w,a,c,e⟩|⟨w,d,e,f⟩
  · rw [w.count,if_pos a,if_pos c,if_pos e] at three
    split_ifs at three <;> try omega
    exfalso
    apply no_alternating h g hu w a c e <;> assumption
  · rw [w.count,if_pos d,if_pos e,if_pos f] at three
    split_ifs at three <;> try omega
    exact ⟨w,by assumption,by assumption,by assumption,d,e,f⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 32. AllLayers -/

/-!
# The three estimates for the actual fire

The retained C width at the first A stall is measured in physical site
coordinates. All hypotheses of the delayed layer argument follow from
the chosen run and the terminal stalls. The geometric layer bound then
gives the third estimate for either feasible horizon.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

open FirstReturn FirstReturn.Chronology Honeycomb.LayerCount

namespace Band

/-- The two restricted rows, their output guards, and the delayed layers
satisfy all the inequalities in the strip count. -/
theorem strip (a : Band) : a.data.Strip := by
  classical
  refine ⟨Finset.filter_subset _ _,a.guard_dates,a.strip_start,?_,?_,a.stopS,a.initialS,
    a.moveB,a.growthB a.yB,a.overlap,a.guard_step a.onlyBC,a.early,a.moveC,
    fun u lo => a.growthC a.zC u (a.restart.range.2.1.trans lo),
    a.contained,a.ordinary,a.expanded⟩
  · change a.x.B a.T.toNat = a.x.B (↑(a.T.toNat-1 : ℕ))
    have tp := a.tp
    rw [show (a.T.toNat:ℤ) = a.T by omega,show ((a.T.toNat-1:ℕ):ℤ) = a.T-1 by omega]
    exact a.stopB
  · change a.x.C a.T.toNat = a.x.C (↑(a.T.toNat-1 : ℕ))
    have tp := a.tp
    rw [show (a.T.toNat:ℤ) = a.T by omega,show ((a.T.toNat-1:ℕ):ℤ) = a.T-1 by omega]
    exact a.stopC

theorem bound (a : Band) :
    2 * size a.data.splitTimes + 1 ≤ stalls a.data.C a.data.k a.data.T →
      a.data.v a.data.i ≤ a.data.R a.data.T - a.data.R a.data.k + a.data.B a.data.T / 2 -
        a.data.Bstar / 2 + a.data.χ :=
  Data.geometric_layer_bound a.restart a.run4 (fun _ => a.strip) (fun _ => ⟨a.pathRun,a.pathMatch⟩)

end Band

/-- Combine the independent stop, terminal and delayed layer bounds. -/
theorem estimates_actual
    {R : Finset V} {d : V → ℕ} {w : Wheel} {n : ℕ} {s i j m k : ℤ}
    (g : Best R d) (low : FirstLow R n)
    (h : (w.frame R s ((n:ℤ)+1)).Run) (times : (w.frame R s ((n:ℤ)+1)).Timing i j m k)
    (f : idle (w.frame R s ((n:ℤ)+1)).F s) :
    let x := w.frame R s ((n:ℤ)+1)
    (x.data i j k (reserve R) (retained R w i)).Estimates := by
  intro x
  refine ⟨?_,?_,layer_actual Band.bound h times⟩
  · change x.M + (x.B (s+(j-s)) - x.B s) + 2*(x.A i%2) - x.B (s+(j-s))%2 - x.p s ≤
      2*(retained R w i : ℤ)
    rw [show s+(j-s) = j by omega]
    exact widthI g h times f
  · intro q hq
    obtain ⟨last,lo,idling⟩ := hq
    change q = x.t ∨ q = x.t-1 at last
    change i < q at lo
    have mid : x.s < i := times.firstA.lo
    have term : x.Terminal (reserve R) := terminal g low w s fun _ le => low.speed g le
    have cap := term q last idling
    have runx : x.Run := h
    obtain ⟨D,_,F⟩ := runx.outer (q := q) (by omega) (by omega)
    change x.B q + x.D x.s + x.F x.s + 2*reserve R q + x.K q ≤ 2*x.s
    omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 33. Last -/

/-!
Arithmetic and short-run step in the honeycomb first-return argument.
The inputs are local geometric properties of the six maxima in adjusted
coordinates. This file does not formalize the derivation of those inputs.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Last

abbrev Height := Int → Int
def bit (ε u : Int) := (u + ε) % 2
def up (J : Height) (u : Int) := J u = J (u - 1) + 1
def idle (J : Height) (u : Int) := J u = J (u - 1)

structure Steps (ε s : Int) (J : Height) : Prop where
  move : ∀ u, 0 < u → u ≤ s → idle J u ∨ up J u
  parity : ∀ u, 0 < u → u ≤ s → up J u → J u % 2 = bit ε u

/-- A witness for C = B + D − p or A = B + F − p. -/
def Site (x b d : Int) : Prop :=
  ∃ u v p : Int, u ≤ b ∧ v ≤ d ∧ u % 2 = p ∧ v % 2 = p ∧ x = u + v - p

/-- Stop E at q and the other five at s. At s, A,C,D advance,
B,F stall, and B is odd. The input includes the doubled projection
with the actual union size w and the cap for that union from the three
intervals, which counts the C,D corner once. -/
def Stopped (a b c d e f eq s r p : Int) : Prop :=
  ∃ w : Int,
    6 + (a - 1 + (1-r)) + (b-1) + (c - 1 + (1-r)) +
      (d - 1 - (1-r)) + (eq+p) + (f-r) ≤ 2*s + 2*w ∧
    2*w ≤ (2+b+f-a-r-(1-r)) + (2+b+d-c-r-(1-r)) +
      (2+c+e-d+r) - 2

theorem stop_bound {a b c d e f eq s q r p : Int}
    (proj : Stopped a b c d e f eq s r p)
    (tight : c = b + d - 1) (runE : e = eq + (s-q)) :
    2*(a+d-s) ≤ (s-q) + 3*r - p := by
  obtain ⟨w, hx, hw⟩ := proj
  omega

private theorem prev_idle {ε s u : Int} {J : Height} (step : Steps ε s J)
    (lo : 2 ≤ u) (hi : u ≤ s) (st : idle J u)
    (par : J u % 2 = bit ε u) : idle J (u-1) := by
  rcases step.move (u-1) (by omega) (by omega) with h | h
  · exact h
  · have hp := step.parity (u-1) (by omega) (by omega) h
    unfold idle at st
    unfold bit at *
    omega

/-- In the tight case a C site on a level of odd D attains the odd
upper bound on B as well. -/
private theorem tight_B {b c d w : Int} (hb : b % 2 = 1) (hd : d % 2 = 1)
    (near : b+d-1 ≤ c) (bound : w ≤ b) (site : Site c w d) : w = b := by
  obtain ⟨u,v,p,h1,h2,h3,h4,h5⟩ := site
  omega

/-- The remaining two odd-parity possibilities with a B rise at s.
In Case II, C is stationary and the defect B+D−C is two.
In Case III, C rises and the defect is one. At s−1 this makes
both summands in the C bound even and forces simultaneous stalls. -/
theorem no_odd_B_rise
    (B C D F : Height) (ε s : Int)
    (time : 2 ≤ s)
    (stepB : Steps ε s B) (stepC : Steps ε s C)
    (stepD : Steps ε s D) (stepF : Steps ε s F)
    (site : Site (C (s-2)) (B (s-2)) (D (s-2)))
    (few : ¬ (idle B (s-1) ∧ idle C (s-1) ∧ idle D (s-1) ∧ idle F (s-1)))
    (stF : idle F s) (parF : F s % 2 = bit ε s)
    (parS : bit ε s = 1)
    (actD : up D s)
    (cases : (idle C s ∧ B s+D s-C s=2) ∨ (up C s ∧ B s+D s-C s=1)) :
    ¬ up B s := by
  intro actB
  have preF := prev_idle stepF time (by omega) stF parF
  have hb := stepB.parity s (by omega) (by omega) actB
  have hd := stepD.parity s (by omega) (by omega) actD
  have mb := stepB.move (s-1) (by omega) (by omega)
  have mc := stepC.move (s-1) (by omega) (by omega)
  have md := stepD.move (s-1) (by omega) (by omega)
  obtain ⟨u,v,p,h₁,h₂,h₃,h₄,h₅⟩ := site
  apply few
  refine ⟨?_, ?_, ?_, preF⟩ <;>
    unfold up idle at * <;>
    rw [show s - 2 = s - 1 - 1 by omega] at h₁ h₂ h₅ <;>
    omega

/-- After the uninterrupted A,D run has been established, the
remaining E restart and no-restart cases are impossible.
The assumptions at q and q+1 encode the local restart and stall rules:
opposite stalls exclude a third stall, and a restart of A cannot have
both neighbors idle when slack is zero. -/
theorem no_last_E
    (A B C D E F : Height) (ε s q : Int)
    (eps : 0 ≤ ε ∧ ε ≤ 1) (time : 2 ≤ s) (rangeQ : 0 ≤ q ∧ q < s)
    (stepA : Steps ε s A) (stepB : Steps ε s B) (stepF : Steps ε s F)
    (width : ∀ u, 0 ≤ u → u ≤ s → u ≤ A u + D u)
    (runA : A s = A q + (s-q)) (runD : D s = D q + (s-q))
    (runE : E s = E q + (s-q))
    (firstA : up A (q+1)) (prevD : 0 < q → up D q)
    (baseA : A 0 = -ε) (baseB : B 0 = -ε) (baseF : F 0 = ε)
    (first : ¬ (idle B 1 ∧ idle F 1))
    (ACap : Site (A 2) (B 2) (F 2))
    (CCap : 0 < q → Site (C (q-1)) (B (q-1)) (D (q-1)))
    (monoB : ∀ u, 0 ≤ u → u ≤ s → B u ≤ B s)
    (riseC : 0 < q → C s ≤ C (q-1) + (s-q+1))
    (stB : idle B s) (stF : idle F s)
    (oddB : B s % 2 = 1)
    (parD : D s % 2 = bit ε s) (parF : F s % 2 = bit ε s)
    (lastE : 0 < q → idle E q)
    (opposite : 0 < q → idle E q → idle B q → up A q ∧ up F q)
    (restart : 0 < q → idle A q → up A (q+1) →
      idle B (q+1) → idle F (q+1) → False)
    (tight : C s = B s + D s - 1)
    (proj : Stopped (A s) (B s) (C s) (D s) (E s) (F s) (E q)
      s (bit ε s) (bit ε q)) : False := by
  have bound := stop_bound proj tight runE
  have lower := width q rangeQ.1 (by omega)
  have hs : bit ε s = 1 := by unfold bit at *; omega
  have small : s-q = 1 ∨ s-q = 2 ∨ s-q = 3 := by unfold bit at *; omega
  have prevB := prev_idle stepB time (by omega) stB (by omega)
  have prevF := prev_idle stepF time (by omega) stF parF
  have gt : 3 ≤ s := by
    by_cases h : 3 ≤ s
    · exact h
    have eq : s - 1 = 1 := by omega
    rw [eq] at prevB prevF
    exact False.elim (first ⟨prevB,prevF⟩)
  by_cases q0 : q = 0
  · have s3 : s = 3 := by omega
    have er : ε = 0 := by unfold bit at hs; omega
    have ha := stepA.move 3 (by omega) (by omega)
    have hb := stepB.move 1 (by omega) (by omega)
    have hf := stepF.move 1 (by omega) (by omega)
    obtain ⟨u,v,p,h1,h2,h3,h4,h5⟩ := ACap
    rw [s3, q0] at runA
    rw [er] at baseA baseB baseF
    rw [s3] at prevB prevF
    change A 3 = A 2 ∨ A 3 = A 2 + 1 at ha
    change B 1 = B 0 ∨ B 1 = B 0 + 1 at hb
    change F 1 = F 0 ∨ F 1 = F 0 + 1 at hf
    change B 2 = B 1 at prevB
    change F 2 = F 1 at prevF
    omega
  have pos : 0 < q := by omega
  have notOne : s-q ≠ 1 := by
    intro e
    have h : s - 1 = q := by omega
    rw [h] at prevB prevF
    have hF := (opposite pos (lastE pos) prevB).2
    unfold idle up at *
    omega
  have act : up A q := by
    rcases small with h | h | h
    · contradiction
    · rcases stepA.move q pos (by omega) with hA | hA
      · have eq : s - 1 = q + 1 := by omega
        rw [eq] at prevB prevF
        exact False.elim (restart pos hA firstA prevB prevF)
      · exact hA
    · have d0 := prevD pos
      have oddD : D (q-1) % 2 = 1 := by
        unfold up at d0
        omega
      have cb := tight_B oddB oddD (by
        have := riseC pos
        unfold up at d0
        omega) (monoB (q-1) (by omega) (by omega)) (CCap pos)
      have bq : idle B q := by
        have mm := monoB q (by omega) (by omega)
        have mv := stepB.move q pos (by omega)
        unfold idle up at *
        omega
      exact (opposite pos (lastE pos) bq).1
  have hD := prevD pos
  have extra := width (q-1) (by omega) (by omega)
  unfold up at act hD
  unfold bit at *
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Last

/- Section 34. Finish -/

/-!
# From the parity classification to a contradiction

All coordinates are adjusted. The hypotheses separate local fire and row
properties from stopping inequalities. In particular no choice of a last
restart, no uninterrupted leading row before s and no corner burn at i
are assumed.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.FirstReturn.Chronology.Finish

open Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Honeycomb.Paths

def PairA (x : Frame) (fire : Site → Int → Prop) (u : Int) :=
  ∃ p q, fire p u ∧ A p = x.A u ∧ fire q u ∧ A q = x.A u ∧ p ≠ q

def CommonDE (x : Frame) (fire : Site → Int → Prop) (u : Int) :=
  ∃ p, fire p u ∧ D p = x.D u ∧ E p = x.E u

/-- Only the indicated specializations of the first-turn, width and
consecutive-triple properties are used. The two zero slack implications
concern outputs of individual edges and connectedness at a D split. -/
structure Geometry (x : Frame) (R : Height) (fire due : Site → Int → Prop) : Prop where
  localFire : LocalFire x.A x.B x.C x.D x.E x.F fire due x.ε
  maxima : ∀ u, 0 ≤ u → u ≤ x.t →
    (∃ p, fire p u ∧ A p = x.A u) ∧ (∃ p, fire p u ∧ B p = x.B u) ∧
    (∃ p, fire p u ∧ C p = x.C u) ∧ (∃ p, fire p u ∧ E p = x.E u) ∧
    (∃ p, fire p u ∧ F p = x.F u)
  baseA : x.A 0 = -x.ε
  baseB : x.B 0 = -x.ε
  baseD : x.D 0 = x.ε
  baseE : x.E 0 = x.ε
  first : ¬ (idle x.B 1 ∧ idle x.F 1)
  firstD : idle x.D 1 → up x.B 1 ∧ up x.E 1
  high : ∀ u, 0 < u → u ≤ x.s → 4*u < x.H u
  widthAD : ∀ u, 0 ≤ u → u ≤ x.s → u ≤ x.A u + x.D u
  widthBE : ∀ u, 0 ≤ u → u ≤ x.s → u ≤ x.B u + x.E u
  oppBE : ∀ u, 0 < u → u ≤ x.s → idle x.E u → idle x.B u → up x.A u ∧ up x.F u
  oppCF : ∀ u, 0 < u → u ≤ x.s → idle x.C u → idle x.F u → up x.B u
  sepBF : ∀ u, 0 < u → u ≤ x.s → idle x.B u → idle x.F u → up x.D u
  nonneg : ∀ u, 0 < u → u ≤ x.t → 0 ≤ R u
  mono : ∀ u v, 0 < u → u ≤ v → v ≤ x.t → R u ≤ R v
  outputs : ∀ u, 0 < u → u ≤ x.t → R u = 0 →
    NoLoss x.A x.B x.C x.D x.E x.F fire due u
  intervalD : ∀ u, 0 < u → u ≤ x.s → R (u+1) = 0 → up x.D u → x.p u = 0 →
    ∀ p q, fire p u → D p = x.D u → fire q u → D q = x.D u →
    ∀ y, Y p ≤ y → y ≤ Y q → ∃ z, fire z u ∧ D z = x.D u ∧ Y z = y

/-- The s estimate retains the A row, which costs nothing if stalled
and at most one site if it contains no distinct pair. The k estimate
uses the same one-site cap. The i estimate charges two extra units for
an absent D,E endpoint. The final estimate is used only at positive
stalls of E, so every stop in it is an actual turn. -/
structure Stops (x : Frame) (fire : Site → Int → Prop) (i j k V : Int) : Prop where
  atS : idle x.B x.s → idle x.F x.s → up x.C x.s → up x.D x.s → up x.E x.s →
    (up x.A x.s → ¬ PairA x fire x.s) →
    x.A (x.s-1) + x.A (x.s-1)%2 + x.C x.s + x.E x.s + 2 -
      x.B x.s % 2 - x.F x.s % 2 ≤
      2*x.s + (if x.A x.s = x.A (x.s-1) then 0 else 2)
  atK : ¬ PairA x fire k → x.M + (j-x.s) - 1 ≤ 2
  atI : ¬ CommonDE x fire i →
    x.M + (x.B j - x.B x.s) + 2*(x.A i%2) - x.B j%2 - x.p x.s + 2 ≤ 2*V
  atE : ∀ q, 0 < q → q < x.s → idle x.E q → up x.E (q+1) →
    up x.A x.s → idle x.B x.s → up x.C x.s → up x.D x.s →
    up x.E x.s → idle x.F x.s → x.B x.s%2 = 1 →
    Last.Stopped (x.A x.s) (x.B x.s) (x.C x.s) (x.D x.s) (x.E x.s)
      (x.F x.s) (x.E q) x.s (x.p x.s) (x.p q)

private theorem latest {u v : Int} (ord : u ≤ v) (P : Int → Prop) :
    ∃ q, u ≤ q ∧ q ≤ v ∧ (u < q → P q) ∧ ∀ w, q < w → w ≤ v → ¬P w := by
  suffices ∀ n : Nat, ∀ z : Int, z = u+n →
      ∃ q, u ≤ q ∧ q ≤ z ∧ (u < q → P q) ∧ ∀ w, q < w → w ≤ z → ¬P w from
    this (v-u).toNat v (by omega)
  intro n
  induction n with
  | zero =>
    intro z hz
    exact ⟨u, by omega, by omega, by intro; omega, by intros; omega⟩
  | succ n ih =>
    intro z hz
    by_cases h : P z
    · exact ⟨z, by omega, by omega, fun _ => h, by intros; omega⟩
    obtain ⟨q,h1,h2,h3,h4⟩ := ih (z-1) (by omega)
    refine ⟨q,h1,by omega,h3,?_⟩
    intro w lo hi
    by_cases e : w = z
    · exact e.symm ▸ h
    exact h4 w lo (by omega)

private theorem previous {ε t u : Int} {J : Height} (h : Steps ε t J)
    (lo : 2 ≤ u) (hi : u ≤ t) (st : idle J u) (par : J u % 2 = bit ε u) :
    idle J (u-1) := by
  rcases h.move (u-1) (by omega) (by omega) with hh | hh
  · exact hh
  have := h.fresh _ (by omega) (by omega) hh
  unfold idle at st
  unfold bit at *
  omega

private theorem lastSteps {ε s t : Int} {J : Height} (h : Steps ε t J)
    (hs : s < t) : Last.Steps ε s J :=
  ⟨fun u lo hi => h.move u lo (by omega), fun u lo hi => h.fresh u lo (by omega)⟩

private theorem ids (q : Site) : C q = B q + D q - parity q ∧
    A q = B q + F q - parity q ∧ 2*Y q = F q - A q ∧ 2*Y q = D q - C q := by
  simp only [A,B,C,D,F,parity,X,Y,Z]
  omega

private theorem siteC {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} (g : Geometry x R fire due) {u : Int} (lo : 0 ≤ u) (hi : u ≤ x.t) :
    Last.Site (x.C u) (x.B u) (x.D u) := by
  obtain ⟨p,f,h⟩ := (g.maxima u lo hi).2.2.1
  have cap := g.localFire.cap lo f
  have := (ids p).1
  refine ⟨B p, D p, parity p, cap.2.2.1, cap.2.2.2.2.1, ?_, ?_, by omega⟩ <;>
    unfold B D A at * <;> omega

private theorem siteA {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} (g : Geometry x R fire due) {u : Int} (lo : 0 ≤ u) (hi : u ≤ x.t) :
    Last.Site (x.A u) (x.B u) (x.F u) := by
  obtain ⟨p,f,h⟩ := (g.maxima u lo hi).1
  have cap := g.localFire.cap lo f
  have := (ids p).2.1
  refine ⟨B p, F p, parity p, cap.2.2.1, cap.2.2.2.2.2.2, ?_, ?_, by omega⟩ <;>
    unfold B F C at * <;> omega

private theorem neighbors {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} (g : Geometry x R fire due) {u : Int} (lo : 0 ≤ u) (hi : u ≤ x.t) :
    x.B u ≤ x.A u + x.C u + 1 ∧ x.F u ≤ x.A u + x.E u + 1 ∧
    x.C u ≤ x.B u + x.D u ∧ x.E u ≤ x.D u + x.F u := by
  obtain ⟨_,⟨p,hp,b⟩,⟨r,hr,c⟩,⟨w,hw,e⟩,⟨z,hz,f⟩⟩ := g.maxima u lo hi
  have b1 := g.localFire.cap lo hp
  have b2 := g.localFire.cap lo hr
  have b3 := g.localFire.cap lo hw
  have b4 := g.localFire.cap lo hz
  have t1 := (ids p).1
  have t2 := (ids r).1
  have t3 := (ids w).1
  have t4 := (ids z).1
  unfold E F D at *
  omega

private theorem zeroBefore {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} (g : Geometry x R fire due) (h : x.Run)
    (zero : R (x.s+1) = 0) {u : Int} (lo : 0 < u) (hi : u ≤ x.s+1) : R u = 0 := by
  have lt := h.lt
  have := g.nonneg u lo (by omega)
  have := g.mono u (x.s+1) lo hi (by omega)
  omega

/-- If A restarts while B stalls, its row lies on the advancing F row.
A previous C output would force B up. A previous E output forces F up. -/
private theorem restartA {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} (g : Geometry x R fire due) (h : x.Run)
    (zero : R (x.s+1) = 0) {u : Int} (lo : 2 ≤ u) (hi : u ≤ x.s)
    (prev : idle x.A (u-1)) (act : up x.A u) (st : idle x.B u)
    {p : Site} (burn : fire p u) (row : A p = x.A u) : F p = x.F u ∧ up x.F u := by
  have lt := h.lt
  have out := g.outputs _ (by omega) (by omega) zero (q := p) lo (by omega)
    (Or.inr ⟨burn, Or.inl (by unfold up at act; omega)⟩)
  have cap := g.localFire.cap (by omega) burn
  have opposite := g.widthAD (u-1) (by omega) (by omega)
  have near := neighbors g (u := u-1) (by omega) (by omega)
  have id := (ids p).1
  have mv := h.stepF.move u (by omega) (by omega)
  unfold idle at prev
  rw [show u-1-1 = u-2 by omega] at prev
  unfold Output idle up E F D at *
  omega

private theorem restartD {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} (g : Geometry x R fire due) (h : x.Run)
    (zero : R (x.s+1) = 0) {u : Int} (lo : 2 ≤ u) (hi : u ≤ x.s)
    (prev : idle x.D (u-1)) (act : up x.D u)
    {p : Site} (burn : fire p u) (row : D p = x.D u) :
    C p = x.C u ∨ E p = x.E u := by
  have lt := h.lt
  have out := g.outputs _ (by omega) (by omega) zero (q := p) lo (by omega)
    (Or.inr ⟨burn, Or.inr (Or.inr (Or.inr (Or.inl (by unfold up at act; omega))))⟩)
  have cap := g.localFire.cap (by omega) burn
  have opposite := g.widthAD (u-1) (by omega) (by omega)
  have near := neighbors g (u := u-1) (by omega) (by omega)
  have id := (ids p).1
  have mc := h.stepC.move u (by omega) (by omega)
  have me := h.stepE.move u (by omega) (by omega)
  unfold idle at prev
  rw [show u-1-1 = u-2 by omega] at prev
  unfold Output idle up E F D at *
  omega

private theorem capOdd {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} (g : Geometry x R fire due) (h : x.Run)
    (odd : x.B x.s%2 = 1) {u : Int} (lo : 0 ≤ u) (hi : u ≤ x.s) :
    x.C u ≤ x.B x.s + x.D u - 1 := by
  have lt := h.lt
  have := Steps.bounds h.stepB lo hi (by omega)
  obtain ⟨a,b,p,h1,h2,h3,h4,h5⟩ := siteC g lo (by omega)
  omega

structure Tight (x : Frame) (R : Height) : Prop where
  time : 2 ≤ x.s
  zero : R (x.s+1) = 0
  stB : idle x.B x.s
  stF : idle x.F x.s
  actA : up x.A x.s
  actC : up x.C x.s
  actD : up x.D x.s
  actE : up x.E x.s
  parF : x.F x.s % 2 = x.p x.s
  odd : x.B x.s % 2 = 1
  cap : x.C x.s = x.B x.s + x.D x.s - 1
  surplus : x.H x.s - 4*x.s = x.p x.s + 1
  terminal : x.B x.t + x.D x.s + x.F x.s + 2*R (x.t-1) + 1 ≤ 2*x.s

private theorem classify {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} {i : Int} {j : Int} {k : Int} {V : Int} (g : Geometry x R fire due) (h : x.Run)
    (st : Stops x fire i j k V) (f : idle x.F x.s) (d : up x.D x.s) (e : up x.E x.s)
    (run : (x.data i j k R V).Run) (est : (x.data i j k R V).Estimates) :
    Tight x R ∧ CommonDE x fire i := by
  have lt := h.lt
  have pos := h.pos
  have endpoint : CommonDE x fire i := by
    apply ReturnData.endpoint_burns run est
    intro absent
    simpa only [ReturnData.M, ReturnData.α, ReturnData.β, ReturnData.a,
      ReturnData.b, ReturnData.Bstar, ReturnData.p, Frame.M, Frame.p, bit, Frame.data,
      show x.s + (j - x.s) = j by omega] using st.atI absent
  obtain ⟨zero,_,_,_,_,_,_,_,cases,u,hu,_,gg,_,te⟩ := ReturnData.classify run est
  change R (x.s+1) = 0 at zero
  have par := run.parity.2.2.2
  change x.F x.s % 2 = x.p x.s at par
  have time : 2 ≤ x.s := by
    have base := h.baseF
    by_cases big : 2 ≤ x.s
    · exact big
    have hh := f
    unfold idle at hh
    rw [show x.s-1 = 0 by omega] at hh
    unfold Frame.p bit at par
    omega
  have term : x.B x.t + x.D x.s + x.F x.s + 2*R (x.t-1) + 1 ≤ 2*x.s := by
    have when : u = x.t ∨ u = x.t-1 := hu.1
    have mon := g.mono (x.t-1) u (by omega) (by omega) (by omega)
    have endB := h.stalls.2.1
    unfold Frame.Idle at *
    have eq : x.B x.t = x.B u := by
      rcases when with rfl | rfl
      · rfl
      · exact endB
    unfold ReturnData.terminalGap at te
    unfold ReturnData.g at gg
    simp only [Frame.data] at gg te
    omega
  change ThreeCases (x.H x.s-4*x.s) (x.B x.s+x.D x.s-x.C x.s)
    (x.B x.s%2) (x.C x.s%2) (x.p x.s) at cases
  unfold ThreeCases at cases
  have odd : x.B x.s%2 = 1 := by omega
  have prev := capOdd g h odd (u := x.s-1) (by omega) (by omega)
  have cm := h.stepC.move x.s pos (by omega)
  have bm := h.stepB.move x.s pos (by omega)
  have cp := h.stepC.fresh x.s pos (by omega)
  have bp := h.stepB.fresh x.s pos (by omega)
  change up x.C x.s → x.C x.s%2 = x.p x.s at cp
  change up x.B x.s → x.B x.s%2 = x.p x.s at bp
  have noB : idle x.B x.s := by
    rcases bm with s | a
    · exact s
    have pp : x.p x.s = 1 := (bp a).symm.trans odd
    have few : ¬ (Last.idle x.B (x.s-1) ∧ Last.idle x.C (x.s-1) ∧
        Last.idle x.D (x.s-1) ∧ Last.idle x.F (x.s-1)) := by
      rintro ⟨b,_,dd,ff⟩
      have aa := g.sepBF (x.s-1) (by omega) (by omega) b ff
      unfold Last.idle at dd
      unfold up at aa
      omega
    apply False.elim
    apply Last.no_odd_B_rise x.B x.C x.D x.F x.ε x.s time
      (lastSteps h.stepB lt) (lastSteps h.stepC lt)
      (lastSteps h.stepD lt) (lastSteps h.stepF lt)
      (siteC g (by omega) (by omega)) few f par pp d _ a
    change (idle x.C x.s ∧ _) ∨ (up x.C x.s ∧ _)
    unfold idle up at *
    omega
  have actC : up x.C x.s := by
    rcases cm with cc | cc
    · have := g.oppCF x.s pos (by omega) cc f
      unfold idle up at *
      omega
    exact cc
  have pc := cp actC
  have actA : up x.A x.s := by
    rcases h.stepA.move x.s pos (by omega) with aa | aa
    · have bd := st.atS noB f actC d e (by intro hh; unfold idle up at *; omega)
      unfold idle at aa
      rw [if_pos aa] at bd
      have hi := h.high
      have mono := Steps.bounds h.stepB (l := x.s) (r := x.t) (by omega) (by omega) (by omega)
      have nn := g.nonneg (x.t-1) (by omega) (by omega)
      unfold Frame.H at hi
      omega
    exact aa
  exact ⟨⟨time,zero,noB,f,actA,actC,d,e,par,odd,by omega,by omega,term⟩,endpoint⟩

/-- q is the last stall of D or E up through s, with zero as sentinel. -/
structure Tail (x : Frame) (q : Int) : Prop where
  rng : 0 ≤ q ∧ q < x.s
  stall : 0 < q → idle x.D q ∨ idle x.E q
  actD : ∀ u, q < u → u ≤ x.s → up x.D u
  actE : ∀ u, q < u → u ≤ x.s → up x.E u

private theorem tailExists {x : Frame} {R : Height} (h : x.Run) (z : Tight x R) : ∃ q, Tail x q := by
  have lt := h.lt
  have pos := h.pos
  obtain ⟨q,lo,hi,st,steps⟩ := latest (u := 0) (v := x.s) (by omega)
    (fun u => idle x.D u ∨ idle x.E u)
  have strict : q < x.s := by
    by_cases eq : q = x.s
    · subst q
      have := st pos
      have a := z.actD
      have b := z.actE
      unfold up idle at *
      omega
    omega
  refine ⟨q,⟨lo,strict⟩,st,?_,?_⟩
  · intro u uv us
    exact (h.stepD.move u (by omega) (by omega)).resolve_left (fun ss => steps u uv us (.inl ss))
  · intro u uv us
    exact (h.stepE.move u (by omega) (by omega)).resolve_left (fun ss => steps u uv us (.inr ss))

private theorem tightC {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} {q : Int} (g : Geometry x R fire due) (h : x.Run)
    (z : Tight x R) (tail : Tail x q) {u : Int} (lo : q ≤ u) (hi : u ≤ x.s) :
    x.C u = x.B x.s + x.D u - 1 := by
  have rng := tail.rng
  have lt := h.lt
  have top := capOdd g h z.odd (by omega) hi
  have cap := z.cap
  have step := Steps.bounds h.stepC (by omega) hi (by omega)
  have := advances hi (fun w wu ws => tail.actD w (by omega) ws)
  omega

/-- Trace the common D,E endpoint backwards along simultaneous advances. -/
private theorem backDE {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} {i : Int} {q : Int} (g : Geometry x R fire due) (h : x.Run)
    (tail : Tail x q) (it : i ≤ x.t) (endI : CommonDE x fire i)
    {u : Int} (lo : q ≤ u) (hi : u ≤ i) : CommonDE x fire u := by
  have rng := tail.rng
  suffices ∀ n : Nat, ∀ w : Int, w = i-n → q ≤ w → CommonDE x fire w from
    this (i-u).toNat _ (by omega) lo
  intro n
  induction n with
  | zero =>
    intro w hw _
    rw [show w = i by omega]
    exact endI
  | succ n ih =>
    intro w hw hq
    obtain ⟨p,hp,dp,ep⟩ := ih (w+1) (by omega) (by omega)
    have step : up x.D (w+1) ∧ up x.E (w+1) := by
      by_cases early : w+1 ≤ x.s
      · exact ⟨tail.actD _ (by omega) early,tail.actE _ (by omega) early⟩
      exact ⟨h.runD _ (by omega) (by omega),h.runE _ (by omega) (by omega)⟩
    unfold up at step
    rw [Int.add_sub_cancel] at step
    have pred := g.localFire.pred (u := w+1) (by omega) hp
    rw [Int.add_sub_cancel] at pred
    obtain ⟨r,hr,ed⟩ := pred (by
      intro old
      have := g.localFire.cap (by omega) old
      omega)
    have cap := g.localFire.cap (by omega) hr
    have edge : D p ≤ D r + 1 ∧ E p ≤ E r + 1 := by
      rcases ed with ⟨_,rfl|rfl|rfl⟩ | ⟨_,rfl|rfl|rfl⟩ <;>
        simp only [E,B,D,A,parity,X,Y,Z] <;> omega
    exact ⟨r, hr, by omega, by omega⟩

/-- The first even turn on the restarted D row has a gap between its
two possible endpoints. At turn three, use the first neighbors as well
as opposite widths. -/
private theorem room {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} {q : Int} (g : Geometry x R fire due) (h : x.Run) (z : Tight x R)
    (tail : Tail x q) (pos : 0 < q) (stop : idle x.D q)
    {v : Int} (lo : q < v) (hi : v ≤ x.s) (even : x.p v = 0) :
    5 ≤ x.B x.s + x.E v := by
  have lt := h.lt
  have odd := z.odd
  have ep := h.stepE.fresh v (by omega) (by omega) (tail.actE _ lo hi)
  have dp := h.stepD.fresh (q+1) (by omega) (by omega) (tail.actD _ (by omega) (by omega))
  have step := tail.actD (q+1) (by omega) (by omega)
  unfold up at step
  rw [Int.add_sub_cancel] at step
  have base := g.baseD
  have eps := h.eps
  have pq : x.D q%2 = bit x.ε q := by unfold bit at *; omega
  have two : 2 ≤ q := by
    by_cases big : 2 ≤ q
    · exact big
    unfold idle at stop
    rw [show q-1 = 0 by omega] at stop
    unfold bit at pq
    omega
  have width := g.widthBE _ (by omega) hi
  have mono := Steps.bounds h.stepB (by omega) hi (by omega)
  by_cases large : 4 ≤ v
  · unfold Frame.p at even
    omega
  have three : v = 3 := by omega
  have pre := previous h.stepD two (by omega) stop pq
  rw [show q-1 = 1 by omega] at pre
  obtain ⟨hb,he⟩ := g.firstD pre
  have mon := Steps.bounds h.stepB (l := 1) (r := x.s) (by omega) (by omega) (by omega)
  have e3 := tail.actE _ lo hi
  have e2 := h.stepE.move 2 (by omega) (by omega)
  have eb := g.baseE
  have bb := g.baseB
  change x.B 1 = x.B 0 + 1 at hb
  change x.E 1 = x.E 0 + 1 at he
  change x.E 2 = x.E 1 ∨ x.E 2 = x.E 1 + 1 at e2
  unfold up at e3
  rw [show v-1 = 2 by omega] at e3
  unfold Frame.p bit at *
  omega

private theorem noD {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} {i : Int} {q : Int} (g : Geometry x R fire due) (h : x.Run)
    (z : Tight x R) (tail : Tail x q) (si : x.s < i) (it : i ≤ x.t)
    (endI : CommonDE x fire i) (pos : 0 < q) : up x.D q := by
  have lt := h.lt
  have time := z.time
  have rng := tail.rng
  rcases h.stepD.move q pos (by omega) with stop | act
  · exfalso
    have found : ∃ v, q < v ∧ v ≤ q+2 ∧ v ≤ x.s ∧ x.p v = 0 := by
      by_cases even : x.p (q+1) = 0
      · exact ⟨q+1,by omega,by omega,by omega,even⟩
      have ne : q ≠ x.s-1 := by
        intro eq
        have ps : x.p x.s = 1 := by unfold Frame.p bit at *; omega
        have ib := previous h.stepB time (by omega) z.stB (z.odd.trans ps.symm)
        have iff' := previous h.stepF time (by omega) z.stF z.parF
        have opp := g.sepBF _ (by omega) (by omega) ib iff'
        rw [eq] at stop
        unfold up idle at *
        omega
      exact ⟨q+2,by omega,by omega,by omega,by unfold Frame.p bit at *; omega⟩
    obtain ⟨v,lo,short,hi,even⟩ := found
    have wide := room g h z tail pos stop lo hi even
    have act := tail.actD _ lo hi
    have actE := tail.actE _ lo hi
    have cap := tightC g h z tail (u := v) (by omega) hi
    have mem := Steps.bounds h.stepB (by omega) hi (by omega)
    obtain ⟨p,hp,cp⟩ := (g.maxima v (by omega) (by omega)).2.2.1
    have odd := z.odd
    have dp : D p = x.D v := by
      have lim := g.localFire.cap (by omega) hp
      have id := (ids p).1
      unfold B at *
      omega
    obtain ⟨r,hr,dr,er⟩ := backDE g h tail it endI (u := v) (by omega) (by omega)
    have low := (ids p).2.2.2
    have high : 2*Y r = x.E v := by
      have lim := g.localFire.cap (by omega) hr
      have par := h.stepD.fresh v (by omega) (by omega) act
      unfold Frame.p at even
      unfold E B D A at *
      omega
    have slack := zeroBefore g h z.zero (u := v+1) (by omega) (by omega)
    obtain ⟨y,hy,dy,mid⟩ := g.intervalD v (by omega) hi slack act even p r hp dp hr dr
      (Y p+1) (by omega) (by omega)
    have ends : ∀ u, u = q+1 → ∀ w, fire w u → D w = x.D u → C w = x.C u ∨ E w = x.E u := by
      intro u eq w fw dw
      apply restartD g h z.zero (by omega) (by omega) _ (tail.actD _ (by omega) (by omega)) fw dw
      rw [show u-1 = q by omega]
      exact stop
    have edge : C y = x.C v ∨ E y = x.E v := by
      by_cases first : v = q+1
      · exact ends _ first y hy dy
      obtain ⟨w,fw,e⟩ := g.localFire.pred (by omega) hy (by
        intro old
        have := g.localFire.cap (by omega) old
        unfold up at act
        omega)
      have lim := g.localFire.cap (by omega) fw
      have bp := g.localFire.cap (by omega) hy
      have par := h.stepD.fresh v (by omega) (by omega) act
      unfold Frame.p at even
      have shift : D y = D w + 1 ∧ C y = C w + 1 ∧ E y = E w + 1 := by
        unfold up at act
        rcases e with ⟨_,rfl|rfl|rfl⟩ | ⟨_,rfl|rfl|rfl⟩ <;>
          simp only [E,B,C,D,A,parity,X,Y,Z] at act dy lim par bp ⊢ <;> omega
      have before := tightC g h z tail (u := v-1) (by omega) (by omega)
      unfold up at act actE
      have := ends (v-1) (by omega) w fw (by omega)
      omega
    have ycap := g.localFire.cap (by omega) hy
    have id := (ids y).2.2.2
    unfold E B at edge
    omega
  exact act

private theorem steadyB {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} {q : Int} (g : Geometry x R fire due) (h : x.Run)
    (z : Tight x R) (tail : Tail x q) {u : Int} (lo : q < u) (hi : u ≤ x.s) :
    x.B u = x.B x.s := by
  have lt := h.lt
  have rng := tail.rng
  have odd := z.odd
  have mon := h.stepB.bounds (by omega) hi (by omega)
  have pre := h.stepB.move u (by omega) (by omega)
  have dd := tail.actD _ lo hi
  have c0 := tightC g h z tail (u := u-1) (by omega) (by omega)
  have c1 := tightC g h z tail (by omega) hi
  obtain ⟨a,b,p,h1,h2,h3,h4,h5⟩ := siteC g (u := u-1) (by omega) (by omega)
  obtain ⟨c,d,r,t1,t2,t3,t4,t5⟩ := siteC g (u := u) (by omega) (by omega)
  unfold idle up at *
  omega

/-- Along a rising A row, the quantity F minus the parity cannot
decrease. This follows directly from the allowed negative Y step. -/
private theorem alongA {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} (g : Geometry x R fire due) {r : Int}
    (pos : 0 < r) (moves : ∀ u, r < u → u ≤ x.s → up x.A u)
    (corner : ∀ p, fire p r → A p = x.A r → F p = x.F x.s)
    {u : Int} (lo : r ≤ u) (hi : u ≤ x.s) {p : Site} (hp : fire p u) (ap : A p = x.A u) :
    x.F x.s - 1 ≤ F p - parity p := by
  induction n : (u-r).toNat generalizing u p with
  | zero =>
    have eq : u = r := by omega
    subst u
    have := corner p hp ap
    have := (g.localFire.cap (by omega) hp).1
    omega
  | succ n ih =>
    have act := moves u (by omega) hi
    obtain ⟨w,hw,aw,ed⟩ := g.localFire.parent_A (by omega) act hp ap
    have le := ih (u := u-1) (by omega) (by omega) hw aw (by omega)
    have pbit : parity p = 1 - parity w := by
      rcases ed with ⟨hh,rfl|rfl|rfl⟩ | ⟨hh,rfl|rfl|rfl⟩ <;>
        simp only [parity,X,Y,Z] at hh ⊢ <;> omega
    unfold up at act
    have := (edge_A ed).2.2 (by omega)
    have yp := (ids p).2.2.1
    have yw := (ids w).2.2.1
    omega

private theorem timeForPath {x : Frame} {i : Int} {j : Int} {m : Int} {k : Int} (h : x.Run) (pr : x.Projections) (times : x.Timing i j m k)
    (four : 4 ≤ x.M) : i+2 ≤ x.t-1 := by
  have pos := h.pos
  have lt := h.lt
  have lo := times.firstA.lo
  have hi := times.firstA.hi
  have va := times.firstA.value
  have ma := h.stepA.bounds (l := i) (r := x.t) (by omega) hi (by omega)
  have mb := h.stepB.bounds (l := x.s) (r := x.t) (by omega) (by omega) (by omega)
  obtain ⟨a,b,c⟩ := h.stalls
  have bound := pr.stopped x.t x.t x.t lt (by omega) lt (by omega) lt (by omega) a b c
  have mm : 0 ≤ mismatch (x.C x.t%2) (x.p x.t) := by unfold mismatch; split <;> omega
  unfold Frame.M at four
  unfold Frame.p bit at *
  omega

private theorem stallPair {x : Frame} {i : Int} {j : Int} {m : Int} {k : Int} (h : x.Run) (times : x.Timing i j m k) :
    x.A i = x.A (i-1) ∧ x.A (i+1) = x.A i := by
  have time := times.late
  have pos := h.pos
  have lo := times.firstB.lo
  have jk := times.jk
  have ki := times.ki
  have prev := times.firstA.before (i-1) (by omega) (by omega)
  have par := h.stepA.fresh _ (by omega) (by omega) prev
  have st := times.firstA.stop
  refine ⟨st,?_⟩
  rcases h.stepA.move (i+1) (by omega) (by omega) with move | move
  · unfold idle at move
    rwa [Int.add_sub_cancel] at move
  · have next := h.stepA.fresh _ (by omega) (by omega) move
    unfold up at move
    rw [Int.add_sub_cancel] at move
    unfold idle at st
    unfold bit at *
    omega

/-- A last restart of A forces a single A,F corner at r. The five rises
on that turn consume the entire available surplus. Thus F cannot rise
again up to s. The one-site bound at s then forces the terminal slack
to vanish and leaves enough time for the delayed path. -/
private theorem noRestartA {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} {i : Int} {j : Int} {m : Int} {k : Int} {V : Int} {q : Int} (g : Geometry x R fire due) (h : x.Run)
    (pr : x.Projections) (times : x.Timing i j m k) (st : Stops x fire i j k V)
    (z : Tight x R) (tail : Tail x q) (wide : PairA x fire k) {r : Int}
    (lo : q < r-1) (hi : r ≤ x.s) (old : idle x.A (r-1))
    (moves : ∀ u, r ≤ u → u ≤ x.s → up x.A u) : False := by
  have rng := tail.rng
  have lt := h.lt
  have time := z.time
  have br := steadyB g h z tail (u := r) (by omega) hi
  have bp := steadyB g h z tail (u := r-1) lo (by omega)
  have stB : idle x.B r := br.trans bp.symm
  have act := moves r (by omega) hi
  have corner := fun p f a => restartA g h z.zero (by omega) hi old act stB (p := p) f a
  obtain ⟨p,fp,ap⟩ := (g.maxima r (by omega) (by omega)).1
  have fr := (corner p fp ap).2
  have equal : x.p x.s = 1 ∧ x.F x.s = x.F r := by
    have high := g.high (r-1) (by omega) (by omega)
    have delta := z.surplus
    have tight := z.cap
    have near := tightC g h z tail (u := r-1) (by omega) (by omega)
    have ra := advances (J := x.A) (l := r-1) (r := x.s) (by omega)
      (fun w wl wh => moves w (by omega) wh)
    have rd := advances (J := x.D) (l := r-1) (r := x.s) (by omega)
      (fun w wl wh => tail.actD w (by omega) wh)
    have re := advances (J := x.E) (l := r-1) (r := x.s) (by omega)
      (fun w wl wh => tail.actE w (by omega) wh)
    have mf := h.stepF.bounds (by omega) hi (by omega)
    unfold up at fr
    unfold Frame.H Frame.p bit at *
    omega
  obtain ⟨ps,fs⟩ := equal
  have pf := z.parF
  have pa := h.stepA.fresh _ h.pos (by omega) z.actA
  change x.A x.s % 2 = x.p x.s at pa
  have lag := @alongA x R fire due g r (by omega)
    (fun u hu us => moves u (by omega) us)
    (fun y fy ay => (corner y fy ay).1.trans fs.symm)
  let w := (x.F x.s - x.A x.s)/2
  have one : ∀ y, fire y x.s → A y = x.A x.s → Y y = w := by
    intro y fy ay
    have low := lag hi (Int.le_refl _) fy ay
    have id := (ids y).2.2.1
    have cap := g.localFire.cap (by omega) fy
    unfold w
    omega
  have narrow : ¬PairA x fire x.s := by
    rintro ⟨y,v,fy,ay,fv,av,ne⟩
    exact ne (site_ext_A (g.localFire.cap (by omega) fy).1 (g.localFire.cap (by omega) fv).1
      (ay.trans av.symm) ((one _ fy ay).trans (one _ fv av).symm))
  have proj := st.atS z.stB z.stF z.actC z.actD z.actE (fun _ => narrow)
  have aa := z.actA
  unfold up at aa
  rw [if_neg (by omega)] at proj
  have bound : x.B x.t = x.B x.s ∧ R (x.t-1) = 0 ∧ x.F x.s = x.s + x.ε - 2 ∧
      4 ≤ x.M := by
    have mono := h.stepB.bounds (l := x.s) (r := x.t) (by omega) (by omega) (by omega)
    have cn := h.stepC.bounds (l := 0) (r := x.s) (by omega) (by omega) (by omega)
    have cb := h.baseC
    have fn := h.stepF.restart_cap h.pos lt z.stF (h.runF _ (by omega) (by omega)) h.baseF
    have surplus := z.surplus
    have tight := z.cap
    have odd := z.odd
    have nn := g.nonneg (x.t-1) (by omega) (by omega)
    have tm := z.terminal
    unfold Frame.H at surplus
    unfold Frame.M
    omega
  obtain ⟨stay,none,lateF,four⟩ := bound
  have gap : r = x.s - 2 := by
    have moved := h.stepF.fresh _ (by omega) (by omega) fr
    have base := h.baseF
    have limit := h.stepF.bounds (l := 0) (r := r) (by omega) (by omega) (by omega)
    have halt := z.stF
    have ne : r ≠ x.s := by
      intro eq
      rw [eq] at fr
      unfold up idle at *
      omega
    unfold Frame.p bit at *
    omega
  have late := timeForPath h pr times four
  have before := times.firstB.lo
  have jk := times.jk
  have ki := times.ki
  have zero : R (i+2) = 0 := by
    have := g.nonneg (i+2) (by omega) (by omega)
    have := g.mono _ _ (by omega) late (by omega)
    omega
  have runA : ∀ u, x.s-2 ≤ u → u < i → x.A u = x.A x.s + (u-x.s) := by
    intro u lu ui
    by_cases soon : u ≤ x.s
    · have := advances soon (fun v vu vs => moves v (by omega) vs)
      omega
    exact times.firstA.prefix (by omega) ui
  apply no_singleton (s := x.s) (i := i) (k := k) (w := w) g.localFire
    (g.outputs _ (by omega) (by omega) zero) ⟨time,by omega,ki⟩ _ one wide _ runA
    (stallPair h times)
  · intro u su ui
    have := h.stepB.bounds (by omega) su (by omega)
    have := h.stepB.bounds (l := u) (r := x.t) (by omega) (by omega) (by omega)
    omega
  · intro u su ui
    have := h.stepC.bounds (by omega) su (by omega)
    have := h.stepD.bounds (l := 0) (r := x.s) (by omega) (by omega) (by omega)
    have := z.cap
    have := g.baseD
    have := h.eps
    omega
  · have := runA r (by omega) (by omega)
    have := h.stepA.bounds (l := 0) (r := r-1) (by omega) (by omega) (by omega)
    have := h.eps
    have := g.baseA
    unfold up at act
    omega
  · intro y fy ay
    have low := lag (u := x.s-1) (by omega) (by omega) fy ay
    have id := (ids y).2.2.1
    have cap := (g.localFire.cap (by omega) fy).1
    unfold w
    omega

private theorem uninterrupted {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} {i : Int} {j : Int} {m : Int} {k : Int} {V : Int} {q : Int} (g : Geometry x R fire due) (h : x.Run)
    (pr : x.Projections) (times : x.Timing i j m k) (st : Stops x fire i j k V)
    (z : Tight x R) (tail : Tail x q) : ∀ u, q < u → u ≤ x.s → up x.A u := by
  have lt := h.lt
  have rng := tail.rng
  have wide : PairA x fire k := by
    apply Classical.byContradiction
    intro absent
    have := st.atK absent
    have := times.three
    have := times.firstB.lo
    omega
  obtain ⟨l,lo,hi,prev,after⟩ := latest (u := q) (v := x.s) (by omega) (idle x.A)
  have run (u : Int) (lu : l < u) (us : u ≤ x.s) :=
    (h.stepA.move u (by omega) (by omega)).resolve_left (after u lu us)
  by_cases start : l = q
  · exact start ▸ run
  have stop := prev (by omega)
  have strict : l < x.s := by
    by_cases eq : l = x.s
    · rw [eq] at stop
      have := z.actA
      unfold idle up at *
      omega
    omega
  exact False.elim (noRestartA g h pr times st z tail wide (r := l+1)
    (by omega) (by omega) (by rw [Int.add_sub_cancel]; exact stop)
    (fun u lu us => run u (by omega) us))

/-- With no earlier D,E stall the simultaneous A,D run is too long
even for one A maximizer. This case needs no projection at turn zero. -/
private theorem noZero {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} (g : Geometry x R fire due) (h : x.Run) (z : Tight x R)
    (ra : x.A x.s = x.A 0 + (x.s-0)) (rd : x.D x.s = x.D 0 + (x.s-0)) : False := by
  have pos := h.pos
  have lt := h.lt
  have a := g.baseA
  have d := g.baseD
  have tm := z.terminal
  have nn := g.nonneg (x.t-1) (by omega) (by omega)
  have mon := h.stepB.bounds (l := x.s) (r := x.t) (by omega) (by omega) (by omega)
  obtain ⟨u,v,p,hu,hv,hp,_,eq⟩ := siteA g (u := x.s) (by omega) (by omega)
  omega

/-- Combine the layer and projection estimates with the local geometric
hypotheses. The stall choices and both restart arguments are internal. -/
theorem exclude {x : Frame} {R : Height} {fire : Site → Int → Prop} {due : Site → Int → Prop} {i : Int} {j : Int} {m : Int} {k : Int} {V : Int} (g : Geometry x R fire due) (h : x.Run) (pr : x.Projections)
    (times : x.Timing i j m k) (st : Stops x fire i j k V)
    (f : idle x.F x.s) (d : up x.D x.s) (e : up x.E x.s)
    (est : (x.data i j k R V).Estimates) : False := by
  have pos := h.pos
  have lt := h.lt
  have bj := times.firstB.lo
  have jk := times.jk
  have ki := times.ki
  have it := times.firstA.hi
  have run := Frame.timing_run h times (R := R)
    ⟨g.nonneg _ (by omega) (by omega),g.mono _ _ (by omega) (by omega) (by omega)⟩ V
  obtain ⟨z,endI⟩ := classify g h st f d e run est
  obtain ⟨q,tail⟩ := tailExists h z
  have rng := tail.rng
  have acts := uninterrupted g h pr times st z tail
  have ra := advances (l := q) (r := x.s) (by omega) acts
  have rd := advances (l := q) (r := x.s) (by omega) tail.actD
  have re := advances (l := q) (r := x.s) (by omega) tail.actE
  by_cases eq : q = 0
  · subst q
    exact noZero g h z ra rd
  have qp : 0 < q := by omega
  have actD := noD g h z tail times.firstA.lo it endI qp
  have lastE := (tail.stall qp).resolve_left (by
    intro dd
    unfold up at actD
    unfold idle at dd
    omega)
  have proj := st.atE q qp rng.2 lastE (tail.actE _ (by omega) (by omega))
    z.actA z.stB z.actC d e f z.odd
  have time := z.time
  refine Last.no_last_E x.A x.B x.C x.D x.E x.F x.ε x.s q h.eps time rng
    (lastSteps h.stepA lt) (lastSteps h.stepB lt) (lastSteps h.stepF lt)
    g.widthAD ra rd re (acts _ (by omega) (by omega)) (fun _ => actD)
    g.baseA g.baseB h.baseF g.first (siteA g (by omega) (by omega))
    (fun _ => siteC g (by omega) (by omega))
    (fun u lo hi => (h.stepB.bounds lo hi (by omega)).1) ?_
    z.stB f z.odd (h.stepD.fresh _ pos (by omega) d) z.parF
    (fun _ => lastE) (fun _ => g.oppBE q qp (by omega)) ?_ z.cap proj
  · intro _
    have := h.stepC.bounds (l := q-1) (r := x.s) (by omega) (by omega) (by omega)
    omega
  · intro _ old act ib iff'
    obtain ⟨p,hp,ap⟩ := (g.maxima (q+1) (by omega) (by omega)).1
    have prev : idle x.A (q+1-1) := by rw [Int.add_sub_cancel]; exact old
    have af := (restartA g h z.zero (by omega) (by omega) prev act ib hp ap).2
    unfold Last.idle at iff'
    unfold up at af
    omega

end Bio.hexagonal_grid_firefighter_one_per_turn.FirstReturn.Chronology.Finish

/- Section 35. EStop -/

/-!
# Stopping E before the other five directions

Use the C,D corner at s. The mismatch at B appears twice, in both
the A and C capacities. The rise of E just after q fixes its parity
at the earlier stop. All quantities passed to Last.Stopped are adjusted.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

open FirstReturn FirstReturn.Chronology

private theorem stopped_of_bound {a b c d e f eq s r p : ℤ}
    (pa : a%2 = r) (pb : b%2 = 1) (pc : c%2 = r)
    (pd : d%2 = r) (pe : eq%2 = p) (pf : f%2 = r)
    (bd : 2*a-b+c+d-e+eq+1-3*r+p ≤ 2*s) :
    Last.Stopped a b c d e f eq s r p := by
  let L := 6 + (a - 1 + (1-r)) + (b-1) + (c - 1 + (1-r)) +
    (d - 1 - (1-r)) + (eq+p) + (f-r)
  refine ⟨L/2-s,?_,?_⟩ <;> unfold L <;> omega

set_option maxHeartbeats 700000 in
private theorem earlier_E_packet {R : Finset V} {d : V → ℕ} (g : Best R d) (w : Wheel) {m n : ℕ} (le : m ≤ n)
    (stop : ¬ (U R m w.E).Nonempty)
    (a : (U R n w.A).Nonempty) (b : ¬ (U R n w.B).Nonempty)
    (c : (U R n w.C).Nonempty) (du : (U R n w.D).Nonempty)
    (f : ¬ (U R n w.F).Nonempty) :
    6 + riseCharge (H R (n+1)) ((n+1)%2) w.A w.F w.B +
      stallCharge (H R (n+1)) w.B +
      riseCharge (H R (n+1)) ((n+1)%2) w.C w.D w.B +
      riseCharge (H R (n+1)) ((n+1)%2) w.D w.C w.E + 2 +
      stallCharge (H R (m+1)) w.E + stallCharge (H R (n+1)) w.F ≤ 2*((n:ℤ)+1) := by
  let τ := fun z => if z = w.E then m else n
  have lim (z : Dir) : τ z ≤ n := by unfold τ; split <;> omega
  have pa := w.oneA R τ (lim w.A)
  have pb := w.oneB R τ (lim w.B)
  have pcd := w.pairCD R τ (le_refl n) (by simp [τ,w.ne]) (by simp [τ,w.ne]) c du
  have pe := w.oneE R τ (lim w.E)
  have pf := w.oneF R τ (lim w.F)
  rw [show τ w.A = n by simp [τ,w.ne], charge, if_pos a] at pa
  rw [show τ w.B = n by simp [τ,w.ne], charge, if_neg b] at pb
  rw [charge, if_pos c, charge, if_pos du] at pcd
  rw [show τ w.E = m by simp [τ], charge, if_neg stop] at pe
  rw [show τ w.F = n by simp [τ,w.ne], charge, if_neg f] at pf
  have ab := pa.join pb (by simp [w.ne])
  have ef := pe.join pf (by simp [w.ne])
  have all := (ab.join pcd (by simp [w.ne])).join ef (by simp [w.ne])
  have bound := all.budget_three g.toClock g.budget (fun z _ => lim z) (Or.inl (by simp [w.ne]))
  omega

set_option maxHeartbeats 700000 in
theorem atE_actual {R : Finset V} {w : Wheel} {d : V → ℕ} {s : ℤ} {t : ℤ} (g : Best R d) (h : (w.frame R s t).Run) :
    let x := w.frame R s t
    ∀ q, 0 < q → q < x.s → idle x.E q → up x.E (q+1) →
    up x.A x.s → idle x.B x.s → up x.C x.s → up x.D x.s →
    up x.E x.s → idle x.F x.s → x.B x.s%2 = 1 →
    Last.Stopped (x.A x.s) (x.B x.s) (x.C x.s) (x.D x.s) (x.E x.s)
      (x.F x.s) (x.E q) x.s (x.p x.s) (x.p q) := by
  dsimp only
  intro q qp qs stop next a b c du _ f odd
  have sp := h.pos
  have st := h.lt
  have pa := h.stepA.fresh _ sp st.le a
  have pc := h.stepC.fresh _ sp st.le c
  have pd := h.stepD.fresh _ sp st.le du
  have pe := h.stepE.prev_parity qp.le (qs.trans st) next
  have pf := h.stepF.prev_parity sp.le st (h.runF _ (by omega) (by omega))
  apply stopped_of_bound pa odd pc pd pe pf
  obtain ⟨m,rfl⟩ := pos_turn qp
  obtain ⟨n,rfl⟩ := pos_turn (show 0 < s from sp)
  have bound := earlier_E_packet g w (m := m) (n := n)
    (by change (m:ℤ)+1 < (n:ℤ)+1 at qs; omega) (idle_line.mp stop)
    (up_line.mp a) (idle_line.mp b) (up_line.mp c) (up_line.mp du) (idle_line.mp f)
  have nn (i : Dir) : 0 ≤ miss (H R (n+1)) ((n+1)%2) i := by unfold miss; split <;> omega
  have mc := nn w.C
  have md := nn w.D
  have me := nn w.E
  have mf := nn w.F
  have e : -w.eps % 2 = w.eps % 2 := by omega
  have mb := mismatch_eq (H R (n+1)) (n+1) w.B _ _ e
  rw [Nat.cast_add, Nat.cast_one] at mb
  simp only [Wheel.frame, line, bit, show ((n:ℤ)+1).toNat = n+1 by omega,
    show ((m:ℤ)+1).toNat = m+1 by omega] at odd pe pf ⊢
  rw [odd] at mb
  unfold mismatch at mb
  cases hs : w.s <;>
    simp [stallCharge,riseCharge,sign,Wheel.eps,hs] at bound odd pe pf mb ⊢ <;>
    split at mb <;> omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 36. Proj4 -/

/-!
# The two independent stopping estimates of the chronology argument

For either orientation the terms are expressed in adjusted coordinates.
All four stopping times are actual times of the same finite game.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open FirstReturn FirstReturn.Chronology

private theorem chargeCDE {R : Finset V} {w : Wheel} {d : V → ℕ} {s : ℕ} {i : ℕ} {j : ℕ} {k : ℕ} {n : ℕ} (g : Best R d) (sn : s ≤ n) (a : i ≤ n) (b' : j ≤ n) (c : k ≤ n)
    (fa : ¬(U R s w.F).Nonempty) (aa : ¬(U R i w.A).Nonempty) (bb : ¬(U R j w.B).Nonempty)
    (dd : (U R k w.D).Nonempty) (ee : (U R k w.E).Nonempty) :
    6 + stallCharge (H R (s+1)) w.F + stallCharge (H R (i+1)) w.A +
      stallCharge (H R (j+1)) w.B + charge R k w.C w.B w.D +
      riseCharge (H R (k+1)) ((k+1)%2) w.D w.C w.E +
      riseCharge (H R (k+1)) ((k+1)%2) w.E w.D w.F +
      (if (U R k w.C).Nonempty then 4 else 2) ≤ 2*((n:ℤ)+1) := by
  have game := stops_game g sn a b' c fa aa bb
  have rd := charge_active R k w.D w.C w.E dd
  have re := charge_active R k w.E w.D w.F ee
  rw [charge,if_pos dd] at rd
  rw [charge,if_pos ee] at re
  by_cases cc : (U R k w.C).Nonempty
  · have tri := capacity_triple (wave_legal R k Finset.univ) _ _ _ _ _ w.cd w.de
      w.bc.symm w.ef (by simp [w.ne]) (by simp [w.ne]) (by simp [w.ne]) cc dd ee
    have rc := charge_active R k w.C w.B w.D cc
    rw [show cap2 (H R (k+1)) ((k+1)%2) w.C w.B w.D =
        cap2 (H R (k+1)) ((k+1)%2) w.C w.D w.B by unfold cap2; omega] at rc
    rw [if_pos cc]
    omega
  · have pair := capacity_pair (wave_legal R k Finset.univ) _ _ _ _ w.de
      w.cd.symm w.ef (by simp [w.ne]) (by simp [w.ne]) dd ee
    rw [show cap2 (H R (k+1)) ((k+1)%2) w.D w.E w.C =
        cap2 (H R (k+1)) ((k+1)%2) w.D w.C w.E by unfold cap2; omega] at pair
    rw [Finset.not_nonempty_iff_eq_empty.mp cc,Finset.empty_union] at game
    rw [charge,if_neg cc,still_cost cc,if_neg cc]
    omega

private theorem proj_clock {R : Finset V} {w : Wheel} {s t k : ℤ} (h : (w.frame R s t).Run) (l : s < k) (r : k ≤ t) :
    let x := w.frame R s t
    x.D k = x.D s + (k-s) ∧ x.E k = x.E s + (k-s) ∧ x.F k = x.F s + (k-s) ∧
    x.F s % 2 = x.p s := by
  obtain ⟨a,b',c⟩ := h.outer (q := k) l.le r
  have pos : 0 < s := h.pos
  have lt : s < t := h.lt
  exact ⟨a,b',c,h.stepF.prev_parity (s := s) pos.le lt (h.runF (s+1) (by change s < s+1; omega) (by change s+1 ≤ t; omega))⟩

theorem miss_nonnegative (H : Dir → ℕ) (p : ℕ) (i : Dir) : 0 ≤ miss H p i := by
  unfold miss
  split <;> omega

set_option maxHeartbeats 1500000 in
theorem projection_actual {R : Finset V} {w : Wheel} {d : V → ℕ} {s t : ℤ} (g : Best R d) (h : (w.frame R s t).Run)
    (f : idle (w.frame R s t).F s) : (w.frame R s t).Projections := by
  have pos : 0 < s := h.pos
  obtain ⟨s,rfl⟩ := pos_turn pos
  have fs := idle_line.mp f
  have e : -w.eps % 2 = w.eps % 2 := by omega
  constructor
  · intro i j k li hi lj hj lk hk a b' c
    simp only [Wheel.frame] at li hi lj hj lk hk
    obtain ⟨i,rfl⟩ := pos_turn (show 0 < i by omega)
    obtain ⟨j,rfl⟩ := pos_turn (show 0 < j by omega)
    obtain ⟨k,rfl⟩ := pos_turn (show 0 < k by omega)
    have dd := up_line.mp (h.runD _ lk hk)
    have ee := up_line.mp (h.runE _ lk hk)
    have z := chargeCDE (n := max (max i j) k) g (by omega) (by omega) (by omega)
      (by omega) fs (idle_line.mp a) (idle_line.mp b') dd ee
    rw [charge,if_neg (idle_line.mp c),if_neg (idle_line.mp c)] at z
    have eq := proj_clock h lk hk
    have mc := mismatch_eq (H R (k+1)) (k+1) w.C _ _ e
    rw [Nat.cast_add,Nat.cast_one] at mc
    have md := miss_nonnegative (H R (k+1)) ((k+1)%2) w.D
    have me := miss_nonnegative (H R (k+1)) ((k+1)%2) w.E
    have mf := miss_nonnegative (H R (k+1)) ((k+1)%2) w.F
    simp only [Wheel.frame,line,Frame.p,bit,
      show ∀ l : ℕ, ((l:ℤ)+1).toNat = l+1 from fun _ => by omega] at eq ⊢
    rw [mc]
    cases hs : w.s <;> simp [stallCharge,riseCharge,sign,Wheel.eps,hs] at z eq ⊢ <;> omega
  · intro i j k li hi lj hj km a b' c
    simp only [Wheel.frame] at li hi lj hj
    have lk : (s:ℤ)+1 < k := by omega
    have hk : k ≤ t := by omega
    obtain ⟨i,rfl⟩ := pos_turn (show 0 < i by omega)
    obtain ⟨j,rfl⟩ := pos_turn (show 0 < j by omega)
    obtain ⟨k,rfl⟩ := pos_turn (show 0 < k by omega)
    have dd := up_line.mp (h.runD _ lk hk)
    have ee := up_line.mp (h.runE _ lk hk)
    have z := chargeCDE g (by omega) (by omega) (by omega) (le_refl k)
      fs (idle_line.mp a) (idle_line.mp b') dd ee
    rw [charge,if_pos (up_line.mp c),if_pos (up_line.mp c)] at z
    have eq := proj_clock h lk hk
    have mb := mismatch_eq (H R (k+1)) (k+1) w.B _ _ e
    rw [Nat.cast_add,Nat.cast_one] at mb
    have mc := miss_nonnegative (H R (k+1)) ((k+1)%2) w.C
    have md := miss_nonnegative (H R (k+1)) ((k+1)%2) w.D
    have me := miss_nonnegative (H R (k+1)) ((k+1)%2) w.E
    have mf := miss_nonnegative (H R (k+1)) ((k+1)%2) w.F
    simp only [Wheel.frame,line,Frame.p,bit,
      show ∀ l : ℕ, ((l:ℤ)+1).toNat = l+1 from fun _ => by omega] at eq ⊢
    rw [mb]
    cases hs : w.s <;> simp [stallCharge,riseCharge,sign,Wheel.eps,hs] at z eq ⊢ <;> omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 37. Center -/

/-!
Projection inequalities for a proposed last stall of the middle direction.
All stops are actual turns of the burn process. We express the resulting
bounds in the signed coordinates of the chronology argument.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

open FirstReturn.Chronology

namespace Middle

private theorem index (n : ℕ) : ((n : ℤ)+1).toNat = n+1 := by omega

private theorem nonneg (h : Dir → ℕ) (p : ℕ) (j : Dir) : 0 ≤ miss h p j := by
  unfold miss
  split <;> omega

/-- Three stalls with the same sign cover all three first neighbors. -/
private theorem same {R : Finset V} {d : V → ℕ} {s : ℤ} {i : ℤ} {j : ℤ} (w : Wheel) (g : Best R d) (pos : 0 < s) (si : s < i) (sj : s < j)
    (a : idle (line R w.A (-w.eps)) i) (c : idle (line R w.C (-w.eps)) j)
    (e : idle (line R w.E w.eps) s) :
    line R w.A (-w.eps) i + line R w.C (-w.eps) j + line R w.E w.eps s + 4 ≤ 2*max i j := by
  obtain ⟨m,rfl⟩ := pos_turn pos
  obtain ⟨u,rfl⟩ := pos_turn (pos.trans si)
  obtain ⟨v,rfl⟩ := pos_turn (pos.trans sj)
  let τ := fun z => if z = w.A then u else if z = w.C then v else m
  have lim (z : Dir) : τ z ≤ max u v := by unfold τ; split_ifs <;> omega
  have pa := w.oneA R τ (lim w.A)
  have pc := w.oneC R τ (lim w.C)
  have pe := w.oneE R τ (lim w.E)
  rw [show τ w.A = u by simp [τ], charge, if_neg (idle_line.mp a)] at pa
  rw [show τ w.C = v by simp [τ,w.ne], charge, if_neg (idle_line.mp c)] at pc
  rw [show τ w.E = m by simp [τ,w.ne], charge, if_neg (idle_line.mp e)] at pe
  have ac := pa.join pc (by simp [w.ne])
  have ace := ac.join pe (by simp [w.ne])
  have bd := ace.budget_three g.toClock g.budget (fun z _ => lim z) (Or.inr ⟨w.s,by
    intro z
    have := w.ij
    have := w.ik
    have := w.jk
    have cases : z = w.i ∨ z = w.j ∨ z = w.k := by omega
    rcases cases with rfl | rfl | rfl <;> simp [Wheel.A,Wheel.C,Wheel.E]⟩)
  simp only [line,index]
  cases hs : w.s <;>
    simp [stallCharge, sign, Wheel.eps, hs] at bd ⊢ <;> omega

/-- Stop E at s, the two stationary directions A,B at i,j and C at q.
The C charge covers both a tie and a rise. Reflection handles the other end. -/
private theorem early {R : Finset V} {d : V → ℕ} {s : ℤ} {i : ℤ} {j : ℤ} {q : ℤ} (w : Wheel) (g : Best R d) (pos : 0 < s)
    (si : s < i) (sj : s < j) (eq : q = max i j)
    (a : idle (line R w.A (-w.eps)) i) (b : idle (line R w.B (-w.eps)) j)
    (e : idle (line R w.E w.eps) s) :
    (idle (line R w.C (-w.eps)) q →
      line R w.A (-w.eps) i + line R w.B (-w.eps) j + line R w.C (-w.eps) q +
        line R w.E w.eps s + 5 ≤ 2*q) ∧
    (up (line R w.C (-w.eps)) q →
      line R w.A (-w.eps) i + line R w.B (-w.eps) j + line R w.E w.eps s +
        2*line R w.C (-w.eps) q - line R w.B (-w.eps) q - line R w.D w.eps q + 3 ≤ 2*q) := by
  obtain ⟨m,rfl⟩ := pos_turn pos
  obtain ⟨u,rfl⟩ := pos_turn (pos.trans si)
  obtain ⟨v,rfl⟩ := pos_turn (pos.trans sj)
  obtain ⟨n,rfl⟩ := pos_turn (show 0 < q by omega)
  let τ := fun z => if z = w.A then u else if z = w.B then v else if z = w.E then m else n
  have lim (z : Dir) : τ z ≤ n := by unfold τ; split_ifs <;> omega
  have pa := w.oneA R τ (lim w.A)
  have pb := w.oneB R τ (lim w.B)
  have pe := w.oneE R τ (lim w.E)
  have pc := w.oneC R τ (lim w.C)
  rw [show τ w.A = u by simp [τ], charge, if_neg (idle_line.mp a)] at pa
  rw [show τ w.B = v by simp [τ,w.ne], charge, if_neg (idle_line.mp b)] at pb
  rw [show τ w.E = m by simp [τ,w.ne], charge, if_neg (idle_line.mp e)] at pe
  rw [show τ w.C = n by simp [τ,w.ne], charge] at pc
  have ab := pa.join pb (by simp [w.ne])
  have ec := pe.join pc (by simp [w.ne])
  have all := ab.join ec (by simp [w.ne])
  have bd := all.budget_three g.toClock g.budget (fun z _ => lim z) (Or.inl (by simp [w.ne]))
  constructor
  · intro c
    rw [if_neg (idle_line.mp c)] at bd
    simp only [line,index]
    cases hs : w.s <;>
      simp [stallCharge, sign, Wheel.eps, hs] at bd ⊢ <;> omega
  · intro c
    rw [if_pos (up_line.mp c)] at bd
    have mb := nonneg (H R (n+1)) ((n+1)%2) w.B
    have md := nonneg (H R (n+1)) ((n+1)%2) w.D
    simp only [line,index]
    cases hs : w.s <;>
      simp [stallCharge, riseCharge, sign, Wheel.eps, hs] at bd ⊢ <;> omega

/-- When E stops at s only D and F pay active charges at the terminal
turn. Mismatches are nonnegative and we can discard them. -/
private theorem last {R : Finset V} {d : V → ℕ} {s : ℤ} {t : ℤ} (w : Wheel) (g : Best R d) (pos : 0 < s) (st : s < t)
    (e : idle (line R w.E w.eps) s)
    (a : idle (line R w.A (-w.eps)) t) (b : idle (line R w.B (-w.eps)) t)
    (c : idle (line R w.C (-w.eps)) t) (ud : up (line R w.D w.eps) t)
    (uf : up (line R w.F w.eps) t) :
    line R w.B (-w.eps) t + 2*line R w.D w.eps t + 2*line R w.F w.eps t -
      2*line R w.E w.eps t + line R w.E w.eps s - 3 ≤ 2*t := by
  obtain ⟨m,rfl⟩ := pos_turn pos
  obtain ⟨n,rfl⟩ := pos_turn (pos.trans st)
  let τ := fun z => if z = w.E then m else n
  have lim (z : Dir) : τ z ≤ n := by unfold τ; split <;> omega
  have pa := w.oneA R τ (lim w.A)
  have pb := w.oneB R τ (lim w.B)
  have pc := w.oneC R τ (lim w.C)
  have pd := w.oneD R τ (lim w.D)
  have pe := w.oneE R τ (lim w.E)
  have pf := w.oneF R τ (lim w.F)
  rw [show τ w.A = n by simp [τ,w.ne], charge, if_neg (idle_line.mp a)] at pa
  rw [show τ w.B = n by simp [τ,w.ne], charge, if_neg (idle_line.mp b)] at pb
  rw [show τ w.C = n by simp [τ,w.ne], charge, if_neg (idle_line.mp c)] at pc
  rw [show τ w.D = n by simp [τ,w.ne], charge, if_pos (up_line.mp ud)] at pd
  rw [show τ w.E = m by simp [τ], charge, if_neg (idle_line.mp e)] at pe
  rw [show τ w.F = n by simp [τ,w.ne], charge, if_pos (up_line.mp uf)] at pf
  have ab := pa.join pb (by simp [w.ne])
  have abc := ab.join pc (by simp [w.ne])
  have de := pd.join pe (by simp [w.ne])
  have def' := de.join pf (by simp [w.ne])
  have all := abc.join def' (by simp [w.ne])
  have bd := all.budget_three g.toClock g.budget (fun z _ => lim z) (Or.inl (by simp [w.ne]))
  have ma := nonneg (H R (n+1)) ((n+1)%2) w.A
  have mc := nonneg (H R (n+1)) ((n+1)%2) w.C
  have me := nonneg (H R (n+1)) ((n+1)%2) w.E
  simp only [line,index]
  cases hs : w.s <;>
    simp [stallCharge, riseCharge, sign, Wheel.eps, hs] at bd ⊢ <;> omega

end Middle

/-- Every possible central restart on the actual six fronts satisfies the
projection inputs of the chronology argument. -/
theorem center_actual {R : Finset V} {d : V → ℕ} {s t : ℤ} {w : Wheel}
    (g : Best R d) (h : (w.frame R s t).Run) (e : idle (w.frame R s t).E s) :
    (w.frame R s t).Center := by
  have pos : 0 < s := h.pos
  have st : s < t := h.lt
  constructor
  · intro i m si _ sm _ a c
    exact Middle.same w g pos si sm a c e
  · have bd := Middle.last w g pos st e h.stalls.1 h.stalls.2.1 h.stalls.2.2
      (h.runD t st le_rfl) (h.runF t st le_rfl)
    have ud := advances st.le h.runD
    have ue := advances st.le h.runE
    have uf := advances st.le h.runF
    simp only [Wheel.frame] at ud ue uf ⊢
    omega
  · intro i j sj ji _ a b c
    exact (Middle.early w g pos (sj.trans ji) sj (max_eq_left ji.le).symm a b e).1 c
  · intro i j q si _ sj _ eq a b c
    exact (Middle.early w g pos si sj eq a b e).2 c
  · intro m j q sm _ sj _ eq c b a
    exact (Middle.early w.revW g pos sm sj eq c b e).2 a

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 38. Approach -/

/-!
# Obtaining an oriented run in the actual game

If all three terminal directions advanced all the way from the origin,
apply the terminal charge with baseline one. Both outside heights already
equal one plus the parity offset there. This also covers returns at turn two.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open FirstReturn FirstReturn.Chronology

theorem low_terminal {R : Finset V} {d : V → ℕ} {n : ℕ} (g : Best R d) (low : FirstLow R n) (w : Wheel) (s : ℤ) :
    (w.frame R s ((n:ℤ)+1)).Terminal (reserve R) :=
  terminal g low w s fun _ le => low.speed g le

theorem earlier {R : Finset V} {w : Wheel} {d : V → ℕ} {n : ℕ} (g : Best R d) (low : FirstLow R n) (tri : ThreeRun R n w)
    (go : ∀ v : ℕ, 0 ≤ v → v ≤ n →
      (U R v w.D).Nonempty ∧ (U R v w.E).Nonempty ∧ (U R v w.F).Nonempty) : False := by
  have hn := low.pos
  have h := w.frame_run low (s := 1) (by omega) (by omega) tri
    (fun v _ hi => go v (by omega) hi)
  have cost := Frame.terminal_bound h (low_terminal g low w 1)
    (reserve_mono R (by omega))
  have init := go 0 le_rfl (by omega)
  have hd := H_move R 0 w.D
  have hf := H_move R 0 w.F
  rw [H_zero,if_pos init.1] at hd
  rw [H_zero,if_pos init.2.2] at hf
  change H R 1 w.D = 1 at hd
  change H R 1 w.F = 1 at hf
  have hn := reserve_nonneg R n
  have he : 0 ≤ w.eps := by unfold Wheel.eps; split <;> omega
  simp only [Wheel.frame,line,Int.add_sub_cancel,Int.toNat_one] at cost
  omega

theorem opp_width {R : Finset V} {d : V → ℕ} {n : ℕ} (g : Best R d) (low : FirstLow R n) {q : ℤ}
    (hi : q ≤ (n:ℤ)+1) (idx : Fin 3) (sign : Bool) (a : ℤ) :
    q ≤ line R (idx,sign) (-a) q + line R (idx,!sign) a q := by
  have h := low.width g (u := q.toNat) (by omega) idx
  cases sign <;> simp only [line,Bool.not_false,Bool.not_true] <;> omega

theorem middle_up {R : Finset V} {w : Wheel} {d : V → ℕ} {n : ℕ} {s : ℤ} (g : Best R d) (low : FirstLow R n)
    (h : (w.frame R s ((n:ℤ)+1)).Run) : up (w.frame R s ((n:ℤ)+1)).E s := by
  have pos : 0 < s := h.pos
  have lt : s < (n:ℤ)+1 := h.lt
  rcases h.stepE.move s pos lt.le with e|e
  · exact (Frame.no_center h (low_terminal g low _ _) (reserve_mono R (by omega))
      (reserve_nonneg R _) (center_actual g h e) (by simp [Wheel.frame,line,H_zero])
      (opp_width g low lt.le w.i w.s _) (opp_width g low lt.le w.k w.s _) e).elim
  · exact e

theorem ordered {R : Finset V} {w : Wheel} {d : V → ℕ} {n : ℕ} {s : ℤ} (g : Best R d) (low : FirstLow R n)
    (h : (w.frame R s ((n:ℤ)+1)).Run) (f : idle (w.frame R s ((n:ℤ)+1)).F s) :
    ∃ i j m k, (w.frame R s ((n:ℤ)+1)).Timing i j m k :=
  Frame.chronology h (low_terminal g low _ _) (reserve_mono R (by omega)) (reserve_nonneg R _)
    (projection_actual g h f) f

theorem reflect_run {R : Finset V} {w : Wheel} {n : ℕ} {s : ℤ} (h : (w.frame R s ((n:ℤ)+1)).Run) :
    (w.revW.frame R s ((n:ℤ)+1)).Run := by
  refine ⟨h.eps,h.pos,h.lt,h.stepC,h.stepB,h.stepA,h.stepF,h.stepE,h.stepD,
    by simp [Wheel.frame,line,H_zero], by simp [Wheel.frame,line,H_zero],
    h.runF,h.runE,h.runD,⟨h.stalls.2.2,h.stalls.2.1,h.stalls.1⟩,?_,?_,w.revW.site_frame _ _ _⟩
  · exact (show 4*s < (w.revW.frame R s ((n:ℤ)+1)).H s by
      rw [Wheel.total_frame,← w.total_frame R s ((n:ℤ)+1)]; exact h.high)
  · exact (show (w.revW.frame R s ((n:ℤ)+1)).H ((n:ℤ)+1) = 4*((n:ℤ)+1) by
      rw [Wheel.total_frame,← w.total_frame R s ((n:ℤ)+1)]; exact h.back)

theorem first_orientation {R : Finset V} {d : V → ℕ} {n : ℕ} (g : Best R d) (low : FirstLow R n) :
    ∃ (w : Wheel) (s : ℤ), (w.frame R s ((n:ℤ)+1)).Run ∧
      idle (w.frame R s ((n:ℤ)+1)).F s := by
  obtain ⟨w,tri⟩ := low.consecutive g le_rfl low.three
  obtain ⟨m,le,st,go⟩ := latestRun R _ _ _ n tri.2.2.2.1 tri.2.2.2.2.1 tri.2.2.2.2.2
  cases m with
  | zero => exact (earlier g low tri go).elim
  | succ m =>
    have h := w.frame_run low (s := (m:ℤ)+1) (by omega) (by omega) tri
      (fun v l r => go v (by omega) r)
    simp only [Nat.succ_ne_zero,Nat.succ_sub_one,false_or] at st
    rcases st with d'|e|f
    · exact ⟨w.revW,_,reflect_run h,idle_line.mpr d'⟩
    · exact (e (up_line.mp (middle_up g low h))).elim
    · exact ⟨w,_,h,idle_line.mpr f⟩

set_option maxHeartbeats 1000000 in
theorem actual_timing {R : Finset V} {d : V → ℕ} {n : ℕ} (g : Best R d) (low : FirstLow R n) :
    ∃ (w : Wheel) (s i j m k : ℤ), let x := w.frame R s ((n:ℤ)+1)
      x.Run ∧ idle x.F s ∧ up x.D s ∧ up x.E s ∧ x.Timing i j m k := by
  obtain ⟨w,s,h,f⟩ := first_orientation g low
  obtain ⟨i,j,m,k,tim⟩ := ordered g low h f
  refine ⟨w,s,i,j,m,k,h,f,?_,middle_up g low h,tim⟩
  rcases h.stepD.move _ h.pos h.lt.le with d'|d'
  · obtain ⟨_,_,_,_,other⟩ := ordered g low (reflect_run h) d'
    exact (Frame.no_tie tim other).elim
  · exact d'

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 39. WidthK -/

/-!
Retaining the actual A row in the projection. At the last C stall the D,E
corner is charged once. At the restart time the active C,D,E triple supplies
two corner savings. Both inequalities retain the cardinality of A exactly.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open FirstReturn.Chronology

private theorem width_index (n : ℕ) : ((n:ℤ)+1).toNat = n+1 := by omega

private theorem miss_lower (f : Dir → ℕ) (p : ℕ) (i : Dir) :
    0 ≤ miss f p i := by
  unfold miss
  split <;> omega

/-- At k the parity loss of the advancing A is offset by the C parity
and its mismatch. This works for both choices of sign. -/
private theorem costK {R : Finset V} {d : V → ℕ} {w : Wheel} (g : Best R d) {l q n : ℕ} (ln : l ≤ n) (qn : q ≤ n)
    (fa : ¬(U R l w.F).Nonempty) (bb : ¬(U R q w.B).Nonempty)
    (aa : (U R n w.A).Nonempty) (cc : ¬(U R n w.C).Nonempty)
    (dd : (U R n w.D).Nonempty) (ee : (U R n w.E).Nonempty) :
    (H R (n+1) w.A : ℤ) + H R (q+1) w.B + H R (n+1) w.D + H R (n+1) w.E -
      H R (n+1) w.F + H R (l+1) w.F ≤ 2*((n:ℤ)+1) + 2*((U R n w.A).card : ℤ) := by
  have bd := stops_open g ln le_rfl qn le_rfl fa bb
  rw [← still_cost cc, Finset.not_nonempty_iff_eq_empty.mp cc,Finset.empty_union] at bd
  have cap := capacity_pair (wave_legal R n Finset.univ) _ _ _ _ w.de w.cd.symm w.ef
    (by simp [w.ne]) (by simp [w.ne]) dd ee
  have rd := charge_active R n w.D w.E w.C dd
  have re := charge_active R n w.E w.D w.F ee
  simp only [charge,if_pos dd,if_pos ee] at rd re
  have raw : 6 + stallCharge (H R (l+1)) w.F + 2 * (b w.A (H R n w.A) : ℤ) +
      stallCharge (H R (q+1)) w.B + stallCharge (H R (n+1)) w.C +
      riseCharge (H R (n+1)) ((n+1)%2) w.D w.E w.C +
      riseCharge (H R (n+1)) ((n+1)%2) w.E w.D w.F + 2 ≤
      2*((n:ℤ)+1) + 2*((U R n w.A).card : ℤ) := by omega
  have ma := H_move R n w.A
  rw [if_pos aa] at ma
  have pa := active_parity (wave_legal R n Finset.univ) w.A aa
  have md := miss_lower (H R (n+1)) ((n+1)%2) w.D
  have me := miss_lower (H R (n+1)) ((n+1)%2) w.E
  have mf := miss_lower (H R (n+1)) ((n+1)%2) w.F
  have mc : -miss (H R (n+1)) ((n+1)%2) w.C ≤
      ((H R (n+1) w.C % 2 : ℕ) : ℤ) - ((n+1)%2 : ℕ) ∧
      ((H R (n+1) w.C % 2 : ℕ) : ℤ) - ((n+1)%2 : ℕ) ≤
        miss (H R (n+1)) ((n+1)%2) w.C := by
    unfold miss
    split <;> omega
  cases hs : w.s <;>
    simp [stallCharge,sign,riseCharge,b,hs] at raw <;> omega

/-- The occupied width at the last C stall before the first A stall. -/
theorem width_K_full {R : Finset V} {d : V → ℕ} {w : Wheel} {s : ℤ} {t : ℤ} {i : ℤ} {j : ℤ} {m : ℤ} {k : ℤ} (g : Best R d) (h : (w.frame R s t).Run)
    (times : (w.frame R s t).Timing i j m k) (fa : idle (w.frame R s t).F s) :
    (w.frame R s t).M + (j-s) - 1 ≤ 2 * ((U R (k-1).toNat w.A).card : ℤ) := by
  have pos : 0 < s := h.pos
  have sj : s < j := times.firstB.lo
  have sk : s < k := sj.trans_le times.jk
  have kt : k ≤ t := times.ki.le.trans times.firstA.hi
  have ak := times.firstA.prefix sk.le times.ki
  have bj := times.firstB.value
  have out := h.outer sk.le kt
  obtain ⟨l,rfl⟩ := pos_turn pos
  obtain ⟨q,rfl⟩ := pos_turn (pos.trans sj)
  obtain ⟨n,rfl⟩ := pos_turn (pos.trans sk)
  have jk := times.jk
  have cost := costK (w := w) (l := l) (q := q) (n := n) g (by omega) (by omega)
    (idle_line.mp fa) (idle_line.mp times.firstB.stop)
    (up_line.mp (times.firstA.before _ sk times.ki)) (idle_line.mp times.lastC)
    (up_line.mp (h.runD _ sk kt)) (up_line.mp (h.runE _ sk kt))
  simp only [Frame.M,Wheel.frame,line,width_index,Int.add_sub_cancel,Int.toNat_natCast]
    at ak bj out ⊢
  omega

theorem width_K {R : Finset V} {d : V → ℕ} {w : Wheel} {s : ℤ} {t : ℤ} {i : ℤ} {j : ℤ} {m : ℤ} {k : ℤ} (g : Best R d) (h : (w.frame R s t).Run)
    (times : (w.frame R s t).Timing i j m k) (fa : idle (w.frame R s t).F s)
    (small : (U R (k-1).toNat w.A).card ≤ 1) :
    (w.frame R s t).M + (j-s) - 1 ≤ 2 := by
  have := width_K_full g h times fa
  omega

/-- At the restart turn stop all six directions. The C,D,E triple pays
two corners. No activity assumption on A is needed. -/
theorem width_S_full {R : Finset V} {d : V → ℕ} {w : Wheel} {s : ℤ} {t : ℤ} (g : Best R d) (h : (w.frame R s t).Run)
    (bb : idle (w.frame R s t).B s) (fa : idle (w.frame R s t).F s)
    (uc : up (w.frame R s t).C s) (ud : up (w.frame R s t).D s)
    (ue : up (w.frame R s t).E s) :
    let x := w.frame R s t
    x.A (s-1) + x.A (s-1)%2 + x.C s + x.E s + 2 - x.B s % 2 - x.F s % 2 ≤
      2*s + 2*((U R (s-1).toNat w.A).card : ℤ) := by
  obtain ⟨n,rfl⟩ := pos_turn (show 0 < s from h.pos)
  have cc := up_line.mp uc
  have dd := up_line.mp ud
  have ee := up_line.mp ue
  have bd := stops_open (w := w) (n := n) g le_rfl le_rfl le_rfl le_rfl
    (idle_line.mp fa) (idle_line.mp bb)
  have cap := capacity_triple (wave_legal R n Finset.univ) _ _ _ _ _ w.cd w.de
    w.bc.symm w.ef (by simp [w.ne]) (by simp [w.ne]) (by simp [w.ne]) cc dd ee
  have rc := charge_active R n w.C w.D w.B cc
  have rd := charge_active R n w.D w.C w.E dd
  have re := charge_active R n w.E w.D w.F ee
  simp only [charge,if_pos cc,if_pos dd,if_pos ee] at rc rd re
  have raw : 6 + stallCharge (H R (n+1)) w.F + 2 * (b w.A (H R n w.A) : ℤ) +
      stallCharge (H R (n+1)) w.B +
      riseCharge (H R (n+1)) ((n+1)%2) w.C w.D w.B +
      riseCharge (H R (n+1)) ((n+1)%2) w.D w.C w.E +
      riseCharge (H R (n+1)) ((n+1)%2) w.E w.D w.F + 4 ≤
      2*((n:ℤ)+1) + 2*((U R n w.A).card : ℤ) := by omega
  have mb := miss_lower (H R (n+1)) ((n+1)%2) w.B
  have mc := miss_lower (H R (n+1)) ((n+1)%2) w.C
  have md := miss_lower (H R (n+1)) ((n+1)%2) w.D
  have me := miss_lower (H R (n+1)) ((n+1)%2) w.E
  have mf := miss_lower (H R (n+1)) ((n+1)%2) w.F
  simp only [Wheel.frame,line,width_index,Int.add_sub_cancel,Int.toNat_natCast]
  cases hs : w.s <;>
    simp [stallCharge,sign,riseCharge,b,Wheel.eps,hs] at raw ⊢ <;> omega

theorem width_S {R : Finset V} {d : V → ℕ} {w : Wheel} {s : ℤ} {t : ℤ} (g : Best R d) (h : (w.frame R s t).Run)
    (bb : idle (w.frame R s t).B s) (fa : idle (w.frame R s t).F s)
    (uc : up (w.frame R s t).C s) (ud : up (w.frame R s t).D s)
    (ue : up (w.frame R s t).E s)
    (small : up (w.frame R s t).A s → (U R (s-1).toNat w.A).card ≤ 1) :
    let x := w.frame R s t
    x.A (s-1) + x.A (s-1)%2 + x.C s + x.E s + 2 - x.B s % 2 - x.F s % 2 ≤
      2*s + (if x.A s = x.A (s-1) then 0 else 2) := by
  apply (width_S_full g h bb fa uc ud ue).trans
  rcases h.stepA.move s h.pos h.lt.le with st | act
  · rw [if_pos (show (w.frame R s t).A s = (w.frame R s t).A (s-1) from st)]
    obtain ⟨n,rfl⟩ := pos_turn (show 0 < s from h.pos)
    simp [Finset.not_nonempty_iff_eq_empty.mp (idle_line.mp st)]
  · have := small act
    unfold up at act
    rw [if_neg (show (w.frame R s t).A s ≠ (w.frame R s t).A (s-1) by omega)]
    omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 40. Shape4 -/

/-!
The first-spread and simultaneous-stall consequences used by the final
case analysis, in the adjusted coordinates of the actual game.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open FirstReturn.Chronology

structure Shape (x : Frame) : Prop where
  first : ¬ (idle x.B 1 ∧ idle x.F 1)
  firstD : idle x.D 1 → up x.B 1 ∧ up x.E 1
  oppBE : ∀ u, 0 < u → u ≤ x.s → idle x.E u → idle x.B u → up x.A u ∧ up x.F u
  oppCF : ∀ u, 0 < u → u ≤ x.s → idle x.C u → idle x.F u → up x.B u
  sepBF : ∀ u, 0 < u → u ≤ x.s → idle x.B u → idle x.F u → up x.D u

theorem shape_actual {R : Finset V} {d : V → ℕ} {w : Wheel} {s : ℤ} {n : ℕ}
    (g : Best R d) (low : FirstLow R n) (h : (w.frame R s ((n:ℤ)+1)).Run) :
    Shape (w.frame R s ((n:ℤ)+1)) := by
  have lt : s < (n:ℤ)+1 := h.lt
  have five : 5 ≤ (Finset.univ.filter fun j => (U R 0 j).Nonempty).card := by
    have z := totalH_step R 0
    rw [show totalH R 0 = 0 by simp [totalH,H_zero],zero_add] at z
    have := first_five g
    omega
  rw [w.count] at five
  constructor
  · rintro ⟨b,f⟩
    rw [if_neg ((idle_line (n := 0)).mp b),if_neg ((idle_line (n := 0)).mp f)] at five
    split_ifs at five <;> omega
  · intro d
    rw [if_neg ((idle_line (n := 0)).mp d)] at five
    refine ⟨(up_line (n := 0)).mpr ?_,(up_line (n := 0)).mpr ?_⟩
    all_goals by_contra bad
    all_goals rw [if_neg bad] at five
    all_goals split_ifs at five <;> omega
  · intro u pos le e b
    change u ≤ s at le
    obtain ⟨m,rfl⟩ := pos_turn pos
    have be := low.opposite_stalls g (u := m) (by omega) w.j w.s
      (idle_line.mp e) (idle_line.mp b)
    rw [w.count,if_neg (idle_line.mp e),if_neg (idle_line.mp b)] at be
    refine ⟨up_line.mpr ?_,up_line.mpr ?_⟩
    all_goals by_contra bad
    all_goals rw [if_neg bad] at be
    all_goals split_ifs at be <;> omega
  · intro u pos le c f
    change u ≤ s at le
    obtain ⟨m,rfl⟩ := pos_turn pos
    have cf := low.opposite_stalls g (u := m) (by omega) w.k w.s
      (idle_line.mp c) (idle_line.mp f)
    rw [w.count,if_neg (idle_line.mp c),if_neg (idle_line.mp f)] at cf
    apply up_line.mpr
    by_contra bad
    rw [if_neg bad] at cf
    split_ifs at cf <;> omega
  · intro u pos le b f
    change u ≤ s at le
    obtain ⟨m,rfl⟩ := pos_turn pos
    exact up_line.mpr (low.separated_stalls g (u := m) (by omega) w
      (idle_line.mp b) (idle_line.mp f))

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 41. SlackSites -/

/-!
The zero-slack interval estimate in the adjusted coordinates of the
final D row. The negative orientation reverses the order of the Y axis.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Wheel

open FirstReturn.Chronology
open Honeycomb.Paths (Site Y)

/-- Connectedness of the D front at every even adjusted splitting turn
before a zero-slack turn. The two input sites are arbitrary actual burns
at the new maximum. -/
theorem intervalD (w : Wheel) (R : Finset V) (s t : ℤ) :
    let x := w.frame R s t
    ∀ u, 0 < u → u ≤ x.s → reserve R (u+1) = 0 → up x.D u → x.p u = 0 →
    ∀ p q, w.fire R p u → Honeycomb.Paths.D p = x.D u →
      w.fire R q u → Honeycomb.Paths.D q = x.D u →
    ∀ y, Y p ≤ y → y ≤ Y q →
      ∃ z, w.fire R z u ∧ Honeycomb.Paths.D z = x.D u ∧ Y z = y := by
  intro x u pos _ zero go parity p q hp topP hq topQ y lo hi
  obtain ⟨n,rfl⟩ := pos_turn pos
  have act : (U R n w.D).Nonempty := (up_line (a := w.eps)).mp go
  have mv := H_move R n w.D
  rw [if_pos act] at mv
  have turn : ((n:ℤ)+1).toNat = n+1 := by omega
  have shift : (n+1)%2 = w.D.2.toNat := by
    change ((n:ℤ)+1+w.eps)%2 = 0 at parity
    cases eq : w.s <;> simp [eps,eq] at parity ⊢ <;> omega
  have clean : slack R (n+2) = 0 := by
    unfold reserve at zero
    rwa [show ((n:ℤ)+1+1).toNat = n+2 by omega] at zero
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  rw [turn] at ha hb
  change Honeycomb.Paths.D _ = line R w.D w.eps _ at topP topQ
  simp only [line,turn,site_D] at topP topQ
  have first : a ∈ U R n w.D := Finset.mem_filter.mpr ⟨ha,by omega⟩
  have last : b ∈ U R n w.D := Finset.mem_filter.mpr ⟨hb,by omega⟩
  have middle : ∃ z ∈ U R n w.D, Y (w.site z) = y := by
    cases eq : w.s <;> simp only [site,eq,Bool.false_eq_true,↓reduceIte,Y] at lo hi ⊢
    · obtain ⟨z,hz,ze⟩ := zero_slack_interval clean shift last first
        (j := w.j) w.ij.symm (1-y) (by omega) (by omega)
      exact ⟨z,hz,by omega⟩
    · exact zero_slack_interval clean shift first last w.ij.symm y lo hi
  obtain ⟨z,hz,ze⟩ := middle
  obtain ⟨m,h⟩ := Finset.mem_filter.mp hz
  refine ⟨w.site z, ⟨z,turn.symm ▸ m,rfl⟩,?_,ze⟩
  change Honeycomb.Paths.D _ = line R w.D w.eps _
  rw [site_D,line,turn]
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Wheel

/- Section 42. Assembly4 -/

/-!
# Geometric inputs of the final case analysis

Every row, exposure and stop used by Finish is evaluated on the original
finite-region game. Distinct vertices remain distinct in adjusted
coordinates, and the D,E endpoint has the same two height equalities.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open FirstReturn.Chronology FirstReturn.Chronology.Finish

private theorem small_A {R : Finset V} {w : Wheel} {s t q : ℤ} (pos : 0 < q)
    (absent : ¬PairA (w.frame R s t) (w.fire R) q) :
    (U R (q-1).toNat w.A).card ≤ 1 := by
  obtain ⟨n,rfl⟩ := pos_turn pos
  rw [Int.add_sub_cancel, Int.toNat_natCast]
  by_contra! many
  obtain ⟨x,hx,y,hy,diff⟩ := Finset.one_lt_card.mp many
  apply absent
  have wx := (wave_legal R n Finset.univ) w.A (Finset.mem_univ _) x hx
  have wy := (wave_legal R n Finset.univ) w.A (Finset.mem_univ _) y hy
  refine ⟨w.site x,w.site y,?_,?_,?_,?_,fun h => diff (w.site_injective h)⟩
  · rw [w.fire_site, show ((n:ℤ)+1).toNat = n+1 by omega]
    exact (Finset.mem_filter.mp hx).1
  · rw [w.site_A, wx.2.1]
    simp [Wheel.frame,line,show ((n:ℤ)+1).toNat = n+1 by omega,sub_eq_add_neg]
  · rw [w.fire_site, show ((n:ℤ)+1).toNat = n+1 by omega]
    exact (Finset.mem_filter.mp hy).1
  · rw [w.site_A, wy.2.1]
    simp [Wheel.frame,line,show ((n:ℤ)+1).toNat = n+1 by omega,sub_eq_add_neg]

theorem stops_actual {R : Finset V} {w : Wheel} {d : V → ℕ} {s : ℤ} {t : ℤ} {i : ℤ} {j : ℤ} {m : ℤ} {k : ℤ} (g : Best R d) (h : (w.frame R s t).Run)
    (times : (w.frame R s t).Timing i j m k) (f : idle (w.frame R s t).F s) :
    Stops (w.frame R s t) (w.fire R) i j k (retained R w i) := by
  refine ⟨?_,?_,?_,atE_actual g h⟩
  · intro b fl c du e absent
    exact width_S g h b fl c du e (fun act => small_A h.pos (absent act))
  · intro absent
    have sj : s < j := times.firstB.lo
    have jk := times.jk
    have sp : 0 < s := h.pos
    exact width_K g h times f (small_A (by omega) absent)
  · intro absent
    apply widthI_loss g h times f
    rintro ⟨y,hy,hd,he⟩
    apply absent
    exact ⟨w.site y,⟨y,hy,rfl⟩,by rw [w.site_D,hd]; rfl,by rw [w.site_E,he]; rfl⟩

theorem geometry_actual {R : Finset V} {w : Wheel} {d : V → ℕ} {s : ℤ} {n : ℕ} (g : Best R d) (low : FirstLow R n)
    (h : (w.frame R s ((n:ℤ)+1)).Run) :
    Geometry (w.frame R s ((n:ℤ)+1)) (reserve R) (w.fire R) (w.due R) := by
  have lt : s < (n:ℤ)+1 := h.lt
  have shape := shape_actual g low h
  refine ⟨w.localFire R s _,w.maxima R s _,?_,?_,?_,?_,shape.first,shape.firstD,
    ?_,?_,?_,shape.oppBE,shape.oppCF,shape.sepBF,fun u _ _ => reserve_nonneg R u,
    fun _ _ _ le _ => reserve_mono R le, fun u _ _ zero => w.noLoss R s _ u zero,
    w.intervalD R s _⟩
  · simp [Wheel.frame,line,H_zero]
  · simp [Wheel.frame,line,H_zero]
  · simp [Wheel.frame,line,H_zero]
  · simp [Wheel.frame,line,H_zero]
  · intro u pos hi
    change u ≤ s at hi
    rw [w.total_frame]
    have := low.before u.toNat (by omega) (by omega)
    omega
  · intro u _ hi
    change u ≤ s at hi
    exact opp_width g low (hi.trans lt.le) w.i w.s w.eps
  · intro u _ hi
    change u ≤ s at hi
    have width := opp_width g low (hi.trans lt.le) w.j (!w.s) w.eps
    rw [Bool.not_not] at width
    exact width

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/- Section 43. Complete -/

/-!
# One protection per turn cannot contain the fire on the honeycomb

All data below come from the same play. First minimize the time of a
height return. Orient its advancing triple so F is the last to restart.
The timing, stop and strip theorems give the hypotheses of the final
case analysis with no bound on the number of turns.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Front

theorem no_first_low (R : Finset V) (d : V → ℕ) (g : Best R d) (n : ℕ) :
    ¬ FirstLow R n := by
  intro low
  obtain ⟨w,s,i,j,m,k,h,f,d',e,times⟩ := actual_timing g low
  exact FirstReturn.Chronology.Finish.exclude
    (geometry_actual g low h) h (projection_actual g h f) times
    (stops_actual g h times f) f d' e (estimates_actual g low h times f)

theorem proof :
    ¬ ∃ strat : ℕ → Finset V → Finset V → V, ∃ t : ℕ, Contained (play strat t) :=
  game_of_no_first_return no_first_low

end Bio.hexagonal_grid_firefighter_one_per_turn
