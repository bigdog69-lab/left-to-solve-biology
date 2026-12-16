import FireGrowth

/-!
# Sharp growth at every turn

Both signs must occur among the advancing directions. Indeed at least
three advance, and precisely the three of one sign would alternate around
the hexagon. In particular some rising height, by parity, improves on
the worst possible rounding of the projection by one unit. This removes
the one-site loss per turn in the coarse bound.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open scoped Classical

theorem both_signs (C : Set V) (g : Best C) (u : ℕ) (s : Bool) :
    ∃ i : Dir, (U C u i).Nonempty ∧ i.2 = s := by
  have high := strict_growth C g (u+1) (by omega)
  have speed : 3 ≤ (Finset.univ.filter fun i => (U C u i).Nonempty).card := by
    have step := totalH_step C u
    by_contra! slow
    have bd := totalH_budget g u (by omega)
    have cap := Nat.mul_le_mul_right (u+1)
      (show 2 + (totalH C (u+1) - totalH C u) ≤ 4 by omega)
    omega
  by_contra h
  let w : Wheel := ⟨0,1,2,!s,by decide,by decide,by decide⟩
  have sb : ¬(U C u w.B).Nonempty := fun a => h ⟨_,a,by simp [w]⟩
  have sd : ¬(U C u w.D).Nonempty := fun a => h ⟨_,a,by simp [w]⟩
  have sf : ¬(U C u w.F).Nonempty := fun a => h ⟨_,a,by simp [w]⟩
  rw [w.count, if_neg sb, if_neg sd, if_neg sf] at speed
  split_ifs at speed with a c e
  · exact no_alternating g high.le w a c e sb sd sf
  all_goals omega

theorem rounded_growth (C : Set V) (g : Best C) (n : ℕ) :
    2*n ≤ ∑ i, b i (H C n i) := by
  obtain _ | u := n
  · exact Nat.zero_le _
  have high := strict_growth C g (u+1) (by omega)
  obtain ⟨i,up,sgn⟩ := both_signs C g u (decide ((u+1)%2 = 1))
  have par := active_parity (wave_legal C u Finset.univ) i up
  have lt : totalH C (u+1) < ∑ j : Dir,
      (b j (H C (u+1) j) + b j (H C (u+1) j) + if j.2 = false then 1 else 0) := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
    · unfold b
      cases h : j.2 <;> simp <;> omega
    · unfold b
      cases h : i.2 <;> simp [h] at sgn ⊢ <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at lt
  have signs : (∑ j : Dir, if j.2 = false then 1 else 0) = (3 : ℕ) := by decide
  omega

/-- Each vertex on the exposed front either burns or costs one protection. -/
theorem exposure (C : Set V) (g : Best C) (n : ℕ) :
    2*n+3 ≤ (burn C (n+1) \ burn C n).card + (guards C n).card := by
  let J := (Finset.univ : Finset Dir)
  have pr := projection (expands C) J (fun _ => n) n (fun _ _ => le_rfl)
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))] at pr
  rotate_left
  · intro k _ nk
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
  have bd : 2*n ≤ ∑ i ∈ J, b i (H C n i) := rounded_growth C g n
  omega

/-- At least t+1 vertices burn for the first time on turn t = n+1. -/
theorem exact_fresh (C : Set V) (g : Best C) (n : ℕ) :
    n+2 ≤ (burn C (n+1) \ burn C n).card := by
  have bound := exposure C g n
  have budget := g.budget n
  omega

/-- The outer vertex boundary counts both protected and unprotected sites. -/
theorem fire_boundary (C : Set V) (g : Best C) (n : ℕ) (ho : origin ∈ C) :
    2*n+3 ≤ ((burn C n).biUnion nbrs \ burn C n).card := by
  have inside (m : ℕ) : ∀ y ∈ burn C m, y ∈ C := by
    induction m with
    | zero => simpa [burn] using ho
    | succ m ih =>
      intro y hy
      rw [burn] at hy
      rcases Finset.mem_union.mp hy with old | new
      · exact ih y old
      · exact (Finset.mem_filter.mp new).2
  have dis : Disjoint (burn C (n+1) \ burn C n) (guards C n) := by
    refine Finset.disjoint_left.mpr fun x hx h => ?_
    exact (Finset.mem_filter.mp h).2 (inside _ x (Finset.mem_sdiff.mp hx).1)
  apply le_trans (exposure C g n)
  rw [← Finset.card_union_of_disjoint dis]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨new,old⟩ := Finset.mem_sdiff.mp h
    rw [burn] at new
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp
      ((Finset.mem_union.mp new).resolve_left old)).1, old⟩
  · obtain ⟨near,out⟩ := Finset.mem_filter.mp h
    exact Finset.mem_sdiff.mpr ⟨near,fun old => out (inside _ x old)⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

/-!
## From an arbitrary strategy to an infinite region

The region consists of the sites that burn at some point in this play.
A vertex in the region can never be protected. So whenever it is reached,
it burns immediately, and conversely any reached vertex outside the region
must already be protected. This identifies the two evolutions for all time.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Rate
open Front
open scoped Classical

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

theorem valid (f : TacticFn) (t : ℕ) :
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

def region (f : TacticFn) : Set V := {x | ∃ n, x ∈ (play f n).1}

theorem never_protected {f : TacticFn} {x : V} (hx : x ∈ region f) (t : ℕ) :
    x ∉ (play f t).2 := by
  obtain ⟨n,h⟩ := hx
  exact fun hp => Finset.disjoint_left.mp (valid f (max n t)).2
    ((growing f).1 (le_max_left _ _) h) ((growing f).2 (le_max_right _ _) hp)

theorem burn_eq (f : TacticFn) (n : ℕ) : burn (region f) n = (play f n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [burn, ih]
    ext y
    constructor
    · intro m
      rcases Finset.mem_union.mp m with m | new
      · exact (running f n).1 m
      obtain ⟨adj,hy⟩ := Finset.mem_filter.mp new
      obtain ⟨x,hx,xy⟩ := Finset.mem_biUnion.mp adj
      exact (Finset.mem_union.mp (spreads f hx xy)).resolve_right (never_protected hy _)
    · intro m
      have h : y ∈ region f := ⟨n+1,m⟩
      rw [play] at m
      unfold step at m
      dsimp only at m
      apply Finset.mem_union.mpr
      exact (Finset.mem_union.mp m).imp_right fun new =>
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp new).1,h⟩

theorem guards_protected (f : TacticFn) (n : ℕ) :
    guards (region f) n ⊆ (play f (n+1)).2 := by
  intro y hy
  obtain ⟨adj,miss⟩ := Finset.mem_filter.mp hy
  obtain ⟨x,hx,xy⟩ := Finset.mem_biUnion.mp adj
  rw [burn_eq] at hx
  exact (Finset.mem_union.mp (spreads f hx xy)).resolve_left fun m => miss ⟨n+1,m⟩

theorem playable (f : TacticFn) : Best (region f) :=
  ⟨fun n => (Finset.card_le_card (guards_protected f n)).trans (valid f (n+1)).1⟩

theorem play_mono (f : TacticFn) (n : ℕ) :
    (play f n).1 ⊆ (play f (n+1)).1 := (running f n).1

end Bio.hexagonal_grid_firefighter_one_per_turn.Rate

/-!
# Distance in the game graph

At each edge exactly one of the three coordinates `i`, `j`, `i+j+p` changes
by one in absolute value. Away from the origin one can choose a step that
decreases the sum of their absolute values. Thus the sets defined by
`radius` agree with the graph balls for the very same `nbrs` used by the
game.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Rate

/-- Reachability from the initial vertex by at most `t` edges, ignoring all
protections. -/
def reaches : ℕ → V → Prop
  | 0, x => x = origin
  | t+1, x => reaches t x ∨ ∃ y, reaches t y ∧ x ∈ nbrs y

theorem radius_zero (x : V) : radius x = 0 ↔ x = origin := by
  obtain ⟨i,j,p⟩ := x
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    simp [radius, origin] <;> omega

theorem radius_step {x y : V} (h : y ∈ nbrs x) : radius y ≤ radius x + 1 := by
  obtain ⟨i,j,p⟩ := x
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    simp [nbrs] at h <;> rcases h with rfl | rfl | rfl <;> simp [radius] <;> omega

/-- Choose the penultimate vertex of a shortest walk. -/
theorem radius_pred {x : V} (hx : 0 < radius x) :
    ∃ y, radius y + 1 = radius x ∧ x ∈ nbrs y := by
  obtain ⟨i,j,p⟩ := x
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · by_cases hi : 0 < i
    · exact ⟨(i-1,j,1), by simp [radius]; omega, by simp [nbrs]⟩
    by_cases hj : 0 < j
    · exact ⟨(i,j-1,1), by simp [radius]; omega, by simp [nbrs]⟩
    exact ⟨(i,j,1), by simp [radius] at hx ⊢; omega, by simp [nbrs]⟩
  · by_cases hi : i < 0
    · exact ⟨(i+1,j,0), by simp [radius]; omega, by simp [nbrs]⟩
    by_cases hj : j < 0
    · exact ⟨(i,j+1,0), by simp [radius]; omega, by simp [nbrs]⟩
    exact ⟨(i,j,0), by simp [radius]; omega, by simp [nbrs]⟩

theorem reaches_iff {t : ℕ} {x : V} : reaches t x ↔ radius x ≤ t := by
  induction t generalizing x with
  | zero => simp [reaches, radius_zero]
  | succ t ih =>
    rw [reaches]
    constructor
    · rintro (h | ⟨y, hy, edge⟩)
      · exact Nat.le_succ_of_le (ih.mp h)
      · exact (radius_step edge).trans (Nat.succ_le_succ (ih.mp hy))
    · intro h
      by_cases he : radius x ≤ t
      · exact Or.inl (ih.mpr he)
      obtain ⟨y, hy, edge⟩ := radius_pred (x := x) (by omega)
      exact Or.inr ⟨y, ih.mpr (by omega), edge⟩

theorem burn_radius (f : TacticFn) (t : ℕ) {x : V} (hx : x ∈ (play f t).1) :
    radius x ≤ t := by
  induction t generalizing x with
  | zero =>
    simp [play] at hx
    exact le_of_eq ((radius_zero x).mpr hx)
  | succ t ih =>
    rw [play] at hx
    unfold step at hx
    dsimp only at hx
    rcases Finset.mem_union.mp hx with old | fresh
    · exact Nat.le_succ_of_le (ih old)
    obtain ⟨y, hy, edge⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp fresh).1
    exact (radius_step edge).trans (Nat.succ_le_succ (ih hy))

end Bio.hexagonal_grid_firefighter_one_per_turn.Rate

/-!
# Counting metric balls in the honeycomb

Write a vertex as a triple of integers with sum 0 or −1. At positive
radius there is precisely one cyclic transition from a negative coordinate
to a nonnegative one. Thus the sphere consists of three disjoint rotations
of one sector. In that sector the sum of the first two coordinates, shifted
by the ceiling of half the radius, indexes the vertices without repetition.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Rate

private def sectorPoint (n k : ℕ) : V :=
  (if k ≤ n / 2 then -(((n+1)/2 : ℕ) : ℤ) else (k : ℤ) - n,
   min k (n / 2), ⟨n % 2, by omega⟩)

def sector (n : ℕ) : Finset V := (Finset.range n).image (sectorPoint n)

theorem card_sector (n : ℕ) : (sector n).card = n := by
  have sum (k : ℕ) :
      (sectorPoint n k).1 + (sectorPoint n k).2.1 = (k : ℤ) - ((n+1)/2 : ℕ) := by
    simp only [sectorPoint]
    split <;> omega
  unfold sector
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro i j e
  have h := sum i
  rw [e, sum j] at h
  omega

theorem mem_sector {x : V} {n : ℕ} :
    x ∈ sector n ↔ radius x = n ∧ x.1 < 0 ∧ 0 ≤ x.2.1 := by
  rw [sector, Finset.mem_image]
  constructor
  · rintro ⟨k,hk,rfl⟩
    rw [Finset.mem_range] at hk
    simp only [radius, sectorPoint]
    split <;> omega
  · obtain ⟨a,b,p⟩ := x
    simp only [radius]
    rintro ⟨h,ha,hb⟩
    refine ⟨(a+b+((n+1)/2 : ℕ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [sectorPoint, Prod.mk.injEq, Fin.ext_iff]
    split <;> omega

private def third (x : V) : ℤ := -(x.2.2.val : ℤ) - x.1 - x.2.1

private def rot (x : V) : V := (third x, x.1, x.2.2)

private theorem third_rot (x : V) : third (rot x) = x.2.1 := by
  simp only [rot, third]
  omega

private theorem rot_three (x : V) : rot (rot (rot x)) = x := by
  change (third (rot (rot x)), third (rot x), x.2.2) = x
  rw [third_rot, third_rot]
  rfl

private theorem rot_injective : Function.Injective rot := by
  intro x y e
  simpa only [rot_three] using congrArg rot (congrArg rot e)

private theorem radius_rot (x : V) : radius (rot x) = radius x := by
  simp only [radius, rot, third]
  omega

private theorem rot_mem {x : V} {n : ℕ} :
    x ∈ (sector n).image rot ↔ radius x = n ∧ x.2.1 < 0 ∧ 0 ≤ third x := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [radius_rot, third_rot]
    exact mem_sector.mp hy
  · rintro ⟨h,h₁,h₂⟩
    refine ⟨rot (rot x), mem_sector.mpr ?_, rot_three x⟩
    rw [radius_rot, radius_rot]
    exact ⟨h, (third_rot x).trans_lt h₁, h₂⟩

private theorem rot_rot_mem {x : V} {n : ℕ} :
    x ∈ ((sector n).image rot).image rot ↔ radius x = n ∧ third x < 0 ∧ 0 ≤ x.1 := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [radius_rot, third_rot]
    exact rot_mem.mp hy
  · rintro ⟨h,h₁,h₂⟩
    refine ⟨rot (rot x), rot_mem.mpr ?_, rot_three x⟩
    rw [radius_rot, radius_rot, third_rot]
    exact ⟨h, h₁, h₂⟩

/-- The union of the three sectors on the n-th shell, omitting the origin. -/
def sphere (n : ℕ) : Finset V :=
  sector n ∪ (sector n).image rot ∪ ((sector n).image rot).image rot

theorem mem_sphere {x : V} {n : ℕ} (hn : 0 < n) :
    x ∈ sphere n ↔ radius x = n := by
  simp only [sphere, Finset.mem_union, mem_sector, rot_mem, rot_rot_mem]
  constructor
  · tauto
  · intro h
    simp only [radius, third] at *
    omega

theorem card_sphere (n : ℕ) : (sphere n).card = 3*n := by
  have d₁ : Disjoint (sector n) ((sector n).image rot) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (rot_mem.mp hy).2.1.not_ge (mem_sector.mp hx).2.2
  have d₂ : Disjoint (sector n ∪ (sector n).image rot) (((sector n).image rot).image rot) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨_,h₁,h₂⟩ := rot_rot_mem.mp hy
    rcases Finset.mem_union.mp hx with h|h
    · exact (mem_sector.mp h).2.1.not_ge h₂
    · exact h₁.not_ge (rot_mem.mp h).2.2
  rw [sphere, Finset.card_union_of_disjoint d₂, Finset.card_union_of_disjoint d₁]
  simp only [Finset.card_image_of_injective _ rot_injective, card_sector]
  omega

/-- The honeycomb ball around the origin, including the radius-zero shell. -/
def ball : ℕ → Finset V
  | 0 => {origin}
  | n+1 => ball n ∪ sphere (n+1)

theorem mem_ball {x : V} {t : ℕ} : x ∈ ball t ↔ radius x ≤ t := by
  induction t with
  | zero =>
    obtain ⟨a,b,p⟩ := x
    simp only [ball, Finset.mem_singleton, origin, Prod.mk.injEq, Fin.ext_iff, radius]
    omega
  | succ t ih =>
    rw [ball, Finset.mem_union, ih, mem_sphere (Nat.succ_pos _)]
    omega

theorem card_ball (t : ℕ) : 2 * (ball t).card = 2 + 3*t*(t+1) := by
  induction t with
  | zero => simp [ball]
  | succ t ih =>
    have dis : Disjoint (ball t) (sphere (t+1)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have := mem_ball.mp hx
      have := (mem_sphere (Nat.succ_pos _)).mp hy
      omega
    rw [ball, Finset.card_union_of_disjoint dis, card_sphere, Nat.mul_add, ih]
    ring

end Bio.hexagonal_grid_firefighter_one_per_turn.Rate

/-!
# A strategy confining all burns to a 120-degree wedge

The coordinate wedge has one ray in each of two lattice directions. We
guard the first outside neighbor of each ray vertex that has one. The
two rays need these guards on alternate turns. A pair of signed heights
gives the earliest possible time an edge could leave the wedge.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Rate

/-- On turn 2k+1 guard B(-k,-1). On turn 2k+2 guard A(1,k).
The game passes a turn index starting at zero. -/
def wedgeTarget (t : ℕ) : V :=
  if t % 2 = 0 then (-((t / 2 : ℕ) : ℤ), -1, 1)
  else (1, ((t / 2 : ℕ) : ℤ), 0)

def wedgeStrategy : TacticFn := fun t _ _ => wedgeTarget t

private theorem target_outside (t : ℕ) : ¬ wedge (wedgeTarget t) := by
  unfold wedgeTarget
  split <;> simp [wedge]

private theorem target_injective : Function.Injective wedgeTarget := by
  intro t s h
  unfold wedgeTarget at h
  split_ifs at h <;> simp at h <;> omega

private def reached (t : ℕ) (x : V) : Prop :=
  wedge x ∧ -2 * x.1 - x.2.2.val ≤ (t : ℤ) ∧ 2 * x.2.1 + x.2.2.val ≤ (t : ℤ)

/-- Every possible step outside the wedge meets a guard already in place. -/
private theorem wedge_step {x y : V} {t : ℕ} (h : reached t x) (e : y ∈ nbrs x)
    (free : y ∉ (Finset.range (t+1)).image wedgeTarget) : reached (t+1) y := by
  obtain ⟨i,j,p⟩ := x
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · simp [reached, wedge] at h
    simp [nbrs] at e
    rcases e with rfl | rfl | rfl
    · simp [reached, wedge]; omega
    · simp [reached, wedge]; omega
    · by_cases hj : j = 0
      · exfalso
        apply free
        refine Finset.mem_image.mpr ⟨2 * (-i).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        rw [wedgeTarget, if_pos (by omega)]
        simp only [Prod.mk.injEq]
        exact ⟨by omega, by omega, trivial⟩
      · simp [reached, wedge]; omega
  · simp [reached, wedge] at h
    simp [nbrs] at e
    rcases e with rfl | rfl | rfl
    · simp [reached, wedge]; omega
    · by_cases hi : i = 0
      · exfalso
        apply free
        refine Finset.mem_image.mpr ⟨2 * j.toNat + 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [wedgeTarget, if_neg (by omega)]
        simp only [Prod.mk.injEq]
        exact ⟨by omega, by omega, trivial⟩
      · simp [reached, wedge]; omega
    · simp [reached, wedge]; omega

private theorem wedge_invariant (t : ℕ) :
    (∀ x ∈ (play wedgeStrategy t).1, reached t x) ∧
    (play wedgeStrategy t).2 = (Finset.range t).image wedgeTarget := by
  induction t with
  | zero => simp [play, reached, wedge]
  | succ t ih =>
    have safe : wedgeTarget t ∉ (play wedgeStrategy t).1 :=
      fun h => target_outside t (ih.1 _ h).1
    rw [play]
    unfold step
    simp only [show ∀ a b, wedgeStrategy t a b = wedgeTarget t from fun _ _ => rfl,
      if_neg safe, ih.2, Finset.range_add_one, Finset.image_insert, and_true]
    intro y hy
    rcases Finset.mem_union.mp hy with old | new
    · have hh := ih.1 y old
      unfold reached at *
      exact ⟨hh.1, by omega, by omega⟩
    · obtain ⟨edge,free⟩ := Finset.mem_sdiff.mp new
      obtain ⟨x,hx,hxy⟩ := Finset.mem_biUnion.mp edge
      apply wedge_step (ih.1 x hx) hxy
      rwa [Finset.range_add_one, Finset.image_insert]

/-- The prescribed move is always unburned and has never been protected. -/
theorem wedge_legal (t : ℕ) :
    wedgeStrategy t (play wedgeStrategy t).1 (play wedgeStrategy t).2 ∉
      (play wedgeStrategy t).1 ∪ (play wedgeStrategy t).2 := by
  change wedgeTarget t ∉ _
  intro h
  rcases Finset.mem_union.mp h with fire | old
  · exact target_outside t ((wedge_invariant t).1 _ fire).1
  · rw [(wedge_invariant t).2] at old
    obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp old
    exact (Finset.mem_range.mp hs).ne (target_injective eq)

theorem wedge_burn (t : ℕ) {x : V} (hx : x ∈ (play wedgeStrategy t).1) : wedge x :=
  ((wedge_invariant t).1 _ hx).1

theorem wedge_clear (t : ℕ) {x : V} (hx : wedge x) :
    x ∉ (play wedgeStrategy t).2 := by
  rw [(wedge_invariant t).2]
  intro h
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
  exact target_outside s hx

end Bio.hexagonal_grid_firefighter_one_per_turn.Rate

/-!
## A shortest path entirely within the wedge

Every wedge vertex burns as early as its graph distance allows.
Thus to count vertices that ever burn in any ball, it suffices
to count the burned vertices at the turn equal to its radius.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Rate

private theorem wedge_pred {x : V} (hw : wedge x) (hx : 0 < radius x) :
    ∃ y, wedge y ∧ radius y + 1 = radius x ∧ x ∈ nbrs y := by
  obtain ⟨i,j,p⟩ := x
  simp [wedge] at hw
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · by_cases hj : 0 < j
    · exact ⟨(i,j-1,1), by simp [wedge]; omega, by simp [radius]; omega, by simp [nbrs]⟩
    exact ⟨(i,j,1), hw, by simp [radius] at hx ⊢; omega, by simp [nbrs]⟩
  · by_cases hi : i < 0
    · exact ⟨(i+1,j,0), by simp [wedge]; omega, by simp [radius]; omega, by simp [nbrs]⟩
    exact ⟨(i,j,0), hw, by simp [radius]; omega, by simp [nbrs]⟩

private theorem burn_in_wedge (t : ℕ) {x : V} (hw : wedge x) (hx : radius x ≤ t) :
    x ∈ (play wedgeStrategy t).1 := by
  induction t generalizing x with
  | zero =>
    have he := (radius_zero x).mp (Nat.eq_zero_of_le_zero hx)
    simp [he, play, origin]
  | succ t ih =>
    have clear := wedge_clear (t+1) hw
    rw [play] at clear ⊢
    unfold step at clear ⊢
    dsimp only at clear ⊢
    apply Finset.mem_union.mpr
    by_cases early : radius x ≤ t
    · exact Or.inl (ih hw early)
    obtain ⟨y,wy,ry,edge⟩ := wedge_pred hw (by omega)
    exact Or.inr (Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨y,ih wy (by omega),edge⟩,clear⟩)

theorem wedge_burn_iff (t : ℕ) (x : V) :
    x ∈ (play wedgeStrategy t).1 ↔ wedge x ∧ radius x ≤ t :=
  ⟨fun hx => ⟨wedge_burn t hx, burn_radius _ _ hx⟩, fun h => burn_in_wedge _ h.1 h.2⟩

theorem wedge_eventual (x : V) : (∃ t, x ∈ (play wedgeStrategy t).1) ↔ wedge x :=
  ⟨fun ⟨t,h⟩ => wedge_burn t h, fun h => ⟨radius x, burn_in_wedge _ h le_rfl⟩⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Rate

/-!
## Counting the burned wedge

Write a site of the wedge as `(-a, b, p)` for nonnegative integers
`a, b` and parity `p`. Its radius is the larger of `2a - p` and `2b + p`.
Consequently each parity class in a ball is a rectangle.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Rate
open Finset

private def planar (x : V) : ℕ × ℕ := (x.1.natAbs, x.2.1.natAbs)

private theorem planar_inj {x y : V} (hx : wedge x) (hy : wedge y)
    (hp : x.2.2 = y.2.2) (he : planar x = planar y) : x = y := by
  simp only [planar, Prod.mk.injEq] at he
  unfold wedge at hx hy
  exact Prod.ext (by omega) (Prod.ext (by omega) hp)

private theorem rectangles (m n t : ℕ) (hm : m = t / 2) (hn : n = (t+1) / 2) :
    2*((m+1)*(m+1)+(n+1)*n) = (t+1)*(t+2) := by
  rcases (show (t = 2*m ∧ n = m) ∨ (t = 2*m+1 ∧ n = m+1) by omega) with
    ⟨ht, h⟩ | ⟨ht, h⟩ <;> rw [h, ht] <;> ring

/-- Counting the two parity classes gives a triangular upper bound. -/
theorem wedge_bound (B : Finset V) (t : ℕ)
    (hB : ∀ x ∈ B, radius x ≤ t) (h : ∀ x ∈ B, wedge x) :
    2 * B.card ≤ (t+1)*(t+2) := by
  let m := t / 2
  let n := (t+1) / 2
  have even : (B.filter fun x => x.2.2 = 0).card ≤ (m+1)*(m+1) := by
    suffices (B.filter fun x => x.2.2 = 0).card ≤
        (range (m+1) ×ˢ range (m+1)).card by simpa using this
    apply card_le_card_of_injOn planar
    · intro x hx
      obtain ⟨xb, xp⟩ := mem_filter.mp hx
      have xr := hB x xb
      have xw := h x xb
      simp only [radius, xp, Fin.val_zero] at xr
      unfold wedge at xw
      simp only [planar, Finset.mem_coe, mem_product, mem_range, m]
      omega
    · intro x hx y hy he
      obtain ⟨xb, xp⟩ := mem_filter.mp hx
      obtain ⟨yb, yp⟩ := mem_filter.mp hy
      exact planar_inj (h x xb) (h y yb) (xp.trans yp.symm) he
  have odd : (B.filter fun x => ¬ x.2.2 = 0).card ≤ (n+1)*n := by
    suffices (B.filter fun x => ¬ x.2.2 = 0).card ≤
        (range (n+1) ×ˢ range n).card by simpa using this
    apply card_le_card_of_injOn planar
    · intro x hx
      obtain ⟨xb, xp⟩ := mem_filter.mp hx
      have xr := hB x xb
      have xw := h x xb
      unfold radius at xr
      unfold wedge at xw
      simp only [planar, Finset.mem_coe, mem_product, mem_range, n]
      omega
    · intro x hx y hy he
      obtain ⟨xb, xp⟩ := mem_filter.mp hx
      obtain ⟨yb, yp⟩ := mem_filter.mp hy
      exact planar_inj (h x xb) (h y yb) (by omega) he
  rw [← rectangles m n t rfl rfl, ← card_filter_add_card_filter_not (s := B) (fun x => x.2.2 = 0)]
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add even odd)

private def liftPair (p : Fin 2) (z : ℕ × ℕ) : V := (-(z.1 : ℤ), z.2, p)

private theorem liftPair_inj (p : Fin 2) : Function.Injective (liftPair p) := by
  intro z w e
  simpa [liftPair, Prod.ext_iff] using e

/-- Both rectangles are filled if every site in the wedge burns. -/
theorem wedge_card (B : Finset V) (t : ℕ)
    (hb : ∀ x : V, x ∈ B ↔ wedge x ∧ radius x ≤ t) :
    2 * B.card = (t+1)*(t+2) := by
  apply Nat.le_antisymm (wedge_bound B t (fun x hx => ((hb x).mp hx).2)
    (fun x hx => ((hb x).mp hx).1))
  let m := t / 2
  let n := (t+1) / 2
  have even : (m+1)*(m+1) ≤ (B.filter fun x => x.2.2 = 0).card := by
    suffices (range (m+1) ×ˢ range (m+1)).card ≤
        (B.filter fun x => x.2.2 = 0).card by simpa using this
    refine card_le_card_of_injOn (liftPair 0) ?_ (liftPair_inj 0).injOn
    intro z hz
    simp only [Finset.mem_coe, mem_product, mem_range, m] at hz
    refine mem_filter.mpr ⟨(hb _).mpr ?_, rfl⟩
    simp only [wedge, radius, liftPair, Fin.val_zero]
    omega
  have odd : (n+1)*n ≤ (B.filter fun x => ¬ x.2.2 = 0).card := by
    suffices (range (n+1) ×ˢ range n).card ≤
        (B.filter fun x => ¬ x.2.2 = 0).card by simpa using this
    refine card_le_card_of_injOn (liftPair 1) ?_ (liftPair_inj 1).injOn
    intro z hz
    simp only [Finset.mem_coe, mem_product, mem_range, n] at hz
    refine mem_filter.mpr ⟨(hb _).mpr ?_, show (1 : Fin 2) ≠ 0 by decide⟩
    simp only [wedge, radius, liftPair, Fin.val_one]
    omega
  rw [← rectangles m n t rfl rfl, ← card_filter_add_card_filter_not (s := B) (fun x => x.2.2 = 0)]
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add even odd)

end Bio.hexagonal_grid_firefighter_one_per_turn.Rate

/-!
# Passing from finite counts to the surviving rate

Here B t counts all vertices of a ball and F t counts the ones in that
ball that eventually burn. The upper bound holds at every radius. For
the wedge strategy, the deficit is at most 2/(t+1).
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Rate
open Filter Topology

noncomputable def savedRatio (B F : ℕ → ℕ) (t : ℕ) : ℝ :=
  ((B t - F t : ℕ) : ℝ) / (B t : ℝ)

theorem saved_upper (B F : ℕ → ℕ) (hB : ∀ t, 2 * B t = 2 + 3*t*(t+1))
    (hF : ∀ t, F t ≤ B t) (hlo : ∀ t, 2 + t*(t+1) ≤ 2 * F t) (t : ℕ) :
    savedRatio B F t ≤ (2 : ℝ)/3 := by
  have b : 2 * (B t : ℝ) = 2 + 3*(t : ℝ)*(t+1) := by exact_mod_cast hB t
  have f : 2 + (t : ℝ)*(t+1) ≤ 2 * F t := by exact_mod_cast hlo t
  have pos : 0 < (B t : ℝ) := by
    have : 0 < B t := by have := hB t; omega
    exact_mod_cast this
  rw [savedRatio, Nat.cast_sub (hF t), div_le_div_iff₀ pos (by norm_num)]
  linarith

theorem saved_limsup (B F : ℕ → ℕ) (hB : ∀ t, 2 * B t = 2 + 3*t*(t+1))
    (hF : ∀ t, F t ≤ B t) (hlo : ∀ t, 2 + t*(t+1) ≤ 2 * F t) :
    limsup (savedRatio B F) atTop ≤ (2 : ℝ)/3 := by
  refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) ?_)
    (Eventually.of_forall (saved_upper B F hB hF hlo))
  intro t
  unfold savedRatio
  positivity

theorem saved_lower (B F : ℕ → ℕ) (hB : ∀ t, 2 * B t = 2 + 3*t*(t+1))
    (hF : ∀ t, F t ≤ B t) (hhi : ∀ t, 2 * F t ≤ (t+1)*(t+2)) (t : ℕ) :
    (2 : ℝ)/3 - 2/((t : ℝ)+1) ≤ savedRatio B F t := by
  have b : 2 * (B t : ℝ) = 2 + 3*(t : ℝ)*(t+1) := by exact_mod_cast hB t
  have f : 2 * (F t : ℝ) ≤ ((t : ℝ)+1)*(t+2) := by exact_mod_cast hhi t
  have pos : 0 < (B t : ℝ) := by
    have : 0 < B t := by have := hB t; omega
    exact_mod_cast this
  have ht : 0 < (t : ℝ) + 1 := by positivity
  have d : 2*(B t : ℝ)/3 - (B t - (F t : ℝ)) ≤ (t : ℝ) + 1 := by linarith
  rw [savedRatio, Nat.cast_sub (hF t), le_div_iff₀ pos, sub_mul, div_mul_eq_mul_div,
    div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ ht]
  refine (mul_le_mul_of_nonneg_right d ht.le).trans ?_
  nlinarith [Nat.cast_nonneg (α := ℝ) t]

theorem saved_tendsto (B F : ℕ → ℕ) (hB : ∀ t, 2 * B t = 2 + 3*t*(t+1))
    (hF : ∀ t, F t ≤ B t) (hlo : ∀ t, 2 + t*(t+1) ≤ 2 * F t)
    (hhi : ∀ t, 2 * F t ≤ (t+1)*(t+2)) :
    Tendsto (savedRatio B F) atTop (𝓝 ((2 : ℝ)/3)) := by
  have lower : Tendsto (fun t : ℕ => (2 : ℝ)/3 - 2/((t : ℝ)+1)) atTop (𝓝 ((2 : ℝ)/3)) := by
    simpa only [mul_zero, sub_zero, ← mul_div_assoc, mul_one] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).const_sub (2/3)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds
    (saved_lower B F hB hF hhi) (saved_upper B F hB hF hlo)

/-- The liminf definition of surviving rate. The strategy attaining the
bound gives an actual maximum, even if other strategies have no limit. -/
theorem saved_optimal {α : Type*} (B : ℕ → ℕ) (F : α → ℕ → ℕ) (f₀ : α)
    (hB : ∀ t, 2 * B t = 2 + 3*t*(t+1)) (hF : ∀ f t, F f t ≤ B t)
    (hlo : ∀ f t, 2 + t*(t+1) ≤ 2 * F f t) (hhi : ∀ t, 2 * F f₀ t ≤ (t+1)*(t+2)) :
    IsGreatest (Set.range (fun f => liminf (savedRatio B (F f)) atTop)) ((2 : ℝ)/3) ∧
    sSup (Set.range (fun f => liminf (savedRatio B (F f)) atTop)) = (2 : ℝ)/3 := by
  suffices m : IsGreatest (Set.range (fun f => liminf (savedRatio B (F f)) atTop))
      ((2 : ℝ)/3) from ⟨m, m.csSup_eq⟩
  refine ⟨⟨f₀, (saved_tendsto B (F f₀) hB (hF f₀) (hlo f₀) hhi).liminf_eq⟩, ?_⟩
  rintro _ ⟨f, rfl⟩
  have upper := saved_upper B (F f) hB (hF f) (hlo f)
  have lower : ∀ t, 0 ≤ savedRatio B (F f) t := by
    intro t
    unfold savedRatio
    positivity
  exact (liminf_le_limsup (isBoundedUnder_of_eventually_le (Eventually.of_forall upper))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall lower))).trans
      (saved_limsup B (F f) hB (hF f) (hlo f))

end Bio.hexagonal_grid_firefighter_one_per_turn.Rate

/-!
# The optimum at each turn, each radius, and in the limit

One legal strategy realizes all three optima simultaneously.
The saved sites in a ball are those which never burn, even at later times.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Rate
open Filter Topology
open scoped Classical
noncomputable section

theorem fresh_bound (f : TacticFn) (n : ℕ) :
    n+2 ≤ ((play f (n+1)).1 \ (play f n).1).card := by
  simpa only [burn_eq] using Front.exact_fresh (region f) (playable f) n

theorem boundary_bound (f : TacticFn) (n : ℕ) :
    2*n+3 ≤ ((play f n).1.biUnion nbrs \ (play f n).1).card := by
  have h : origin ∈ region f := ⟨0,by simp [play,origin]⟩
  simpa only [burn_eq] using Front.fire_boundary (region f) (playable f) n h

/-- Only protected sites adjacent to the fire can reduce the next spread. -/
theorem exposure_bound (f : TacticFn) (n : ℕ) :
    2*n+3 ≤ ((play f (n+1)).1 \ (play f n).1).card +
      (((play f n).1.biUnion nbrs) ∩ (play f (n+1)).2).card := by
  have h := Front.exposure (region f) (playable f) n
  rw [burn_eq, burn_eq] at h
  apply le_trans h
  refine Nat.add_le_add_left (Finset.card_le_card ?_) _
  intro x hx
  apply Finset.mem_inter.mpr
  have ad := (Finset.mem_filter.mp hx).1
  rw [burn_eq] at ad
  exact ⟨ad,guards_protected f n hx⟩

theorem total_bound (f : TacticFn) (n : ℕ) :
    (n+1)*(n+2) ≤ 2 * (play f n).1.card := by
  induction n with
  | zero => simp [play]
  | succ n ih =>
    have h := fresh_bound f n
    have eq := Finset.card_sdiff_add_card_eq_card (play_mono f n)
    rw [show (n+1+1)*(n+1+2) = (n+1)*(n+2) + 2*(n+2) by ring]
    omega

theorem wedge_total (n : ℕ) :
    2 * (play wedgeStrategy n).1.card = (n+1)*(n+2) :=
  wedge_card _ _ (wedge_burn_iff n)

theorem wedge_fresh (n : ℕ) :
    ((play wedgeStrategy (n+1)).1 \ (play wedgeStrategy n).1).card = n+2 := by
  have h := wedge_total (n+1)
  have := wedge_total n
  have eq := Finset.card_sdiff_add_card_eq_card (play_mono wedgeStrategy n)
  rw [show (n+1+1)*(n+1+2) = (n+1)*(n+2) + 2*(n+2) by ring] at h
  omega

theorem turn_optimal (f : TacticFn) (n : ℕ) :
    (play wedgeStrategy n).1.card ≤ (play f n).1.card ∧
      ((play wedgeStrategy (n+1)).1 \ (play wedgeStrategy n).1).card ≤
      ((play f (n+1)).1 \ (play f n).1).card := by
  rw [wedge_fresh]
  exact ⟨by have := wedge_total n; have := total_bound f n; omega, fresh_bound f n⟩

/-- For the actual game graph, an unrestricted walk characterizes ball membership. -/
theorem ball_iff {x : V} {n : ℕ} : x ∈ ball n ↔ reaches n x :=
  mem_ball.trans reaches_iff.symm

def eventuallyBurned (f : TacticFn) (n : ℕ) : Finset V :=
  (ball n).filter (fun x => x ∈ region f)

def saved (f : TacticFn) (n : ℕ) : Finset V :=
  (ball n) \ eventuallyBurned f n

theorem mem_saved {x : V} {n : ℕ} {f : TacticFn} :
    x ∈ saved f n ↔ reaches n x ∧ ∀ t, x ∉ (play f t).1 := by
  rw [saved, Finset.mem_sdiff, eventuallyBurned, Finset.mem_filter, ball_iff]
  constructor
  · exact fun h => ⟨h.1,fun t hx => h.2 ⟨h.1,t,hx⟩⟩
  · exact fun h => ⟨h.1,fun ⟨_,t,hx⟩ => h.2 t hx⟩

theorem counts (f : TacticFn) (n : ℕ) :
    (saved f n).card + (eventuallyBurned f n).card = (ball n).card :=
  Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)

theorem eventual_lower (f : TacticFn) (n : ℕ) :
    (n+1)*(n+2) ≤ 2 * (eventuallyBurned f n).card := by
  apply le_trans (total_bound f n)
  refine Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)
  exact fun x hx => Finset.mem_filter.mpr ⟨mem_ball.mpr (burn_radius f n hx),⟨n,hx⟩⟩

theorem eventual_wedge (n : ℕ) :
    2 * (eventuallyBurned wedgeStrategy n).card = (n+1)*(n+2) := by
  apply wedge_card
  intro x
  rw [eventuallyBurned, Finset.mem_filter, mem_ball, and_comm]
  exact and_congr (wedge_eventual x) Iff.rfl

theorem saved_le (f : TacticFn) (n : ℕ) : (saved f n).card ≤ n^2 := by
  have := eventual_lower f n
  have := counts f n
  have := card_ball n
  nlinarith

theorem wedge_saved (n : ℕ) : (saved wedgeStrategy n).card = n^2 := by
  have := eventual_wedge n
  have := counts wedgeStrategy n
  have := card_ball n
  nlinarith

theorem exact_saved (n : ℕ) :
    IsGreatest (Set.range fun f => (saved f n).card) (n^2) :=
  ⟨⟨wedgeStrategy, wedge_saved n⟩, by rintro _ ⟨f,rfl⟩; exact saved_le f n⟩

def fraction (f : TacticFn) (n : ℕ) : ℝ := ((saved f n).card : ℝ) / (ball n).card

/-- A single, radius-independent strategy attains the best saved fraction
at every finite radius, including radius zero. -/
theorem exact_fraction (n : ℕ) :
    IsGreatest (Set.range fun f => fraction f n)
      ((2 * (n : ℝ)^2) / (2 + 3*(n : ℝ)*(n+1))) := by
  have b : 2 * ((ball n).card : ℝ) = 2 + 3*(n : ℝ)*(n+1) := by
    exact_mod_cast card_ball n
  have eq : fraction wedgeStrategy n = (2 * (n : ℝ)^2) / (2 + 3*(n : ℝ)*(n+1)) := by
    rw [fraction, wedge_saved, Nat.cast_pow, ← b]
    exact (mul_div_mul_left _ _ (show (2 : ℝ) ≠ 0 by norm_num)).symm
  refine ⟨⟨wedgeStrategy,eq⟩,?_⟩
  rintro _ ⟨f,rfl⟩
  rw [← eq]
  change fraction f n ≤ fraction wedgeStrategy n
  unfold fraction
  rw [wedge_saved]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (saved_le f n)) (by positivity)

def rate (f : TacticFn) : ℝ := liminf (fraction f) atTop

def survivingRate : ℝ := sSup (Set.range rate)

private theorem frac_eq (f : TacticFn) :
    fraction f = savedRatio (fun t => (ball t).card) (fun t => (eventuallyBurned f t).card) := by
  funext t
  unfold fraction savedRatio
  rw [show (ball t).card - (eventuallyBurned f t).card = (saved f t).card by
    have := counts f t; omega]

private theorem upper_count (f : TacticFn) (n : ℕ) :
    (eventuallyBurned f n).card ≤ (ball n).card := by
  have := counts f n
  omega

private theorem lower_count (f : TacticFn) (n : ℕ) :
    2+n*(n+1) ≤ 2*(eventuallyBurned f n).card := by
  have := eventual_lower f n
  nlinarith

theorem universal_limsup (f : TacticFn) : limsup (fraction f) atTop ≤ (2 : ℝ)/3 := by
  rw [frac_eq]
  exact saved_limsup _ _ card_ball (upper_count f) (lower_count f)

theorem wedge_limit : Tendsto (fraction wedgeStrategy) atTop (𝓝 ((2 : ℝ)/3)) := by
  rw [frac_eq]
  exact saved_tendsto _ _ card_ball (upper_count _) (lower_count _) (fun t => (eventual_wedge t).le)

theorem optimal_rate :
    IsGreatest (Set.range rate) ((2 : ℝ)/3) ∧ survivingRate = (2 : ℝ)/3 := by
  unfold survivingRate rate
  simp_rw [frac_eq]
  exact saved_optimal (fun t => (ball t).card) (fun f t => (eventuallyBurned f t).card)
    wedgeStrategy card_ball upper_count lower_count (fun t => (eventual_wedge t).le)

/-- Requiring every protection to be new and unburned gives the same optimum. -/
def legal (f : TacticFn) : Prop :=
  ∀ t, f t (play f t).1 (play f t).2 ∉ (play f t).1 ∪ (play f t).2

theorem legal_optimal :
    legal wedgeStrategy ∧ rate wedgeStrategy = (2 : ℝ)/3 ∧
    IsGreatest (rate '' {f | legal f}) ((2 : ℝ)/3) := by
  have eq : rate wedgeStrategy = (2 : ℝ)/3 := wedge_limit.liminf_eq
  refine ⟨wedge_legal, eq, ⟨wedgeStrategy, wedge_legal, eq⟩, ?_⟩
  rintro _ ⟨f,_,rfl⟩
  exact optimal_rate.1.2 ⟨f,rfl⟩

theorem noncontainment :
    ¬ ∃ f : TacticFn, ∃ t : ℕ, Contained (play f t) := by
  rintro ⟨f,t,h⟩
  have sub : (play f t).1.biUnion nbrs \ (play f t).1 ⊆ (play f t).2 := by
    intro y hy
    obtain ⟨nb,miss⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x,hx,xy⟩ := Finset.mem_biUnion.mp nb
    exact (h x hx y xy).resolve_left miss
  have bd := (boundary_bound f t).trans (Finset.card_le_card sub)
  have := (valid f t).1
  omega

end
end Bio.hexagonal_grid_firefighter_one_per_turn.Rate

#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.fresh_bound
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.boundary_bound
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.exposure_bound
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.total_bound
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.wedge_total
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.wedge_fresh
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.turn_optimal
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.ball_iff
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.mem_saved
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.saved_le
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.wedge_saved
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.exact_saved
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.exact_fraction
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.universal_limsup
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.wedge_limit
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.optimal_rate
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.legal_optimal
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Rate.noncontainment
