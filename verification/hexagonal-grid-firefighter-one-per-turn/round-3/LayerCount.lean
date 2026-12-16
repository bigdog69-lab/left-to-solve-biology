import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Order.Basic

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

variable {α : Type*} [DecidableEq α]

/-- Counts as integers to allow signed changes of size. -/
def size (s : Finset α) : ℤ := s.card

/-- Members whose label is at most h. -/
def through (s : Finset α) (label : α → ℤ) (h : ℤ) : ℤ :=
  size (s.filter fun x => label x ≤ h)

/-- Members with label exactly h. -/
def slice (s : Finset α) (label : α → ℤ) (h : ℤ) : ℤ :=
  size (s.filter fun x => label x = h)

theorem through_step (s : Finset α) (label : α → ℤ) (h : ℤ) :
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

variable (d : Data α)

def v (u : ℕ) := size (d.V u)
def gB (u : ℕ) := size (d.WB u) - size (d.UB u)
def gC (u : ℕ) := size (d.WC u) - size (d.UC u)
def net (u : ℕ) := d.gC u - d.eC u
def active (u : ℕ) := size (d.UB u ∪ d.UC u)
def output (u : ℕ) := size (d.WB u ∪ d.WC u)
def regular := d.G \ d.extra
def layer (h : ℤ) := slice d.regular d.level h
def splitTimes := splits d.C d.l d.i
def χ := d.C d.l % 2
def excess := ∑ u ∈ Ico d.r d.i, d.eC u

/-- The restart cost is paid from the slack increase, with at most one
exception. Any exception forces a strictly larger even B height. -/
structure Restart : Prop where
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
structure Run : Prop where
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
structure Strip : Prop where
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
def Paths : Prop :=
  InTime d.C d.i d.T d.useful.card →
    ∃ f : Fin d.useful.card → α,
      (∀ a, f a ∈ d.extra ∨ f a ∈ d.S (d.C d.i) ∧ f a ∉ d.V d.i) ∧
      Function.Injective f

variable {d}

omit [DecidableEq α] in
theorem Restart.range (h : d.Restart) : d.l ≤ d.r ∧ d.r ≤ d.i ∧ d.r ≤ d.T := by
  have := h.first
  have := h.early
  have := h.late
  omega

omit [DecidableEq α] in
theorem Restart.paid (h : d.Restart) :
    d.v d.l ≤ d.R d.r - d.R d.k + d.B (d.r-1) / 2 - d.Bstar / 2 := by
  have hs := h.slack
  have hb := h.baseline
  have hv := h.initial
  by_cases e : d.R d.l - d.R d.k < d.v d.l
  · have := h.exception e
    omega
  · omega

theorem path_count (a : d.Restart) (b : d.Run) (c : d.Strip) (paths : d.Paths)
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
theorem output_growth (c : d.Strip) {u : ℕ} (lo : d.r ≤ u) (hi : u < d.T) :
    d.output u ≤ d.active u + d.gB u + d.gC u := by
  have common := c.overlap u lo hi
  have h := card_union_add_card_inter (d.UB u) (d.UC u)
  have h' := card_union_add_card_inter (d.WB u) (d.WC u)
  unfold output active gB gC size
  unfold size at common
  omega

/-- Global guard budget in P, obtained by summation over turns. -/
theorem guard_budget (a : d.Restart) (c : d.Strip) :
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
theorem early_guards (a : d.Restart) (b : d.Run) (c : d.Strip) :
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
theorem layer_step (c : d.Strip) {u : ℕ} (lo : d.i ≤ u) (hi : u < d.T) :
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
theorem late_guards (a : d.Restart) (b : d.Run) (c : d.Strip) :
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
theorem remaining (a : d.Restart) (b : d.Run) (c : d.Strip) :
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

omit [DecidableEq α] in
theorem Run.alternate (b : d.Run) {u : ℕ} (lo : d.l ≤ u) (hi : u < d.i) :
    d.C (u+1) % 2 = 1 - d.C u % 2 := by
  have := b.rises u lo hi.le
  have := b.rises (u+1) (by omega) hi
  omega

/-- A unit in this potential at turn u > l has already been lost on
the preceding step. Carry it forward to pay for a blocked split. -/
def carry (d : Data α) (u : ℕ) : ℤ := if u ∈ d.blocked then 1 else 0

omit [DecidableEq α] in
theorem Run.next (b : d.Run) {u : ℕ} (lo : d.l ≤ u) (hi : u < d.i) :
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

omit [DecidableEq α] in
theorem Run.useful_step (b : d.Run) {u : ℕ} (lo : d.l+1 ≤ u) (hi : u < d.i) :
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

omit [DecidableEq α] in
theorem Run.sum_useful (b : d.Run) :
    (∑ u ∈ Ico (d.l+1) d.i, (if u ∈ d.useful then (1 : ℤ) else 0)) = size d.useful := by
  have eq : (Ico (d.l+1) d.i).filter (fun u => u ∈ d.useful) = d.useful := by
    ext u
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨(mem_filter.mp (b.useful h)).1, h⟩⟩
  rw [← sum_filter, eq]
  simp [size]

omit [DecidableEq α] in
theorem excess_eq (a : d.Restart) (b : d.Run) :
    d.excess = d.eC d.l + ∑ u ∈ Ico (d.l+1) d.i, d.eC u := by
  unfold excess
  rcases a.first with ⟨r, p⟩ | ⟨r, p⟩
  · rw [r, ← sum_Ico_consecutive d.eC (show d.l ≤ d.l+1 by omega) a.early]
    simp
  · rw [r, b.even d.l le_rfl a.early p, zero_add]

omit [DecidableEq α] in
/-- Inequality (3), including the case in which the first step is a
nonsplitting loss. -/
theorem growth (a : d.Restart) (b : d.Run) :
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
theorem layer_bound (a : d.Restart) (b : d.Run)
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

#print axioms count_bSplits
#print axioms count_splits
#print axioms deadline
#print axioms remaining
#print axioms growth
#print axioms layer_bound

end Data
end Honeycomb.LayerCount
