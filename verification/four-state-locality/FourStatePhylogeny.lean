import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Five-character locality for four-state perfect phylogeny

The theorem `sharp` proves the six-taxon lower bound. The theorem `finite_reduction`
unconditionally reduces any failure of five-locality to 6–9 columns with at most
twice as many rows. The theorem `four_state_threshold` is a conditional reduction. Its
two explicit premises are `EightTest` and `TwelveTest`. They are checked by
external computations in the accompanying review package, outside the Lean kernel.

Uses the split formulation of perfect phylogeny. See README.md for the equivalence,
attribution and full replay instructions. The core argument builds on the work in
lefttosolve-bio/left-to-solve-biology PRs 312, 336 and 551, including the singleton
lemma credited to npnelson and the grid example of Habib and To. Formalization
prepared with OpenAI Codex for bigdog69-lab, December 2026.
-/

/-! ## Basic -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

def Noncross {α : Type} (X : Finset α) (s t : α → Bool) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X,
    s x = true → s y = true → s z = false → s w = false →
    t x = true → t y = false → t z = true → t w = false → False

def Separates {α : Type} (X : Finset α) (c : α → Fin 4) (a b : Fin 4) (s : α → Bool) : Prop :=
  ∀ x ∈ X, (c x = a → s x = true) ∧ (c x = b → s x = false)

def Compatible {α β : Type} (X : Finset α) (C : Finset β) (M : β → α → Fin 4) : Prop :=
  ∃ H : Set (α → Bool), (∀ s ∈ H, ∀ t ∈ H, Noncross X s t) ∧
    ∀ i ∈ C, ∀ a b : Fin 4, a ≠ b → ∃ s ∈ H, Separates X (M i) a b s

def LocalTest {α β : Type} (X : Finset α) (C : Finset β) (M : β → α → Fin 4) (k : ℕ) : Prop :=
  ∀ D : Finset β, D ⊆ C → D.card ≤ k → Compatible X D M

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Grid -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

namespace Grid

open Finset

/-- The grid, with the six entries of each column listed in the order
    a₁, a₂, a₃, b₁, b₂, b₃.  The fifth column pairs corresponding ends. -/
def matrix : Fin 5 → Fin 6 → Fin 4 :=
  ![![0, 0, 2, 1, 1, 3],
    ![0, 0, 2, 3, 1, 1],
    ![2, 0, 0, 1, 1, 3],
    ![2, 0, 0, 3, 1, 1],
    ![0, 2, 1, 0, 3, 1]]

/-- The split for the last column crosses a consecutive pair in each row
    of the grid. The column indexed by these two pairs is impossible. -/
theorem obstruction : ¬ Compatible univ univ matrix := by
  rintro ⟨H, hH, h⟩
  obtain ⟨s, hs, ps⟩ := h 4 (mem_univ _) 0 1 (by decide)
  have impossible (j : Fin 5) (x y z w : Fin 6)
      (sx : s x = true) (sy : s y = false) (sz : s z = true) (sw : s w = false)
      (mx : matrix j x = 0) (my : matrix j y = 0)
      (mz : matrix j z = 1) (mw : matrix j w = 1) : False := by
    obtain ⟨t, ht, pt⟩ := h j (mem_univ _) 0 1 (by decide)
    exact hH t ht s hs x (mem_univ _) y (mem_univ _) z (mem_univ _) w (mem_univ _)
      ((pt x (mem_univ _)).1 mx) ((pt y (mem_univ _)).1 my)
      ((pt z (mem_univ _)).2 mz) ((pt w (mem_univ _)).2 mw) sx sy sz sw
  have a₁ := (ps 0 (mem_univ _)).1 rfl
  have a₃ := (ps 2 (mem_univ _)).2 rfl
  have b₁ := (ps 3 (mem_univ _)).1 rfl
  have b₃ := (ps 5 (mem_univ _)).2 rfl
  cases a₂ : s 1 <;> cases b₂ : s 4
  · exact impossible 0 0 1 3 4 a₁ a₂ b₁ b₂ rfl rfl rfl rfl
  · exact impossible 1 0 1 4 5 a₁ a₂ b₂ b₃ rfl rfl rfl rfl
  · exact impossible 2 1 2 3 4 a₂ a₃ b₁ b₂ rfl rfl rfl rfl
  · exact impossible 3 1 2 4 5 a₂ a₃ b₂ b₃ rfl rfl rfl rfl

/-- In row i, entry j separates states 0 and 1 of column j when deleting i.
    The diagonal is unused. Each of the first four trees has two disjoint
    two-leaf branches and a central edge. The last uses just the row split. -/
def cut : Fin 5 → Fin 5 → Fin 6 → Bool :=
  let a₁ := ![true, true, false, false, false, false]
  let a₂ := ![false, true, true, false, false, false]
  let b₁ := ![true, true, true, false, false, true]
  let b₂ := ![true, true, true, true, false, false]
  let rows := ![true, true, true, false, false, false]
  ![![a₂, b₂, a₂, a₂, ![true, false, false, true, false, false]],
    ![b₁, a₂, a₂, a₂, ![true, false, false, true, true, false]],
    ![a₁, a₁, a₁, b₂, ![true, true, false, true, false, false]],
    ![a₁, a₁, b₁, a₁, ![true, true, false, true, true, false]],
    ![rows, rows, rows, rows, rows]]

theorem cut_valid : ∀ i j : Fin 5, i ≠ j → ∀ x : Fin 6,
    (matrix j x = 0 → cut i j x = true) ∧
    (matrix j x = 1 → cut i j x = false) := by decide

theorem thin : ∀ (j : Fin 5) (a : Fin 4), 2 ≤ a →
    ∀ x y : Fin 6, matrix j x = a → matrix j y = a → x = y := by decide

theorem cut_consistent : ∀ i j k : Fin 5,
    (∀ x, cut i j x = true → cut i k x = true → False) ∨
    (∀ x, cut i j x = true → cut i k x = false → False) ∨
    (∀ x, cut i j x = false → cut i k x = true → False) ∨
    (∀ x, cut i j x = false → cut i k x = false → False) := by decide

/-- Add pendant edges to the listed internal edges. -/
def Basis (i : Fin 5) (s : Fin 6 → Bool) : Prop :=
  (∃ j, s = cut i j) ∨ ∀ x y, s x = true → s y = true → x = y

def edges (i : Fin 5) : Set (Fin 6 → Bool) :=
  {s | Basis i s ∨ Basis i (fun x => !(s x))}

theorem basis_noncross {i : Fin 5} {s t : Fin 6 → Bool} (hs : Basis i s) (ht : Basis i t) :
    Noncross univ s t := by
  intro x _ y _ z _ w _ sx sy sz sw tx ty tz tw
  rcases hs with ⟨j, rfl⟩ | h
  · rcases ht with ⟨k, rfl⟩ | h
    · rcases cut_consistent i j k with p | p | p | p
      · exact p x sx tx
      · exact p y sy ty
      · exact p z sz tz
      · exact p w sw tw
    · rw [h x z tx tz, sz] at sx
      contradiction
  · rw [h x y sx sy, ty] at tx
    contradiction

theorem edges_noncross (i : Fin 5) : ∀ s ∈ edges i, ∀ t ∈ edges i, Noncross univ s t := by
  intro s hs t ht
  have left {u : Fin 6 → Bool} (hu : Basis i u) : Noncross univ u t := by
    rcases ht with h | h
    · exact basis_noncross hu h
    intro x hx y hy z hz w hw ux uy uz uw tx ty tz tw
    exact basis_noncross hu h y hy x hx w hw z hz uy ux uw uz
      (by simp [ty]) (by simp [tx]) (by simp [tw]) (by simp [tz])
  rcases hs with h | h
  · exact left h
  intro x hx y hy z hz w hw sx sy sz sw tx ty tz tw
  exact left h z hz w hw x hx y hy
    (by simp [sz]) (by simp [sw]) (by simp [sx]) (by simp [sy]) tz tw tx ty

theorem display {i j : Fin 5} (hne : i ≠ j) (a b : Fin 4) (hab : a ≠ b) :
    ∃ s ∈ edges i, Separates univ (matrix j) a b s := by
  by_cases ha : 2 ≤ a
  · refine ⟨fun x => decide (matrix j x = a), Or.inl (Or.inr ?_), ?_⟩
    · intro x y hx hy
      exact thin j a ha x y (of_decide_eq_true hx) (of_decide_eq_true hy)
    intro x _
    constructor
    · exact fun hx => decide_eq_true hx
    · intro hx
      simp [hx, Ne.symm hab]
  by_cases hb : 2 ≤ b
  · refine ⟨fun x => !(decide (matrix j x = b)), Or.inr (Or.inr ?_), ?_⟩
    · intro x y hx hy
      exact thin j b hb x y (by simpa using hx) (by simpa using hy)
    intro x _
    constructor <;> intro hx <;> simp [hx, hab]
  have pairs : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
  rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨cut i j, Or.inl (Or.inl ⟨j, rfl⟩), fun x _ => cut_valid i j hne x⟩
  · refine ⟨fun x => !(cut i j x), Or.inr (Or.inl ⟨j, ?_⟩), ?_⟩
    · funext x
      simp
    intro x _
    constructor
    · intro hx
      simp [(cut_valid i j hne x).2 hx]
    · intro hx
      simp [(cut_valid i j hne x).1 hx]

theorem four_local : LocalTest univ univ matrix 4 := by
  intro D _ hD
  obtain ⟨i, hi⟩ : ∃ i : Fin 5, i ∉ D := by
    by_contra! hall
    have h := Finset.card_le_card (show (univ : Finset (Fin 5)) ⊆ D from fun i _ => hall i)
    simp at h
    omega
  exact ⟨edges i, edges_noncross i, fun _ hj => display (fun h => hi (h.symm ▸ hj))⟩

end Grid

/-- Four-character tests cannot suffice, already for six taxa. -/
theorem sharp : ∃ M : Fin 5 → Fin 6 → Fin 4,
    LocalTest Finset.univ Finset.univ M 4 ∧ ¬ Compatible Finset.univ Finset.univ M :=
  ⟨Grid.matrix, Grid.four_local, Grid.obstruction⟩

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Setup -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

def weight {α β : Type} (X : Finset α) (C : Finset β) (M : β → α → Fin 4) : ℕ :=
  ∑ i ∈ C, (X.image (M i)).card

structure First {α β : Type} (X : Finset α) (C : Finset β) (M : β → α → Fin 4) : Prop where
  test : LocalTest X C M 5
  bad : ¬ Compatible X C M
  cols : ∀ D : Finset β, D ⊂ C → Compatible X D M
  rows : ∀ Y : Finset α, Y ⊂ X → ∀ N : β → α → Fin 4, LocalTest Y C N 5 → Compatible Y C N
  least : ∀ N : β → α → Fin 4, weight X C N < weight X C M → LocalTest X C N 5 → Compatible X C N

def Exposes {α β : Type} (X : Finset α) (C : Finset β) (M : β → α → Fin 4) (s : α → Bool) : Prop :=
  ∃ H : Set (α → Bool), s ∈ H ∧ (∀ t ∈ H, ∀ u ∈ H, Noncross X t u) ∧
    ∀ i ∈ C, ∀ a b : Fin 4, a ≠ b → ∃ t ∈ H, Separates X (M i) a b t

def mergeAt {α β : Type} [DecidableEq α] [DecidableEq β]
    (M : β → α → Fin 4) (i : β) (x : α) (b : Fin 4) : β → α → Fin 4 :=
  fun j y => if j = i ∧ y = x then b else M j y

theorem Compatible.restrict {α β : Type} {X Y : Finset α} {C D : Finset β} {M : β → α → Fin 4}
    (h : Compatible X C M) (hY : Y ⊆ X) (hD : D ⊆ C) : Compatible Y D M := by
  obtain ⟨H,hc,h⟩ := h
  refine ⟨H,?_,?_⟩
  · intro s hs t ht w hw x hx y hy z hz
    exact hc s hs t ht w (hY hw) x (hY hx) y (hY hy) z (hY hz)
  · intro i hi a b hab
    obtain ⟨s,hs,hst⟩ := h i (hD hi) a b hab
    exact ⟨s,hs,fun x hx => hst x (hY hx)⟩

theorem First.size {α β : Type} {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    (h : First X C M) : 6 ≤ C.card := by
  by_contra h'
  exact h.bad (h.test _ (Subset.refl _) (by omega))

theorem First.erase {α β : Type} [DecidableEq β] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (h : First X C M) {i : β} (hi : i ∈ C) :
    Compatible X (C.erase i) M := h.cols _ (Finset.erase_ssubset hi)

theorem First.row {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (h : First X C M) {Y : Finset α} (hY : Y ⊂ X) :
    Compatible Y C M := h.rows Y hY M fun D hs hd => (h.test D hs hd).restrict hY.1 (Subset.refl _)

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Minimal -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

open Finset

/-- Minimize the number of columns first, then the number of taxa, and finally
    the total number of observed states. At every stage the matrix may change. -/
theorem minimal_failure {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (ht : LocalTest X C M 5) (hn : ¬ Compatible X C M) :
    ∃ Y ⊆ X, ∃ D ⊆ C, ∃ N : β → α → Fin 4, First Y D N := by
  classical
  let bad (Y : Finset α) (D : Finset β) (N : β → α → Fin 4) :=
    LocalTest Y D N 5 ∧ ¬ Compatible Y D N
  let columns := C.powerset.filter fun D => ∃ Y ⊆ X, ∃ N, bad Y D N
  have hc : columns.Nonempty :=
    ⟨C, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), X, Subset.refl _, M, ht, hn⟩⟩
  obtain ⟨D, hD, hminD⟩ := exists_min_image columns Finset.card hc
  obtain ⟨hDC, Y₀, hY₀, hbad⟩ := mem_filter.mp hD
  have hsubD := mem_powerset.mp hDC
  let rows := X.powerset.filter fun Y => ∃ N, bad Y D N
  have hr : rows.Nonempty := ⟨Y₀, mem_filter.mpr ⟨mem_powerset.mpr hY₀, hbad⟩⟩
  obtain ⟨Y, hY, hminY⟩ := exists_min_image rows Finset.card hr
  obtain ⟨hYX, N₀, hb⟩ := mem_filter.mp hY
  have hsubY := mem_powerset.mp hYX
  have hw : ∃ w : ℕ, ∃ N, bad Y D N ∧ weight Y D N = w := ⟨_, N₀, hb, rfl⟩
  obtain ⟨N, ⟨hlocal, hfail⟩, he⟩ := Nat.find_spec hw
  refine ⟨Y, hsubY, D, hsubD, N, hlocal, hfail, ?_, ?_, ?_⟩
  · intro E hE
    by_contra h
    have hl : LocalTest Y E N 5 := fun F hF => hlocal F (hF.trans hE.1)
    exact Nat.not_le.mpr (card_lt_card hE) (hminD E (mem_filter.mpr
      ⟨mem_powerset.mpr (hE.1.trans hsubD), Y, hsubY, N, hl, h⟩))
  · intro Z hZ P hl
    by_contra h
    exact Nat.not_le.mpr (card_lt_card hZ) (hminY Z (mem_filter.mpr
      ⟨mem_powerset.mpr (hZ.1.trans hsubY), P, hl, h⟩))
  · intro P hP hl
    by_contra h
    rw [he] at hP
    exact Nat.find_min hw hP ⟨P, ⟨hl, h⟩, rfl⟩

/-- Relabelling the rows and columns of a compatible table preserves its
    display, even when the maps repeat or discard labels. -/
theorem Compatible.pullback {α β γ δ : Type} {X : Finset α} {C : Finset β}
    {Y : Finset γ} {D : Finset δ} {M : β → α → Fin 4} {N : δ → γ → Fin 4}
    (h : Compatible X C M) (f : Y → X) (g : D → C)
    (he : ∀ j : D, ∀ y : Y, N j y = M (g j) (f y)) :
    Compatible Y D N := by
  classical
  obtain ⟨H, hc, hp⟩ := h
  let liftCut (s : α → Bool) (z : γ) := if hz : z ∈ Y then s (f ⟨z, hz⟩) else false
  refine ⟨{t | ∃ s ∈ H, t = liftCut s}, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ u hu v hv w hw z hz
    simpa only [liftCut, dif_pos hu, dif_pos hv, dif_pos hw, dif_pos hz] using
      hc s hs t ht _ (f ⟨u, hu⟩).property _ (f ⟨v, hv⟩).property
        _ (f ⟨w, hw⟩).property _ (f ⟨z, hz⟩).property
  · intro j hj a b hab
    obtain ⟨s, hs, hsep⟩ := hp _ (g ⟨j, hj⟩).property a b hab
    refine ⟨liftCut s, ⟨s, hs, rfl⟩, ?_⟩
    intro y hy
    have e : N j y = M (g ⟨j, hj⟩) (f ⟨y, hy⟩) := he ⟨j, hj⟩ ⟨y, hy⟩
    simpa only [e, liftCut, dif_pos hy] using hsep _ (f ⟨y, hy⟩).property

/-- Replace the finite sets by ordinals of their exact sizes. Only the labels
    change, including when one of the underlying ambient types is infinite. -/
theorem pad {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (ht : LocalTest X C M 5) (hn : ¬ Compatible X C M) :
    ∃ N : Fin C.card → Fin X.card → Fin 4,
      LocalTest univ univ N 5 ∧ ¬ Compatible univ univ N := by
  classical
  let f := X.equivFin
  let g := C.equivFin
  let N (j : Fin C.card) (y : Fin X.card) := M (g.symm j) (f.symm y)
  refine ⟨N, ?_, ?_⟩
  · intro J _ hJ
    let D := J.image fun j => (g.symm j).val
    have hD : D ⊆ C := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact (g.symm j).property
    have hh := ht D hD (card_image_le.trans hJ)
    exact hh.pullback (fun y => f.symm y)
      (fun j => ⟨(g.symm j).val, mem_image_of_mem (fun z => (g.symm z).val) j.property⟩)
      (fun _ _ => rfl)
  · intro h
    apply hn
    exact h.pullback (fun x => ⟨f x, mem_univ _⟩) (fun i => ⟨g i, mem_univ _⟩)
      (by intro i x; simp [N])

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Marked -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

def shore {α : Type} (X : Finset α) (s : α → Bool) (b : Bool) : Finset α :=
  X.filter fun y => s y = b

def MarkOK {α β : Type} (X : Finset α) (C : Finset β) (M : β → α → Fin 4)
    (s : α → Bool) (b : Bool) (r : β → α) : Prop :=
  ∀ i ∈ C, r i ∈ shore X s (!b) ∧
    ∀ x ∈ shore X s b, ∀ y ∈ shore X s (!b), M i x = M i y → M i x = M i (r i)

def marked {α β : Type} (M : β → α → Fin 4)
    (s : α → Bool) (b : Bool) (r : β → α) : β → α → Fin 4 :=
  fun i y => if s y = b then M i y else M i (r i)

def Frequent {α β : Type} [DecidableEq β] (X : Finset α) (C : Finset β) (M : β → α → Fin 4)
    (s : α → Bool) (J : Finset β) : Prop :=
  J ⊆ C ∧ ∀ j ∈ J, Exposes X (C.erase j) M s

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Slots -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

/-- One side of the cut contains at most one taxon. -/
def ThinCut {α : Type} (X : Finset α) (s : α → Bool) : Prop :=
  ∃ d : Bool, ∀ x ∈ X, ∀ y ∈ X, s x = d → s y = d → x = y

theorem thin_noncross_left {α : Type} {X : Finset α} {s t : α → Bool}
    (hs : ThinCut X s) : Noncross X s t := by
  intro x hx y hy z hz w hw sx sy sz sw tx ty tz tw
  obtain ⟨d, hd⟩ := hs
  cases d with
  | false => exact Bool.noConfusion (tz.symm.trans ((congrArg t (hd z hz w hw sz sw)).trans tw))
  | true => exact Bool.noConfusion (tx.symm.trans ((congrArg t (hd x hx y hy sx sy)).trans ty))

theorem thin_noncross_right {α : Type} {X : Finset α} {s t : α → Bool}
    (ht : ThinCut X t) : Noncross X s t := by
  intro x hx y hy z hz w hw sx sy sz sw tx ty tz tw
  obtain ⟨d, hd⟩ := ht
  cases d with
  | false => exact Bool.noConfusion (sy.symm.trans ((congrArg s (hd y hy w hw ty tw)).trans sw))
  | true => exact Bool.noConfusion (sx.symm.trans ((congrArg s (hd x hx z hz tx tz)).trans sz))

def SparseState {α : Type} (X : Finset α) (c : α → Fin 4) (a : Fin 4) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, c x = a → c y = a → x = y

/-- An essential column has at least two states each containing at least two taxa.
Otherwise adding all cuts with a singleton or empty side restores the column. -/
theorem essential_states {α β : Type} [DecidableEq β] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {i : β}
    (hn : ¬ Compatible X C M) (hcol : Compatible X (C.erase i) M) :
    ∃ a b, a ≠ b ∧ ¬ SparseState X (M i) a ∧ ¬ SparseState X (M i) b := by
  by_contra h
  apply hn
  obtain ⟨H, hcross, hsep⟩ := hcol
  refine ⟨{s | s ∈ H ∨ ThinCut X s}, ?_, ?_⟩
  · intro s hs t ht
    rcases hs with hs | hs
    · rcases ht with ht | ht
      · exact hcross s hs t ht
      · exact thin_noncross_right ht
    · exact thin_noncross_left hs
  · intro j hj a b hab
    by_cases hji : j = i
    · subst j
      by_cases ha : SparseState X (M i) a
      · refine ⟨fun x => decide (M i x = a), Or.inr ⟨true, ?_⟩, ?_⟩
        · intro x hx y hy h₁ h₂
          exact ha x hx y hy (of_decide_eq_true h₁) (of_decide_eq_true h₂)
        · intro x _
          constructor
          · intro h₁
            simp [h₁]
          · intro h₂
            simp [h₂, Ne.symm hab]
      · have hb : SparseState X (M i) b := by
          by_contra hb
          exact h ⟨a, b, hab, ha, hb⟩
        refine ⟨fun x => decide (M i x ≠ b), Or.inr ⟨false, ?_⟩, ?_⟩
        · intro x hx y hy h₁ h₂
          exact hb x hx y hy (by simpa using h₁) (by simpa using h₂)
        · intro x _
          constructor
          · intro h₁
            simp [h₁, hab]
          · intro h₂
            simp [h₂]
    · obtain ⟨s, hs, hcut⟩ := hsep j (Finset.mem_erase.mpr ⟨hji, hj⟩) a b hab
      exact ⟨s, Or.inl hs, hcut⟩

/-- Distinct singleton positions use distinct states, and two additional
observed states are needed by an essential column. -/
theorem singleton_slots_image {α β : Type} [DecidableEq β] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {i : β} (_hi : i ∈ C)
    (hn : ¬ Compatible X C M) (hcol : Compatible X (C.erase i) M) :
    ∃ S : Finset α, S.card + 2 ≤ (X.image (M i)).card ∧
      ∀ x ∈ X, (∀ y ∈ X, M i y = M i x → y = x) → x ∈ S := by
  classical
  let S := X.filter fun x => ∀ y ∈ X, M i y = M i x → y = x
  refine ⟨S, ?_, fun _ hx h => Finset.mem_filter.mpr ⟨hx,h⟩⟩
  obtain ⟨a, b, hab, ha, hb⟩ := essential_states hn hcol
  have hused : ∀ v, ¬ SparseState X (M i) v →
      v ∈ X.image (M i) ∧ v ∉ S.image (M i) := by
    intro v hv
    constructor
    · by_contra h
      apply hv
      intro x hx y hy he _
      exact (h (Finset.mem_image.mpr ⟨x,hx,he⟩)).elim
    · intro h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      have huniq := (Finset.mem_filter.mp hz).2
      apply hv
      intro x hx y hy h₁ h₂
      exact (huniq x hx h₁).trans (huniq y hy h₂).symm
  obtain ⟨hax,has⟩ := hused _ ha
  obtain ⟨hbx,hbs⟩ := hused _ hb
  have hinj : Set.InjOn (M i) S := by
    intro x hx y hy he
    exact (Finset.mem_filter.mp hy).2 x (Finset.mem_filter.mp hx).1 he
  have hsub : insert a (insert b (S.image (M i))) ⊆ X.image (M i) := by
    exact Finset.insert_subset hax
      (Finset.insert_subset hbx (Finset.image_subset_image (Finset.filter_subset _ _)))
  have hcard := Finset.card_le_card hsub
  have hnot : a ∉ insert b (S.image (M i)) := by simp [hab,has]
  rw [Finset.card_insert_of_notMem hnot, Finset.card_insert_of_notMem hbs,
      Finset.card_image_of_injOn hinj] at hcard
  exact hcard

theorem singleton_slots {α β : Type} [DecidableEq β] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {i : β} (hi : i ∈ C)
    (hn : ¬ Compatible X C M) (hcol : Compatible X (C.erase i) M) :
    ∃ S : Finset α, S.card ≤ 2 ∧
      ∀ x ∈ X, (∀ y ∈ X, M i y = M i x → y = x) → x ∈ S := by
  obtain ⟨S,hS,h⟩ := singleton_slots_image hi hn hcol
  have hu := (X.image (M i)).card_le_univ
  rw [Fintype.card_fin] at hu
  exact ⟨S,by omega,h⟩

theorem singleton_slots_miss {α β : Type} [DecidableEq β] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {i : β} (hi : i ∈ C)
    (hn : ¬ Compatible X C M) (hcol : Compatible X (C.erase i) M)
    (hmiss : ∃ a, ∀ x ∈ X, M i x ≠ a) :
    ∃ S : Finset α, S.card ≤ 1 ∧
      ∀ x ∈ X, (∀ y ∈ X, M i y = M i x → y = x) → x ∈ S := by
  obtain ⟨S,hS,h⟩ := singleton_slots_image hi hn hcol
  obtain ⟨a,ha⟩ := hmiss
  have hnot : a ∉ X.image (M i) := by
    intro hm
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hm
    exact ha x hx he
  have hu := Finset.card_lt_univ_of_notMem hnot
  rw [Fintype.card_fin] at hu
  exact ⟨S,by omega,h⟩

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Common -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

def Crosses {α : Type} (X : Finset α) (c : α → Fin 4) (a : Fin 4) (d : α → Fin 4) (p : Fin 4) : Prop :=
  (∃ x ∈ X, c x = a ∧ d x = p) ∧ ∃ y ∈ X, c y ≠ a ∧ d y = p

def Blocked {α β : Type} (X : Finset α) (C : Finset β) (M : β → α → Fin 4) (i : β) (a : Fin 4) : Prop :=
  ∃ h ∈ C, ∃ p q, p ≠ q ∧ Crosses X (M i) a (M h) p ∧ Crosses X (M i) a (M h) q

def Three {α : Type} (X : Finset α) (c : α → Fin 4) : Prop :=
  ∃ a b d, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ ¬ SparseState X c a ∧ ¬ SparseState X c b ∧ ¬ SparseState X c d

def stateCut {α : Type} (c : α → Fin 4) (a : Fin 4) (x : α) : Bool := decide (c x = a)

theorem Three.unique {α : Type} {X : Finset α} {c : α → Fin 4}
    (h : Three X c) {a b : Fin 4} (ha : SparseState X c a) (hb : SparseState X c b) : a = b := by
  obtain ⟨u,v,w,huv,huw,hvw,hu,hv,hw⟩ := h
  have ua : u ≠ a := fun e => hu (e.symm ▸ ha)
  have ub : u ≠ b := fun e => hu (e.symm ▸ hb)
  have va : v ≠ a := fun e => hv (e.symm ▸ ha)
  have vb : v ≠ b := fun e => hv (e.symm ▸ hb)
  have wa : w ≠ a := fun e => hw (e.symm ▸ ha)
  have wb : w ≠ b := fun e => hw (e.symm ▸ hb)
  by_contra hab
  have he : ({u,v,w,a,b} : Finset (Fin 4)).card ≤ 4 := by
    simpa using ({u,v,w,a,b} : Finset (Fin 4)).card_le_univ
  simp [huv,huw,hvw,ua,ub,va,vb,wa,wb,hab] at he

theorem nonsparse_pair {α : Type} {X : Finset α} {c : α → Fin 4} {a : Fin 4}
    (h : ¬ SparseState X c a) : ∃ x ∈ X, ∃ y ∈ X, c x = a ∧ c y = a ∧ x ≠ y := by
  unfold SparseState at h
  push Not at h
  exact h

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Project -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

/-- If a cut takes both values on one shore of a compatible split, it
takes a single value on the opposite shore. -/
theorem Noncross.opposite_eq {α : Type} {X : Finset α} {s t : α → Bool}
    {b : Bool} {u v w z : α} (h : Noncross X s t)
    (hu : u ∈ shore X s b) (hv : v ∈ shore X s b) (tu : t u = true) (tv : t v = false)
    (hw : w ∈ shore X s (!b)) (hz : z ∈ shore X s (!b)) : t w = t z := by
  have no (p q : α) (hp : p ∈ shore X s (!b)) (hq : q ∈ shore X s (!b))
      (tp : t p = true) (tq : t q = false) : False := by
    obtain ⟨hu', su⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv', sv⟩ := Finset.mem_filter.mp hv
    obtain ⟨hp', sp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq', sq⟩ := Finset.mem_filter.mp hq
    cases b
    · exact h p hp' q hq' u hu' v hv' sp sq su sv tp tq tu tv
    · exact h u hu' v hv' p hp' q hq' su sv sp sq tu tv tp tq
  cases tw : t w <;> cases tz : t z
  · rfl
  · exact (no z w hz hw tz tw).elim
  · exact (no w z hw hz tw tz).elim
  · rfl

/-- Project the display to one shore with a single marker on the other.
A cut which varies on the retained shore already has the correct marker
value. For a constant cut, changing the marker adds at most a pendant split. -/
theorem marked_project {α β : Type} [DecidableEq α] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {s : α → Bool} {b : Bool} {x : α} {r : β → α}
    (hx : x ∈ shore X s (!b)) (hr : MarkOK X C M s b r) (h : Exposes X C M s) :
    Compatible (insert x (shore X s b)) C (marked M s b r) := by
  obtain ⟨H, hs, hnc, hsep⟩ := h
  let Y := insert x (shore X s b)
  have sub : Y ⊆ X := Finset.insert_subset (Finset.mem_filter.mp hx).1 (Finset.filter_subset _ _)
  let pendant (t : α → Bool) := ∃ d : Bool, ∀ y ∈ Y, t y = d → y = x
  refine ⟨{t | t ∈ H ∨ pendant t}, ?_, ?_⟩
  · intro p hp q hq u hu v hv w hw z hz pu pv pw pz qu qv qw qz
    rcases hp with hp | ⟨d, hd⟩
    · rcases hq with hq | ⟨d, hd⟩
      · exact hnc p hp q hq u (sub hu) v (sub hv) w (sub hw) z (sub hz)
          pu pv pw pz qu qv qw qz
      cases d
      · rw [hd v hv qv, ← hd z hz qz, pz] at pv
        contradiction
      · rw [hd u hu qu, ← hd w hw qw, pw] at pu
        contradiction
    · cases d
      · rw [hd w hw pw, ← hd z hz pz, qz] at qw
        contradiction
      · rw [hd u hu pu, ← hd v hv pv, qv] at qu
        contradiction
  · intro i hi a c hac
    obtain ⟨t, ht, htsep⟩ := hsep i hi a c hac
    have hri := (hr i hi).1
    have sx : s x ≠ b := by simp [(Finset.mem_filter.mp hx).2]
    by_cases varies : (∃ u ∈ shore X s b, t u = true) ∧ (∃ v ∈ shore X s b, t v = false)
    · obtain ⟨⟨u, hu, tu⟩, v, hv, tv⟩ := varies
      have tx := (hnc s hs t ht).opposite_eq hu hv tu tv hx hri
      refine ⟨t, Or.inl ht, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · simpa only [marked, if_neg sx, tx] using htsep (r i) (Finset.mem_filter.mp hri).1
      · simpa only [marked, if_pos (Finset.mem_filter.mp hy').2] using
          htsep y (Finset.mem_filter.mp hy').1
    · let q := fun y => if s y = b then t y else t (r i)
      have missing : ∃ d : Bool, ¬ ∃ y ∈ shore X s b, t y = d := by
        by_cases has : ∃ u ∈ shore X s b, t u = true
        · exact ⟨false, fun hfalse => varies ⟨has, hfalse⟩⟩
        · exact ⟨true, has⟩
      obtain ⟨d, hd⟩ := missing
      refine ⟨q, Or.inr ⟨d, ?_⟩, ?_⟩
      · intro y hy hq
        rcases Finset.mem_insert.mp hy with e | hy'
        · exact e
        · exact (hd ⟨y, hy', by simpa only [q, if_pos (Finset.mem_filter.mp hy').2] using hq⟩).elim
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · simpa only [marked, q, if_neg sx] using htsep (r i) (Finset.mem_filter.mp hri).1
        · simpa only [marked, q, if_pos (Finset.mem_filter.mp hy').2] using
            htsep y (Finset.mem_filter.mp hy').1

/-- With two distinct omissions, each column occurs in a display exposing
the split. Therefore it has at most one crossing state, whose representative
can be used as its marker. -/
theorem pick_mark {α β : Type} [DecidableEq β] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {s : α → Bool} {b : Bool} {x : α} {J : Finset β}
    (hx : x ∈ shore X s (!b)) (h : Frequent X C M s J) (hj : 2 ≤ J.card) :
    ∃ r : β → α, MarkOK X C M s b r := by
  classical
  have one (i : β) : ∃ z ∈ shore X s (!b), i ∈ C →
      ∀ u ∈ shore X s b, ∀ v ∈ shore X s (!b), M i u = M i v → M i u = M i z := by
    by_cases cross : ∃ p ∈ shore X s b, ∃ q ∈ shore X s (!b), M i p = M i q
    · obtain ⟨p, hp, q, hq, hpq⟩ := cross
      refine ⟨q, hq, ?_⟩
      intro hi u hu v hv huv
      obtain ⟨j, hjJ, hji⟩ := Finset.exists_mem_ne hj i
      obtain ⟨H, hs, hnc, hsep⟩ := h.2 j hjJ
      by_contra hne
      obtain ⟨t, ht, htsep⟩ := hsep i (Finset.mem_erase.mpr ⟨hji.symm, hi⟩) _ _ hne
      have tu := (htsep u (Finset.mem_filter.mp hu).1).1 rfl
      have tp := (htsep p (Finset.mem_filter.mp hp).1).2 hpq
      have tv := (htsep v (Finset.mem_filter.mp hv).1).1 huv.symm
      have tq := (htsep q (Finset.mem_filter.mp hq).1).2 rfl
      have heq := (hnc s hs t ht).opposite_eq hu hp tu tp hv hq
      rw [tv, tq] at heq
      contradiction
    · exact ⟨x, hx, fun _ u hu v hv huv => (cross ⟨u, hu, v, hv, huv⟩).elim⟩
  choose r hr using one
  exact ⟨r, fun i hi => ⟨(hr i).1, (hr i).2 hi⟩⟩

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Glue -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states
namespace Gluing

def side {α : Type} [DecidableEq α] (X : Finset α) (x : α) (s : α → Bool) (b : Bool) :
    Finset α := insert x ((X.erase x).filter fun y => s y = b)

def project {α : Type} (x : α) (s : α → Bool) (b : Bool) (y : α) : α :=
  if s y = b then y else x

theorem mem_side {α : Type} [DecidableEq α] {X : Finset α} {x y : α}
    {s : α → Bool} {b : Bool} (hy : y ∈ X) :
    project x s b y ∈ side X x s b := by
  unfold project side
  split
  next h =>
    by_cases e : y = x
    · subst y
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨e, hy⟩, h⟩)
  next => exact Finset.mem_insert_self _ _

theorem side_strict {α : Type} [DecidableEq α] {X : Finset α} {x y : α}
    {s : α → Bool} {b : Bool} (hx : x ∈ X) (hy : y ∈ X.erase x) (h : s y ≠ b) :
    side X x s b ⊂ X := by
  constructor
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hx
    · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).2
  · intro hg
    obtain ⟨hne, hy'⟩ := Finset.mem_erase.mp hy
    rcases Finset.mem_insert.mp (hg hy') with e | hf
    · exact hne e
    · exact h (Finset.mem_filter.mp hf).2

def apart {α : Type} [DecidableEq α] (x : α) (y : α) : Bool := decide (y ≠ x)

theorem local_noncross {α : Type} [DecidableEq α] {Y : Finset α} {x : α}
    {H : Set (α → Bool)} (h : ∀ r ∈ H, ∀ t ∈ H, Noncross Y r t)
    {r t : α → Bool} (hr : r ∈ H ∨ r = apart x) (ht : t ∈ H ∨ t = apart x) :
    Noncross Y r t := by
  rcases hr with hr | rfl
  · rcases ht with ht | rfl
    · exact h r hr t ht
    · intro u _ v _ w _ z _ _ rv _ rz _ tv _ tz
      simp [apart] at tv tz
      exact (show true ≠ false by decide) (rv.symm.trans ((congrArg r (tv.trans tz.symm)).trans rz))
  · intro u _ v _ w _ z _ _ _ rw rz _ _ tw tz
    simp [apart] at rw rz
    exact (show true ≠ false by decide) (tw.symm.trans ((congrArg t (rw.trans rz.symm)).trans tz))

theorem independent {α : Type} (X : Finset α) (r t : α → Bool) (b c : Bool)
    (h : ∀ y, r y = b ∨ t y = c) : Noncross X r t := by
  intro u _ v _ w _ z _ ru rv rw rz tu tv tw tz
  cases b <;> cases c
  · simpa [ru, tu] using h u
  · simpa [rv, tv] using h v
  · simpa [rw, tw] using h w
  · simpa [rz, tz] using h z

def union {α : Type} [DecidableEq α] (x : α) (s : α → Bool)
    (H : Bool → Set (α → Bool)) : Set (α → Bool) :=
  {q | ∃ b r, (r ∈ H b ∨ r = apart x) ∧ q = r ∘ project x s b}

theorem union_noncross {α : Type} [DecidableEq α] {X : Finset α}
    {x : α} {s : α → Bool} {H : Bool → Set (α → Bool)}
    (h : ∀ b, ∀ r ∈ H b, ∀ t ∈ H b, Noncross (side X x s b) r t) :
    ∀ r ∈ union x s H, ∀ t ∈ union x s H, Noncross X r t := by
  rintro _ ⟨b, r, hr, rfl⟩ _ ⟨c, t, ht, rfl⟩
  by_cases e : b = c
  · subst c
    intro u hu v hv w hw z hz
    exact local_noncross (h b) hr ht _ (mem_side hu) _ (mem_side hv)
      _ (mem_side hw) _ (mem_side hz)
  · apply independent _ _ _ (r x) (t x)
    intro y
    by_cases hy : s y = b
    · exact Or.inr (by simp [project, hy, e])
    · exact Or.inl (by simp [project, hy])

theorem state_side {α : Type} [DecidableEq α] {X : Finset α}
    {x : α} {s : α → Bool} {m : α → Fin 4}
    (hs : ∀ u ∈ X.erase x, ∀ v ∈ X.erase x, m u = m v → m u ≠ m x → s u = s v)
    (a : Fin 4) : ∃ b, ∀ y ∈ X, m y = a → m x = a ∨ s y = b := by
  by_cases h : ∃ y ∈ X, m y = a
  · obtain ⟨z, hz, e⟩ := h
    refine ⟨s z, ?_⟩
    intro y hy ey
    by_cases ex : m x = a
    · exact Or.inl ex
    · have yn : y ≠ x := by rintro rfl; exact ex ey
      have zn : z ≠ x := by rintro rfl; exact ex e
      exact Or.inr (hs y (Finset.mem_erase.mpr ⟨yn, hy⟩) z
        (Finset.mem_erase.mpr ⟨zn, hz⟩) (ey.trans e.symm) (fun he => ex (he.symm.trans ey)))
  · exact ⟨false, fun y hy ey => False.elim (h ⟨y, hy, ey⟩)⟩

theorem project_value {α : Type} {X : Finset α} {x : α} {s : α → Bool}
    {m : α → Fin 4} {a : Fin 4} {b : Bool}
    (h : ∀ y ∈ X, m y = a → m x = a ∨ s y = b)
    {y : α} (hy : y ∈ X) (he : m y = a) : m (project x s b y) = a := by
  unfold project
  split
  · exact he
  next hn => exact (h y hy he).resolve_right hn

theorem union_separates {α : Type} [DecidableEq α] {X : Finset α}
    {x : α} {s : α → Bool} {m : α → Fin 4} {H : Bool → Set (α → Bool)}
    {a b : Fin 4} (hl : ∀ d, ∃ r ∈ H d, Separates (side X x s d) m a b r)
    (hs : ∀ u ∈ X.erase x, ∀ v ∈ X.erase x, m u = m v → m u ≠ m x → s u = s v) :
    ∃ r ∈ union x s H, Separates X m a b r := by
  obtain ⟨p, hp⟩ := state_side hs a
  obtain ⟨q, hq⟩ := state_side hs b
  have same (d : Bool) (ha : ∀ y ∈ X, m y = a → m x = a ∨ s y = d)
      (hb : ∀ y ∈ X, m y = b → m x = b ∨ s y = d) :
      ∃ r ∈ union x s H, Separates X m a b r := by
    obtain ⟨r, hr, h⟩ := hl d
    refine ⟨_, ⟨d, r, Or.inl hr, rfl⟩, ?_⟩
    intro y hy
    exact ⟨fun he => (h _ (mem_side hy)).1 (project_value ha hy he),
           fun he => (h _ (mem_side hy)).2 (project_value hb hy he)⟩
  by_cases ex : m x = a
  · exact same q (fun _ _ _ => Or.inl ex) hq
  by_cases fx : m x = b
  · exact same p hp (fun _ _ _ => Or.inl fx)
  by_cases e : p = q
  · subst q
    exact same p hp hq
  refine ⟨_, ⟨p, apart x, Or.inr rfl, rfl⟩, ?_⟩
  intro y hy
  constructor
  · intro he
    have yn : y ≠ x := by rintro rfl; exact ex he
    simp [project, apart, (hp y hy he).resolve_left ex, yn]
  · intro he
    simp [project, apart, (hq y hy he).resolve_left fx, Ne.symm e]

end Gluing

theorem avoid_connected {α β : Type} [DecidableEq α] {X : Finset α}
    {C : Finset β} {M : β → α → Fin 4} {x : α} (hx : x ∈ X)
    (hn : ¬ Compatible X C M) (hrow : ∀ Y : Finset α, Y ⊂ X → Compatible Y C M)
    (s : α → Bool) (hs : ∀ k ∈ C, ∀ u ∈ X.erase x, ∀ v ∈ X.erase x,
        M k u = M k v → M k u ≠ M k x → s u = s v) :
    ∀ u ∈ X.erase x, ∀ v ∈ X.erase x, s u = s v := by
  intro u hu v hv
  by_contra e
  have sides (b : Bool) : Compatible (Gluing.side X x s b) C M := by
    apply hrow
    by_cases h : s u = b
    · exact Gluing.side_strict hx hv (fun f => e (h.trans f.symm))
    · exact Gluing.side_strict hx hu h
  unfold Compatible at sides
  choose H hH using sides
  apply hn
  refine ⟨Gluing.union x s H, Gluing.union_noncross (fun b => (hH b).1), ?_⟩
  intro k hk a b hab
  exact Gluing.union_separates (fun d => (hH d).2 k hk a b hab) (hs k hk)

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Join -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states
namespace Joining

open Gluing (apart project)

/-- Extend a cut on one marked shore by sending the opposite shore to its marker.
The cut separating that marker from its shore is always available. -/
def cuts {α : Type} [DecidableEq α] (m : Bool → α) (s : α → Bool)
    (H : Bool → Set (α → Bool)) : Set (α → Bool) :=
  {u | ∃ b r, (r ∈ H b ∨ r = apart (m b)) ∧ u = r ∘ project (m b) s b}

theorem mem_marked {α : Type} [DecidableEq α] {X : Finset α} {z : α}
    {s : α → Bool} {b : Bool} {u : α} (hz : z ∈ X) :
    project u s b z ∈ insert u (shore X s b) := by
  unfold project
  split
  next h => exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz,h⟩)
  next => exact Finset.mem_insert_self _ _

theorem noncross {α : Type} [DecidableEq α] {X : Finset α}
    {m : Bool → α} {s : α → Bool} {H : Bool → Set (α → Bool)}
    (h : ∀ b, ∀ r ∈ H b, ∀ t ∈ H b, Noncross (insert (m b) (shore X s b)) r t) :
    ∀ r ∈ cuts m s H, ∀ t ∈ cuts m s H, Noncross X r t := by
  rintro _ ⟨b, r, hr, rfl⟩ _ ⟨c, t, ht, rfl⟩
  by_cases e : b = c
  · subst c
    intro u hu v hv w hw z hz
    exact Gluing.local_noncross (h b) hr ht _ (mem_marked hu) _ (mem_marked hv)
      _ (mem_marked hw) _ (mem_marked hz)
  · apply Gluing.independent _ _ _ (r (m b)) (t (m c))
    intro y
    by_cases hy : s y = b
    · exact Or.inr (by simp [project, hy, e])
    · exact Or.inl (by simp [project, hy])

/-- A state visible on one shore retains its label under projection to that shore,
because a crossing state is represented at the marker. -/
theorem value {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {s : α → Bool} {d : Bool} {r : β → α}
    {m y : α} {i : β} {a : Fin 4} (hm : s m = !d) (hr : MarkOK X C M s d r)
    (hi : i ∈ C) (ha : (∃ z ∈ X, M i z = a) → ∃ z ∈ shore X s d, M i z = a)
    (hy : y ∈ X) (he : M i y = a) :
    marked M s d r i (project m s d y) = a := by
  by_cases e : s y = d
  · simp [project, e, marked, he]
  · obtain ⟨z, hz, ez⟩ := ha ⟨y, hy, he⟩
    have hn : s y = !d := by cases d <;> simpa using e
    have hy' : y ∈ shore X s (!d) := Finset.mem_filter.mpr ⟨hy, hn⟩
    have h := (hr i hi).2 z hz y hy' (ez.trans he.symm)
    have h' := h.symm.trans ez
    simp [project, e, marked, hm, h']

theorem separates {α β : Type} [DecidableEq α] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {s : α → Bool} {m : Bool → α}
    {r : Bool → β → α} {H : Bool → Set (α → Bool)} {i : β} {a b : Fin 4}
    (hm : ∀ d, s (m d) = !d) (hr : ∀ d, MarkOK X C M s d (r d)) (hi : i ∈ C)
    (hl : ∀ d, ∃ u ∈ H d,
      Separates (insert (m d) (shore X s d)) (marked M s d (r d) i) a b u) :
    ∃ u ∈ cuts m s H, Separates X (M i) a b u := by
  let visible (d : Bool) (c : Fin 4) :=
    (∃ z ∈ X, M i z = c) → ∃ z ∈ shore X s d, M i z = c
  have from_row {z : α} {c : Fin 4} {d : Bool}
      (hz : z ∈ X) (e : M i z = c) (hd : s z = d) : visible d c :=
    fun _ => ⟨z, Finset.mem_filter.mpr ⟨hz,hd⟩, e⟩
  have some_side (c : Fin 4) : ∃ d, visible d c := by
    by_cases h : ∃ z ∈ X, M i z = c
    · obtain ⟨z, hz, e⟩ := h
      exact ⟨s z, from_row hz e rfl⟩
    · exact ⟨false, fun hv => (h hv).elim⟩
  by_cases overlap : ∃ d, visible d a ∧ visible d b
  · obtain ⟨d, ha, hb⟩ := overlap
    obtain ⟨u, hu, h⟩ := hl d
    refine ⟨_, ⟨d, u, Or.inl hu, rfl⟩, ?_⟩
    intro z hz
    exact ⟨fun e => (h _ (mem_marked hz)).1 (value (hm d) (hr d) hi ha hz e),
           fun e => (h _ (mem_marked hz)).2 (value (hm d) (hr d) hi hb hz e)⟩
  obtain ⟨p, hp⟩ := some_side a
  obtain ⟨q, hq⟩ := some_side b
  have hn : p ≠ q := by rintro rfl; exact overlap ⟨p, hp, hq⟩
  refine ⟨_, ⟨p, apart (m p), Or.inr rfl, rfl⟩, ?_⟩
  intro z hz
  constructor
  · intro e
    have hne : s z ≠ q := fun h => overlap ⟨q, from_row hz e h, hq⟩
    have h : s z = p := by
      cases p <;> cases q <;> first | exact (hn rfl).elim | simpa using hne
    have he : z ≠ m p := by
      intro eq
      rw [eq, hm] at h
      simp at h
    simp [project, apart, h, he]
  · intro e
    have hne : s z ≠ p := fun h => overlap ⟨p, hp, from_row hz e h⟩
    simp [project, apart, hne]

end Joining

theorem marked_join {α β : Type} [DecidableEq α] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {s : α → Bool} {x y : α}
    (hx : x ∈ shore X s false) (hy : y ∈ shore X s true) {r t : β → α}
    (hr : MarkOK X C M s true r) (ht : MarkOK X C M s false t)
    (ha : Compatible (insert x (shore X s true)) C (marked M s true r))
    (hb : Compatible (insert y (shore X s false)) C (marked M s false t)) :
    Compatible X C M := by
  let m : Bool → α := fun d => if d then x else y
  let ρ : Bool → β → α := fun d => if d then r else t
  have hm (d : Bool) : s (m d) = !d := by
    cases d
    · exact (Finset.mem_filter.mp hy).2
    · exact (Finset.mem_filter.mp hx).2
  have hρ (d : Bool) : MarkOK X C M s d (ρ d) := by cases d <;> assumption
  have hd (d : Bool) :
      Compatible (insert (m d) (shore X s d)) C (marked M s d (ρ d)) := by
    cases d <;> assumption
  unfold Compatible at hd
  choose H hH using hd
  refine ⟨Joining.cuts m s H, Joining.noncross (fun d => (hH d).1), ?_⟩
  intro i hi a b hab
  exact Joining.separates hm hρ hi (fun d => (hH d).2 i hi a b hab)

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## SplitBound -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

open Finset

theorem marked_ssubset {α : Type} [DecidableEq α] {X : Finset α} {s : α → Bool}
    {b : Bool} {x : α} (hx : x ∈ shore X s (!b)) (hc : 2 ≤ (shore X s (!b)).card) :
    insert x (shore X s b) ⊂ X := by
  refine ⟨insert_subset (mem_filter.mp hx).1 (filter_subset _ _), ?_⟩
  intro h
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne hc x
  obtain ⟨hyX, sy⟩ := mem_filter.mp hy
  have he := (mem_filter.mp ((mem_insert.mp (h hyX)).resolve_left hyx)).2
  simp [sy] at he

/-- In a marked column with four states, the original value of the representative
    must occur somewhere. If it occurs on the retained shore then it is crossing,
    and the marker is already assigned this value. -/
theorem marked_full_eq {α β : Type} [DecidableEq α] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {s : α → Bool} {b : Bool} {r : β → α} {x : α}
    {i : β} (hx : x ∈ shore X s (!b)) (hr : MarkOK X C M s b r) (hi : i ∈ C)
    (ha : ((insert x (shore X s b)).image (marked M s b r i)).card = 4) :
    ∀ z ∈ insert x (shore X s b), marked M s b r i z = M i z := by
  have sx : s x ≠ b := by simp [(mem_filter.mp hx).2]
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · have hmem : M i z ∈ (insert z (shore X s b)).image (marked M s b r i) := by
      rw [eq_univ_of_card ((insert z (shore X s b)).image (marked M s b r i))
        (by rw [Fintype.card_fin]; exact ha)]
      exact mem_univ _
    obtain ⟨u, hu, he⟩ := mem_image.mp hmem
    rcases mem_insert.mp hu with rfl | hu
    · exact he
    simp only [marked, if_pos (mem_filter.mp hu).2] at he
    simp only [marked, if_neg sx]
    exact ((hr i hi).2 u hu z hx he).symm.trans he
  · simp [marked, (mem_filter.mp hz).2]

/-- Every omission permitting a fixed split belongs to one minimal incompatible
    test on a smaller marked table. Some column in this test has lost a state,
    since otherwise the original five-locality test would display it. -/
theorem split_witness {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} (h : First X C M)
    {s : α → Bool} {J : Finset β} (hf : Frequent X C M s J)
    (hs : ∀ b, 2 ≤ (shore X s b).card) (hj : 2 ≤ J.card) :
    ∃ Y ⊂ X, ∃ D ⊆ C, ∃ N : β → α → Fin 4,
      J ⊆ D ∧ D.card ≤ 5 ∧ ¬ Compatible Y D N ∧
      (∀ E : Finset β, E ⊂ D → Compatible Y E N) ∧
      ¬ (∀ i ∈ D, (Y.image (N i)).card = 4) := by
  classical
  by_contra none
  have side (b : Bool) : ∃ x ∈ shore X s (!b), ∃ r, MarkOK X C M s b r ∧
      Compatible (insert x (shore X s b)) C (marked M s b r) := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (shore X s (!b)).card from lt_of_lt_of_le
      (by decide : 0 < 2) (hs (!b)))
    obtain ⟨r, hr⟩ := pick_mark hx hf hj
    let Y := insert x (shore X s b)
    let N := marked M s b r
    have hy : Y ⊂ X := marked_ssubset hx (hs (!b))
    refine ⟨x, hx, r, hr, h.rows Y hy N ?_⟩
    intro F hF hsize
    by_contra hbad
    let tests := F.powerset.filter fun D => ¬ Compatible Y D N
    have ht : tests.Nonempty := ⟨F, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hbad⟩⟩
    obtain ⟨D, hD, hmin⟩ := exists_min_image tests Finset.card ht
    obtain ⟨hDF, hd⟩ := mem_filter.mp hD
    have hsub := mem_powerset.mp hDF
    have hDC := hsub.trans hF
    have hcard := (card_le_card hsub).trans hsize
    apply none
    refine ⟨Y, hy, D, hDC, N, ?_, hcard, hd, ?_, ?_⟩
    · intro j hjJ
      by_contra hjD
      apply hd
      have he := hf.2 j hjJ
      have hmark : MarkOK X (C.erase j) M s b r :=
        fun i hi => hr i (mem_erase.mp hi).2
      exact (marked_project hx hmark he).restrict (Subset.refl _) (fun i hi =>
        mem_erase.mpr ⟨fun e => hjD (e ▸ hi), hDC hi⟩)
    · intro E he
      by_contra hbad'
      exact Nat.not_le.mpr (card_lt_card he)
        (hmin E (mem_filter.mpr ⟨mem_powerset.mpr (he.1.trans hsub), hbad'⟩))
    · intro hall
      apply hd
      obtain ⟨H, hH, hp⟩ := (h.test D hDC hcard).restrict hy.1 (Subset.refl _)
      refine ⟨H, hH, ?_⟩
      intro i hi a c hac
      obtain ⟨t, ht, hsep⟩ := hp i hi a c hac
      refine ⟨t, ht, ?_⟩
      intro z hz
      have heq : N i z = M i z := marked_full_eq hx hr (hDC hi) (hall i hi) z hz
      rw [heq]
      exact hsep z hz
  obtain ⟨x, hx, r, hr, h₁⟩ := side true
  obtain ⟨y, hy, t, ht, h₂⟩ := side false
  exact h.bad (marked_join hx hy hr ht h₁ h₂)

theorem split_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} (h : First X C M)
    {s : α → Bool} {J : Finset β} (hf : Frequent X C M s J)
    (hs : ∀ b, 2 ≤ (shore X s b).card) : J.card ≤ 5 := by
  by_cases hj : 2 ≤ J.card
  · obtain ⟨_, _, _, _, _, hsub, hcard, _⟩ := split_witness h hf hs hj
    exact (card_le_card hsub).trans hcard
  omega

theorem split_bound_of_full_arity {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} (h : First X C M)
    {s : α → Bool} {J : Finset β} (hf : Frequent X C M s J)
    (hs : ∀ b, 2 ≤ (shore X s b).card)
    (full : ∀ (Y : Finset α) (D : Finset β) (N : β → α → Fin 4), D.card = 5 →
      ¬ Compatible Y D N → (∀ E : Finset β, E ⊂ D → Compatible Y E N) →
      ∀ i ∈ D, (Y.image (N i)).card = 4) :
    J.card ≤ 4 := by
  by_cases hj : 2 ≤ J.card
  · obtain ⟨Y, _, D, _, N, hsub, hcard, hbad, hmin, hmiss⟩ := split_witness h hf hs hj
    have hne : D.card ≠ 5 := fun he => hmiss (full Y D N he hbad hmin)
    have := card_le_card hsub
    omega
  omega

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Expose -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

theorem expose_state {α β : Type} {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    {H : Set (α → Bool)} {c : α → Fin 4} {a : Fin 4}
    (hnc : ∀ s ∈ H, ∀ t ∈ H, Noncross X s t)
    (hd : ∀ i ∈ C, ∀ b d : Fin 4, b ≠ d → ∃ s ∈ H, Separates X (M i) b d s)
    (he : ∀ s ∈ H, ∀ x ∈ X, ∀ y ∈ X, c x = a → c y = a → s x ≠ s y →
      ∀ u ∈ X, ∀ v ∈ X, c u ≠ a → c v ≠ a → s u = s v) :
    Exposes X C M (stateCut c a) := by

  let r := stateCut c a
  have hn (s : α → Bool) (hs : s ∈ H) : Noncross X r s := by
    intro x hx y hy u hu v hv rx ry ru rv sx sy su sv
    simp only [r, stateCut, decide_eq_true_eq, decide_eq_false_iff_not] at rx ry ru rv
    have e := he s hs x hx y hy rx ry (by simp [sx,sy]) u hu v hv ru rv
    simp [su,sv] at e
  refine ⟨insert r H, Set.mem_insert _ _, ?_, ?_⟩
  · intro s hs t ht
    rcases Set.mem_insert_iff.mp hs with rfl | hs
    · rcases Set.mem_insert_iff.mp ht with rfl | ht
      · intro x hx y hy u hu v hv _ sy _ _ _ ty
        exact Bool.noConfusion (sy.symm.trans ty)
      · exact hn t ht
    · rcases Set.mem_insert_iff.mp ht with rfl | ht
      · intro x hx y hy u hu v hv sx sy su sv tx ty tu tv
        exact hn s hs x hx u hu y hy v hv tx tu ty tv sx su sy sv
      · exact hnc s hs t ht
  · intro i hi b d hbd
    obtain ⟨s,hs,hsep⟩ := hd i hi b d hbd
    exact ⟨s,Set.mem_insert_of_mem _ hs,hsep⟩

theorem exposure_bound {α β : Type} [DecidableEq α] [DecidableEq β] {X : Finset α}
    {C : Finset β} {M : β → α → Fin 4} (h : First X C M)
    {i : β} (hi : i ∈ C) (_h3 : Three X (M i)) {a : Fin 4} (ha : ¬ SparseState X (M i) a)
    {J : Finset β} (hj : J ⊆ C) (hf : ∀ j ∈ J, Exposes X (C.erase j) M (stateCut (M i) a)) :
    J.card ≤ 5 := by
  apply split_bound h (s := stateCut (M i) a) ⟨hj,hf⟩
  have hex : ∃ b, b ≠ a ∧ ¬ SparseState X (M i) b := by
    obtain ⟨b,d,hbd,hb,hd⟩ := essential_states h.bad (h.erase hi)
    by_cases e : b = a
    · exact ⟨d, e ▸ hbd.symm,hd⟩
    · exact ⟨b,e,hb⟩
  intro b
  apply Finset.one_lt_card.mpr
  cases b
  · obtain ⟨d,hda,hd⟩ := hex
    obtain ⟨x,hx,y,hy,h₁,h₂,hxy⟩ := nonsparse_pair hd
    exact ⟨x,mem_filter.mpr ⟨hx,by simp [stateCut,h₁,hda]⟩,
      y,mem_filter.mpr ⟨hy,by simp [stateCut,h₂,hda]⟩,hxy⟩
  · obtain ⟨x,hx,y,hy,h₁,h₂,hxy⟩ := nonsparse_pair ha
    exact ⟨x,mem_filter.mpr ⟨hx,by simp [stateCut,h₁]⟩,
      y,mem_filter.mpr ⟨hy,by simp [stateCut,h₂]⟩,hxy⟩

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Merger -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states
open Finset

theorem merge_other {α β : Type} [DecidableEq α] [DecidableEq β] (M : β → α → Fin 4)
    (i : β) (x : α) (b : Fin 4) {j : β} (h : j ≠ i) :
    mergeAt M i x b j = M j := by
  funext y
  simp [mergeAt, h]

theorem merge_image {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {M : β → α → Fin 4} {i : β} {x : α}
    (hs : ∀ y ∈ X, M i y = M i x → y = x)
    {b : Fin 4} (hb : b ∈ X.image (M i)) (hne : b ≠ M i x) :
    X.image (mergeAt M i x b i) = (X.image (M i)).erase (M i x) := by
  ext a
  constructor
  · intro ha
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    by_cases he : u = x
    · simpa [mergeAt, he] using mem_erase.mpr ⟨hne, hb⟩
    · have hux : M i u ≠ M i x := fun h => he (hs _ hu h)
      simpa [mergeAt, he] using mem_erase.mpr ⟨hux, mem_image.mpr ⟨u, hu, rfl⟩⟩
  · intro ha
    obtain ⟨hax, ha⟩ := mem_erase.mp ha
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    have hux : u ≠ x := fun h => hax (congrArg (M i) h)
    exact mem_image.mpr ⟨u, hu, by simp [mergeAt, hux]⟩

theorem merge_weight {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    {i : β} (hi : i ∈ C) {x : α} (hx : x ∈ X)
    (hs : ∀ y ∈ X, M i y = M i x → y = x)
    {b : Fin 4} (hb : b ∈ X.image (M i)) (hne : b ≠ M i x) :
    weight X C (mergeAt M i x b) < weight X C M := by
  have he : (∑ j ∈ C.erase i, (X.image (mergeAt M i x b j)).card) =
      ∑ j ∈ C.erase i, (X.image (M j)).card := by
    apply sum_congr rfl
    intro j hj
    rw [merge_other _ _ _ _ (mem_erase.mp hj).1]
  unfold weight
  rw [← add_sum_erase C (fun j => (X.image (mergeAt M i x b j)).card) hi,
    ← add_sum_erase C (fun j => (X.image (M j)).card) hi, he, merge_image hs hb hne]
  exact Nat.add_lt_add_right (card_lt_card (erase_ssubset (mem_image_of_mem _ hx))) _

/-- Restore a singleton on its pendant edge. The target state b need not be
observed for this implication. -/
theorem restore_singleton {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} {i : β} {x : α} {b : Fin 4}
    (hs : ∀ y ∈ X, M i y = M i x → y = x)
    (hd : Compatible X C (mergeAt M i x b)) : Compatible X C M := by
  obtain ⟨H, hn, hd⟩ := hd
  refine ⟨{s | s ∈ H ∨ ThinCut X s}, ?_, ?_⟩
  · intro s hs' t ht
    rcases hs' with hsH | h
    · rcases ht with htH | h
      · exact hn s hsH t htH
      · exact thin_noncross_right h
    · exact thin_noncross_left h
  · intro j hj a d had
    by_cases hij : j = i
    · subst j
      by_cases ha : a = M i x
      · refine ⟨fun u => decide (u = x), Or.inr ⟨true, ?_⟩, ?_⟩
        · intro u _ v _ hu hv
          exact (of_decide_eq_true hu).trans (of_decide_eq_true hv).symm
        · intro u hu
          constructor
          · intro he
            exact decide_eq_true (hs _ hu (he.trans ha))
          · intro he
            exact decide_eq_false (fun h => had (ha.trans ((congrArg (M i) h).symm.trans he)))
      by_cases hd' : d = M i x
      · refine ⟨fun u => decide (u ≠ x), Or.inr ⟨false, ?_⟩, ?_⟩
        · intro u _ v _ hu hv
          have hu' : u = x := by simpa using hu
          have hv' : v = x := by simpa using hv
          exact hu'.trans hv'.symm
        · intro u hu
          constructor
          · intro he
            exact decide_eq_true (fun h => had (he.symm.trans ((congrArg (M i) h).trans hd'.symm)))
          · intro he
            simp [hs _ hu (he.trans hd')]
      obtain ⟨s, hsH, sep⟩ := hd i hj a d had
      refine ⟨s, Or.inl hsH, ?_⟩
      intro u hu
      have hux {e} (h : M i u = e) (hne : e ≠ M i x) : u ≠ x :=
        fun h' => hne (h.symm.trans (congrArg (M i) h'))
      exact ⟨fun he => (sep u hu).1 (by simp [mergeAt, he, hux he ha]),
        fun he => (sep u hu).2 (by simp [mergeAt, he, hux he hd'])⟩
    · obtain ⟨s, hsH, sep⟩ := hd j hj a d had
      rw [merge_other _ _ _ _ hij] at sep
      exact ⟨s, Or.inl hsH, sep⟩

/-- Every omission that permits the merger belongs to every incompatible
test of the merged matrix. A minimal such test has at most five columns. -/
theorem merger_witness {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} (h : First X C M)
    {i : β} (hi : i ∈ C) {x : α} (hx : x ∈ X)
    (hs : ∀ y ∈ X, M i y = M i x → y = x)
    {b : Fin 4} (hb : b ∈ X.image (M i)) (hne : b ≠ M i x)
    {J : Finset β} (hJ : J ⊆ C.erase i)
    (allow : ∀ j ∈ J, Compatible X (C.erase j) (mergeAt M i x b)) :
    ∃ D ⊆ C, D.card ≤ 5 ∧ i ∈ D ∧ J ⊆ D.erase i ∧
      ¬ Compatible X D (mergeAt M i x b) ∧
      ∀ E : Finset β, E ⊂ D → Compatible X E (mergeAt M i x b) := by
  classical
  let N := mergeAt M i x b
  have bad : ¬ LocalTest X C N 5 := by
    intro hl
    exact h.bad (restore_singleton hs (h.least N (merge_weight hi hx hs hb hne) hl))
  unfold LocalTest at bad
  push Not at bad
  obtain ⟨F, hF, hsize, hbad⟩ := bad
  let tests := F.powerset.filter fun E => ¬ Compatible X E N
  have hne' : tests.Nonempty := ⟨F, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hbad⟩⟩
  obtain ⟨D, hD, hmin⟩ := exists_min_image tests Finset.card hne'
  obtain ⟨hDF, hd⟩ := mem_filter.mp hD
  have hsub := mem_powerset.mp hDF
  have hDC := hsub.trans hF
  have hiD : i ∈ D := by
    by_contra hout
    apply hd
    obtain ⟨H, hn, hsep⟩ := h.test D hDC ((card_le_card hsub).trans hsize)
    refine ⟨H, hn, ?_⟩
    intro j hj
    have hji : j ≠ i := fun he => hout (he ▸ hj)
    unfold N
    rw [merge_other _ _ _ _ hji]
    exact hsep j hj
  refine ⟨D, hDC, (card_le_card hsub).trans hsize, hiD, ?_, hd, ?_⟩
  · intro j hj
    refine mem_erase.mpr ⟨(mem_erase.mp (hJ hj)).1, ?_⟩
    by_contra hout
    apply hd
    exact (allow j hj).restrict (Subset.refl _) (fun k hk =>
      mem_erase.mpr ⟨fun he => hout (he ▸ hk), hDC hk⟩)
  · intro E he
    by_contra hbad'
    exact Nat.not_le.mpr (card_lt_card he)
      (hmin E (mem_filter.mpr ⟨mem_powerset.mpr (he.1.trans hsub), hbad'⟩))

theorem merger_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} (h : First X C M)
    {i : β} (hi : i ∈ C) {x : α} (hx : x ∈ X)
    (hs : ∀ y ∈ X, M i y = M i x → y = x)
    {b : Fin 4} (hb : b ∈ X.image (M i)) (hne : b ≠ M i x)
    {J : Finset β} (hJ : J ⊆ C.erase i)
    (allow : ∀ j ∈ J, Compatible X (C.erase j) (mergeAt M i x b)) :
    J.card ≤ 4 := by
  obtain ⟨D, _, hD, hiD, hsub, _⟩ := merger_witness h hi hx hs hb hne hJ allow
  have := card_le_card hsub
  have := card_erase_add_one hiD
  omega

/-- If all five-column obstructions on these taxa use four observed states
in every column, the same count improves by one. -/
theorem merger_bound_of_full_arity {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} (h : First X C M)
    {i : β} (hi : i ∈ C) {x : α} (hx : x ∈ X)
    (hs : ∀ y ∈ X, M i y = M i x → y = x)
    {b : Fin 4} (hb : b ∈ X.image (M i)) (hne : b ≠ M i x)
    {J : Finset β} (hJ : J ⊆ C.erase i)
    (allow : ∀ j ∈ J, Compatible X (C.erase j) (mergeAt M i x b))
    (full : ∀ (D : Finset β) (N : β → α → Fin 4), D.card = 5 → ¬ Compatible X D N →
      (∀ E : Finset β, E ⊂ D → Compatible X E N) → ∀ k ∈ D, (X.image (N k)).card = 4) :
    J.card ≤ 3 := by
  obtain ⟨D, _, hD, hiD, hsub, hbad, hmin⟩ := merger_witness h hi hx hs hb hne hJ allow
  have hsml : D.card ≠ 5 := by
    intro he
    have h4 := full D _ he hbad hmin i hiD
    rw [merge_image hs hb hne] at h4
    have hle := (X.image (M i)).card_le_univ
    rw [Fintype.card_fin] at hle
    have := card_erase_add_one (mem_image_of_mem (M i) hx)
    omega
  have := card_le_card hsub
  have := card_erase_add_one hiD
  omega

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Marker -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

namespace Marker

def ConstantOn {α : Type} (X : Finset α) (A : α → Prop) (s : α → Bool) (b : Bool) : Prop :=
  ∀ x ∈ X, A x → s x = b

/-- A new point can belong to the hulls of several sets provided no existing
cut separates two of them. For each cut give the point the value forced by
a set lying entirely on one side, breaking ties with a fixed taxon. -/
theorem profile {α : Type} {X : Finset α} {H : Set (α → Bool)}
    (hne : X.Nonempty) (G : Set (α → Prop))
    (hc : ∀ s ∈ H, ∀ A ∈ G, ∀ B ∈ G, ∀ a b, ConstantOn X A s a →
      ConstantOn X B s b → a = b) :
    ∃ p : (α → Bool) → Bool,
      (∀ s ∈ H, ∀ A ∈ G, ∀ b, ConstantOn X A s b → p s = b) ∧
      (∀ s ∈ H, ∀ t ∈ H, ∃ x ∈ X, s x = p s ∧ t x = p t) := by
  classical
  obtain ⟨r, hr⟩ := hne
  let Forced := fun s b => ∃ A ∈ G, ConstantOn X A s b
  let p := fun s => if Forced s true then true else if Forced s false then false else s r
  have obey : ∀ s ∈ H, ∀ A ∈ G, ∀ b, ConstantOn X A s b → p s = b := by
    intro s hs A hA b hb
    cases b with
    | true => exact if_pos ⟨A,hA,hb⟩
    | false =>
      have hnf : ¬ Forced s true := by
        rintro ⟨B,hB,hcB⟩
        exact Bool.false_ne_true (hc s hs A hA B hB _ _ hb hcB)
      exact (if_neg hnf).trans (if_pos ⟨A,hA,hb⟩)
  have claim {s t} (hs : s ∈ H) (ht : t ∈ H) (hf : ∃ b, Forced s b) :
      ∃ x ∈ X, s x = p s ∧ t x = p t := by
    obtain ⟨b,A,hA,hb⟩ := hf
    by_contra hn
    have nt : ConstantOn X A t (!(p t)) := by
      intro x hx hAx
      have ne : t x ≠ p t := fun eq =>
        hn ⟨x, hx, (hb x hx hAx).trans (obey s hs A hA b hb).symm, eq⟩
      cases hv : t x <;> cases hw : p t <;> simp_all only [Bool.not_true, Bool.not_false, ne_eq, not_true_eq_false]
    have h := obey t ht A hA _ nt
    cases hw : p t <;> simp [hw] at h
  refine ⟨p, obey, ?_⟩
  intro s hs t ht
  by_cases fs : ∃ b, Forced s b
  · exact claim hs ht fs
  by_cases ft : ∃ b, Forced t b
  · obtain ⟨x,hx,htx,hsx⟩ := claim ht hs ft
    exact ⟨x,hx,hsx,htx⟩
  exact ⟨r,hr, by simp [p, show ¬ Forced s true from fun h => fs ⟨_,h⟩,
      show ¬ Forced s false from fun h => fs ⟨_,h⟩],
    by simp [p, show ¬ Forced t true from fun h => ft ⟨_,h⟩,
      show ¬ Forced t false from fun h => ft ⟨_,h⟩]⟩

def lifted {α : Type} [DecidableEq α] (t : α) (p : (α → Bool) → Bool) (s : α → Bool)
    (y : α) : Bool := if y = t then p s else s y

def pendant {α : Type} [DecidableEq α] (t : α) (b : Bool) (y : α) : Bool :=
  if y = t then b else !b

theorem pendant_noncross {α : Type} [DecidableEq α] (Y : Finset α)
    (t : α) (b : Bool) (s : α → Bool) : Noncross Y (pendant t b) s := by
  intro u _ v _ w _ z _ au av aw az bu bv bw bz
  cases b
  · simp [pendant] at aw az
    exact (show true ≠ false by decide) (bw.symm.trans ((congrArg s (aw.trans az.symm)).trans bz))
  · simp [pendant] at au av
    exact (show true ≠ false by decide) (bu.symm.trans ((congrArg s (au.trans av.symm)).trans bv))

theorem lifted_noncross {α : Type} [DecidableEq α] {X Y : Finset α}
    {t : α} {p : (α → Bool) → Bool} {s r : α → Bool}
    (hs : Y ⊆ X) (hnc : Noncross X s r)
    (hw : ∃ x ∈ X, s x = p s ∧ r x = p r) :
    Noncross Y (lifted t p s) (lifted t p r) := by
  have hw' : ∀ y ∈ Y, ∃ x ∈ X, s x = lifted t p s y ∧ r x = lifted t p r y := by
    intro y hy
    by_cases e : y = t
    · simpa only [lifted, if_pos e] using hw
    · exact ⟨y,hs hy,(if_neg e).symm,(if_neg e).symm⟩
  intro u hu v hv w hw z hz su sv sw sz ru rv rw rz
  obtain ⟨a,ha,sa,ra⟩ := hw' u hu
  obtain ⟨b,hb,sb,rb⟩ := hw' v hv
  obtain ⟨c,hc,sc,rc⟩ := hw' w hw
  obtain ⟨d,hd,sd,rd⟩ := hw' z hz
  exact hnc a ha b hb c hc d hd (sa.trans su) (sb.trans sv) (sc.trans sw) (sd.trans sz)
    (ra.trans ru) (rb.trans rv) (rc.trans rw) (rd.trans rz)

/-- A restriction of a display may reset the states at one taxon t.
For every two states t joins in the new table, no cut in the original
display may put the original states wholly on opposite sides. -/
theorem reset {α β : Type} [DecidableEq α] {X Y : Finset α} {D : Finset β}
    {M N : β → α → Fin 4} {t : α} {H : Set (α → Bool)}
    (ht : t ∈ X) (hs : Y ⊆ X)
    (hm : ∀ i ∈ D, ∀ y ∈ Y, y ≠ t → N i y = M i y)
    (hnc : ∀ s ∈ H, ∀ r ∈ H, Noncross X s r)
    (hd : ∀ j ∈ D, ∀ b c : Fin 4, b ≠ c → ∃ s ∈ H, Separates X (M j) b c s)
    (hc : ∀ i ∈ D, (∃ y ∈ Y, y ≠ t ∧ N i y = N i t) →
          ∀ j ∈ D, (∃ y ∈ Y, y ≠ t ∧ N j y = N j t) →
          ∀ s ∈ H, ∀ b c : Bool, (∀ x ∈ X, M i x = N i t → s x = b) →
            (∀ x ∈ X, M j x = N j t → s x = c) → b = c) :
    Compatible Y D N := by
  let G : Set (α → Prop) := {A | ∃ i ∈ D, (∃ y ∈ Y, y ≠ t ∧ N i y = N i t) ∧
      A = fun x => M i x = N i t}
  obtain ⟨p, hp, hpair⟩ := profile (H := H) ⟨t,ht⟩ G (by
    rintro s hs _ ⟨i,hi,ni,rfl⟩ _ ⟨j,hj,nj,rfl⟩
    exact hc i hi ni j hj nj s hs)
  let K : Set (α → Bool) := {r | (∃ s ∈ H, r = lifted t p s) ∨ ∃ b, r = pendant t b}
  refine ⟨K, ?_, ?_⟩
  · rintro s (⟨u,hu,rfl⟩|⟨b,rfl⟩) r hr
    · rcases hr with ⟨v,hv,rfl⟩ | ⟨c,rfl⟩
      · exact lifted_noncross hs (hnc u hu v hv) (hpair u hu v hv)
      · intro a ha b hb d hd e he sa sb sd se ra rb rd re
        exact pendant_noncross Y t c (lifted t p u) a ha d hd b hb e he ra rd rb re sa sd sb se
    · exact pendant_noncross _ _ _ _
  intro i hi a b hab
  by_cases ni : ∃ y ∈ Y, y ≠ t ∧ N i y = N i t
  · obtain ⟨s,hH,hsep⟩ := hd i hi a b hab
    refine ⟨_, Or.inl ⟨s,hH,rfl⟩, ?_⟩
    intro y hy
    by_cases e : y = t
    · subst y
      simp only [lifted]
      have hG : (fun x => M i x = N i t) ∈ G := ⟨i,hi,ni,rfl⟩
      exact ⟨fun he => hp s hH _ hG _ fun x hx hx' => (hsep x hx).1 (hx'.trans he),
        fun he => hp s hH _ hG _ fun x hx hx' => (hsep x hx).2 (hx'.trans he)⟩
    · simpa only [lifted, if_neg e, hm i hi y hy e] using hsep y (hs hy)
  have uniq : ∀ y ∈ Y, N i y = N i t → y = t := by
    intro y hy ey
    exact Classical.byContradiction fun h => ni ⟨y,hy,h,ey⟩
  by_cases ea : N i t = a
  · refine ⟨_, Or.inr ⟨true,rfl⟩, ?_⟩
    intro y hy
    constructor
    · intro e
      simp [pendant, uniq y hy (e.trans ea.symm)]
    · intro e
      have ne : y ≠ t := by rintro rfl; exact hab (ea.symm.trans e)
      simp [pendant,ne]
  by_cases eb : N i t = b
  · refine ⟨_, Or.inr ⟨false,rfl⟩, ?_⟩
    intro y hy
    constructor
    · intro e
      have ne : y ≠ t := by rintro rfl; exact ea e
      simp [pendant,ne]
    · intro e
      simp [pendant, uniq y hy (e.trans eb.symm)]
  obtain ⟨s,hH,hsep⟩ := hd i hi a b hab
  refine ⟨_, Or.inl ⟨s,hH,rfl⟩, ?_⟩
  intro y hy
  by_cases e : y = t
  · subst y
    exact ⟨fun he => (ea he).elim, fun he => (eb he).elim⟩
  · simpa only [lifted, if_neg e, hm i hi y hy e] using hsep y (hs hy)

end Marker

/-- If every two nonsingleton states prescribed at the marker originally
shared a taxon, a restriction may place that marker simultaneously. -/
theorem marker_of_intersect {α β : Type} [DecidableEq α] {X Y : Finset α} {D : Finset β}
    {M N : β → α → Fin 4} {t : α}
    (ht : t ∈ X) (hs : Y ⊆ X)
    (hm : ∀ i ∈ D, ∀ y ∈ Y, y ≠ t → N i y = M i y)
    (hd : Compatible X D M)
    (hc : ∀ i ∈ D, (∃ y ∈ Y, y ≠ t ∧ N i y = N i t) →
          ∀ j ∈ D, (∃ y ∈ Y, y ≠ t ∧ N j y = N j t) →
          ∃ x ∈ X, M i x = N i t ∧ M j x = N j t) :
    Compatible Y D N := by
  obtain ⟨H,hnc,hsep⟩ := hd
  refine Marker.reset ht hs hm hnc hsep ?_
  intro i hi ni j hj nj s _ b c hb hc'
  obtain ⟨x,hx,hi',hj'⟩ := hc i hi ni j hj nj
  exact (hb x hx hi').symm.trans (hc' x hx hj')

/-- To rule out an attempted merger into state a, some other retained
column must have a nonsingleton state at t separated from a in this display. -/
theorem mergeAt_of_no_cut {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {D : Finset β} {M : β → α → Fin 4}
    {i : β} {t : α} {a : Fin 4} {H : Set (α → Bool)}
    (ht : t ∈ X) (hnc : ∀ s ∈ H, ∀ r ∈ H, Noncross X s r)
    (hd : ∀ j ∈ D, ∀ b c : Fin 4, b ≠ c → ∃ s ∈ H, Separates X (M j) b c s)
    (hc : ∀ g ∈ D, g ≠ i → (∃ y ∈ X, y ≠ t ∧ M g y = M g t) →
          ∀ s ∈ H, ∀ b c : Bool, (∀ x ∈ X, M i x = a → s x = b) →
            (∀ x ∈ X, M g x = M g t → s x = c) → b = c) :
    Compatible X D (mergeAt M i t a) := by
  refine Marker.reset ht (Finset.Subset.refl _) ?_ hnc hd ?_
  · intro j _ y _ hne
    simp [mergeAt,hne]
  intro j hj nj k hk nk s hH b c hb hc'
  by_cases ej : j = i
  · subst j
    simp only [mergeAt, and_self, if_true] at hb
    by_cases ek : k = i
    · subst k
      obtain ⟨y,hy,ne,ey⟩ := nj
      simp [mergeAt,ne] at ey
      simp [mergeAt] at hc'
      exact (hb y hy ey).symm.trans (hc' y hy ey)
    · simp [mergeAt,ek] at nk hc'
      exact hc k hk ek nk s hH b c hb hc'
  · simp [mergeAt,ej] at nj hb
    by_cases ek : k = i
    · subst k
      simp [mergeAt] at hc'
      exact (hc j hj ej nj s hH c b hc' hb).symm
    · simp [mergeAt,ek] at hc'
      exact (hb t ht rfl).symm.trans (hc' t ht rfl)

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Blocked -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states
namespace Bridge

/-- Both shores of a cut have a taxon carrying the specified state. -/
def Divides {α : Type} (X : Finset α) (s : α → Bool) (c : α → Fin 4) (a : Fin 4) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, c x = a ∧ c y = a ∧ s x ≠ s y

theorem agrees {α : Type} {X : Finset α} {s r : α → Bool} {c d : α → Fin 4}
    {a b : Fin 4} {u v : Bool}
    (hr : Noncross X r s) (hc : Divides X s c a) (hd : Divides X s d b)
    (hu : ∀ x ∈ X, c x = a → r x = u) (hv : ∀ y ∈ X, d y = b → r y = v) : u = v := by
  obtain ⟨x,hx,y,hy,cx,cy,ne⟩ := hc
  obtain ⟨w,hw,z,hz,dw,dz,ne'⟩ := hd
  by_contra hne
  have ev : v = !u := by cases v <;> cases u <;> simp_all
  have hx' : x ∈ shore X r u := mem_filter.mpr ⟨hx,hu x hx cx⟩
  have hy' : y ∈ shore X r u := mem_filter.mpr ⟨hy,hu y hy cy⟩
  have hw' : w ∈ shore X r (!u) := mem_filter.mpr ⟨hw,(hv w hw dw).trans ev⟩
  have hz' : z ∈ shore X r (!u) := mem_filter.mpr ⟨hz,(hv z hz dz).trans ev⟩
  apply ne'
  cases ex : s x <;> cases ey : s y
  · exact (ne (ex.trans ey.symm)).elim
  · exact hr.opposite_eq hy' hx' ey ex hw' hz'
  · exact hr.opposite_eq hx' hy' ex ey hw' hz'
  · exact (ne (ex.trans ey.symm)).elim

def Displays {α : Type} (X : Finset α) (H : Set (α → Bool)) (c : α → Fin 4) : Prop :=
  ∀ a b : Fin 4, a ≠ b → ∃ s ∈ H, Separates X c a b s

/-- A displayed column has at most one state divided by any chosen cut. -/
theorem sole {α : Type} {X : Finset α} {H : Set (α → Bool)} {s : α → Bool}
    {c : α → Fin 4} {a b : Fin 4}
    (hnc : ∀ r ∈ H, ∀ t ∈ H, Noncross X r t) (hd : Displays X H c) (hs : s ∈ H)
    (ha : Divides X s c a) (hb : Divides X s c b) : a = b := by
  by_contra hne
  obtain ⟨r,hr,sep⟩ := hd a b hne
  exact Bool.noConfusion (agrees (hnc r hr s hs) ha hb
    (fun x hx => (sep x hx).1) (fun x hx => (sep x hx).2))

theorem same {α : Type} {X : Finset α} {H : Set (α → Bool)} {s : α → Bool}
    {c : α → Fin 4} {a : Fin 4}
    (hnc : ∀ r ∈ H, ∀ t ∈ H, Noncross X r t) (hd : Displays X H c) (hs : s ∈ H)
    (ha : Divides X s c a) {x y : α} (hx : x ∈ X) (hy : y ∈ X)
    (he : c x = c y) (hne : c x ≠ a) : s x = s y := by
  by_contra ne
  exact hne (sole hnc hd hs ⟨x,hx,y,hy,rfl,he.symm,ne⟩ ha)

/-- If one cut divides two states that share no taxon, the first state
contains at least two different labels of the second column. -/
theorem two {α : Type} {X : Finset α} {H : Set (α → Bool)} {s : α → Bool}
    {c d : α → Fin 4} {a z : Fin 4}
    (hnc : ∀ r ∈ H, ∀ t ∈ H, Noncross X r t) (hd : Displays X H d) (hs : s ∈ H)
    (ha : Divides X s c a) (hz : Divides X s d z)
    (hmiss : ∀ x ∈ X, c x = a → d x ≠ z) :
    ∃ x ∈ X, ∃ y ∈ X, c x = a ∧ c y = a ∧ d x ≠ d y := by
  have hcopy := ha
  obtain ⟨x,hx,_,_,cx,_⟩ := hcopy
  obtain ⟨r,hr,sep⟩ := hd _ _ (hmiss x hx cx)
  by_contra! hf
  exact Bool.noConfusion (agrees (hnc r hr s hs) ha hz
    (fun y hy cy => (sep y hy).1 (hf x hx y hy cx cy).symm)
    (fun y hy => (sep y hy).2))

theorem four (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (e : Fin 4) :
    e = a ∨ e = b ∨ e = c ∨ e = d := by
  have h : ({a,b,c,d} : Finset (Fin 4)) = univ := by
    apply eq_univ_of_card
    simp [hab,hac,had,hbc,hbd,hcd]
  have he : e ∈ ({a,b,c,d} : Finset (Fin 4)) := h.symm ▸ mem_univ e
  simpa only [mem_insert,mem_singleton] using he

/-- Two distinct states of c cannot each be divided together with z by
cuts in H unless at least one shares a taxon with z. -/
theorem observation {α : Type} {X : Finset α} {H : Set (α → Bool)} {s t : α → Bool}
    {c d : α → Fin 4} {a w z : Fin 4}
    (hnc : ∀ r ∈ H, ∀ u ∈ H, Noncross X r u) (hc : Displays X H c) (hd : Displays X H d)
    (hs : s ∈ H) (ht : t ∈ H)
    (ha : Divides X s c a) (hz : Divides X s d z)
    (hw : Divides X t c w) (hz' : Divides X t d z)
    (hmiss : ∀ x ∈ X, c x = a → d x ≠ z) (hmiss' : ∀ x ∈ X, c x = w → d x ≠ z)
    (hne : a ≠ w) : False := by
  have disj (x : α) (hx : x ∈ X) (cx : c x = a)
      (y : α) (hy : y ∈ X) (cy : c y = w) : d x ≠ d y := by
    intro e
    obtain ⟨r,hr,sep⟩ := hd _ _ (hmiss x hx cx)
    have ar : Divides X r c a := by
      by_contra na
      exact Bool.noConfusion (agrees (hnc r hr s hs) ha hz (fun u hu cu => by
        have eq : r u = r x := by
          by_contra neu
          exact na ⟨u,hu,x,hx,cu,cx,neu⟩
        exact eq.trans ((sep x hx).1 rfl)) (fun u hu => (sep u hu).2))
    have wr : Divides X r c w := by
      by_contra nw
      exact Bool.noConfusion (agrees (hnc r hr t ht) hw hz' (fun u hu cu => by
        have eq : r u = r y := by
          by_contra neu
          exact nw ⟨u,hu,y,hy,cu,cy,neu⟩
        exact eq.trans ((sep y hy).1 e.symm)) (fun u hu => (sep u hu).2))
    exact hne (sole hnc hc hr ar wr)
  obtain ⟨x,hx,y,hy,cx,cy,hxy⟩ := two hnc hd hs ha hz hmiss
  obtain ⟨u,hu,v,hv,cu,cv,huv⟩ := two hnc hd ht hw hz' hmiss'
  rcases four (d x) (d y) (d u) (d v) hxy (disj x hx cx u hu cu)
    (disj x hx cx v hv cv) (disj y hy cy u hu cu) (disj y hy cy v hv cv) huv z
    with e | e | e | e
  · exact hmiss x hx cx e.symm
  · exact hmiss y hy cy e.symm
  · exact hmiss' u hu cu e.symm
  · exact hmiss' v hv cv e.symm

theorem fresh (a b c : Fin 4) : ∃ w : Fin 4, w ≠ a ∧ w ≠ b ∧ w ≠ c := by
  by_contra! h
  have hs : (univ : Finset (Fin 4)) ⊆ {a,b,c} := by
    intro w _
    simp only [mem_insert,mem_singleton]
    by_cases ha : w = a
    · exact Or.inl ha
    by_cases hb : w = b
    · exact Or.inr (Or.inl hb)
    exact Or.inr (Or.inr (h w ha hb))
  have hle := (card_le_card hs).trans card_le_three
  simp at hle

/-- A separator of two states blocking a also divides the complement of a. -/
theorem blocker {α : Type} {X : Finset α} {H : Set (α → Bool)}
    {c d : α → Fin 4} {a p q : Fin 4}
    (hd : Displays X H d) (hpq : p ≠ q) (hp : Crosses X c a d p) (hq : Crosses X c a d q) :
    ∃ r ∈ H, Divides X r c a ∧ ∃ u ∈ X, ∃ v ∈ X, c u ≠ a ∧ c v ≠ a ∧ r u ≠ r v := by
  obtain ⟨r,hr,sep⟩ := hd p q hpq
  obtain ⟨⟨x,hx,cx,dx⟩,u,hu,cu,du⟩ := hp
  obtain ⟨⟨y,hy,cy,dy⟩,v,hv,cv,dv⟩ := hq
  refine ⟨r,hr,⟨x,hx,y,hy,cx,cy,?_⟩,u,hu,v,hv,cu,cv,?_⟩
  · rw [(sep x hx).1 dx,(sep y hy).2 dy]
    decide
  · rw [(sep u hu).1 du,(sep v hv).2 dv]
    decide

/-- If r divides a but gives t and y equal values, taxa outside a and w
have that same value. The four possible labels are a, w, c t and c y. -/
theorem middle {α : Type} {X : Finset α} {H : Set (α → Bool)} {c : α → Fin 4}
    {a w : Fin 4} {r : α → Bool} {t y : α}
    (hnc : ∀ s ∈ H, ∀ u ∈ H, Noncross X s u) (hc : Displays X H c)
    (hr : r ∈ H) (ha : Divides X r c a)
    (ht : t ∈ X) (hy : y ∈ X) (hty : c t ≠ c y)
    (hta : c t ≠ a) (hya : c y ≠ a) (htw : c t ≠ w) (hyw : c y ≠ w) (haw : a ≠ w)
    (he : r t = r y) {x : α} (hx : x ∈ X) (hxa : c x ≠ a) (hxw : c x ≠ w) :
    r x = r t := by
  rcases four _ _ _ _ hty hta htw hya hyw haw (c x) with e | e | e | e
  · exact same hnc hc hr ha hx ht e hxa
  · exact (same hnc hc hr ha hx hy e hxa).trans he.symm
  · exact (hxa e).elim
  · exact (hxw e).elim

/-- The state at t in d cannot also meet w. Otherwise it would meet all
three outside states, although a cut separates it from a. -/
theorem missed {α : Type} {X : Finset α} {H : Set (α → Bool)} {c d : α → Fin 4}
    {a w : Fin 4} {r : α → Bool} {t y : α}
    (hnc : ∀ s ∈ H, ∀ u ∈ H, Noncross X s u) (hc : Displays X H c)
    (hr : r ∈ H) (ha : Divides X r c a)
    (ho : ∃ u ∈ X, ∃ v ∈ X, c u ≠ a ∧ c v ≠ a ∧ r u ≠ r v)
    (ht : t ∈ X) (hy : y ∈ X) (hty : c t ≠ c y)
    (hta : c t ≠ a) (hya : c y ≠ a) (htw : c t ≠ w) (hyw : c y ≠ w) (haw : a ≠ w)
    (he : d y = d t) (hn : ¬ Divides X r d (d t)) :
    ∀ x ∈ X, c x = w → d x ≠ d t := by
  intro x hx cx dx
  have rty : r t = r y := by
    by_contra h
    exact hn ⟨t,ht,y,hy,rfl,he,h⟩
  have rxt : r x = r t := by
    by_contra h
    exact hn ⟨x,hx,t,ht,dx,rfl,h⟩
  have hall (b : α) (hb : b ∈ X) (cb : c b ≠ a) : r b = r t := by
    by_cases bw : c b = w
    · exact (same hnc hc hr ha hb hx (bw.trans cx.symm) cb).trans rxt
    · exact middle hnc hc hr ha ht hy hty hta hya htw hyw haw rty hb cb bw
  obtain ⟨u,hu,v,hv,cu,cv,ne⟩ := ho
  exact ne ((hall u hu cu).trans (hall v hv cv).symm)

theorem opposite {α : Type} {X : Finset α} {s r : α → Bool} {l m : α}
    (h : Noncross X r s) (hl : l ∈ X) (hm : m ∈ X)
    (hr : r l = r m) (hs : s l ≠ s m) {x y : α} (hx : x ∈ X) (hy : y ∈ X)
    (hxl : r x ≠ r l) (hyl : r y ≠ r l) : s x = s y := by
  have hn (a b : Bool) (hne : a ≠ b) : a = !b := by
    cases a <;> cases b <;> simp_all
  have hl' : l ∈ shore X r (r l) := mem_filter.mpr ⟨hl,rfl⟩
  have hm' : m ∈ shore X r (r l) := mem_filter.mpr ⟨hm,hr.symm⟩
  have hx' : x ∈ shore X r (!(r l)) := mem_filter.mpr ⟨hx,hn _ _ hxl⟩
  have hy' : y ∈ shore X r (!(r l)) := mem_filter.mpr ⟨hy,hn _ _ hyl⟩
  cases e : s l <;> cases f : s m
  · exact (hs (e.trans f.symm)).elim
  · exact h.opposite_eq hm' hl' f e hx' hy'
  · exact h.opposite_eq hl' hm' e f hx' hy'
  · exact (hs (e.trans f.symm)).elim

/-- In a fresh display, any cut dividing w is constant off w. We use only
the label incidences proved above, and no cuts from the original display. -/
theorem fixed {α : Type} {X : Finset α} {H : Set (α → Bool)} {c d : α → Fin 4}
    {a w : Fin 4} {r : α → Bool} {t y : α}
    (hnc : ∀ s ∈ H, ∀ u ∈ H, Noncross X s u) (hc : Displays X H c) (hd : Displays X H d)
    (hr : r ∈ H) (ha : Divides X r c a)
    (ho : ∃ u ∈ X, ∃ v ∈ X, c u ≠ a ∧ c v ≠ a ∧ r u ≠ r v)
    (ht : t ∈ X) (hy : y ∈ X) (hty : c t ≠ c y)
    (hta : c t ≠ a) (hya : c y ≠ a) (htw : c t ≠ w) (hyw : c y ≠ w) (haw : a ≠ w)
    (he : d y = d t)
    (hma : ∀ x ∈ X, c x = a → d x ≠ d t)
    (hmw : ∀ x ∈ X, c x = w → d x ≠ d t)
    {s : α → Bool} (hs : s ∈ H) (hw : Divides X s c w) :
    ∀ u ∈ X, ∀ v ∈ X, c u ≠ w → c v ≠ w → s u = s v := by
  have hw' := hw
  obtain ⟨l,hl,m,hm,cl,cm,slm⟩ := hw'
  have rlm := same hnc hc hr ha hl hm (cl.trans cm.symm) (cl ▸ haw.symm)
  have neq (x y : α) (e : r x ≠ r y) : r x ≠ r l ∨ r y ≠ r l := by
    by_cases h : r x = r l
    · exact Or.inr (fun f => e (h.trans f.symm))
    · exact Or.inl h
  obtain ⟨b,hb,cb,rb⟩ : ∃ b ∈ X, c b ≠ a ∧ r b ≠ r l := by
    obtain ⟨u,hu,v,hv,cu,cv,ne⟩ := ho
    rcases neq u v ne with h | h
    · exact ⟨u,hu,cu,h⟩
    · exact ⟨v,hv,cv,h⟩
  have bw : c b ≠ w := by
    intro e
    exact rb (same hnc hc hr ha hb hl (e.trans cl.symm) cb)
  have sty : s t = s y := by
    by_contra ne
    have rty : r t = r y := by
      by_contra ne'
      exact observation hnc hc hd hr hs ha ⟨t,ht,y,hy,rfl,he,ne'⟩ hw
        ⟨t,ht,y,hy,rfl,he,ne⟩ hma hmw haw
    have rt := middle hnc hc hr ha ht hy hty hta hya htw hyw haw rty hb cb bw
    exact ne (opposite (hnc r hr s hs) hl hm rlm slm ht hy
      (fun e => rb (rt.trans e)) (fun e => rb ((rt.trans rty).trans e)))
  obtain ⟨k,hk,ck,rk⟩ : ∃ k ∈ X, c k = a ∧ r k ≠ r l := by
    obtain ⟨u,hu,v,hv,cu,cv,ne⟩ := ha
    rcases neq u v ne with h | h
    · exact ⟨u,hu,cu,h⟩
    · exact ⟨v,hv,cv,h⟩
  have sk := opposite (hnc r hr s hs) hl hm rlm slm hk hb rk rb
  have mid {x : α} := middle hnc hc hs hw ht hy hty htw hyw hta hya haw.symm sty (x := x)
  have all (u : α) (hu : u ∈ X) (cu : c u ≠ w) : s u = s t := by
    by_cases ca : c u = a
    · exact (same hnc hc hs hw hu hk (ca.trans ck.symm) cu).trans
        (sk.trans (mid hb bw cb))
    · exact mid hu cu ca
  intro u hu v hv cu cv
  exact (all u hu cu).trans (all v hv cv).symm

end Bridge

/-- A column with three nonsingleton states and one singleton cannot
have a blocked state in a first failure with at least ten columns. -/
theorem no_block_singleton {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    (h : First X C M) (hk : 10 ≤ C.card) {i : β} (hi : i ∈ C)
    (h3 : Three X (M i)) {t : α} (ht : t ∈ X) (hts : SparseState X (M i) (M i t))
    {a : Fin 4} (hb : Blocked X C M i a) : False := by
  obtain ⟨f,hf,p,q,hpq,hp,hq⟩ := hb
  have hpx := hp.1
  have hqx := hq.1
  obtain ⟨x₁,hx₁,cx₁,dx₁⟩ := hpx
  obtain ⟨x₂,hx₂,cx₂,dx₂⟩ := hqx
  have hao : a ∈ X.image (M i) := mem_image.mpr ⟨x₁,hx₁,cx₁⟩
  have hat : a ≠ M i t := by
    intro eq
    have ex := hts x₁ hx₁ x₂ hx₂ (cx₁.trans eq) (cx₂.trans eq)
    exact hpq (dx₁.symm.trans ((congrArg (M f) ex).trans dx₂))
  let J := (C.erase i).erase f
  have hJ : J ⊆ C.erase i := erase_subset _ _
  have hJC : J ⊆ C := hJ.trans (erase_subset _ _)
  have cardJ : 8 ≤ J.card := by
    have e := card_erase_add_one hi
    have e' : (C.erase i).card ≤ J.card + 1 := by
      by_cases hfi : f ∈ C.erase i
      · exact (card_erase_add_one hfi).symm.le
      · simp [J,erase_eq_of_notMem hfi]
    omega
  have hjif (j : β) (hj : j ∈ J) : i ∈ C.erase j ∧ f ∈ C.erase j := by
    exact ⟨mem_erase.mpr ⟨(mem_erase.mp (hJ hj)).1.symm,hi⟩,
      mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hf⟩⟩
  -- Choose an omission retaining i and f which forbids merging t into a.
  obtain ⟨j,hj,hbad⟩ : ∃ j ∈ J, ¬ Compatible X (C.erase j) (mergeAt M i t a) := by
    by_contra! allow
    have hm := merger_bound h hi ht (fun y hy he => hts y hy t ht he rfl) hao hat hJ allow
    omega
  obtain ⟨hi',hf'⟩ := hjif j hj
  obtain ⟨H,hnc,hd⟩ := h.erase (hJC hj)
  obtain ⟨r,hr,ha,ho⟩ := Bridge.blocker (hd f hf') hpq hp hq
  -- A state through t in a retained column g is separated from a.
  have bad : ¬ (∀ g ∈ C.erase j, g ≠ i → (∃ y ∈ X, y ≠ t ∧ M g y = M g t) →
          ∀ s ∈ H, ∀ b c : Bool, (∀ x ∈ X, M i x = a → s x = b) →
            (∀ x ∈ X, M g x = M g t → s x = c) → b = c) :=
    fun hc => hbad (mergeAt_of_no_cut ht hnc hd hc)
  push Not at bad
  obtain ⟨g,hg,_,⟨y,hy,hyt,he⟩,s,hs,b,c,hb,hc,hne⟩ := bad
  have hma (x : α) (hx : x ∈ X) (cx : M i x = a) : M g x ≠ M g t :=
    fun ex => hne ((hb x hx cx).symm.trans (hc x hx ex))
  have hya : M i y ≠ a := fun e => hma y hy e he
  have hty : M i t ≠ M i y := fun e => hyt (hts y hy t ht e.symm rfl)
  obtain ⟨w,hwa,hwt,hwy⟩ := Bridge.fresh a (M i t) (M i y)
  have hw : ¬ SparseState X (M i) w := fun e => hwt (h3.unique e hts)
  have hn : ¬ Bridge.Divides X r (M g) (M g t) :=
    fun hz => hne (Bridge.agrees (hnc s hs r hr) ha hz hb hc)
  have hmw := Bridge.missed hnc (hd i hi') hr ha ho ht hy hty hat.symm hya
    hwt.symm hwy.symm hwa.symm he hn
  -- The same fixed state w is exposed in every omission retaining i,f,g.
  have bound : (J.erase g).card ≤ 5 := by
    apply exposure_bound h hi h3 hw ((erase_subset _ _).trans hJC)
    intro k hk'
    obtain ⟨hkg,hkJ⟩ := mem_erase.mp hk'
    obtain ⟨hi'',hf''⟩ := hjif k hkJ
    have hg' : g ∈ C.erase k := mem_erase.mpr ⟨hkg.symm,(mem_erase.mp hg).2⟩
    obtain ⟨K,nc,dis⟩ := h.erase (hJC hkJ)
    obtain ⟨r',hr',ha',ho'⟩ := Bridge.blocker (dis f hf'') hpq hp hq
    apply expose_state nc dis
    intro u hu x hx z hz cx cz ne
    exact Bridge.fixed nc (dis i hi'') (dis g hg') hr' ha' ho' ht hy hty hat.symm hya
      hwt.symm hwy.symm hwa.symm he hma hmw hu ⟨x,hx,z,hz,cx,cz,ne⟩
  by_cases hgJ : g ∈ J
  · have := card_erase_add_one hgJ
    omega
  · rw [erase_eq_of_notMem hgJ] at bound
    omega

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Resolved -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

open Finset

/-- A resolved system contains every cut compatible with all its members. -/
def Resolved {α : Type} (X : Finset α) (H : Set (α → Bool)) : Prop :=
  (∀ s ∈ H, ∀ t ∈ H, Noncross X s t) ∧ ∀ r, (∀ s ∈ H, Noncross X r s) → r ∈ H

namespace Resolution

theorem extend {α : Type} [Fintype α] {X : Finset α} {H : Set (α → Bool)}
    (hn : ∀ s ∈ H, ∀ t ∈ H, Noncross X s t) :
    ∃ K : Set (α → Bool), H ⊆ K ∧ Resolved X K := by
  classical
  let U : Finset (α → Bool) := univ
  let S := U.powerset.filter fun J =>
    (∀ s ∈ H, s ∈ J) ∧ ∀ s ∈ J, ∀ t ∈ J, Noncross X s t
  have hS : S.Nonempty := by
    refine ⟨U.filter (· ∈ H), mem_filter.mpr
      ⟨mem_powerset.mpr (filter_subset _ _),fun s hs => mem_filter.mpr ⟨mem_univ _,hs⟩,?_⟩⟩
    exact fun s hs t ht => hn s (mem_filter.mp hs).2 t (mem_filter.mp ht).2
  obtain ⟨J,hJ,hmax⟩ := exists_max_image S Finset.card hS
  obtain ⟨_,sub,nc⟩ := mem_filter.mp hJ
  refine ⟨↑J,fun s hs => sub s hs,nc,?_⟩
  intro r hr
  by_contra hnot
  have larger : insert r J ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      fun s hs => mem_insert_of_mem (sub s hs),?_⟩
    intro s hs t ht
    rcases mem_insert.mp hs with rfl|hsJ
    · rcases mem_insert.mp ht with rfl|ht
      · intro x _ y _ z _ w _ _ sy _ _ _ ty _ _
        exact Bool.noConfusion (sy.symm.trans ty)
      · exact hr t ht
    · rcases mem_insert.mp ht with rfl|ht
      · intro x hx y hy z hz w hw sx sy sz sw tx ty tz tw
        exact hr s hsJ x hx z hz y hy w hw tx tz ty tw sx sz sy sw
      · exact nc s hsJ t ht
  have hle := hmax _ larger
  rw [card_insert_of_notMem hnot] at hle
  exact Nat.not_succ_le_self _ hle

/-- The union of all shores that contain some a and contain no b. -/
def inside {α : Type} (X : Finset α) (H : Set (α → Bool)) (c : α → Fin 4)
    (a b : Fin 4) (x : α) : Prop :=
  ∃ t ∈ H, (∃ z ∈ X, c z = a ∧ t z = t x) ∧ (∀ z ∈ X, c z = b → t z ≠ t x)

/-- If a cut splits the union and also its complement, its two shores
both contain a and b. Here we prove that claim for the shore of u. -/
theorem both {α : Type} {X : Finset α} {H : Set (α → Bool)} {c : α → Fin 4}
    {a b : Fin 4} {s : α → Bool} {u w z : α}
    (hn : ∀ r ∈ H, ∀ t ∈ H, Noncross X r t) (hs : s ∈ H)
    (hu : u ∈ X) (hw : w ∈ X) (hz : z ∈ X)
    (su : s w = s u) (sz : s z ≠ s u)
    (iu : inside X H c a b u) (ow : ¬ inside X H c a b w)
    (oz : ¬ inside X H c a b z) :
    (∃ v ∈ X, c v = a ∧ s v = s u) ∧ ∃ v ∈ X, c v = b ∧ s v = s u := by
  obtain ⟨t,ht,⟨v,hv,av,tv⟩,tb⟩ := iu
  have same (q : α) (tq : t q = t u) : inside X H c a b q :=
    ⟨t,ht,⟨v,hv,av,tv.trans tq.symm⟩,fun r hr br eq => tb r hr br (eq.trans tq)⟩
  have tw : t w ≠ t u := fun e => ow (same w e)
  have tz : t z ≠ t u := fun e => oz (same z e)
  have sv : s v = s u := by
    by_contra vs
    have opp {p q : Bool} (ne : p ≠ q) : p = !q := by
      cases p <;> cases q <;> first | exact (ne rfl).elim | rfl
    have U : u ∈ shore X s (s u) := mem_filter.mpr ⟨hu,rfl⟩
    have W : w ∈ shore X s (s u) := mem_filter.mpr ⟨hw,su⟩
    have V : v ∈ shore X s (!(s u)) := mem_filter.mpr ⟨hv,opp vs⟩
    have Z : z ∈ shore X s (!(s u)) := mem_filter.mpr ⟨hz,opp sz⟩
    apply tz
    have ne := opp tw
    cases tu : t u
    · rw [tu] at ne
      exact ((hn s hs t ht).opposite_eq W U ne tu Z V).trans (tv.trans tu)
    · rw [tu] at ne
      exact ((hn s hs t ht).opposite_eq U W tu ne Z V).trans (tv.trans tu)
  refine ⟨⟨v,hv,av,sv⟩,?_⟩
  by_contra nb
  exact ow ⟨s,hs,⟨v,hv,av,sv.trans su.symm⟩,
    fun q hq bq eq => nb ⟨q,hq,bq,eq.trans su⟩⟩

end Resolution

theorem Resolved.displays {α : Type} {X : Finset α} {H : Set (α → Bool)}
    {c : α → Fin 4} (h : Resolved X H)
    (hc : ∀ s ∈ H, ∀ a b, Bridge.Divides X s c a → Bridge.Divides X s c b → a = b) :
    Bridge.Displays X H c := by
  classical
  intro a b ne
  let r := fun x => decide (Resolution.inside X H c a b x)
  have hr : r ∈ H := by
    apply h.2
    intro s hs u hu v hv w hw z hz ru rv rw rz su sv sw sz
    have ow : ¬ Resolution.inside X H c a b w := by simpa [r] using rw
    have oz : ¬ Resolution.inside X H c a b z := by simpa [r] using rz
    obtain ⟨⟨p,hp,ap,sp⟩,q,hq,bq,sq⟩ := Resolution.both h.1 hs hu hw hz
      (sw.trans su.symm) (by simp [sz,su]) (of_decide_eq_true ru) ow oz
    obtain ⟨⟨l,hl,al,sl⟩,m,hm,bm,sm⟩ := Resolution.both h.1 hs hv hz hw
      (sz.trans sv.symm) (by simp [sw,sv]) (of_decide_eq_true rv) oz ow
    exact ne (hc s hs a b ⟨p,hp,l,hl,ap,al,by simp [sp,sl,su,sv]⟩
      ⟨q,hq,m,hm,bq,bm,by simp [sq,sm,su,sv]⟩)
  refine ⟨r,hr,?_⟩
  intro x hx
  constructor
  · intro ax
    let t := fun z => decide (z = x)
    have ht : ThinCut X t := ⟨true,fun u _ v _ hu hv =>
      (of_decide_eq_true hu).trans (of_decide_eq_true hv).symm⟩
    apply decide_eq_true
    refine ⟨t,h.2 _ (fun _ _ => thin_noncross_left ht),⟨x,hx,ax,rfl⟩,?_⟩
    intro z _ bz eq
    have zx : z = x := by simpa [t] using eq
    exact ne (ax.symm.trans ((congrArg c zx).symm.trans bz))
  · intro bx
    apply decide_eq_false
    rintro ⟨_,_,_,tb⟩
    exact tb x hx bx rfl

theorem compatible_iff_resolved {α β : Type} [Fintype α] {X : Finset α}
    {C : Finset β} {M : β → α → Fin 4} :
    Compatible X C M ↔ ∃ H : Set (α → Bool), Resolved X H ∧
      ∀ i ∈ C, ∀ s ∈ H, ∀ a b, Bridge.Divides X s (M i) a → Bridge.Divides X s (M i) b → a = b := by
  constructor
  · rintro ⟨H,hn,hd⟩
    obtain ⟨K,sub,hK⟩ := Resolution.extend hn
    refine ⟨K,hK,?_⟩
    intro i hi s hs a b
    apply Bridge.sole hK.1 _ hs
    intro p q ne
    obtain ⟨t,ht,sep⟩ := hd i hi p q ne
    exact ⟨t,sub ht,sep⟩
  · rintro ⟨H,hH,hc⟩
    exact ⟨H,hH.1,fun i hi => hH.displays (hc i hi)⟩

theorem compatible_iff_resolved_displays {α β : Type} [Fintype α] {X : Finset α}
    {C : Finset β} {M : β → α → Fin 4} :
    Compatible X C M ↔ ∃ H : Set (α → Bool), Resolved X H ∧
      ∀ i ∈ C, Bridge.Displays X H (M i) := by
  constructor
  · intro h
    obtain ⟨H,hH,hc⟩ := compatible_iff_resolved.mp h
    exact ⟨H,hH,fun i hi => hH.displays (hc i hi)⟩
  · rintro ⟨H,hH,hc⟩
    exact ⟨H,hH.1,hc⟩

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Cover -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states
namespace Cover

open Finset Bridge

/-- The columns of the reference pool rejected by one display. -/
noncomputable def rejects {α β : Type} (X : Finset α) (B : Finset β)
    (M : β → α → Fin 4) (H : Set (α → Bool)) : Finset β := by
  classical
  exact B.filter fun j => ¬ Displays X H (M j)

/-- A row of the hitting-set problem comes from a display of the pivot.
    The predicate P specifies the allowed class of displays. -/
def Rows {α β : Type} (X : Finset α) (B : Finset β) (M : β → α → Fin 4)
    (i : β) (P : Set (α → Bool) → Prop) (r : Finset β) : Prop :=
  ∃ H, P H ∧ Displays X H (M i) ∧ r = rejects X B M H

def MinimalRows {β : Type} (R : Finset β → Prop) (r : Finset β) : Prop :=
  R r ∧ ∀ q ⊂ r, ¬ R q

def Hits {β : Type} [DecidableEq β] (R : Finset β → Prop) (C : Finset β) : Prop :=
  ∀ r, R r → (C ∩ r).Nonempty

/-- Each selected column must have a private hit. -/
def MinimalCover {β : Type} [DecidableEq β] (R : Finset β → Prop) (C : Finset β) : Prop :=
  Hits R C ∧ ∀ j ∈ C, ∃ r, R r ∧ C ∩ r = {j}

def Obstruction {α β : Type} [DecidableEq β] (X : Finset α) (C : Finset β)
    (M : β → α → Fin 4) : Prop :=
  ¬ Compatible X C M ∧ ∀ j ∈ C, Compatible X (C.erase j) M

/-- Discarding strict supersets preserves exactly the hitting sets. -/
theorem minimal_rows {β : Type} [DecidableEq β] {R : Finset β → Prop} {C : Finset β} :
    Hits (MinimalRows R) C ↔ Hits R C := by
  classical
  refine ⟨?_, fun h r hr => h r hr.1⟩
  intro h r hr
  let S := r.powerset.filter R
  have hS : S.Nonempty := ⟨r, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hr⟩⟩
  obtain ⟨q, hq, hm⟩ := exists_min_image S Finset.card hS
  obtain ⟨hqr, hR⟩ := mem_filter.mp hq
  have sub := mem_powerset.mp hqr
  have hmin : MinimalRows R q := ⟨hR, fun t ht he =>
    Nat.not_le.mpr (card_lt_card ht) (hm t (mem_filter.mpr
      ⟨mem_powerset.mpr (ht.1.trans sub), he⟩))⟩
  obtain ⟨j, hj⟩ := h q hmin
  exact ⟨j, mem_inter.mpr ⟨(mem_inter.mp hj).1, sub (mem_inter.mp hj).2⟩⟩

theorem private_hit {β : Type} [DecidableEq β] {R : Finset β → Prop} {C : Finset β}
    (h : Hits R C) (j : β) : ¬ Hits R (C.erase j) ↔ ∃ r, R r ∧ C ∩ r = {j} := by
  constructor
  · intro hn
    unfold Hits at hn
    push Not at hn
    obtain ⟨r, hr, he⟩ := hn
    rw [erase_inter, erase_eq_empty_iff] at he
    exact ⟨r, hr, he.resolve_left (h r hr).ne_empty⟩
  · rintro ⟨r, hr, he⟩ hp
    have ht := hp r hr
    rw [erase_inter, he, erase_singleton] at ht
    exact ht.ne_empty rfl

theorem hit_iff {α β : Type} [DecidableEq β] {X : Finset α} {B C : Finset β}
    {M : β → α → Fin 4} {P : Set (α → Bool) → Prop}
    (spec : ∀ D, Compatible X D M ↔ ∃ H, P H ∧ ∀ j ∈ D, Displays X H (M j))
    (sub : C ⊆ B) (i : β) :
    Hits (MinimalRows (Rows X B M i P)) C ↔ ¬ Compatible X (insert i C) M := by
  classical
  rw [minimal_rows, spec]
  constructor
  · rintro hit ⟨H, hp, hd⟩
    obtain ⟨j, hj⟩ := hit _ ⟨H, hp, hd i (mem_insert_self _ _), rfl⟩
    obtain ⟨hjC, hjR⟩ := mem_inter.mp hj
    exact (mem_filter.mp hjR).2 (hd j (mem_insert_of_mem hjC))
  · rintro hn _ ⟨H, hp, hi, rfl⟩
    by_contra he
    apply hn
    refine ⟨H, hp, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hi
    by_contra hd
    exact he ⟨j, mem_inter.mpr ⟨hj, mem_filter.mpr ⟨sub hj, hd⟩⟩⟩

theorem criterion {α β : Type} [DecidableEq β] {X : Finset α} {B C : Finset β}
    {M : β → α → Fin 4} {P : Set (α → Bool) → Prop} {i : β}
    (spec : ∀ D, Compatible X D M ↔ ∃ H, P H ∧ ∀ j ∈ D, Displays X H (M j))
    (sub : C ⊆ B) (hi : i ∉ B) :
    Obstruction X (insert i C) M ↔
      Compatible X C M ∧ MinimalCover (MinimalRows (Rows X B M i P)) C := by
  have hnot : i ∉ C := fun h => hi (sub h)
  have other {j : β} (hj : j ∈ C) : (insert i C).erase j = insert i (C.erase j) :=
    erase_insert_of_ne (fun e => hnot (e.symm ▸ hj))
  have ht := hit_iff spec sub i
  have del (j : β) := hit_iff spec ((erase_subset j C).trans sub) i
  constructor
  · rintro ⟨bad, good⟩
    have hit := ht.mpr bad
    refine ⟨by simpa [erase_insert hnot] using good i (mem_insert_self _ _), hit, ?_⟩
    intro j hj
    have h := good j (mem_insert_of_mem hj)
    rw [other hj] at h
    exact (private_hit hit j).mp (fun he => (del j).mp he h)
  · rintro ⟨base, hit, priv⟩
    refine ⟨ht.mp hit, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rwa [erase_insert hnot]
    rw [other hj]
    by_contra hn
    exact (private_hit hit j).mpr (priv j hj) ((del j).mpr hn)

/-- With the pivot removed, compatibility is required independently. -/
theorem pivot {α β : Type} [DecidableEq β] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {i : β} (hi : i ∈ C) :
    Obstruction X C M ↔ Compatible X (C.erase i) M ∧
      MinimalCover (MinimalRows (Rows X (C.erase i) M i
        (fun H => ∀ s ∈ H, ∀ t ∈ H, Noncross X s t))) (C.erase i) := by
  simpa only [insert_erase hi] using criterion (X := X) (M := M)
    (P := fun H => ∀ s ∈ H, ∀ t ∈ H, Noncross X s t)
    (fun _ => Iff.rfl) (Subset.refl (C.erase i)) (notMem_erase i C)

/-- A compatible pool B supplies the reference display. A choice of columns
    from this pool is a minimal cover of the resolved pivot displays exactly
    when adjoining the pivot gives a minimal obstruction. -/
theorem reference {α β : Type} [Fintype α] [DecidableEq β] {X : Finset α}
    {B C : Finset β} {M : β → α → Fin 4} {i : β}
    (pool : Compatible X B M) (sub : C ⊆ B) (hi : i ∉ B) :
    Obstruction X (insert i C) M ↔
      MinimalCover (MinimalRows (Rows X B M i (Resolved X))) C := by
  rw [criterion (P := Resolved X) (fun _ => compatible_iff_resolved_displays) sub hi]
  exact and_iff_right (pool.restrict (Subset.refl _) sub)

/-- In a resolved display a rejection is witnessed on one cut. -/
theorem rejection_iff {α β : Type} {X : Finset α} {B : Finset β} {M : β → α → Fin 4}
    {H : Set (α → Bool)} (h : Resolved X H) {j : β} :
    j ∈ rejects X B M H ↔ j ∈ B ∧ ∃ s ∈ H, ∃ a b,
      Divides X s (M j) a ∧ Divides X s (M j) b ∧ a ≠ b := by
  classical
  rw [rejects, mem_filter]
  constructor
  · rintro ⟨hj, hn⟩
    refine ⟨hj, ?_⟩
    by_contra he
    exact hn (h.displays fun s hs a b ha hb => by
      by_contra ne
      exact he ⟨s, hs, a, b, ha, hb, ne⟩)
  · rintro ⟨hj, s, hs, a, b, ha, hb, ne⟩
    exact ⟨hj, fun hd => ne (sole h.1 hd hs ha hb)⟩

end Cover
end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Symmetry -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

/-- Change the names of the taxa once and the names of the states
independently in every column. -/
def relabel {α β : Type} (M : β → α → Fin 4) (ρ : α ≃ α)
    (σ : β → Fin 4 ≃ Fin 4) : β → α → Fin 4 :=
  fun i x => σ i (M i (ρ x))

private theorem relabel_display {α β : Type} [Fintype α] {C : Finset β}
    {M : β → α → Fin 4} (h : Compatible univ C M)
    (ρ : α ≃ α) (σ : β → Fin 4 ≃ Fin 4) :
    Compatible univ C (relabel M ρ σ) := by
  obtain ⟨H,hn,hd⟩ := h
  refine ⟨{s | ∃ t ∈ H, s = t ∘ ρ},?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ u _ v _ w _ z _
    exact hn s hs t ht (ρ u) (mem_univ _) (ρ v) (mem_univ _)
      (ρ w) (mem_univ _) (ρ z) (mem_univ _)
  · intro i hi a b hab
    obtain ⟨s,hs,hsep⟩ := hd i hi _ _ ((σ i).symm.injective.ne hab)
    refine ⟨s ∘ ρ,⟨s,hs,rfl⟩,?_⟩
    intro x _
    have sep := hsep (ρ x) (mem_univ _)
    exact ⟨fun ha => sep.1 ((σ i).eq_symm_apply.mpr ha),
      fun hb => sep.2 ((σ i).eq_symm_apply.mpr hb)⟩

theorem compatible_relabel {α β : Type} [Fintype α] (C : Finset β)
    (M : β → α → Fin 4) (ρ : α ≃ α) (σ : β → Fin 4 ≃ Fin 4) :
    Compatible univ C (relabel M ρ σ) ↔ Compatible univ C M := by
  refine ⟨?_,fun h => relabel_display h ρ σ⟩
  intro h
  have inv : relabel (relabel M ρ σ) ρ.symm (fun i => (σ i).symm) = M := by
    funext i x
    simp [relabel]
  exact inv ▸ relabel_display h ρ.symm (fun i => (σ i).symm)

theorem local_relabel {α β : Type} [Fintype α] (C : Finset β)
    (M : β → α → Fin 4) (ρ : α ≃ α) (σ : β → Fin 4 ≃ Fin 4) (k : ℕ) :
    LocalTest univ C (relabel M ρ σ) k ↔ LocalTest univ C M k := by
  simp only [LocalTest,compatible_relabel]

theorem Cover.obstruction_relabel {α β : Type} [Fintype α] [DecidableEq β]
    (C : Finset β) (M : β → α → Fin 4) (ρ : α ≃ α) (σ : β → Fin 4 ≃ Fin 4) :
    Obstruction univ C (relabel M ρ σ) ↔ Obstruction univ C M := by
  simp only [Obstruction,compatible_relabel]

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Binary -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states.Binary

open Finset

/-- Two clusters are nested whenever they meet. -/
def Nested {α : Type} (A B : Finset α) : Prop :=
  ∀ x ∈ A, x ∈ B → A ⊆ B ∨ B ⊆ A

/-- The empty cluster represents a constant cut. Every other cluster of
size at least two has two nonempty children, B and A minus B. -/
structure Shape {α : Type} [DecidableEq α] (U : Finset α) (F : Set (Finset α)) : Prop where
  sub : ∀ A ∈ F, A ⊆ U
  nested : ∀ A ∈ F, ∀ B ∈ F, Nested A B
  empty : ∅ ∈ F
  top : U ∈ F
  fork : ∀ A ∈ F, 1 < A.card → ∃ B ∈ F, B.Nonempty ∧ B ⊂ A ∧ A \ B ∈ F

structure Maximal {α : Type} (U : Finset α) (F : Set (Finset α)) : Prop where
  sub : ∀ A ∈ F, A ⊆ U
  nested : ∀ A ∈ F, ∀ B ∈ F, Nested A B
  add : ∀ A ⊆ U, (∀ B ∈ F, Nested A B) → A ∈ F

/-- A largest proper subcluster B of A has a complementary sibling.
Otherwise that sibling could be added while retaining nesting. -/
theorem Maximal.shape {α : Type} [DecidableEq α] {U : Finset α} {F : Set (Finset α)}
    (h : Maximal U F) : Shape U F := by
  classical
  refine ⟨h.sub,h.nested,h.add ∅ (empty_subset _) (fun _ _ _ _ _ => Or.inl (empty_subset _)),
    h.add U (Subset.refl _) (fun B hB _ _ _ => Or.inr (h.sub B hB)),?_⟩
  intro A hA hsize
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hsize
  have one : ({x} : Finset α) ∈ F := by
    refine h.add _ (singleton_subset_iff.mpr (h.sub A hA hx)) ?_
    intro D _ z hz hzd
    have zx := mem_singleton.mp hz
    exact Or.inl (singleton_subset_iff.mpr (zx ▸ hzd))
  let S := A.ssubsets.filter fun B => B ∈ F ∧ B.Nonempty
  have hS : S.Nonempty := by
    refine ⟨{x},mem_filter.mpr ⟨mem_ssubsets.mpr
      ⟨singleton_subset_iff.mpr hx,fun he => ne (mem_singleton.mp (he hy)).symm⟩,
      one,singleton_nonempty _⟩⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image S Finset.card hS
  obtain ⟨hBA,hBF,neB⟩ := mem_filter.mp hB
  have lt := mem_ssubsets.mp hBA
  refine ⟨B,hBF,neB,lt,h.add _ (Subset.trans sdiff_subset (h.sub A hA)) ?_⟩
  intro T hT z hz zt
  obtain ⟨za,zb⟩ := mem_sdiff.mp hz
  by_cases at' : A ⊆ T
  · exact Or.inl (Subset.trans sdiff_subset at')
  have ta := (h.nested A hA T hT z za zt).resolve_left at'
  right
  intro w wt
  refine mem_sdiff.mpr ⟨ta wt,?_⟩
  intro wb
  have bt := (h.nested B hBF T hT w wb wt).resolve_right (fun sub => zb (sub zt))
  have bt' : B ⊂ T := ⟨bt,fun sub => zb (sub zt)⟩
  have mem : T ∈ S := mem_filter.mpr ⟨mem_ssubsets.mpr ⟨ta,at'⟩,hT,⟨z,zt⟩⟩
  exact (Nat.not_lt.mpr (hmax T mem)) (card_lt_card bt')

/-- A proposed new cluster fits into the smallest existing cluster
containing it. If that inclusion were strict, the two children would
both be contained in the proposed cluster, contradicting strictness. -/
theorem Shape.maximal {α : Type} [DecidableEq α] {U : Finset α} {F : Set (Finset α)}
    (h : Shape U F) : Maximal U F := by
  classical
  refine ⟨h.sub,h.nested,?_⟩
  intro A sub nc
  by_cases emp : A = ∅
  · exact emp.symm ▸ h.empty
  let S := U.powerset.filter fun T => T ∈ F ∧ A ⊆ T
  have init : S.Nonempty := ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h.top,sub⟩⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image S Finset.card init
  obtain ⟨_,tf,ta⟩ := mem_filter.mp hT
  by_cases at' : T ⊆ A
  · exact (Subset.antisymm at' ta) ▸ tf
  have hn := card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
  have lt : A ⊂ T := ⟨ta,at'⟩
  have sz := card_lt_card lt
  obtain ⟨B,bf,neB,bt,cf⟩ := h.fork T tf (by omega)
  have ct : T \ B ⊂ T := by
    obtain ⟨b,hb⟩ := neB
    exact ⟨sdiff_subset,fun sub => (mem_sdiff.mp (sub (bt.1 hb))).2 hb⟩
  have small (K) (kf : K ∈ F) (kt : K ⊂ T) : ¬ A ⊆ K := fun ak =>
    (Nat.not_lt.mpr (hmin K (mem_filter.mpr ⟨mem_powerset.mpr (h.sub K kf),kf,ak⟩)))
      (card_lt_card kt)
  have nb := small B bf bt
  have nc' := small (T \ B) cf ct
  obtain ⟨x,hx,xb⟩ := not_subset.mp nb
  obtain ⟨y,hy,yc⟩ := not_subset.mp nc'
  have yb : y ∈ B := Classical.byContradiction fun e => yc (mem_sdiff.mpr ⟨ta hy,e⟩)
  have ba := (nc B bf y hy yb).resolve_left nb
  have ca := (nc _ cf x hx (mem_sdiff.mpr ⟨ta hx,xb⟩)).resolve_left nc'
  apply (at' ?_).elim
  intro z hz
  by_cases zb : z ∈ B
  · exact ba zb
  · exact ca (mem_sdiff.mpr ⟨hz,zb⟩)

/-- Orient away from a distinguished leaf o. -/
def branch {α : Type} (X : Finset α) (o : α) (s : α → Bool) : Finset α :=
  X.filter fun z => s z ≠ s o

def cut {α : Type} [DecidableEq α] (A : Finset α) : α → Bool :=
  fun z => decide (z ∈ A)

theorem branch_sub {α : Type} [DecidableEq α] (X : Finset α) (o : α) (s : α → Bool) :
    branch X o s ⊆ X.erase o := by
  intro z hz
  obtain ⟨h,e⟩ := mem_filter.mp hz
  exact mem_erase.mpr ⟨fun he => e (congrArg s he),h⟩

theorem branch_cut {α : Type} [DecidableEq α] {X : Finset α} {o : α} {A : Finset α}
    (h : A ⊆ X.erase o) : branch X o (cut A) = A := by
  have no : o ∉ A := fun ho => (mem_erase.mp (h ho)).1 rfl
  ext z
  simp only [branch,mem_filter,cut,decide_eq_false no,ne_eq,decide_eq_false_iff_not,
    not_not]
  exact ⟨And.right,fun hz => ⟨(mem_erase.mp (h hz)).2,hz⟩⟩

theorem noncross_iff {α : Type} {X : Finset α} {o : α} (ho : o ∈ X)
    (s t : α → Bool) :
    Noncross X s t ↔ Nested (branch X o s) (branch X o t) := by
  constructor
  · intro nc x xA xB
    by_cases sub : branch X o s ⊆ branch X o t
    · exact Or.inl sub
    obtain ⟨y,yA,yB⟩ := not_subset.mp sub
    obtain ⟨hx,sx⟩ := mem_filter.mp xA
    have tx := (mem_filter.mp xB).2
    obtain ⟨hy,sy⟩ := mem_filter.mp yA
    have ty : t y = t o := Classical.byContradiction fun e => yB (mem_filter.mpr ⟨hy,e⟩)
    have opp {p q : Bool} (e : p ≠ q) : p = !q := by
      cases p <;> cases q <;> first | exact (e rfl).elim | rfl
    have xu : x ∈ shore X s (!(s o)) := mem_filter.mpr ⟨hx,opp sx⟩
    have yu : y ∈ shore X s (!(s o)) := mem_filter.mpr ⟨hy,opp sy⟩
    have ou : o ∈ shore X s (!(!(s o))) := mem_filter.mpr ⟨ho,by simp⟩
    right
    intro z hz
    obtain ⟨hz,tz⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hz,?_⟩
    intro sz
    have zu : z ∈ shore X s (!(!(s o))) := mem_filter.mpr ⟨hz,by simp [sz]⟩
    apply tz
    have ex := opp tx
    cases et : t o
    · rw [et] at ex ty
      exact (nc.opposite_eq xu yu ex ty zu ou).trans et
    · rw [et] at ex ty
      exact (nc.opposite_eq yu xu ty ex zu ou).trans et
  · intro n x hx y hy z hz w hw sx sy sz sw tx ty tz tw
    have all (p q : Bool) : ∃ u ∈ X, s u = p ∧ t u = q := by
      cases p <;> cases q
      · exact ⟨w,hw,sw,tw⟩
      · exact ⟨z,hz,sz,tz⟩
      · exact ⟨y,hy,sy,ty⟩
      · exact ⟨x,hx,sx,tx⟩
    obtain ⟨u,hu,su,tu⟩ := all (!(s o)) (!(t o))
    obtain ⟨v,hv,sv,tv⟩ := all (!(s o)) (t o)
    obtain ⟨r,hr,sr,tr⟩ := all (s o) (!(t o))
    rcases n u (mem_filter.mpr ⟨hu,by simp [su]⟩) (mem_filter.mpr ⟨hu,by simp [tu]⟩)
      with sub|sub
    · exact (mem_filter.mp (sub (mem_filter.mpr ⟨hv,by simp [sv]⟩))).2 tv
    · exact (mem_filter.mp (sub (mem_filter.mpr ⟨hr,by simp [tr]⟩))).2 sr

/-- A resolved split family, including both orientations and all choices
outside X, is exactly the system from a binary hierarchy rooted at o. -/
theorem resolved_iff_shape {α : Type} [DecidableEq α] {X : Finset α} {o : α}
    {H : Set (α → Bool)} (ho : o ∈ X) :
    Resolved X H ↔ ∃ F : Set (Finset α), Shape (X.erase o) F ∧
      ∀ s : α → Bool, s ∈ H ↔ branch X o s ∈ F := by
  constructor
  · intro h
    let F : Set (Finset α) := {A | ∃ s ∈ H, A = branch X o s}
    have n : ∀ A ∈ F, ∀ B ∈ F, Nested A B := by
      rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
      exact (noncross_iff ho s t).mp (h.1 s hs t ht)
    have m : Maximal (X.erase o) F := by
      refine ⟨?_,n,?_⟩
      · rintro _ ⟨s,hs,rfl⟩
        exact branch_sub X o s
      · intro A sub nest
        refine ⟨cut A,h.2 _ ?_,(branch_cut sub).symm⟩
        intro s hs
        rw [noncross_iff ho,branch_cut sub]
        exact nest _ ⟨s,hs,rfl⟩
    refine ⟨F,m.shape,?_⟩
    intro s
    exact ⟨fun hs => ⟨s,hs,rfl⟩,fun e => h.2 s fun t ht =>
      (noncross_iff ho s t).mpr (n _ e _ ⟨t,ht,rfl⟩)⟩
  · rintro ⟨F,hF,mem⟩
    constructor
    · exact fun s hs t ht =>
        (noncross_iff ho s t).mpr (hF.nested _ ((mem s).mp hs) _ ((mem t).mp ht))
    · intro s h
      refine (mem s).mpr (hF.maximal.add _ (branch_sub X o s) ?_)
      intro A hA
      have e := branch_cut (hF.sub _ hA)
      have hc : cut A ∈ H := (mem _).mpr (e.symm ▸ hA)
      exact e ▸ ((noncross_iff ho s (cut A)).mp (h _ hc))

theorem divides_branch {α : Type} [DecidableEq α] {X : Finset α} {o : α}
    {s : α → Bool} {c : α → Fin 4} {a : Fin 4}
    (h : Bridge.Divides X s c a) : Bridge.Divides X (cut (branch X o s)) c a := by
  obtain ⟨x,hx,y,hy,ex,ey,ne⟩ := h
  refine ⟨x,hx,y,hy,ex,ey,?_⟩
  cases so : s o <;> cases sx : s x <;> cases sy : s y <;>
    first | exact (ne (sx.trans sy.symm)).elim | simp [cut,branch,hx,hy,so,sx,sy]

/-- The exact feasibility test with any chosen root. Every nontrivial
cluster decomposes into a pair of children. An edge rejects a column
precisely when it divides at least two different states. -/
theorem compatible_iff_shape {α β : Type} [Fintype α] [DecidableEq α]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} {o : α} (ho : o ∈ X) :
    Compatible X C M ↔ ∃ F : Set (Finset α), Shape (X.erase o) F ∧
      ∀ i ∈ C, ∀ A ∈ F, ∀ a b, Bridge.Divides X (cut A) (M i) a →
        Bridge.Divides X (cut A) (M i) b → a = b := by
  rw [compatible_iff_resolved]
  constructor
  · rintro ⟨H,hH,hvalid⟩
    obtain ⟨F,hF,mem⟩ := (resolved_iff_shape ho).mp hH
    refine ⟨F,hF,?_⟩
    intro i hi A hA
    have hc : cut A ∈ H := (mem _).mpr ((branch_cut (hF.sub A hA)).symm ▸ hA)
    exact hvalid i hi _ hc
  · rintro ⟨F,hF,hvalid⟩
    let H : Set (α → Bool) := {s | branch X o s ∈ F}
    exact ⟨H,(resolved_iff_shape ho).mpr ⟨F,hF,fun _ => Iff.rfl⟩,
      fun i hi s hs a b ha hb => hvalid i hi _ hs a b (divides_branch ha) (divides_branch hb)⟩

end Bio.perfect_phylogeny_local_obstructions_four_states.Binary

/-! ## Recursion -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states.Binary

open Finset

/-- Combine two hierarchies by putting a new cluster above them. -/
def parent {α : Type} (U : Finset α) (P Q : Set (Finset α)) : Set (Finset α) :=
  {A | A = U ∨ A ∈ P ∨ A ∈ Q}

theorem Shape.restrict {α : Type} [DecidableEq α] {U A : Finset α}
    {F : Set (Finset α)} (h : Shape U F) (ha : A ∈ F) :
    Shape A {D | D ∈ F ∧ D ⊆ A} := by
  refine ⟨fun _ hD => hD.2,fun _ hD _ hE => h.nested _ hD.1 _ hE.1,
    ⟨h.empty,empty_subset _⟩,⟨ha,Subset.refl _⟩,?_⟩
  rintro D ⟨hd,da⟩ size
  obtain ⟨B,bf,ne,bd,cf⟩ := h.fork _ hd size
  exact ⟨B,⟨bf,bd.1.trans da⟩,ne,bd,cf,Subset.trans sdiff_subset da⟩

/-- Every binary hierarchy decomposes into two child hierarchies. -/
theorem Shape.split {α : Type} [DecidableEq α] {U : Finset α}
    {F : Set (Finset α)} (h : Shape U F) (size : 1 < U.card) :
    ∃ B P Q, B.Nonempty ∧ B ⊂ U ∧ Shape B P ∧ Shape (U \ B) Q ∧ F = parent U P Q := by
  obtain ⟨B,bf,ne,bu,cf⟩ := h.fork _ h.top size
  refine ⟨B,_,_,ne,bu,h.restrict bf,h.restrict cf,?_⟩
  ext T
  constructor
  · intro tf
    by_cases tb : T ⊆ B
    · exact Or.inr (Or.inl ⟨tf,tb⟩)
    by_cases tc : T ⊆ U \ B
    · exact Or.inr (Or.inr ⟨tf,tc⟩)
    obtain ⟨x,hx,xb⟩ := not_subset.mp tb
    obtain ⟨y,hy,yc⟩ := not_subset.mp tc
    have yb : y ∈ B := Classical.byContradiction fun no =>
      yc (mem_sdiff.mpr ⟨h.sub _ tf hy,no⟩)
    have bt := (h.nested T tf _ bf y hy yb).resolve_left tb
    have ct := (h.nested T tf _ cf x hx (mem_sdiff.mpr ⟨h.sub _ tf hx,xb⟩)).resolve_left tc
    refine Or.inl (Subset.antisymm (h.sub T tf) ?_)
    intro z hz
    by_cases zb : z ∈ B
    · exact bt zb
    · exact ct (mem_sdiff.mpr ⟨hz,zb⟩)
  · rintro (rfl|⟨tf,_⟩|⟨tf,_⟩)
    · exact h.top
    · exact tf
    · exact tf

/-- Conversely every pair of child hierarchies gives a binary hierarchy. -/
theorem Shape.join {α : Type} [DecidableEq α] {U B : Finset α}
    {P Q : Set (Finset α)} (p : Shape B P) (q : Shape (U \ B) Q)
    (ne : B.Nonempty) (bu : B ⊂ U) : Shape U (parent U P Q) := by
  have sub : ∀ A ∈ parent U P Q, A ⊆ U := by
    rintro A (rfl|ap|aq)
    · exact Subset.refl _
    · exact (p.sub _ ap).trans bu.1
    · exact (q.sub _ aq).trans sdiff_subset
  refine ⟨sub,?_,Or.inr (Or.inl p.empty),Or.inl rfl,?_⟩
  · intro A ha D hd
    have au := sub A ha
    have du := sub D hd
    rcases ha with rfl|ap|aq
    · exact fun _ _ _ => Or.inr du
    · rcases hd with rfl|dp|dq
      · exact fun _ _ _ => Or.inl au
      · exact p.nested _ ap _ dp
      · exact fun _ xa xd => ((mem_sdiff.mp (q.sub _ dq xd)).2 (p.sub _ ap xa)).elim
    · rcases hd with rfl|dp|dq
      · exact fun _ _ _ => Or.inl au
      · exact fun _ xa xd => ((mem_sdiff.mp (q.sub _ aq xa)).2 (p.sub _ dp xd)).elim
      · exact q.nested _ aq _ dq
  · rintro A (rfl|ap|aq) size
    · exact ⟨B,Or.inr (Or.inl p.top),ne,bu,Or.inr (Or.inr q.top)⟩
    · obtain ⟨D,dp,nd,da,cp⟩ := p.fork A ap size
      exact ⟨D,Or.inr (Or.inl dp),nd,da,Or.inr (Or.inl cp)⟩
    · obtain ⟨D,dq,nd,da,cq⟩ := q.fork A aq size
      exact ⟨D,Or.inr (Or.inr dq),nd,da,Or.inr (Or.inr cq)⟩

def fails {α : Type} [DecidableEq α] (X A : Finset α) (c : α → Fin 4) : Prop :=
  ∃ a b, Bridge.Divides X (cut A) c a ∧ Bridge.Divides X (cut A) c b ∧ a ≠ b

def accepts {α : Type} [DecidableEq α] (X : Finset α) (F : Set (Finset α))
    (c : α → Fin 4) : Prop :=
  ∀ A ∈ F, ¬ fails X A c

noncomputable def edgeMask {α β : Type} [DecidableEq α] (X : Finset α)
    (B : Finset β) (M : β → α → Fin 4) (U : Finset α) : Finset β := by
  classical
  exact B.filter fun j => fails X U (M j)

noncomputable def mask {α β : Type} [DecidableEq α] (X : Finset α)
    (B : Finset β) (M : β → α → Fin 4) (F : Set (Finset α)) : Finset β := by
  classical
  exact B.filter fun j => ¬ accepts X F (M j)

/-- The attainable rejection sets at a cluster, subject to accepting the pivot. -/
def masks {α β : Type} [DecidableEq α] (X : Finset α) (B : Finset β)
    (M : β → α → Fin 4) (i : β) (U : Finset α) (r : Finset β) : Prop :=
  ∃ F, Shape U F ∧ accepts X F (M i) ∧ r = mask X B M F

theorem accepts_iff {α : Type} [DecidableEq α] {X : Finset α} {o : α}
    {H : Set (α → Bool)} {F : Set (Finset α)} {c : α → Fin 4}
    (ho : o ∈ X) (hf : Shape (X.erase o) F)
    (mem : ∀ s : α → Bool, s ∈ H ↔ branch X o s ∈ F) :
    accepts X F c ↔ Bridge.Displays X H c := by
  have res : Resolved X H := (resolved_iff_shape ho).mpr ⟨F,hf,mem⟩
  constructor
  · intro acc
    apply res.displays
    intro s hs a b ha hb
    by_contra ne
    exact acc _ ((mem s).mp hs) ⟨a,b,divides_branch ha,divides_branch hb,ne⟩
  · rintro disp A hA ⟨a,b,ha,hb,ne⟩
    have hc : cut A ∈ H := (mem _).mpr ((branch_cut (hf.sub A hA)).symm ▸ hA)
    exact ne (Bridge.sole res.1 disp hc ha hb)

theorem mask_eq {α β : Type} [DecidableEq α] {X : Finset α} {o : α}
    {H : Set (α → Bool)} {F : Set (Finset α)}
    (ho : o ∈ X) (hf : Shape (X.erase o) F)
    (mem : ∀ s : α → Bool, s ∈ H ↔ branch X o s ∈ F)
    (B : Finset β) (M : β → α → Fin 4) :
    mask X B M F = Cover.rejects X B M H := by
  classical
  ext j
  simp only [mask,Cover.rejects,mem_filter,accepts_iff (c := M j) ho hf mem]

/-- The rows in the cover test are exactly the masks at the root cluster. -/
theorem rows_iff {α β : Type} [DecidableEq α] {X : Finset α} {o : α}
    {B : Finset β} {M : β → α → Fin 4} {i : β} {r : Finset β} (ho : o ∈ X) :
    Cover.Rows X B M i (Resolved X) r ↔ masks X B M i (X.erase o) r := by
  constructor
  · rintro ⟨H,hH,hi,rfl⟩
    obtain ⟨F,hf,mem⟩ := (resolved_iff_shape ho).mp hH
    exact ⟨F,hf,(accepts_iff ho hf mem).mpr hi,(mask_eq ho hf mem B M).symm⟩
  · rintro ⟨F,hf,hi,rfl⟩
    let H : Set (α → Bool) := {s | branch X o s ∈ F}
    have mem : ∀ s, s ∈ H ↔ branch X o s ∈ F := fun _ => Iff.rfl
    exact ⟨H,(resolved_iff_shape ho).mpr ⟨F,hf,mem⟩,
      (accepts_iff ho hf mem).mp hi,mask_eq ho hf mem B M⟩

theorem accepts_parent {α : Type} [DecidableEq α] {X U : Finset α}
    {P Q : Set (Finset α)} {c : α → Fin 4} :
    accepts X (parent U P Q) c ↔ ¬ fails X U c ∧ accepts X P c ∧ accepts X Q c := by
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl),fun _ hp => h _ (Or.inr (Or.inl hp)),
      fun _ hq => h _ (Or.inr (Or.inr hq))⟩
  · rintro ⟨hu,hp,hq⟩ A (rfl|ap|aq)
    · exact hu
    · exact hp _ ap
    · exact hq _ aq

theorem parent_mask {α β : Type} [DecidableEq α] [DecidableEq β] (X : Finset α)
    (B : Finset β) (M : β → α → Fin 4) (U : Finset α) (P Q : Set (Finset α)) :
    mask X B M (parent U P Q) = edgeMask X B M U ∪ (mask X B M P ∪ mask X B M Q) := by
  classical
  ext j
  simp only [mask, edgeMask, mem_filter, mem_union, accepts_parent]
  by_cases hj : j ∈ B
  · by_cases f : fails X U (M j)
    · simp [hj,f]
    · by_cases a : accepts X P (M j) <;> simp [hj,f,a]
  · simp [hj]

/-- One step of the cluster recursion. R provides the permitted masks on
each child cluster. -/
def combine {α β : Type} [DecidableEq α] [DecidableEq β] (X : Finset α)
    (B : Finset β) (M : β → α → Fin 4) (i : β)
    (R : Finset α → Finset β → Prop) (U : Finset α) (r : Finset β) : Prop :=
  ¬ fails X U (M i) ∧ ∃ A p q, A.Nonempty ∧ A ⊂ U ∧ R A p ∧ R (U \ A) q ∧
    r = edgeMask X B M U ∪ (p ∪ q)

theorem masks_step {α β : Type} [DecidableEq α] [DecidableEq β] {X U : Finset α}
    {B : Finset β} {M : β → α → Fin 4} {i : β} {r : Finset β} (hu : 1 < U.card) :
    masks X B M i U r ↔ combine X B M i (masks X B M i) U r := by
  constructor
  · rintro ⟨F,hf,hi,rfl⟩
    obtain ⟨A,P,Q,ne,au,hp,hq,rfl⟩ := hf.split hu
    obtain ⟨ok,ip,iq⟩ := accepts_parent.mp hi
    exact ⟨ok,A,_,_,ne,au,⟨P,hp,ip,rfl⟩,⟨Q,hq,iq,rfl⟩,parent_mask X B M U P Q⟩
  · rintro ⟨ok,A,p,q,ne,au,⟨P,hp,ip,rfl⟩,⟨Q,hq,iq,rfl⟩,rfl⟩
    exact ⟨_,hp.join hq ne au,accepts_parent.mpr ⟨ok,ip,iq⟩,(parent_mask X B M U P Q).symm⟩

theorem tiny_accepts {α : Type} [DecidableEq α] {X U : Finset α}
    {F : Set (Finset α)} (hu : U.card ≤ 1) (hf : Shape U F) (c : α → Fin 4) :
    accepts X F c := by
  rintro A hA ⟨a,b,ha,hb,ne⟩
  have witness {d} (hd : Bridge.Divides X (cut A) c d) : ∃ z ∈ U, c z = d := by
    obtain ⟨x,_,y,_,ex,ey,xy⟩ := hd
    by_cases hx : x ∈ A
    · exact ⟨x,hf.sub _ hA hx,ex⟩
    by_cases hy : y ∈ A
    · exact ⟨y,hf.sub _ hA hy,ey⟩
    exact (xy (by simp [cut,hx,hy])).elim
  obtain ⟨x,hx,ex⟩ := witness ha
  obtain ⟨y,hy,ey⟩ := witness hb
  exact ne (ex.symm.trans ((congrArg c (card_le_one.mp hu x hx y hy)).trans ey))

/-- Leaf clusters (and the empty cluster) have exactly the empty mask. -/
theorem masks_base {α β : Type} [DecidableEq α] {X U : Finset α}
    {B : Finset β} {M : β → α → Fin 4} {i : β} {r : Finset β} (hu : U.card ≤ 1) :
    masks X B M i U r ↔ r = ∅ := by
  classical
  have zero {F} (hf : Shape U F) : mask X B M F = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    exact (mem_filter.mp hj).2 (tiny_accepts hu hf (M j))
  constructor
  · rintro ⟨F,hf,_,rfl⟩
    exact zero hf
  · rintro rfl
    let F : Set (Finset α) := {A | A ⊆ U}
    have hf : Shape U F := by
      refine ⟨fun _ h => h,?_,empty_subset _,Subset.refl _,?_⟩
      · intro A hA D hD x _ hx
        left
        intro z hz
        exact (card_le_one.mp hu x (hD hx) z (hA hz)) ▸ hx
      · intro A hA hn
        exact (Nat.not_lt.mpr ((card_le_card (show A ⊆ U from hA)).trans hu) hn).elim
    exact ⟨F,hf,tiny_accepts hu hf _,(zero hf).symm⟩

/-- Inside an attained mask there is an inclusion-minimal attained mask. -/
theorem tighten {β : Type} {R : Finset β → Prop} {r : Finset β} (hr : R r) :
    ∃ s ⊆ r, Cover.MinimalRows R s := by
  classical
  let S := r.powerset.filter R
  obtain ⟨s,hs,hmin⟩ := exists_min_image S Finset.card
    ⟨r,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hr⟩⟩
  obtain ⟨hsr,hR⟩ := mem_filter.mp hs
  have sr := mem_powerset.mp hsr
  exact ⟨s,sr,hR,fun t ht hRt => Nat.not_le.mpr (card_lt_card ht)
    (hmin t (mem_filter.mpr ⟨mem_powerset.mpr (ht.1.trans sr),hRt⟩))⟩

theorem domination {β : Type} {R S : Finset β → Prop}
    (sub : ∀ r, S r → R r) (down : ∀ r, R r → ∃ s ⊆ r, S s) :
    Cover.MinimalRows R = Cover.MinimalRows S := by
  funext r
  apply propext
  constructor
  · rintro ⟨hr,m⟩
    obtain ⟨s,sr,hs⟩ := down r hr
    have rs : r ⊆ s := Classical.byContradiction fun n => m s ⟨sr,n⟩ (sub s hs)
    exact ⟨(Subset.antisymm sr rs) ▸ hs,fun t ht h => m t ht (sub t h)⟩
  · rintro ⟨hr,m⟩
    refine ⟨sub _ hr,?_⟩
    intro q qr hq
    obtain ⟨s,sq,hs⟩ := down q hq
    exact m s ⟨sq.trans qr.1,fun rs => qr.2 (rs.trans sq)⟩ hs

/-- Discarding nonminimal child masks leaves every minimal parent mask
unchanged. This handles comparisons across different choices of the split. -/
theorem prune_children {α β : Type} [DecidableEq α] [DecidableEq β] (X U : Finset α)
    (B : Finset β) (M : β → α → Fin 4) (i : β) (R : Finset α → Finset β → Prop) :
    Cover.MinimalRows (combine X B M i R U) =
      Cover.MinimalRows (combine X B M i (fun A => Cover.MinimalRows (R A)) U) := by
  apply domination
  · rintro _ ⟨ok,A,p,q,ne,au,hp,hq,rfl⟩
    exact ⟨ok,A,p,q,ne,au,hp.1,hq.1,rfl⟩
  · rintro _ ⟨ok,A,p,q,ne,au,hp,hq,rfl⟩
    obtain ⟨s,sp,hs⟩ := tighten hp
    obtain ⟨t,tq,ht⟩ := tighten hq
    exact ⟨_,union_subset_union (Subset.refl _) (union_subset_union sp tq),
      ok,A,s,t,ne,au,hs,ht,rfl⟩

/-- The complete recursion for inclusion-minimal rejection masks. -/
theorem minimal_step {α β : Type} [DecidableEq α] [DecidableEq β] (X : Finset α)
    {U : Finset α} (B : Finset β) (M : β → α → Fin 4) (i : β) (hu : 1 < U.card) :
    Cover.MinimalRows (masks X B M i U) =
      Cover.MinimalRows (combine X B M i
        (fun A => Cover.MinimalRows (masks X B M i A)) U) := by
  have eq : masks X B M i U = combine X B M i (masks X B M i) U :=
    funext fun _ => propext (masks_step hu)
  rw [eq]
  exact prune_children _ _ _ _ _ _

end Bio.perfect_phylogeny_local_obstructions_four_states.Binary

/-! ## Compute -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states.Binary

open Finset

/-- Decidable finite edge test. -/
instance decidableFails {α : Type} [DecidableEq α] (X U : Finset α) (c : α → Fin 4) :
    Decidable (fails X U c) := by
  unfold fails Bridge.Divides
  infer_instance

/-- Remove all masks containing a strictly smaller attainable mask. -/
def prune {β : Type} [DecidableEq β] (S : Finset (Finset β)) : Finset (Finset β) :=
  S.filter fun r => ∀ q ∈ S, ¬ q ⊂ r

/-- Executable reference for the cluster recurrence. Each recursion depth
reduces the maximum size of the two children. -/
def computeAux {α β : Type} [DecidableEq α] [DecidableEq β] (X : Finset α)
    (B : Finset β) (M : β → α → Fin 4) (i : β) : ℕ → Finset α → Finset (Finset β)
  | 0, _ => {∅}
  | d+1, U =>
    if U.card ≤ 1 then {∅}
    else if fails X U (M i) then ∅
    else
      let E := B.filter fun j => fails X U (M j)
      prune ((U.ssubsets.filter (fun A => A.Nonempty)).biUnion fun A =>
        (computeAux X B M i d A).biUnion fun p =>
          (computeAux X B M i d (U \ A)).image fun q => E ∪ (p ∪ q))

def compute {α β : Type} [DecidableEq α] [DecidableEq β] (X : Finset α)
    (B : Finset β) (M : β → α → Fin 4) (i : β) (U : Finset α) : Finset (Finset β) :=
  computeAux X B M i U.card U

theorem mem_prune {β : Type} [DecidableEq β] {S : Finset (Finset β)}
    {R : Finset β → Prop} (h : ∀ r, r ∈ S ↔ R r) (r : Finset β) :
    r ∈ prune S ↔ Cover.MinimalRows R r := by
  rw [prune,mem_filter,h]
  exact and_congr_right fun _ =>
    ⟨fun hn q qr hq => hn q ((h q).mpr hq) qr,fun hn q hq qr => hn q qr ((h q).mp hq)⟩

theorem minimal_base {α β : Type} [DecidableEq α] {X U : Finset α}
    {B : Finset β} {M : β → α → Fin 4} {i : β} {r : Finset β} (hu : U.card ≤ 1) :
    Cover.MinimalRows (masks X B M i U) r ↔ r = ∅ := by
  constructor
  · exact fun hr => (masks_base hu).mp hr.1
  · rintro rfl
    exact ⟨(masks_base hu).mpr rfl,fun q hq => (hq.2 (empty_subset _)).elim⟩

theorem computeAux_spec {α β : Type} [DecidableEq α] [DecidableEq β] (X : Finset α)
    (B : Finset β) (M : β → α → Fin 4) (i : β) (d : ℕ) (U : Finset α)
    (hd : U.card ≤ d) (r : Finset β) :
    r ∈ computeAux X B M i d U ↔ Cover.MinimalRows (masks X B M i U) r := by
  induction d generalizing U r with
  | zero =>
    rw [minimal_base (by omega),computeAux,mem_singleton]
  | succ d ih =>
    rw [computeAux]
    by_cases small : U.card ≤ 1
    · rw [if_pos small,mem_singleton,minimal_base small]
    rw [if_neg small,minimal_step X B M i (by omega)]
    by_cases bad : fails X U (M i)
    · rw [if_pos bad]
      exact ⟨fun h => (notMem_empty _ h).elim,fun h => (h.1.1 bad).elim⟩
    rw [if_neg bad]
    apply mem_prune _ r
    intro t
    let E := B.filter fun j => fails X U (M j)
    have edge : E = edgeMask X B M U := by
      ext j
      simp only [E,edgeMask,mem_filter]
    have sizes {A : Finset α} (ne : A.Nonempty) (lt : A ⊂ U) :
        A.card ≤ d ∧ (U \ A).card ≤ d := by
      obtain ⟨a,ha⟩ := ne
      have ct : U \ A ⊂ U :=
        ⟨sdiff_subset,fun s => (mem_sdiff.mp (s (lt.1 ha))).2 ha⟩
      have := card_lt_card lt
      have := card_lt_card ct
      omega
    constructor
    · intro ht
      obtain ⟨A,hA,hp⟩ := mem_biUnion.mp ht
      obtain ⟨au,ne⟩ := mem_filter.mp hA
      have lt := mem_ssubsets.mp au
      obtain ⟨pa,pb⟩ := sizes ne lt
      obtain ⟨p,hp,hq⟩ := mem_biUnion.mp hp
      obtain ⟨q,hq,et⟩ := mem_image.mp hq
      exact ⟨bad,A,p,q,ne,lt,(ih A pa p).mp hp,(ih _ pb q).mp hq,
        et.symm.trans (congrArg (fun e => e ∪ (p ∪ q)) edge)⟩
    · rintro ⟨_,A,p,q,ne,lt,hp,hq,rfl⟩
      obtain ⟨pa,pb⟩ := sizes ne lt
      exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_ssubsets.mpr lt,ne⟩,mem_biUnion.mpr
        ⟨p,(ih A pa p).mpr hp,mem_image.mpr
          ⟨q,(ih _ pb q).mpr hq,congrArg (fun e => e ∪ (p ∪ q)) edge⟩⟩⟩

/-- The executable returns precisely the minimal rows in the cover test. -/
theorem compute_spec {α β : Type} [DecidableEq α] [DecidableEq β] {X : Finset α}
    {o : α} (ho : o ∈ X) (B : Finset β) (M : β → α → Fin 4) (i : β) (r : Finset β) :
    r ∈ compute X B M i (X.erase o) ↔
      Cover.MinimalRows (Cover.Rows X B M i (Resolved X)) r := by
  have eq : Cover.Rows X B M i (Resolved X) = masks X B M i (X.erase o) :=
    funext fun _ => propext (rows_iff ho)
  rw [eq]
  exact computeAux_spec X B M i _ _ le_rfl r

end Bio.perfect_phylogeny_local_obstructions_four_states.Binary

/-! ## Two -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states
open Finset

namespace Two

/-- Add pendant cuts and both orientations of every cut. -/
private def closed {α : Type} (X : Finset α) (H : Set (α → Bool)) : Set (α → Bool) :=
  {s | (s ∈ H ∨ (fun y => !(s y)) ∈ H) ∨ ThinCut X s}

private theorem noncross {α : Type} {X : Finset α} {H : Set (α → Bool)}
    (hn : ∀ s ∈ H, ∀ t ∈ H, Noncross X s t) :
    ∀ s ∈ closed X H, ∀ t ∈ closed X H, Noncross X s t := by
  intro s hs t ht
  have left {r : α → Bool} (hr : r ∈ H) : Noncross X r t := by
    rcases ht with (ht | ht) | ht
    · exact hn _ hr _ ht
    · intro u hu v hv w hw z hz ru rv rw rz tu tv tw tz
      exact hn _ hr _ ht v hv u hu z hz w hw rv ru rz rw
        (by simp [tv]) (by simp [tu]) (by simp [tz]) (by simp [tw])
    · exact thin_noncross_right ht
  rcases hs with (hs | hs) | hs
  · exact left hs
  · intro u hu v hv w hw z hz su sv sw sz tu tv tw tz
    exact left hs w hw z hz u hu v hv
      (by simp [sw]) (by simp [sz]) (by simp [su]) (by simp [sv]) tw tz tu tv
  · exact thin_noncross_left hs

private theorem separate {α : Type} {X : Finset α} {H : Set (α → Bool)}
    {c : α → Fin 4} {a b : Fin 4}
    (hsp : ∀ d, d ≠ a → d ≠ b → SparseState X c d)
    {s : α → Bool} (hs : s ∈ H) (hsep : Separates X c a b s) :
    ∀ d e : Fin 4, d ≠ e → ∃ t ∈ closed X H, Separates X c d e t := by
  intro d e hde
  by_cases hd : SparseState X c d
  · refine ⟨fun y => decide (c y = d), Or.inr ⟨true, ?_⟩, ?_⟩
    · intro u hu v hv he hf
      exact hd u hu v hv (of_decide_eq_true he) (of_decide_eq_true hf)
    · intro u _
      constructor <;> intro h <;> simp [h, Ne.symm hde]
  by_cases he : SparseState X c e
  · refine ⟨fun y => decide (c y ≠ e), Or.inr ⟨false, ?_⟩, ?_⟩
    · intro u hu v hv hf hg
      exact he u hu v hv (by simpa using hf) (by simpa using hg)
    · intro u _
      constructor <;> intro h <;> simp [h, hde]
  have swap : (d = a ∧ e = b) ∨ (d = b ∧ e = a) := by
    by_cases hda : d = a
    · refine Or.inl ⟨hda, ?_⟩
      by_contra heb
      exact he (hsp e (fun hea => hde (hda.trans hea.symm)) heb)
    · have hdb : d = b := by
        by_contra hdb
        exact hd (hsp d hda hdb)
      refine Or.inr ⟨hdb, ?_⟩
      by_contra hea
      exact he (hsp e hea (fun heb => hde (hdb.trans heb.symm)))
  rcases swap with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨s, Or.inl (Or.inl hs), hsep⟩
  · refine ⟨fun y => !(s y), Or.inl (Or.inr ?_), ?_⟩
    · simpa using hs
    · intro u hu
      constructor
      · intro h
        simp [(hsep u hu).2 h]
      · intro h
        simp [(hsep u hu).1 h]

/-- The side containing x in any separating cut gives an admissible merger. -/
theorem merge_choice {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {D : Finset β} {M : β → α → Fin 4} {i : β} {a b : Fin 4}
    (hi : i ∈ D) (hab : a ≠ b)
    (hsp : ∀ d, d ≠ a → d ≠ b → SparseState X (M i) d)
    (x : α) (hd : Compatible X D M) :
    Compatible X D (mergeAt M i x a) ∨ Compatible X D (mergeAt M i x b) := by
  obtain ⟨H, hn, hd⟩ := hd
  obtain ⟨s, hs, hsep⟩ := hd i hi a b hab
  let c := if s x then a else b
  have hc : c = a ∨ c = b := by cases h : s x <;> simp [c, h]
  have hp : Compatible X D (mergeAt M i x c) := by
    refine ⟨closed X H, noncross hn, ?_⟩
    intro j hj
    by_cases he : j = i
    · subst j
      refine separate (a := a) (b := b) ?_ hs ?_
      · intro d hda hdb
        have hdc : d ≠ c := by rcases hc with h | h <;> simp [h, hda, hdb]
        have prior (y) (hy : mergeAt M i x c i y = d) : M i y = d := by
          by_cases hyx : y = x
          · simp [mergeAt, hyx, Ne.symm hdc] at hy
          · simpa [mergeAt, hyx] using hy
        exact fun u hu v hv du dv => hsp d hda hdb u hu v hv (prior u du) (prior v dv)
      · intro u hu
        by_cases hux : u = x
        · cases h : s x <;> simp [mergeAt, hux, c, h, hab, Ne.symm hab]
        · simpa [mergeAt, hux] using hsep u hu
    · intro d e hde
      obtain ⟨t, ht, hs'⟩ := hd j hj d e hde
      rw [merge_other _ _ _ _ he]
      exact ⟨t, Or.inl (Or.inl ht), hs'⟩
  rcases hc with h | h
  · exact Or.inl (h ▸ hp)
  · exact Or.inr (h ▸ hp)

private theorem expose_congr {α β : Type} {X : Finset α} {D : Finset β} {M : β → α → Fin 4}
    {s t : α → Bool} (h : Exposes X D M t) (he : ∀ u ∈ X, s u = t u) :
    Exposes X D M s := by
  obtain ⟨H, ht, hn, hd⟩ := h
  refine ⟨{r | ∃ q ∈ H, ∀ y ∈ X, r y = q y}, ⟨t, ht, he⟩, ?_, ?_⟩
  · rintro r ⟨p,hp,hr⟩ q ⟨l,hl,hq⟩ u hu v hv w hw z hz
    rw [hr u hu, hr v hv, hr w hw, hr z hz, hq u hu, hq v hv, hq w hw, hq z hz]
    exact hn p hp l hl u hu v hv w hw z hz
  · intro i hi a b hab
    obtain ⟨q, hq, hsep⟩ := hd i hi a b hab
    exact ⟨q, ⟨q, hq, fun _ _ => rfl⟩, hsep⟩

theorem binary_frequent {α β : Type} [DecidableEq β] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (h : First X C M) {i : β} (hi : i ∈ C) {a b : Fin 4}
    (hab : a ≠ b) (ha : ¬ SparseState X (M i) a) (hb : ¬ SparseState X (M i) b)
    (hcov : ∀ u ∈ X, M i u = a ∨ M i u = b) :
    ∃ s, Frequent X C M s (C.erase i) ∧ ∀ d, 2 ≤ (shore X s d).card := by
  let s := fun u => decide (M i u = a)
  refine ⟨s, ⟨erase_subset _ _, ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    obtain ⟨H,hn,hd⟩ := h.erase hj
    obtain ⟨t,ht,hs⟩ := hd i (mem_erase.mpr ⟨hji.symm, hi⟩) a b hab
    refine expose_congr (t := t) ⟨H,ht,hn,hd⟩ ?_
    intro u hu
    rcases hcov u hu with e | e
    · simp [s, e, (hs u hu).1 e]
    · simp [s, e, Ne.symm hab, (hs u hu).2 e]
  · intro d
    by_contra hlt
    have hle : (shore X s d).card ≤ 1 := by omega
    cases d
    · apply hb
      intro u hu v hv eu ev
      exact card_le_one.mp hle _ (mem_filter.mpr ⟨hu, by simp [s, eu, Ne.symm hab]⟩)
        _ (mem_filter.mpr ⟨hv, by simp [s, ev, Ne.symm hab]⟩)
    · apply ha
      intro u hu v hv eu ev
      exact card_le_one.mp hle _ (mem_filter.mpr ⟨hu, by simp [s, eu]⟩)
        _ (mem_filter.mpr ⟨hv, by simp [s, ev]⟩)

/-- In a display of a partial split the position of one omitted taxon
has two choices, so the merger bound alone bounds the number of omissions. -/
theorem bound {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} (h : First X C M)
    {i : β} (hi : i ∈ C) {a b : Fin 4}
    (hab : a ≠ b) (ha : ¬ SparseState X (M i) a) (hb : ¬ SparseState X (M i) b)
    (hsp : ∀ d, d ≠ a → d ≠ b → SparseState X (M i) d)
    {r : ℕ} (limit : ∀ x ∈ X, (∀ y ∈ X, M i y = M i x → y = x) →
      ∀ d ∈ X.image (M i), d ≠ M i x → ∀ J ⊆ C.erase i,
      (∀ j ∈ J, Compatible X (C.erase j) (mergeAt M i x d)) → J.card ≤ r) :
    C.card ≤ 6 ∨ C.card ≤ r + r + 1 := by
  classical
  have hcard := card_erase_add_one hi
  by_cases hcov : ∀ u ∈ X, M i u = a ∨ M i u = b
  · obtain ⟨s, hf, hs⟩ := binary_frequent h hi hab ha hb hcov
    have := split_bound h hf hs
    exact Or.inl (by omega)
  push Not at hcov
  obtain ⟨x,hx,hxa,hxb⟩ := hcov
  have hs : ∀ y ∈ X, M i y = M i x → y = x :=
    fun y hy e => hsp _ hxa hxb y hy x hx e rfl
  let J := fun d => (C.erase i).filter fun j => Compatible X (C.erase j) (mergeAt M i x d)
  have small {d} (hd : ¬ SparseState X (M i) d) (hne : M i x ≠ d) : (J d).card ≤ r := by
    have hmem : d ∈ X.image (M i) := by
      by_contra hnot
      exact hd (fun y hy _ _ e _ => (hnot (mem_image.mpr ⟨y, hy, e⟩)).elim)
    exact limit x hx hs d hmem hne.symm (J d) (filter_subset _ _)
      (fun _ hj => (mem_filter.mp hj).2)
  have hcover : C.erase i ⊆ J a ∪ J b := by
    intro j hj
    obtain ⟨hji,hjC⟩ := mem_erase.mp hj
    rcases merge_choice (mem_erase.mpr ⟨hji.symm, hi⟩) hab hsp x (h.erase hjC) with h' | h'
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hj, h'⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hj, h'⟩))
  have hle := (card_le_card hcover).trans (card_union_le _ _)
  have ha' := small ha hxa
  have hb' := small hb hxb
  exact Or.inr (by omega)

theorem three {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} (h : First X C M)
    {i : β} (hi : i ∈ C) {r : ℕ} (hk : 7 ≤ C.card) (hr : r + r + 1 < C.card)
    (limit : ∀ x ∈ X, (∀ y ∈ X, M i y = M i x → y = x) →
      ∀ d ∈ X.image (M i), d ≠ M i x → ∀ J ⊆ C.erase i,
      (∀ j ∈ J, Compatible X (C.erase j) (mergeAt M i x d)) → J.card ≤ r) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ SparseState X (M i) a ∧
      ¬ SparseState X (M i) b ∧ ¬ SparseState X (M i) c := by
  obtain ⟨a,b,hab,ha,hb⟩ := essential_states h.bad (h.erase hi)
  by_contra hnot
  have hsp : ∀ d, d ≠ a → d ≠ b → SparseState X (M i) d := by
    intro d hda hdb
    by_contra hd
    exact hnot ⟨a,b,d,hab,hda.symm,hdb.symm,ha,hb,hd⟩
  have := bound h hi hab ha hb hsp limit
  omega

end Two

theorem three_nonsingletons {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} (h : First X C M)
    (hk : 10 ≤ C.card) {i : β} (hi : i ∈ C) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ SparseState X (M i) a ∧
      ¬ SparseState X (M i) b ∧ ¬ SparseState X (M i) c := by
  refine Two.three (r := 4) h hi (by omega) (by omega) ?_
  exact fun _ hx hs _ hb hne _ hJ allow => merger_bound h hi hx hs hb hne hJ allow

theorem three_nonsingletons_of_full_arity {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} (h : First X C M)
    (hk : 8 ≤ C.card) {i : β} (hi : i ∈ C)
    (full : ∀ (D : Finset β) (N : β → α → Fin 4), D.card = 5 → ¬ Compatible X D N →
      (∀ E : Finset β, E ⊂ D → Compatible X E N) → ∀ k ∈ D, (X.image (N k)).card = 4) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ SparseState X (M i) a ∧
      ¬ SparseState X (M i) b ∧ ¬ SparseState X (M i) c := by
  refine Two.three (r := 3) h hi (by omega) (by omega) ?_
  exact fun _ hx hs _ hb hne _ hJ allow =>
    merger_bound_of_full_arity h hi hx hs hb hne hJ allow full

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Leaf -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

/-- In the connected graph of states avoiding x one can erase a vertex
without disconnecting the other vertices. Connectivity is expressed by
constancy of every Boolean function constant on edges. -/
theorem avoid_leaf {α β : Type} [DecidableEq α] {Y : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {x : α}
    (hsize : 1 < Y.card)
    (hc : ∀ s : α → Bool, (∀ k ∈ C, ∀ u ∈ Y, ∀ v ∈ Y,
      M k u = M k v → M k u ≠ M k x → s u = s v) →
      ∀ u ∈ Y, ∀ v ∈ Y, s u = s v) :
    ∃ y ∈ Y, ∀ s : α → Bool, (∀ k ∈ C, ∀ u ∈ Y.erase y, ∀ v ∈ Y.erase y,
      M k u = M k v → M k u ≠ M k x → s u = s v) →
      ∀ u ∈ Y.erase y, ∀ v ∈ Y.erase y, s u = s v := by
  classical
  obtain ⟨r, hr, t, ht, hrt⟩ := Finset.one_lt_card.mp hsize
  let connected (Z : Finset α) := ∀ s : α → Bool,
    (∀ k ∈ C, ∀ u ∈ Z, ∀ v ∈ Z, M k u = M k v → M k u ≠ M k x → s u = s v) →
    ∀ u ∈ Z, ∀ v ∈ Z, s u = s v
  let candidates := Y.ssubsets.filter fun Z => r ∈ Z ∧ connected Z
  have initial : {r} ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_ssubsets.mpr ?_, by simp, by simp [connected]⟩
    exact (Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.mpr hr)).mpr
      ⟨t, ht, by simpa using hrt.symm⟩
  obtain ⟨Z, hZ, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨_, initial⟩
  obtain ⟨hproper, hrZ, hconn⟩ := Finset.mem_filter.mp hZ
  obtain ⟨hsub, hnot⟩ := Finset.ssubset_def.mp (Finset.mem_ssubsets.mp hproper)
  -- The indicator of Z would be constant on Y if no edge left Z.
  have boundary : ∃ y ∈ Y, y ∉ Z ∧
      ∃ u ∈ Z, ∃ k ∈ C, M k u = M k y ∧ M k u ≠ M k x := by
    by_contra h
    apply hnot
    intro y hy
    have heq := hc (fun z => decide (z ∈ Z)) (by
      intro k hk u hu v hv huv hux
      by_cases hU : u ∈ Z <;> by_cases hV : v ∈ Z
      · simp [hU, hV]
      · exact (h ⟨v, hv, hV, u, hU, k, hk, huv, hux⟩).elim
      · exact (h ⟨u, hu, hU, v, hV, k, hk, huv.symm, huv ▸ hux⟩).elim
      · simp [hU, hV]) y hy r hr
    simpa [hrZ] using heq
  obtain ⟨y, hy, hyZ, u, hu, k, hk, huy, hux⟩ := boundary
  -- Add the outside endpoint. Every admissible function takes its old
  -- common value there, so maximality forces the result to be all of Y.
  have hplus : connected (insert y Z) := by
    intro s hs a ha b hb
    have sub : Z ⊆ insert y Z := Finset.subset_insert y Z
    have heq : ∀ v ∈ insert y Z, s u = s v := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact hs k hk u (sub hu) _ (Finset.mem_insert_self _ _) huy hux
      · exact hconn s (fun j hj p hp q hq => hs j hj p (sub hp) q (sub hq)) u hu v hv'
    exact (heq a ha).symm.trans (heq b hb)
  have hall : Y = insert y Z := by
    apply Finset.Subset.antisymm _ (Finset.insert_subset hy hsub)
    by_contra hmiss
    have hmem : insert y Z ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_ssubsets.mpr ⟨Finset.insert_subset hy hsub, hmiss⟩,
       Finset.mem_insert_of_mem hrZ, hplus⟩
    have hle := hmax _ hmem
    rw [Finset.card_insert_of_notMem hyZ] at hle
    exact Nat.not_succ_le_self _ hle
  refine ⟨y, hy, ?_⟩
  rw [hall, Finset.erase_insert hyZ]
  exact hconn

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Counting -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

/-- If each coordinate can change while all the others are held fixed,
at least one more pattern than coordinates is realized. Choose representatives
one coordinate at a time. -/
theorem representatives_of_essential_coordinates {α β : Type} {Y : Finset α}
    (hne : Y.Nonempty) (D : Finset β) (s : β → α → Bool)
    (hw : ∀ j ∈ D, ∃ u ∈ Y, ∃ v ∈ Y, s j u ≠ s j v ∧
      ∀ k ∈ D, k ≠ j → s k u = s k v) :
    ∃ R ⊆ Y, R.card = D.card + 1 ∧
      ∀ u ∈ R, ∀ v ∈ R, (∀ j ∈ D, s j u = s j v) → u = v := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    obtain ⟨u, hu⟩ := hne
    exact ⟨{u}, Finset.singleton_subset_iff.mpr hu, by simp, by simp⟩
  | @insert j D hj ih =>
    have sub : D ⊆ insert j D := Finset.subset_insert j D
    obtain ⟨R, hR, hcard, hsep⟩ := ih (by
      intro k hk
      obtain ⟨u, hu, v, hv, hdiff, heq⟩ := hw k (sub hk)
      exact ⟨u, hu, v, hv, hdiff, fun l hl => heq l (sub hl)⟩)
    -- If all patterns were already represented, the two witnesses for j
    -- would have the same representative on D, despite differing at j.
    have fresh : ∃ u ∈ Y, ∀ v ∈ R, ¬ (∀ k ∈ insert j D, s k u = s k v) := by
      by_contra! hall
      have hj' := Finset.mem_insert_self j D
      obtain ⟨u, hu, v, hv, hdiff, heq⟩ := hw j hj'
      obtain ⟨p, hp, hup⟩ := hall u hu
      obtain ⟨q, hq, hvq⟩ := hall v hv
      have hpq : p = q := hsep p hp q hq (by
        intro k hk
        have hne' : k ≠ j := fun h => hj (h ▸ hk)
        exact (hup k (sub hk)).symm.trans ((heq k (sub hk) hne').trans (hvq k (sub hk))))
      exact hdiff ((hup j hj').trans (hpq.symm ▸ (hvq j hj').symm))
    obtain ⟨u, hu, hnew⟩ := fresh
    have huR : u ∉ R := fun h => hnew u h (fun _ _ => rfl)
    refine ⟨insert u R, Finset.insert_subset hu hR, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem huR, Finset.card_insert_of_notMem hj, hcard]
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · exact (hnew _ hb' hab).elim
      · exact (hnew _ ha' (fun k hk => (hab k hk).symm)).elim
      · exact hsep a ha' b hb' (fun k hk => hab k (sub hk))

/-- Counting colours in the singleton argument. After contracting the
non-x-states of i, each remaining colour has its own essential coordinate.
If at most one member of Y agrees with x in i, the four possible i-states
already distinguish every pattern of those coordinates. -/
theorem card_le_four_of_essential_colours {α β : Type} [DecidableEq β]
    {Y : Finset α} {C : Finset β} {M : β → α → Fin 4} {x : α} {i : β}
    (hi : i ∈ C)
    (hsmall : ∀ u ∈ Y, ∀ v ∈ Y, M i u = M i x → M i v = M i x → u = v)
    (hw : ∀ j ∈ C.erase i, ∃ s : α → Bool,
      (∀ k ∈ C.erase j, ∀ u ∈ Y, ∀ v ∈ Y,
        M k u = M k v → M k u ≠ M k x → s u = s v) ∧
      (∃ u ∈ Y, ∃ v ∈ Y, M j u = M j v ∧ M j u ≠ M j x ∧ s u ≠ s v)) :
    C.card ≤ 4 := by
  classical
  have hcard := Finset.card_erase_add_one hi
  by_cases hne : (C.erase i).Nonempty
  · let s : β → α → Bool :=
      fun j => if hj : j ∈ C.erase i then (hw j hj).choose else fun _ => false
    have hs (j : β) (hj : j ∈ C.erase i) :
        (∀ k ∈ C.erase j, ∀ u ∈ Y, ∀ v ∈ Y,
          M k u = M k v → M k u ≠ M k x → s j u = s j v) ∧
        (∃ u ∈ Y, ∃ v ∈ Y, M j u = M j v ∧ M j u ≠ M j x ∧ s j u ≠ s j v) := by
      simp only [s, dif_pos hj]
      exact (hw j hj).choose_spec
    obtain ⟨j, hj⟩ := hne
    obtain ⟨u, hu, _⟩ := (hs j hj).2
    obtain ⟨R, hR, hsize, hsep⟩ :=
      representatives_of_essential_coordinates (Y := Y) ⟨u, hu⟩ (C.erase i) s (by
        intro k hk
        obtain ⟨a, ha, b, hb, hab, hax, hdiff⟩ := (hs k hk).2
        refine ⟨a, ha, b, hb, hdiff, ?_⟩
        intro l hl hlk
        exact (hs l hl).1 k (Finset.mem_erase.mpr ⟨hlk.symm, (Finset.mem_erase.mp hk).2⟩)
          a ha b hb hab hax)
    have hinj : Set.InjOn (M i) R := by
      intro a ha b hb hab
      by_cases hax : M i a = M i x
      · exact hsmall a (hR ha) b (hR hb) hax (hab.symm.trans hax)
      apply hsep a ha b hb
      intro k hk
      exact (hs k hk).1 i (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1.symm, hi⟩)
        a (hR ha) b (hR hb) hab hax
    have hbound := (R.image (M i)).card_le_univ
    rwa [Finset.card_image_of_injOn hinj, hsize, hcard, Fintype.card_fin] at hbound
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty] at hcard
    omega

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Fork -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

namespace Fork

/-- Maximize the number of positive leaves, allowing an infinite set of cuts. -/
private theorem maximal_cut {α : Type} (Y : Finset α) (P : (α → Bool) → Prop)
    (h : ∃ s, P s) :
    ∃ s, P s ∧ ∀ t, P t → (Y.filter fun z => t z).card ≤ (Y.filter fun z => s z).card := by
  classical
  let R := (Finset.range (Y.card + 1)).filter
    (fun n => ∃ s, P s ∧ (Y.filter fun z => s z).card = n)
  have mem {s} (hs : P s) : (Y.filter fun z => s z).card ∈ R :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_filter_le _ _)), s, hs, rfl⟩
  obtain ⟨u, hu⟩ := h
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image R id ⟨_, mem hu⟩
  obtain ⟨s, hs, rfl⟩ := (Finset.mem_filter.mp hn).2
  exact ⟨s, hs, fun t ht => hmax _ (mem ht)⟩

/-- Two noncrossing cuts oriented away from a common leaf are nested whenever
they overlap. Here the leaf v determines the direction of nesting. -/
private theorem nested {α : Type} [DecidableEq α] {X : Finset α} {s t : α → Bool}
    {x u v : α} (hx : x ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (h : Noncross X s t)
    (sx : s x = false) (tx : t x = false)
    (su : s u = true) (tu : t u = true)
    (sv : s v = false) (tv : t v = true) :
    ((X.erase x).filter fun z => s z) ⊂ ((X.erase x).filter fun z => t z) := by
  constructor
  · intro z hz
    obtain ⟨hz, sz⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨hz, ?_⟩
    cases tz : t z with
    | true => rfl
    | false =>
      exact False.elim (h u hu z (Finset.mem_erase.mp hz).2 v hv x hx su sz sv sx tu tz tv tx)
  · intro hsub
    have hne : v ≠ x := by
      intro he
      rw [he, tx] at tv
      contradiction
    have hv' := hsub (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hv⟩, tv⟩)
    have hv'' := (Finset.mem_filter.mp hv').2
    exact Bool.false_ne_true (sv.symm.trans hv'')

end Fork

/-- A display with no singleton state at x admits a nontrivial partition
of the other leaves that never separates a state avoiding x. -/
theorem fork_test {α β : Type} [DecidableEq α] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {x : α} (hx : x ∈ X) (hsize : 2 ≤ (X.erase x).card)
    (hd : Compatible X C M)
    (hns : ∀ k ∈ C, ∃ y ∈ X.erase x, M k y = M k x) :
    ∃ s : α → Bool,
      (∀ k ∈ C, ∀ u ∈ X.erase x, ∀ v ∈ X.erase x, M k u = M k v → M k u ≠ M k x →
        s u = s v) ∧ (∃ u ∈ X.erase x, ∃ v ∈ X.erase x, s u ≠ s v) := by
  obtain ⟨H, hnc, hd⟩ := hd
  let P := fun s : α → Bool => s ∈ H ∧ s x = false ∧
    (∃ u ∈ X.erase x, s u = true) ∧ (∃ v ∈ X.erase x, s v = false)
  have stateCut {k u} (hk : k ∈ C) (hu : u ∈ X.erase x) (hne : M k u ≠ M k x) :
      ∃ t, P t ∧ ∀ v ∈ X, M k v = M k u → t v = true := by
    obtain ⟨t, ht, hsep⟩ := hd k hk _ _ hne
    obtain ⟨y, hy, hyx⟩ := hns k hk
    exact ⟨t, ⟨ht, (hsep x hx).2 rfl,
      ⟨u, hu, (hsep u (Finset.mem_erase.mp hu).2).1 rfl⟩,
      y, hy, (hsep y (Finset.mem_erase.mp hy).2).2 hyx⟩, fun v hv => (hsep v hv).1⟩
  by_cases hp : ∃ s, P s
  · obtain ⟨s, hs, hmax⟩ := Fork.maximal_cut (X.erase x) P hp
    obtain ⟨hsH, hsx, ⟨a, ha, hsa⟩, b, hb, hsb⟩ := hs
    refine ⟨s, ?_, a, ha, b, hb, by simp [hsa, hsb]⟩
    intro k hk u hu v hv huv hne
    obtain ⟨t, ht, htu⟩ := stateCut hk hu hne
    have hnot := Nat.not_lt.mpr (hmax t ht)
    have hn := hnc s hsH t ht.1
    have hu' := (Finset.mem_erase.mp hu).2
    have hv' := (Finset.mem_erase.mp hv).2
    have tu := htu u hu' rfl
    have tv := htu v hv' huv.symm
    cases su : s u <;> cases sv : s v
    · rfl
    · exact False.elim (hnot (Finset.card_lt_card
        (Fork.nested hx hv' hu' hn hsx ht.2.1 sv tv su tu)))
    · exact False.elim (hnot (Finset.card_lt_card
        (Fork.nested hx hu' hv' hn hsx ht.2.1 su tu sv tv)))
    · rfl
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hsize
    refine ⟨fun z => decide (a = z), ?_, a, ha, b, hb, by simp [hab]⟩
    intro k hk u hu v hv huv hne
    obtain ⟨t, ht, _⟩ := stateCut hk hu hne
    exact False.elim (hp ⟨t, ht⟩)

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Vertex -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

theorem four_taxa {α β : Type} [DecidableEq β] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {i : β} (hn : ¬ Compatible X C M)
    (hcol : Compatible X (C.erase i) M) : 4 ≤ X.card := by
  classical
  obtain ⟨a,b,hab,ha,hb⟩ := essential_states hn hcol
  obtain ⟨x,hx,y,hy,hxa,hya,hxy⟩ := nonsparse_pair ha
  obtain ⟨u,hu,v,hv,hub,hvb,huv⟩ := nonsparse_pair hb
  have hxu : x ≠ u := fun e => hab (hxa.symm.trans ((congrArg (M i) e).trans hub))
  have hxv : x ≠ v := fun e => hab (hxa.symm.trans ((congrArg (M i) e).trans hvb))
  have hyu : y ≠ u := fun e => hab (hya.symm.trans ((congrArg (M i) e).trans hub))
  have hyv : y ≠ v := fun e => hab (hya.symm.trans ((congrArg (M i) e).trans hvb))
  have hsub : ({x,y,u,v} : Finset α) ⊆ X := insert_subset hx (insert_subset hy (insert_subset hu (singleton_subset_iff.mpr hv)))
  simpa [hxy,hxu,hxv,hyu,hyv,huv] using card_le_card hsub

/-- Every taxon of a row- and column-minimal obstruction with at least five columns
appears as a singleton in some column. -/
theorem singleton_required {α β : Type} [DecidableEq β] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (hn : ¬ Compatible X C M)
    (hrow : ∀ Y : Finset α, Y ⊂ X → Compatible Y C M)
    (hcol : ∀ i ∈ C, Compatible X (C.erase i) M) (hk : 5 ≤ C.card)
    {x : α} (hx : x ∈ X) :
    ∃ i ∈ C, ∀ y ∈ X, M i y = M i x → y = x := by
  classical
  by_contra he
  push Not at he
  have hm (i) (hi : i ∈ C) : ∃ y ∈ X.erase x, M i y = M i x := by
    obtain ⟨y,hy,heq,hyx⟩ := he i hi
    exact ⟨y,mem_erase.mpr ⟨hyx,hy⟩,heq⟩
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < C.card by omega)
  have hs := four_taxa hn (hcol l hl)
  have hsx := card_erase_add_one hx
  have hc := avoid_connected hx hn hrow
  have hw (j) (hj : j ∈ C) : ∃ s : α → Bool,
      (∀ k ∈ C.erase j, ∀ u ∈ X.erase x, ∀ v ∈ X.erase x,
        M k u = M k v → M k u ≠ M k x → s u = s v) ∧
      ∃ u ∈ X.erase x, ∃ v ∈ X.erase x, M j u = M j v ∧ M j u ≠ M j x ∧ s u ≠ s v := by
    obtain ⟨s,hc',u,hu,v,hv,hne⟩ := fork_test hx (by omega) (hcol j hj)
      (fun k hk' => hm k (mem_of_mem_erase hk'))
    refine ⟨s,hc',?_⟩
    by_contra h
    apply hne
    refine hc s ?_ u hu v hv
    intro k hk' p hp q hq e ne
    by_cases hjk : k = j
    · subst k
      exact Classical.byContradiction fun he' => h ⟨p,hp,q,hq,e,ne,he'⟩
    · exact hc' k (mem_erase.mpr ⟨hjk,hk'⟩) p hp q hq e ne
  obtain ⟨y,hy,hleaf⟩ := avoid_leaf (by omega) hc
  have hxy := (mem_erase.mp hy).1.symm
  have hy' := (mem_erase.mp hy).2
  have hm' (i) (hi : i ∈ C) : ∃ z ∈ (X.erase y).erase x, M i z = M i x := by
    rw [erase_right_comm]
    by_contra hn'
    have heq (u) (hu : u ∈ X.erase x) (e : M i u = M i x) : u = y := by
      by_contra hu'
      exact hn' ⟨u,mem_erase.mpr ⟨hu',hu⟩,e⟩
    have hle := card_le_four_of_essential_colours hi
      (fun u hu v hv eu ev => (heq u hu eu).trans (heq v hv ev).symm)
      (fun j hj => hw j (mem_of_mem_erase hj))
    omega
  have hxy' := mem_erase.mpr ⟨hxy,hx⟩
  have hyc := card_erase_add_one hy'
  have hxyc := card_erase_add_one hxy'
  obtain ⟨s,hs',u,hu,v,hv,hne⟩ :=
    fork_test hxy' (by omega) (hrow _ (erase_ssubset hy')) hm'
  rw [erase_right_comm] at hs' hu hv
  exact hne (hleaf s hs' u hu v hv)

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Arity -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states
namespace Arity

/-- Four columns supply at most eight singleton positions. A ninth taxon
must be private to the remaining column. -/
theorem private_taxon {α β : Type} [DecidableEq β] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (hk : C.card = 5)
    (hn : ¬ Compatible X C M) (hc : ∀ D : Finset β, D ⊂ C → Compatible X D M)
    (hr : ∀ Y : Finset α, Y ⊂ X → Compatible Y C M) {i : β} (hi : i ∈ C)
    (hsize : 8 < X.card) :
    ∃ x ∈ X, (∀ y ∈ X, M i y = M i x → y = x) ∧
      ∀ k ∈ C.erase i, ∃ y ∈ X, M k y = M k x ∧ y ≠ x := by
  classical
  have he (k) (h : k ∈ C) := hc _ (erase_ssubset h)
  let S (k) := X.filter fun x => ∀ y ∈ X, M k y = M k x → y = x
  have hslots (k) (h : k ∈ C.erase i) : (S k).card ≤ 2 := by
    have hk' := (mem_erase.mp h).2
    obtain ⟨T,hT,hsub⟩ := singleton_slots hk' hn (he k hk')
    exact le_trans (card_le_card (show S k ⊆ T from fun y hy =>
      hsub y (mem_filter.mp hy).1 (mem_filter.mp hy).2)) hT
  have hle := card_biUnion_le_card_mul _ _ 2 hslots
  have := card_erase_add_one hi
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show ((C.erase i).biUnion S).card < X.card by omega)
  have hns : ∀ k ∈ C.erase i, ¬ (∀ y ∈ X, M k y = M k x → y = x) :=
    fun k hks hs => hx' (mem_biUnion.mpr ⟨k,hks,mem_filter.mpr ⟨hx,hs⟩⟩)
  obtain ⟨j,hj,hj'⟩ := singleton_required hn hr he hk.ge hx
  have hji : j = i := by
    by_contra hne
    exact hns j (mem_erase.mpr ⟨hne,hj⟩) hj'
  refine ⟨x,hx,hji ▸ hj',?_⟩
  push Not at hns
  exact hns

/-- Restricted to a side on which only x can be exceptional, the pivot
adds no constraint to a compatible family. -/
private theorem add_trivial {α β : Type} [DecidableEq β] {X : Finset α}
    {D : Finset β} {M : β → α → Fin 4} {i : β} {x : α}
    (hd : Compatible X (D.erase i) M)
    (h : ∀ y ∈ X, y ≠ x → ∀ z ∈ X, z ≠ x → M i y = M i z) :
    Compatible X D M := by
  by_contra hn
  obtain ⟨a,b,hab,ha,hb⟩ := essential_states hn hd
  have used {d} (hd' : ¬ SparseState X (M i) d) :
      ∃ y ∈ X, y ≠ x ∧ M i y = d := by
    obtain ⟨u,hu,v,hv,eu,ev,hne⟩ := nonsparse_pair hd'
    by_cases e : u = x
    · exact ⟨v,hv,fun f => hne (e.trans f.symm),ev⟩
    · exact ⟨u,hu,e,eu⟩
  obtain ⟨u,hu,eu,hu'⟩ := used ha
  obtain ⟨v,hv,ev,hv'⟩ := used hb
  exact hab (hu'.symm.trans ((h u hu eu v hv ev).trans hv'))

private theorem skip {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {D : Finset β} {M : β → α → Fin 4} {i : β} {x : α} {d : Fin 4}
    (hd : Compatible X D M) (hi : i ∉ D) : Compatible X D (mergeAt M i x d) := by
  obtain ⟨H,hn,hd⟩ := hd
  refine ⟨H,hn,?_⟩
  intro j hj
  rw [merge_other _ _ _ _ (show j ≠ i from fun e => hi (e ▸ hj))]
  exact hd _ hj

/-- A force comes from a state avoiding x that straddles the two prescribed sides. -/
def Force {α : Type} [DecidableEq α] (X : Finset α) (x : α) (p q : α → Fin 4) : Prop :=
  ∃ u ∈ X.erase x, ∃ v ∈ X.erase x, p u ≠ p v ∧ q u = q v ∧ q u ≠ q x

/-- With no force on a test, identify the two copies of x. -/
private theorem free {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {D : Finset β} {M : β → α → Fin 4} {i : β} {x : α} {a b : Fin 4}
    (hx : x ∈ X) (hcov : ∀ u ∈ X.erase x, M i u = a ∨ M i u = b)
    (hd : Compatible X D M) (hf : ∀ k ∈ D.erase i, ¬ Force X x (M i) (M k))
    (d : Fin 4) : Compatible X D (mergeAt M i x d) := by
  let s := stateCut (M i) a
  let N := mergeAt M i x d
  have hv (j : β) (u : α) (hu : u ≠ x) : N j u = M j u := by
    simp [N,mergeAt,hu]
  have sides (c : Bool) : Compatible (Gluing.side X x s c) D N := by
    have hsub : Gluing.side X x s c ⊆ X :=
      insert_subset hx ((filter_subset _ _).trans (erase_subset _ _))
    have hd' : Compatible (Gluing.side X x s c) (D.erase i) N :=
      skip (hd.restrict hsub (erase_subset _ _)) (notMem_erase _ _)
    apply add_trivial (x := x) hd'
    intro y hy ey z hz ez
    rw [hv i y ey, hv i z ez]
    obtain ⟨hy',sy⟩ := mem_filter.mp ((mem_insert.mp hy).resolve_left ey)
    obtain ⟨hz',sz⟩ := mem_filter.mp ((mem_insert.mp hz).resolve_left ez)
    have hs : s y = s z := sy.trans sz.symm
    rcases hcov y hy' with e | e <;> rcases hcov z hz' with f | f <;>
      simp [s,stateCut,e,f] at hs ⊢ <;> grind
  unfold Compatible at sides
  choose H hH using sides
  refine ⟨Gluing.union x s H, Gluing.union_noncross (fun c => (hH c).1), ?_⟩
  intro j hj p q hpq
  refine Gluing.union_separates (fun c => (hH c).2 j hj p q hpq) ?_
  intro u hu v hv' e ne
  have eu := (mem_erase.mp hu).1
  have ev := (mem_erase.mp hv').1
  have e' : M j u = M j v := (hv j u eu).symm.trans (e.trans (hv j v ev))
  have ep : M i u = M i v := by
    by_cases eji : j = i
    · exact eji ▸ e'
    · by_contra ep'
      apply hf j (mem_erase.mpr ⟨eji,hj⟩)
      refine ⟨u,hu,v,hv',ep',e',?_⟩
      simpa [merge_other _ _ _ _ eji] using ne
  simp [s,stateCut,ep]

/-- A force in k makes the new state at x equal to the state of any other
member of the x-class of k. -/
private theorem force_value {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {D : Finset β} {M : β → α → Fin 4} {i k : β}
    {x y : α} {a b d : Fin 4} (hx : x ∈ X) (hy : y ∈ X) (hyx : y ≠ x)
    (hab : a ≠ b) (hcov : ∀ u ∈ X.erase x, M i u = a ∨ M i u = b)
    (hd : d = a ∨ d = b) (hki : k ≠ i)
    (hxy : M k y = M k x) (hf : Force X x (M i) (M k))
    (hi : i ∈ D) (hk : k ∈ D) (h : Compatible X D (mergeAt M i x d)) :
    d = M i y := by
  let p := mergeAt M i x d i
  have val (w : α) (hw : w ≠ x) : p w = M i w := by simp [p,mergeAt,hw]
  have px : p x = d := by simp [p,mergeAt]
  have cov (w : α) (hw : w ∈ X) : p w = a ∨ p w = b := by
    by_cases e : w = x
    · rwa [e,px]
    · rw [val _ e]
      exact hcov w (mem_erase.mpr ⟨e,hw⟩)
  obtain ⟨u,hu,v,hv,hne,he,hux⟩ := hf
  obtain ⟨eu,hu⟩ := mem_erase.mp hu
  obtain ⟨ev,hv⟩ := mem_erase.mp hv
  obtain ⟨H,hn,hsep⟩ := h
  obtain ⟨s,hs,hs'⟩ := hsep i hi _ _ hab
  obtain ⟨r,hr,hr'⟩ := hsep k hk _ _ hux
  rw [merge_other _ _ _ _ hki] at hr'
  have inj (w : α) (hw : w ∈ X) (z : α) (hz : z ∈ X) (h : s w = s z) :
      p w = p z := by
    rcases cov w hw with ew | ew <;> rcases cov z hz with ez | ez
    · exact ew.trans ez.symm
    · rw [(hs' w hw).1 ew,(hs' z hz).2 ez] at h
      contradiction
    · rw [(hs' w hw).2 ew,(hs' z hz).1 ez] at h
      contradiction
    · exact ew.trans ez.symm
  have sn : s u ≠ s v := fun e => hne
    ((val u eu).symm.trans ((inj u hu v hv e).trans (val v ev)))
  have ru : u ∈ shore X r true := mem_filter.mpr ⟨hu,(hr' u hu).1 rfl⟩
  have rv : v ∈ shore X r true := mem_filter.mpr ⟨hv,(hr' v hv).1 he.symm⟩
  have rx : x ∈ shore X r false := mem_filter.mpr ⟨hx,(hr' x hx).2 rfl⟩
  have ry : y ∈ shore X r false := mem_filter.mpr ⟨hy,(hr' y hy).2 hxy⟩
  have e : s x = s y := by
    cases su : s u <;> cases sv : s v
    · exact (sn (su.trans sv.symm)).elim
    · exact (hn r hr s hs).opposite_eq rv ru sv su rx ry
    · exact (hn r hr s hs).opposite_eq ru rv su sv rx ry
    · exact (sn (su.trans sv.symm)).elim
  exact px.symm.trans ((inj _ hx _ hy e).trans (val _ hyx))

/-- If a prescribed completion fails on any proper test, one column of
that test already forbids it when paired with the pivot. -/
private theorem forbidden {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} {i : β}
    {x : α} {a b d : Fin 4} (hx : x ∈ X)
    (hns : ∀ k ∈ C.erase i, ∃ y ∈ X, M k y = M k x ∧ y ≠ x)
    (hab : a ≠ b) (hcov : ∀ u ∈ X.erase x, M i u = a ∨ M i u = b)
    (hsp : ∀ e, e ≠ a → e ≠ b → SparseState X (M i) e)
    (hc : ∀ D : Finset β, D ⊂ C → Compatible X D M)
    (hd : d = a ∨ d = b)
    (hfail : ¬ (∀ D : Finset β, D ⊂ C → Compatible X D (mergeAt M i x d))) :
    ∃ k ∈ C, ∀ E : Finset β, i ∈ E → k ∈ E → ¬ Compatible X E (mergeAt M i x d) := by
  push Not at hfail
  obtain ⟨D,hD,hbad⟩ := hfail
  have h := hc D hD
  have hi : i ∈ D := by
    by_contra hni
    exact hbad (skip h hni)
  obtain ⟨k,hk,hf⟩ : ∃ k ∈ D.erase i, Force X x (M i) (M k) := by
    by_contra! none
    exact hbad (free hx hcov h none d)
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  obtain ⟨y,hy,hxy,hyx⟩ := hns k (mem_erase.mpr ⟨hki,hD.1 hk⟩)
  obtain ⟨e,he,hgood⟩ : ∃ e, (e = a ∨ e = b) ∧ Compatible X D (mergeAt M i x e) := by
    rcases Two.merge_choice hi hab hsp x h with h' | h'
    · exact ⟨a,Or.inl rfl,h'⟩
    · exact ⟨b,Or.inr rfl,h'⟩
  have heq := force_value hx hy hyx hab hcov he hki hxy hf hi hk hgood
  refine ⟨k,hD.1 hk,?_⟩
  intro E hi' hk' hd'
  have hdq := force_value hx hy hyx hab hcov hd hki hxy hf hi' hk' hd'
  exact hbad ((heq.trans hdq.symm) ▸ hgood)

/-- A private singleton in a three-state partial split can be absorbed
on the same side in all proper tests. -/
theorem private_completion {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} {i : β}
    {x : α} {a b : Fin 4} (hx : x ∈ X)
    (hns : ∀ k ∈ C.erase i, ∃ y ∈ X, M k y = M k x ∧ y ≠ x)
    (hab : a ≠ b) (hcov : ∀ u ∈ X.erase x, M i u = a ∨ M i u = b)
    (hc : ∀ D : Finset β, D ⊂ C → Compatible X D M)
    (hi : i ∈ C) (hsize : 4 ≤ C.card) :
    ∃ d, (d = a ∨ d = b) ∧ ∀ D : Finset β, D ⊂ C → Compatible X D (mergeAt M i x d) := by
  have hsp : ∀ e, e ≠ a → e ≠ b → SparseState X (M i) e := by
    intro e ha hb
    have only (u : α) (hu : u ∈ X) (he : M i u = e) : u = x := by
      by_contra hne
      rcases hcov u (mem_erase.mpr ⟨hne,hu⟩) with h | h
      · exact ha (he.symm.trans h)
      · exact hb (he.symm.trans h)
    exact fun u hu v hv eu ev => (only u hu eu).trans (only v hv ev).symm
  by_cases ha : ∀ D : Finset β, D ⊂ C → Compatible X D (mergeAt M i x a)
  · exact ⟨a,Or.inl rfl,ha⟩
  by_cases hb : ∀ D : Finset β, D ⊂ C → Compatible X D (mergeAt M i x b)
  · exact ⟨b,Or.inr rfl,hb⟩
  obtain ⟨k,hk,hka⟩ := forbidden hx hns hab hcov hsp hc (Or.inl rfl) ha
  obtain ⟨l,hl,hlb⟩ := forbidden hx hns hab hcov hsp hc (Or.inr rfl) hb
  let E : Finset β := {i,k,l}
  have hE : E ⊂ C := by
    refine ⟨insert_subset hi (insert_subset hk (singleton_subset_iff.mpr hl)),?_⟩
    intro hsub
    have hh := card_le_card hsub
    have h1 := card_insert_le i ({k,l} : Finset β)
    have h2 := card_insert_le k ({l} : Finset β)
    rw [card_singleton] at h2
    unfold E at hh
    omega
  have hiE : i ∈ E := by simp [E]
  rcases Two.merge_choice hiE hab hsp x (hc E hE) with h' | h'
  · exact (hka E hiE (by simp [E]) h').elim
  · exact (hlb E hiE (by simp [E]) h').elim

private theorem decrease {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} {i : β}
    (hk : C.card = 5) (hi : i ∈ C) (hn : ¬ Compatible X C M)
    (hc : ∀ D : Finset β, D ⊂ C → Compatible X D M)
    (hr : ∀ Y : Finset α, Y ⊂ X → Compatible Y C M)
    (hsmall : (X.image (M i)).card < 4) (hsize : 8 < X.card) :
    ∃ N : β → α → Fin 4, ¬ Compatible X C N ∧
      (∀ D : Finset β, D ⊂ C → Compatible X D N) ∧
      (X.image (N i)).card < (X.image (M i)).card := by
  obtain ⟨x,hx,hs,hns⟩ := private_taxon hk hn hc hr hi hsize
  obtain ⟨a,b,hab,ha,hb⟩ := essential_states hn (hc _ (erase_ssubset hi))
  have observed {d} (hd : ¬ SparseState X (M i) d) :
      d ∈ X.image (M i) ∧ d ≠ M i x := by
    obtain ⟨u,hu,v,hv,eu,ev,hne⟩ := nonsparse_pair hd
    exact ⟨mem_image.mpr ⟨u,hu,eu⟩, fun ed =>
      hne ((hs u hu (eu.trans ed)).trans (hs v hv (ev.trans ed)).symm)⟩
  obtain ⟨hma,hax⟩ := observed ha
  obtain ⟨hmb,hbx⟩ := observed hb
  have hmx := mem_image_of_mem (M i) hx
  have hcov (u) (hu : u ∈ X.erase x) : M i u = a ∨ M i u = b := by
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    by_contra! none
    have hux : M i u ≠ M i x := fun he => hne (hs u hu he)
    have hsub : ({M i u,a,b,M i x} : Finset (Fin 4)) ⊆ X.image (M i) :=
      insert_subset (mem_image_of_mem _ hu) (insert_subset hma
        (insert_subset hmb (singleton_subset_iff.mpr hmx)))
    have hle := card_le_card hsub
    simp [none.1,none.2,hux,hab,hax,hbx] at hle
    omega
  obtain ⟨d,hd,ht⟩ := private_completion hx hns hab hcov hc hi (by omega)
  have good : d ∈ X.image (M i) ∧ d ≠ M i x := by
    rcases hd with rfl | rfl
    · exact ⟨hma,hax⟩
    · exact ⟨hmb,hbx⟩
  refine ⟨mergeAt M i x d,fun h => hn (restore_singleton hs h),ht,?_⟩
  rw [merge_image hs good.1 good.2]
  exact card_lt_card (erase_ssubset hmx)

end Arity

/-- To prove full arity for all minimal five-column obstructions, it suffices
to prove it for at most eight taxa. The same deficient column is retained. -/
theorem full_arity_reduction {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (hk : C.card = 5) (hn : ¬ Compatible X C M)
    (hc : ∀ D : Finset β, D ⊂ C → Compatible X D M) {i : β} (hi : i ∈ C)
    (hmiss : (X.image (M i)).card ≠ 4) :
    ∃ Y ⊆ X, ∃ N : β → α → Fin 4, Y.card ≤ 8 ∧ ¬ Compatible Y C N ∧
      (∀ D : Finset β, D ⊂ C → Compatible Y D N) ∧ (Y.image (N i)).card ≠ 4 := by
  classical
  let bad (Y : Finset α) (N : β → α → Fin 4) := ¬ Compatible Y C N ∧
    (∀ D : Finset β, D ⊂ C → Compatible Y D N) ∧ (Y.image (N i)).card < 4
  have hsmall : (X.image (M i)).card < 4 := by
    have hu := (X.image (M i)).card_le_univ
    rw [Fintype.card_fin] at hu
    omega
  let rows := X.powerset.filter fun Y => ∃ N, bad Y N
  have hrows : rows.Nonempty :=
    ⟨X,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),M,hn,hc,hsmall⟩⟩
  obtain ⟨Y,hY,hmin⟩ := exists_min_image rows Finset.card hrows
  obtain ⟨hYX,M₀,h₀⟩ := mem_filter.mp hY
  have hsub := mem_powerset.mp hYX
  have weights : ∃ n : ℕ, ∃ N, bad Y N ∧ (Y.image (N i)).card = n := ⟨_,M₀,h₀,rfl⟩
  obtain ⟨N,⟨hbad,ht,hs⟩,he⟩ := Nat.find_spec weights
  refine ⟨Y,hsub,N,?_,hbad,ht,hs.ne⟩
  have hr (Z : Finset α) (hZ : Z ⊂ Y) : Compatible Z C N := by
    by_contra hb
    apply Nat.not_le.mpr (card_lt_card hZ) (hmin Z ?_)
    refine mem_filter.mpr ⟨mem_powerset.mpr (hZ.1.trans hsub),N,hb,?_,?_⟩
    · exact fun D hD => (ht D hD).restrict hZ.1 (Subset.refl _)
    · exact lt_of_le_of_lt (card_le_card (image_subset_image hZ.1)) hs
  by_contra! hsize
  obtain ⟨P,hp,hp',hl⟩ := Arity.decrease hk hi hbad ht hr hs hsize
  have hsmall' := hl.trans hs
  rw [he] at hl
  exact Nat.find_min weights hl ⟨P,⟨hp,hp',hsmall'⟩,rfl⟩

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Pivot -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

noncomputable def Singles {α : Type} (X : Finset α) (c : α → Fin 4) : Finset α := by
  classical
  exact X.filter fun x => SparseState X c (c x)

structure Pivot {α β : Type} (X : Finset α) (C : Finset β) (M : β → α → Fin 4)
    (i : β) (x y : α) (a b : Fin 4) : Prop where
  hi : i ∈ C
  hx : x ∈ X
  hy : y ∈ X
  ne : x ≠ y
  ab : a ≠ b
  na : ¬ SparseState X (M i) a
  nb : ¬ SparseState X (M i) b
  sx : SparseState X (M i) (M i x)
  sy : SparseState X (M i) (M i y)
  parts : ∀ u ∈ X, u = x ∨ u = y ∨ M i u = a ∨ M i u = b
  px : ∀ j ∈ C, j ≠ i → ¬ SparseState X (M j) (M j x)
  py : ∀ j ∈ C, j ≠ i → ¬ SparseState X (M j) (M j y)

def Fat {α : Type} (X : Finset α) (c : α → Fin 4) (d : Fin 4) : Prop :=
  (X.filter fun z => c z ≠ d).card ≤ 5

def Safe {α β : Type} (X : Finset α) (C : Finset β) (M : β → α → Fin 4) (i : β) (x y : α) : Prop :=
  (∀ j ∈ C, 1 ≤ (Singles X (M j)).card) ∧
  (∀ j ∈ C, ∀ g ∈ C, j ≠ g → 2 ≤ (Singles X (M j)).card ∨ 2 ≤ (Singles X (M g)).card) ∧
  ∀ j ∈ C, j ≠ i → (Singles X (M j)).card ≤ 1 → ∀ d, Fat X (M j) d → M j x = d ∧ M j y = d

def Full {α β : Type} (X : Finset α) (_C : Finset β) : Prop :=
  ∀ (D : Finset β) (N : β → α → Fin 4), D.card = 5 → ¬ Compatible X D N →
    (∀ E : Finset β, E ⊂ D → Compatible X E N) → ∀ k ∈ D, (X.image (N k)).card = 4

theorem mem_singles {α : Type} {X : Finset α} {c : α → Fin 4} {x : α} :
    x ∈ Singles X c ↔ x ∈ X ∧ SparseState X c (c x) := by
  classical
  exact mem_filter

theorem singles_le {α β : Type} [DecidableEq β] {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (h : First X C M) {i : β} (hi : i ∈ C) :
    (Singles X (M i)).card ≤ 2 := by
  obtain ⟨S,hS,hsub⟩ := singleton_slots hi h.bad (h.erase hi)
  refine (card_le_card ?_).trans hS
  intro x hx
  obtain ⟨hm,hs⟩ := mem_singles.mp hx
  exact hsub x hm fun y hy e => hs y hy x hm e rfl

theorem Pivot.swap {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4} (p : Pivot X C M i x y a b) :
    Pivot X C M i y x a b :=
  ⟨p.hi,p.hy,p.hx,p.ne.symm,p.ab,p.na,p.nb,p.sy,p.sx,fun u hu => by
    rcases p.parts u hu with e | e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
    · exact Or.inr (Or.inr e),p.py,p.px⟩

theorem Pivot.flip {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4} (p : Pivot X C M i x y a b) :
    Pivot X C M i x y b a :=
  ⟨p.hi,p.hx,p.hy,p.ne,p.ab.symm,p.nb,p.na,p.sx,p.sy,fun u hu => by
    rcases p.parts u hu with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e.symm),p.px,p.py⟩

def Reaches {α : Type} (X : Finset α) (c d : α → Fin 4) (u a : Fin 4) : Prop :=
  ∃ z ∈ X, d z = u ∧ c z = a

structure Directed {α : Type} (X : Finset α) (c d : α → Fin 4) (x y : α) (a b : Fin 4) : Prop where
  ne : d x ≠ d y
  rx : Reaches X c d (d x) a
  ry : Reaches X c d (d y) b
  onlyX : ∀ z ∈ X, z ≠ x → z ≠ y → d z = d x → c z = a
  onlyY : ∀ z ∈ X, z ≠ x → z ≠ y → d z = d y → c z = b

structure Along {α : Type} (X : Finset α) (c d : α → Fin 4) (x y : α) (a b u : Fin 4) : Prop where
  eq : d x = d y
  ne : u ≠ d x
  ra : Reaches X c d u a
  rb : Reaches X c d u b
  only : ∀ z ∈ X, z ≠ x → z ≠ y → d z ≠ d x

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Eight -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

/-- A fixed finite test for full arity. By symmetry only column zero
has to be checked. Repeated rows are allowed. -/
def EightTest : Prop :=
  ∀ N : Fin 5 → Fin 8 → Fin 4, LocalTest univ univ N 4 →
    ¬ Compatible univ univ N → (univ.image (N 0)).card = 4

/-- Reindex a deficient column as zero and fill any unused rows with
copies of a single taxon. Compatibility pulls back along both maps. -/
theorem eight_full {α β : Type} (he : EightTest) (X : Finset α) (C : Finset β) :
    Full X C := by
  classical
  intro D M hk hn hc i hi
  by_contra hmiss
  obtain ⟨Y,_,P,hsize,hbad,hproper,hdef⟩ :=
    full_arity_reduction hk hn hc hi hmiss
  have hcard := four_taxa hbad (hproper _ (erase_ssubset hi))
  obtain ⟨y⟩ := (show Nonempty Y from by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Y.card by omega)
    exact ⟨⟨x,hx⟩⟩)
  let r (z : Y) : Fin 8 := Fin.castLE hsize (Y.equivFin z)
  let f (w : Fin 8) : Y := if h : w.val < Y.card then Y.equivFin.symm ⟨w.val,h⟩ else y
  have retraction (z : Y) : f (r z) = z := by
    simp [f,r,(Y.equivFin z).isLt]
  let e := equivFinOfCardEq hk
  let g : D ≃ Fin 5 := e.trans (Equiv.swap (e ⟨i,hi⟩) 0)
  have zero : g.symm 0 = (⟨i,hi⟩ : D) := by
    apply g.injective
    simp [g]
  let N : Fin 5 → Fin 8 → Fin 4 := fun j w => P (g.symm j) (f w)
  have test : LocalTest univ univ N 4 := by
    intro U _ hu
    let E := U.image fun j => (g.symm j).val
    have hE : E ⊂ D := by
      constructor
      · intro j hj
        obtain ⟨l,_,rfl⟩ := mem_image.mp hj
        exact (g.symm l).property
      · intro hsub
        have hle : D.card ≤ U.card := (card_le_card hsub).trans card_image_le
        omega
    apply (hproper E hE).pullback (fun z => f z)
      (fun l => ⟨(g.symm l).val,
        mem_image_of_mem (fun k => (g.symm k).val) l.property⟩)
    intro l z
    rfl
  have fail : ¬ Compatible univ univ N := by
    intro h
    apply hbad
    apply h.pullback (fun z => ⟨r z,mem_univ _⟩) (fun j => ⟨g j,mem_univ _⟩)
    intro j z
    simp [N,retraction]
  have hsub : univ.image (N 0) ⊆ Y.image (P i) := by
    intro d hd
    obtain ⟨w,_,rfl⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨f w,(f w).property,by simp [N,zero]⟩
  have hle := card_le_card hsub
  rw [he N test fail] at hle
  have hu := (Y.image (P i)).card_le_univ
  rw [Fintype.card_fin] at hu
  exact hdef (Nat.le_antisymm hu hle)

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Twelve -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

open Finset

/-- The single table size used for the bounded five-locality test. -/
def TwelveTest : Prop :=
  ∀ M : Fin 9 → Fin 12 → Fin 4, LocalTest univ univ M 5 → Compatible univ univ M

/-- Index a nonempty finite set by n positions, repeating a chosen element
    after its original positions have been exhausted. -/
theorem repeat_indices {α : Type} {A : Finset α} {n : ℕ} (hne : A.Nonempty)
    (ha : A.card ≤ n) : ∃ r : Fin n → A, ∃ e : A → Fin n, ∀ a, r (e a) = a := by
  obtain ⟨z, hz⟩ := hne
  let f := A.equivFin
  refine ⟨fun i => if h : i.val < A.card then f.symm ⟨i.val, h⟩ else ⟨z, hz⟩,
    fun a => ⟨(f a).val, lt_of_lt_of_le (f a).isLt ha⟩, ?_⟩
  intro a
  simp [(f a).isLt]

/-- A test in the fixed dimensions covers every smaller table. A set of
    five padded columns refers to at most five original columns. Restrict
    a display of the padded table to the positions of the original labels. -/
theorem TwelveTest.small {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (test : TwelveTest) (ht : LocalTest X C M 5)
    (hX : X.card ≤ 12) (hC : C.card ≤ 9) : Compatible X C M := by
  classical
  by_cases hx : X.Nonempty
  case neg =>
    exact ⟨Set.univ, fun _ _ _ _ x h => (hx ⟨x, h⟩).elim,
      fun _ _ _ _ _ => ⟨fun _ => false, trivial, fun x h => (hx ⟨x, h⟩).elim⟩⟩
  by_cases hc : C.Nonempty
  case neg =>
    exact ht _ (Subset.refl _) (by simp [not_nonempty_iff_eq_empty.mp hc])
  obtain ⟨r, e, hr⟩ := repeat_indices hx hX
  obtain ⟨s, f, hs⟩ := repeat_indices hc hC
  let N (j : Fin 9) (z : Fin 12) := M (s j) (r z)
  have padded : LocalTest univ univ N 5 := by
    intro J _ hJ
    let D := J.image fun j => (s j).val
    have hD : D ⊆ C := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact (s j).property
    exact (ht D hD (card_image_le.trans hJ)).pullback (fun z => r z)
      (fun j => ⟨(s j).val, mem_image_of_mem (fun k => (s k).val) j.property⟩)
      (fun _ _ => rfl)
  exact (test N padded).pullback (fun x => ⟨e x, mem_univ _⟩)
    (fun i => ⟨f i, mem_univ _⟩) (by intro i x; simp [N, hs, hr])

theorem twelve_small {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (test : TwelveTest) (h : First X C M)
    (hX : X.card ≤ 12) (hC : C.card ≤ 9) : Compatible X C M :=
  test.small h.test hX hC

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## CoverTests -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states
namespace Cover

open Finset Bridge

theorem Obstruction.proper {α β : Type} [DecidableEq β] {X : Finset α}
    {C : Finset β} {M : β → α → Fin 4} (h : Obstruction X C M)
    (D : Finset β) (hd : D ⊂ C) : Compatible X D M := by
  obtain ⟨i, hi, hiD⟩ := exists_mem_notMem_of_card_lt_card (card_lt_card hd)
  exact (h.2 i hi).restrict (Subset.refl _)
    (fun j hj => mem_erase.mpr ⟨fun e => hiD (e ▸ hj), hd.1 hj⟩)

/-- Index a minimal obstruction by its actual character functions. A duplicate
    would have made either copy redundant. -/
theorem Obstruction.columns {α β : Type} [DecidableEq β] [DecidableEq (α → Fin 4)]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} (h : Obstruction X C M) :
    Obstruction X (C.image M) id ∧ (C.image M).card = C.card := by
  have image_iff (D : Finset β) : Compatible X (D.image M) id ↔ Compatible X D M := by
    constructor
    · rintro ⟨H, hH, hd⟩
      exact ⟨H, hH, fun j hj => hd _ (mem_image_of_mem M hj)⟩
    · rintro ⟨H, hH, hd⟩
      refine ⟨H, hH, ?_⟩
      intro c hc
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hc
      exact hd j hj
  have bad := mt (image_iff C).mp h.1
  have good (j : β) (hj : j ∈ C) := (image_iff _).mpr (h.2 j hj)
  refine ⟨⟨bad, ?_⟩, card_image_of_injOn ?_⟩
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hc
    apply (good j hj).restrict (Subset.refl _)
    intro q hq
    obtain ⟨hne, hm⟩ := mem_erase.mp hq
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
    exact mem_image_of_mem _ (mem_erase.mpr ⟨fun e => hne (congrArg M e), hk⟩)
  · intro j hj k hk he
    by_contra ne
    apply bad
    apply (good k hk).restrict (Subset.refl _)
    intro c hc
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hc
    by_cases e : l = k
    · exact mem_image.mpr ⟨j, mem_erase.mpr ⟨ne, hj⟩, he.trans (congrArg M e.symm)⟩
    exact mem_image_of_mem _ (mem_erase.mpr ⟨e, hl⟩)

def Useful {n : ℕ} (c : Fin n → Fin 4) : Prop :=
  ∃ a b, a ≠ b ∧ ¬ SparseState univ c a ∧ ¬ SparseState univ c b

/-- The eligible pool consists of all useful reference characters whose
    rank is at least the pivot's. A constant rank disables this restriction. -/
noncomputable def eligible {n : ℕ} (rank : (Fin n → Fin 4) → ℕ)
    (p : Fin n → Fin 4) (H : Set (Fin n → Bool)) : Finset (Fin n → Fin 4) := by
  classical
  exact univ.filter fun c => Displays univ H c ∧ Useful c ∧ rank p ≤ rank c

theorem mem_eligible {n : ℕ} {rank : (Fin n → Fin 4) → ℕ}
    {p c : Fin n → Fin 4} {H : Set (Fin n → Bool)} :
    c ∈ eligible rank p H ↔ Displays univ H c ∧ Useful c ∧ rank p ≤ rank c := by
  classical
  simp [eligible]

def SearchCover {n : ℕ} (rank : (Fin n → Fin 4) → ℕ)
    (p : Fin n → Fin 4) (A : Finset (Fin n → Fin 4)) : Prop :=
  Useful p ∧ ∃ H, Resolved univ H ∧ ¬ Displays univ H p ∧ A ⊆ eligible rank p H ∧
    MinimalCover (MinimalRows (Rows univ (eligible rank p H) id p (Resolved univ))) A

theorem eligible_compatible {n : ℕ} {rank : (Fin n → Fin 4) → ℕ}
    {p : Fin n → Fin 4} {H : Set (Fin n → Bool)} (hr : Resolved univ H) :
    Compatible univ (eligible rank p H) id :=
  ⟨H, hr.1, fun _ hc => (mem_eligible.mp hc).1⟩

/-- Any minimum-rank pivot works, including every tie for the minimum. -/
theorem Obstruction.choose_pivot {n : ℕ} {rank : (Fin n → Fin 4) → ℕ}
    {D : Finset (Fin n → Fin 4)} {p : Fin n → Fin 4} (h : Obstruction univ D id)
    (hp : p ∈ D) (hmin : ∀ c ∈ D, rank p ≤ rank c) : SearchCover rank p (D.erase p) := by
  have useful (c : Fin n → Fin 4) (hc : c ∈ D) : Useful c :=
    essential_states h.1 (h.2 c hc)
  obtain ⟨H, hr, hd⟩ := compatible_iff_resolved_displays.mp (h.2 p hp)
  have reject : ¬ Displays univ H p := by
    intro hdp
    apply h.1
    refine ⟨H, hr.1, ?_⟩
    intro c hc
    by_cases e : c = p
    · subst c
      exact hdp
    · exact hd c (mem_erase.mpr ⟨e, hc⟩)
  have sub : D.erase p ⊆ eligible rank p H := fun c hc => mem_eligible.mpr
    ⟨hd c hc, useful c (mem_of_mem_erase hc), hmin c (mem_of_mem_erase hc)⟩
  have out : p ∉ eligible rank p H := fun hm => reject (mem_eligible.mp hm).1
  refine ⟨useful p hp, H, hr, reject, sub, ?_⟩
  exact (reference (eligible_compatible hr) sub out).mp (by rwa [insert_erase hp])

theorem SearchCover.restore {n : ℕ} {rank : (Fin n → Fin 4) → ℕ}
    {p : Fin n → Fin 4} {A : Finset (Fin n → Fin 4)} (h : SearchCover rank p A) :
    Obstruction univ (insert p A) id ∧ (insert p A).card = A.card + 1 := by
  obtain ⟨_, H, hr, reject, sub, hit⟩ := h
  have out : p ∉ eligible rank p H := fun hm => reject (mem_eligible.mp hm).1
  exact ⟨(reference (eligible_compatible hr) sub out).mpr hit,
    card_insert_of_notMem (fun hp => out (sub hp))⟩

/-- The arity test fails exactly for a four-column cover with a pivot using
    at most three observed states. -/
theorem eight_iff : ¬ EightTest ↔
    ∃ (p : Fin 8 → Fin 4) (A : Finset (Fin 8 → Fin 4)),
      (univ.image p).card ≤ 3 ∧ A.card = 4 ∧ SearchCover (fun _ => 0) p A := by
  classical
  constructor
  · intro fail
    unfold EightTest at fail
    push Not at fail
    obtain ⟨M, ht, hn, hmiss⟩ := fail
    have h : Obstruction univ univ M := ⟨hn, fun j _ =>
      ht _ (erase_subset j _) (by simp)⟩
    obtain ⟨hd, hcard⟩ := h.columns
    have hp : M 0 ∈ univ.image M := mem_image_of_mem _ (mem_univ _)
    refine ⟨M 0, (univ.image M).erase (M 0), ?_, ?_,
      hd.choose_pivot hp (fun _ _ => le_rfl)⟩
    · have hu := (univ.image (M 0)).card_le_univ
      rw [Fintype.card_fin] at hu
      omega
    · simp [card_erase_of_mem hp, hcard]
  · rintro ⟨p, A, hsize, hcard, h⟩ he
    obtain ⟨ho, hc⟩ := h.restore
    have hfull := eight_full he univ (insert p A) (insert p A) id
      (by omega) ho.1 ho.proper p (mem_insert_self _ _)
    change (univ.image p).card = 4 at hfull
    omega

/-- The twelve-taxon test fails exactly for a minimal cover of size five
    through eight. The ranking is arbitrary, so the number of displays is
    one permissible choice. -/
theorem twelve_iff (rank : (Fin 12 → Fin 4) → ℕ) : ¬ TwelveTest ↔
    ∃ (p : Fin 12 → Fin 4) (A : Finset (Fin 12 → Fin 4)),
      5 ≤ A.card ∧ A.card ≤ 8 ∧ SearchCover rank p A := by
  classical
  constructor
  · intro fail
    unfold TwelveTest at fail
    push Not at fail
    obtain ⟨M, ht, hn⟩ := fail
    let S := (univ : Finset (Fin 9)).powerset.filter fun D => ¬ Compatible univ D M
    have hs : S.Nonempty :=
      ⟨univ, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hn⟩⟩
    obtain ⟨D, hd, hm⟩ := exists_min_image S Finset.card hs
    obtain ⟨_, bad⟩ := mem_filter.mp hd
    have lower : 5 < D.card := lt_of_not_ge (fun he => bad (ht D (subset_univ _) he))
    have upper : D.card ≤ 9 := by simpa using D.card_le_univ
    have h : Obstruction univ D M := by
      refine ⟨bad, ?_⟩
      intro j hj
      by_contra hjbad
      exact Nat.not_le.mpr (card_lt_card (erase_ssubset hj)) (hm _
        (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hjbad⟩))
    obtain ⟨ho, hc⟩ := h.columns
    obtain ⟨p, hp, hmin⟩ := exists_min_image (D.image M) rank (card_pos.mp (by omega))
    have := card_erase_add_one hp
    exact ⟨p, (D.image M).erase p, by omega, by omega, ho.choose_pivot hp hmin⟩
  · rintro ⟨p, A, hlo, hhi, h⟩ test
    obtain ⟨ho, hc⟩ := h.restore
    apply ho.1
    apply test.small _ (by simp) (by omega)
    intro D hD hsize
    exact ho.proper D ⟨hD, fun sub => by have := card_le_card sub; omega⟩

end Cover
end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Replay -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states.Binary

open Finset

/-- Check both coverage and the private witness of each selected column. -/
def checkMasks {β : Type} [DecidableEq β] (S : Finset (Finset β)) (A : Finset β) : Bool :=
  decide ((∀ r ∈ S, (A ∩ r).Nonempty) ∧ ∀ j ∈ A, ∃ r ∈ S, A ∩ r = {j})

theorem checkMasks_spec {β : Type} [DecidableEq β] {R : Finset β → Prop}
    {S : Finset (Finset β)} (h : ∀ r, r ∈ S ↔ R r) (A : Finset β) :
    checkMasks S A = true ↔ Cover.MinimalCover R A := by
  simp only [checkMasks, decide_eq_true_eq, h, Cover.MinimalCover, Cover.Hits]

/-- Executable exhaustive reference for a given pool. Enumerating its
powerset is appropriate only for small pools. -/
def covers {α β : Type} [DecidableEq α] [DecidableEq β] (X : Finset α)
    (B : Finset β) (M : β → α → Fin 4) (i : β) (o : α) : Finset (Finset β) :=
  let S := compute X B M i (X.erase o)
  B.powerset.filter fun A => checkMasks S A

theorem covers_spec {α β : Type} [DecidableEq α] [DecidableEq β] {X : Finset α}
    {o : α} (ho : o ∈ X) (B : Finset β) (M : β → α → Fin 4) (i : β) (A : Finset β) :
    A ∈ covers X B M i o ↔ A ⊆ B ∧
      Cover.MinimalCover (Cover.MinimalRows (Cover.Rows X B M i (Resolved X))) A := by
  simp only [covers, mem_filter, mem_powerset, checkMasks_spec (compute_spec ho B M i)]

theorem obstruction_iff_mem {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    {X : Finset α} {o : α} {B A : Finset β} {M : β → α → Fin 4} {i : β}
    (ho : o ∈ X) (pool : Compatible X B M) (sub : A ⊆ B) (hi : i ∉ B) :
    Cover.Obstruction X (insert i A) M ↔ A ∈ covers X B M i o := by
  exact (Cover.reference pool sub hi).trans
    ((and_iff_right sub).symm.trans (covers_spec ho B M i A).symm)

theorem search_iff {n : ℕ} (o : Fin n) (rank : (Fin n → Fin 4) → ℕ)
    (p : Fin n → Fin 4) (A : Finset (Fin n → Fin 4)) :
    Cover.SearchCover rank p A ↔ Cover.Useful p ∧ ∃ H, Resolved univ H ∧
      ¬ Bridge.Displays univ H p ∧ A ∈ covers univ (Cover.eligible rank p H) id p o := by
  classical
  simp only [Cover.SearchCover, covers_spec (mem_univ o)]

end Bio.perfect_phylogeny_local_obstructions_four_states.Binary

/-! ## Prune -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states
namespace Cover

open Finset

/-- The still-unhit rows of the finite pool B at selected columns S. -/
noncomputable def unhit {β : Type} [DecidableEq β] (B : Finset β)
    (R : Finset β → Prop) (S : Finset β) : Finset (Finset β) := by
  classical
  exact B.powerset.filter fun r => R r ∧ S ∩ r = ∅

/-- A candidate destroys all current private rows of some selected column. -/
def Destructive {β : Type} [DecidableEq β] (R : Finset β → Prop)
    (S : Finset β) (j : β) : Prop :=
  ∃ s ∈ S, ∀ r, R r → S ∩ r = {s} → j ∈ r

/-- The final private witness of each selected column is already private,
and no future choice in the same solution can hit it. -/
theorem MinimalCover.keep {β : Type} [DecidableEq β] {R : Finset β → Prop}
    {C S : Finset β} (h : MinimalCover R C) (sub : S ⊆ C) (s : β) (hs : s ∈ S) :
    ∃ r, R r ∧ S ∩ r = {s} ∧ Disjoint (C \ S) r := by
  obtain ⟨r,hr,e⟩ := h.2 s (sub hs)
  have own (z : β) (hc : z ∈ C) (hz : z ∈ r) : z = s :=
    mem_singleton.mp (e ▸ mem_inter.mpr ⟨hc,hz⟩)
  refine ⟨r,hr,?_,disjoint_left.mpr ?_⟩
  · ext z
    simp only [mem_inter,mem_singleton]
    constructor
    · exact fun hz => own z (sub hz.1) hz.2
    · rintro rfl
      exact ⟨hs,(mem_inter.mp (e.symm ▸ mem_singleton_self _ : z ∈ C ∩ r)).2⟩
  · intro z hz zr
    obtain ⟨zc,zs⟩ := mem_sdiff.mp hz
    exact zs ((own z zc zr).symm ▸ hs)

/-- Distinct not-yet-selected columns have distinct unhit private witnesses. -/
theorem MinimalCover.unhit_card {β : Type} [DecidableEq β] {R : Finset β → Prop}
    {B C S : Finset β} (h : MinimalCover R C) (sub : S ⊆ C)
    (pool : ∀ r, R r → r ⊆ B) : C.card - S.card ≤ (unhit B R S).card := by
  classical
  choose! w hw ew using h.2
  rw [← card_sdiff_of_subset sub]
  apply card_le_card_of_injOn w
  · intro j hj
    obtain ⟨jc,js⟩ := mem_sdiff.mp hj
    refine mem_filter.mpr ⟨mem_powerset.mpr (pool _ (hw j jc)),hw j jc,?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨ss,sw⟩ := mem_inter.mp hs
    have e : s = j := mem_singleton.mp ((ew j jc) ▸ mem_inter.mpr ⟨sub ss,sw⟩)
    exact js (e ▸ ss)
  · intro j hj k hk e
    have eq := ew j (mem_sdiff.mp hj).1
    rw [e,ew k (mem_sdiff.mp hk).1] at eq
    exact (singleton_inj.mp eq).symm

/-- Branching on any uncovered row retains a candidate in every completion. -/
theorem MinimalCover.branch {β : Type} [DecidableEq β] {R : Finset β → Prop}
    {B C S : Finset β} (h : MinimalCover R C) (sub : S ⊆ C) {r : Finset β}
    (miss : r ∈ unhit B R S) :
    ∃ j ∈ C \ S, j ∈ r ∧ ¬ Destructive R S j := by
  classical
  obtain ⟨_,hr,empty⟩ := mem_filter.mp miss
  obtain ⟨j,hj⟩ := h.1 r hr
  obtain ⟨jc,jr⟩ := mem_inter.mp hj
  have js : j ∈ C \ S := mem_sdiff.mpr ⟨jc,fun he =>
    notMem_empty j (empty ▸ mem_inter.mpr ⟨he,jr⟩)⟩
  refine ⟨j,js,jr,?_⟩
  rintro ⟨s,hs,bad⟩
  obtain ⟨q,hq,eq,dis⟩ := h.keep sub s hs
  exact disjoint_left.mp dis js (bad q hq eq)

theorem unhit_eq_empty_iff {β : Type} [DecidableEq β] {R : Finset β → Prop}
    {B S : Finset β} (pool : ∀ r, R r → r ⊆ B) :
    unhit B R S = ∅ ↔ Hits R S := by
  classical
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro empty r hr
    exact nonempty_iff_ne_empty.mpr fun e =>
      empty r (mem_filter.mpr ⟨mem_powerset.mpr (pool r hr),hr,e⟩)
  · intro hit r hr
    obtain ⟨_,h,e⟩ := mem_filter.mp hr
    exact (hit r h).ne_empty e

/-- Once all rows are hit, a minimal completion cannot add further columns. -/
theorem MinimalCover.finish {β : Type} [DecidableEq β] {R : Finset β → Prop}
    {C S : Finset β} (h : MinimalCover R C) (sub : S ⊆ C) (hit : Hits R S) : S = C := by
  apply Subset.antisymm sub
  intro j hj
  by_contra js
  apply (private_hit h.1 j).mpr (h.2 j hj)
  intro r hr
  obtain ⟨s,hs⟩ := hit r hr
  obtain ⟨ss,sr⟩ := mem_inter.mp hs
  exact ⟨s,mem_inter.mpr ⟨mem_erase.mpr ⟨fun e => js (e ▸ ss),sub ss⟩,sr⟩⟩

end Cover
end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Select -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states
namespace PivotSelection

private theorem count {α β : Type} [DecidableEq α] (Y : Finset α) (C : Finset β)
    (S : β → Finset α) :
    (∑ x ∈ Y, (C.filter fun j => x ∈ S j).card) =
      ∑ j ∈ C, (Y.filter fun x => x ∈ S j).card := by
  simp_rw [card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- Counting singleton positions with multiplicities bounds the number
of private taxa from below. -/
private theorem budget {α β : Type} [DecidableEq α] {X : Finset α} {C : Finset β}
    {S : β → Finset α} (cover : ∀ x ∈ X, ∃ j ∈ C, x ∈ S j) :
    X.card * 2 ≤ (∑ j ∈ C, (S j).card) +
      (X.filter fun x => (C.filter fun j => x ∈ S j).card = 1).card := by
  let d := fun x => (C.filter fun j => x ∈ S j).card
  have hl : ∀ x ∈ X, 2 ≤ d x + (if d x = 1 then 1 else 0) := by
    intro x hx
    obtain ⟨j, hj, hm⟩ := cover x hx
    have h : 0 < d x := card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, hm⟩⟩
    split <;> omega
  calc
    X.card * 2 = ∑ _x ∈ X, 2 := by simp
    _ ≤ ∑ x ∈ X, (d x + (if d x = 1 then 1 else 0)) := sum_le_sum hl
    _ = (∑ j ∈ C, (X.filter fun x => x ∈ S j).card) +
        (X.filter fun x => d x = 1).card := by
          rw [sum_add_distrib, ← sum_filter, ← card_eq_sum_ones, ← count]
    _ ≤ _ := Nat.add_le_add_right (sum_le_sum fun j _ =>
      card_le_card (show (X.filter fun x => x ∈ S j) ⊆ S j from fun _ hx =>
        (mem_filter.mp hx).2)) _

private theorem choose_pair {α β : Type} [DecidableEq α] {Q : Finset α} {C : Finset β}
    {S : β → Finset α} (hQ : C.card < Q.card)
    (cover : ∀ x ∈ Q, ∃ j ∈ C, x ∈ S j) :
    ∃ i ∈ C, ∃ x ∈ Q, ∃ y ∈ Q, x ∈ S i ∧ y ∈ S i ∧ x ≠ y := by
  have hl : ∀ x ∈ Q, 1 ≤ (C.filter fun j => x ∈ S j).card := by
    intro x hx
    obtain ⟨j, hj, h⟩ := cover x hx
    exact one_le_card.mpr ⟨j, mem_filter.mpr ⟨hj,h⟩⟩
  by_contra he
  have hu : ∀ j ∈ C, (Q.filter fun x => x ∈ S j).card ≤ 1 := by
    intro j hj
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxQ, hxj⟩ := mem_filter.mp hx
    obtain ⟨hyQ, hyj⟩ := mem_filter.mp hy
    exact Classical.byContradiction fun hn => he ⟨j,hj,x,hxQ,y,hyQ,hxj,hyj,hn⟩
  have h := (sum_le_sum hl).trans ((count Q C S).le.trans (sum_le_sum hu))
  simp at h
  exact Nat.not_le_of_lt hQ h

theorem fat_unique {α : Type} {X : Finset α} {c : α → Fin 4} {d e : Fin 4}
    (hn : 13 ≤ X.card) (hd : Fat X c d) (he : Fat X c e) : d = e := by
  classical
  by_contra hne
  have sub : X ⊆ (X.filter fun x => c x ≠ d) ∪ (X.filter fun x => c x ≠ e) := by
    intro x hx
    by_cases h : c x = d
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hx, h ▸ hne⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx, h⟩))
  have hc := (card_le_card sub).trans (card_union_le _ _)
  unfold Fat at hd he
  omega

private theorem parts {α : Type} {X : Finset α} {c : α → Fin 4}
    {x y : α} {a b : Fin 4} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y)
    (hab : a ≠ b) (na : ¬ SparseState X c a) (nb : ¬ SparseState X c b)
    (sx : SparseState X c (c x)) (sy : SparseState X c (c y)) :
    ∀ u ∈ X, u = x ∨ u = y ∨ c u = a ∨ c u = b := by
  intro u hu
  have nx : c x ≠ a := fun e => na (e ▸ sx)
  have ny : c y ≠ a := fun e => na (e ▸ sy)
  have mx : c x ≠ b := fun e => nb (e ▸ sx)
  have my : c y ≠ b := fun e => nb (e ▸ sy)
  have xy : c x ≠ c y := fun e => hne (sy x hx y hy e rfl)
  by_cases ux : c u = c x
  · exact Or.inl (sx u hu x hx ux rfl)
  by_cases uy : c u = c y
  · exact Or.inr (Or.inl (sy u hu y hy uy rfl))
  exact Or.inr (Or.inr (by omega))

end PivotSelection

/-- Seven columns cover at least thirteen taxa. If one column has just
one singleton, all singleton occurrences are private, so even after
excluding the at most five taxa outside its large state, a private pair
is still available. -/
theorem select_pivot {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    (h : First X C M) (hk : C.card = 7) (hn : 13 ≤ X.card) :
    ∃ i x y a b, Pivot X C M i x y a b ∧ Safe X C M i x y := by
  classical
  let S := fun i => Singles X (M i)
  let f := fun i => (S i).card
  let P := X.filter fun x => (C.filter fun j => x ∈ S j).card = 1
  have sub : P ⊆ X := filter_subset _ _
  have cover (x : α) (hx : x ∈ X) : ∃ i ∈ C, x ∈ S i := by
    obtain ⟨i,hi,he⟩ := singleton_required h.bad (fun _ he => h.row he)
      (fun _ hi => h.erase hi) (by omega) hx
    exact ⟨i, hi, mem_singles.mpr ⟨hx, fun u hu v hv eu ev =>
      (he u hu eu).trans (he v hv ev).symm⟩⟩
  have budget : X.card * 2 ≤ (∑ i ∈ C, f i) + P.card := PivotSelection.budget cover
  have tot : X.card ≤ ∑ i ∈ C, f i := by
    have := card_le_card sub
    omega
  have bound (D : Finset β) (hD : D ⊆ C) : ∑ i ∈ D, f i ≤ D.card * 2 := by
    calc
      _ ≤ ∑ _i ∈ D, 2 := sum_le_sum (fun _ hi => singles_le h (hD hi))
      _ = _ := by simp
  have one (j : β) (hj : j ∈ C) : (∑ i ∈ C, f i) ≤ 12 + f j := by
    rw [← sum_erase_add _ _ hj]
    have hb := bound _ (erase_subset j C)
    have hc := card_erase_add_one hj
    omega
  have pos : ∀ j ∈ C, 1 ≤ f j := by
    intro j hj
    have := one j hj
    omega
  have two : ∀ j ∈ C, ∀ g ∈ C, j ≠ g → 2 ≤ f j ∨ 2 ≤ f g := by
    intro j hj g hg hne
    have hg' := mem_erase.mpr ⟨hne.symm, hg⟩
    rw [← sum_erase_add _ _ hj, ← sum_erase_add _ _ hg'] at tot
    have hb := bound _ (Subset.trans (erase_subset g (C.erase j)) (erase_subset j C))
    have hj' := card_erase_add_one hj
    have hg'' := card_erase_add_one hg'
    omega
  have eligible : ∃ Q ⊆ P, C.card < Q.card ∧
      ∀ x ∈ Q, ∀ j ∈ C, f j ≤ 1 → ∀ d, Fat X (M j) d → M j x = d := by
    by_cases ex : ∃ j ∈ C, f j ≤ 1 ∧ ∃ d, Fat X (M j) d
    · obtain ⟨j,hj,hfj,d,hd⟩ := ex
      let E := X.filter fun x => M j x ≠ d
      refine ⟨P \ E, sdiff_subset, ?_, ?_⟩
      · have hE : E.card ≤ 5 := hd
        have hP := le_card_sdiff E P
        have := one j hj
        omega
      · intro x hx g hg hfg e he
        have hgj : g = j := by
          by_contra hne
          have := two g hg j hj hne
          omega
        subst g
        have hde := PivotSelection.fat_unique hn hd he
        rw [← hde]
        obtain ⟨hp, hnE⟩ := mem_sdiff.mp hx
        exact Classical.byContradiction fun hne => hnE (mem_filter.mpr ⟨sub hp, hne⟩)
    · have := bound C (Subset.refl _)
      exact ⟨P, Subset.refl _, by omega, fun _ _ j hj hf d hd =>
        (ex ⟨j,hj,hf,d,hd⟩).elim⟩
  obtain ⟨Q,hsub,hsize,good⟩ := eligible
  obtain ⟨i,hi,x,hxQ,y,hyQ,hxi,hyi,hxy⟩ :=
    PivotSelection.choose_pair hsize (fun z hz => cover z (sub (hsub hz)))
  obtain ⟨hx,sx⟩ := mem_singles.mp hxi
  obtain ⟨hy,sy⟩ := mem_singles.mp hyi
  obtain ⟨a,b,hab,na,nb⟩ := essential_states h.bad (h.erase hi)
  have priv (z : α) (hz : z ∈ Q) (hzi : z ∈ S i) :
      ∀ j ∈ C, j ≠ i → ¬ SparseState X (M j) (M j z) := by
    intro j hj hne hzj
    have uniq := card_le_one.mp (mem_filter.mp (hsub hz)).2.le
    exact hne (uniq j (mem_filter.mpr ⟨hj, mem_singles.mpr ⟨sub (hsub hz),hzj⟩⟩)
      i (mem_filter.mpr ⟨hi,hzi⟩))
  exact ⟨i,x,y,a,b,
    ⟨hi,hx,hy,hxy,hab,na,nb,sx,sy,PivotSelection.parts hx hy hxy hab na nb sx sy,
      priv x hxQ hxi, priv y hyQ hyi⟩,
    pos,two,fun j hj _ hf d hd => ⟨good x hxQ j hj hf d hd,good y hyQ j hj hf d hd⟩⟩

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Conflict -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

/-- A separator of the x- and y-states of d has to agree at v and w.
Together with a separator of the x- and z-states of e this realizes all
four forbidden intersections on x, z, y and w. -/
theorem conflict {α : Type} {X : Finset α} {H : Set (α → Bool)} {s : α → Bool}
    {d e : α → Fin 4} {x y z v w : α} (hs : s ∈ H)
    (hnc : ∀ r ∈ H, ∀ t ∈ H, Noncross X r t)
    (hd : ∀ l m : Fin 4, l ≠ m → ∃ t ∈ H, Separates X d l m t)
    (he : ∀ l m : Fin 4, l ≠ m → ∃ t ∈ H, Separates X e l m t)
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (sxy : s x = s y) (_sxz : s x = s z) (sxv : s x ≠ s v) (sxw : s x ≠ s w)
    (dxy : d x ≠ d y) (dz : d z = d x) (dv : d v = d y) (exz : e x ≠ e z)
    (ecase : (e y = e z ∧ e w = e x) ∨ (e y = e x ∧ e w = e z)) : False := by
  obtain ⟨r, hr, sr⟩ := hd _ _ dxy
  obtain ⟨t, ht, st⟩ := he _ _ exz
  have rx := (sr x hx).1 rfl
  have rz := (sr z hz).1 dz
  have ry := (sr y hy).2 rfl
  have tx := (st x hx).1 rfl
  have tz := (st z hz).2 rfl
  have opp {p q : Bool} (h : p ≠ q) : q = !p := by
    cases p <;> cases q <;> first | exact (h rfl).elim | rfl
  have vw := (hnc s hs r hr).opposite_eq (b := s x)
    (Finset.mem_filter.mpr ⟨hx,rfl⟩) (Finset.mem_filter.mpr ⟨hy,sxy.symm⟩) rx ry
    (Finset.mem_filter.mpr ⟨hv,opp sxv⟩) (Finset.mem_filter.mpr ⟨hw,opp sxw⟩)
  have rw' := vw.symm.trans ((sr v hv).2 dv)
  rcases ecase with ⟨ey,ew⟩ | ⟨ey,ew⟩
  · exact hnc r hr t ht x hx z hz w hw y hy rx rz rw' ry tx tz
      ((st w hw).1 ew) ((st y hy).2 ey)
  · exact hnc r hr t ht x hx z hz y hy w hw rx rz ry rw' tx tz
      ((st y hy).1 ey) ((st w hw).2 ew)

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Allowed -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

/-- The partial split of a pivot has no other nonsingleton states. -/
theorem Pivot.other_sparse {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (z : Fin 4) (za : z ≠ a) (zb : z ≠ b) :
    SparseState X (M i) z := by
  intro u hu v hv du dv
  rcases p.parts u hu with rfl | rfl | ua | ub
  · exact p.sx _ hu _ hv rfl (dv.trans du.symm)
  · exact p.sy _ hu _ hv rfl (dv.trans du.symm)
  · exact (za (du.symm.trans ua)).elim
  · exact (zb (du.symm.trans ub)).elim

/-- Four omissions retain all three specified columns. At least one of
them disallows the other merger, hence permits the requested one. -/
theorem Pivot.merge_three {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (h : First X C M) (hk : C.card = 7) (full : Full X C)
    {j g : β} (hj : j ∈ C) (hg : g ∈ C) (d : Bool) :
    Compatible X ({i,j,g} : Finset β) (mergeAt M i x (if d then a else b)) := by
  let J := ((C.erase i).erase j).erase g
  have hJ : J ⊆ C.erase i := (erase_subset _ _).trans (erase_subset _ _)
  have h4 : 4 ≤ J.card := by
    have h₁ := card_erase_add_one p.hi
    have h₂ := pred_card_le_card_erase (s := C.erase i) (a := j)
    have h₃ := pred_card_le_card_erase (s := (C.erase i).erase j) (a := g)
    unfold J
    omega
  let q := if d then b else a
  have hn : ¬ SparseState X (M i) q := by
    cases d
    · exact p.na
    · exact p.nb
  have hq : q ∈ X.image (M i) := by
    by_contra ht
    exact hn (fun u hu _ _ du _ => (ht (mem_image.mpr ⟨u,hu,du⟩)).elim)
  have hqx : q ≠ M i x := fun e => hn (e.symm ▸ p.sx)
  obtain ⟨l,hl,hno⟩ : ∃ l ∈ J, ¬ Compatible X (C.erase l) (mergeAt M i x q) := by
    by_contra! allow
    have := merger_bound_of_full_arity h p.hi p.hx
      (fun z hz e => p.sx z hz x p.hx e rfl) hq hqx hJ allow full
    omega
  obtain ⟨lg,hl'⟩ := mem_erase.mp hl
  obtain ⟨lj,hl''⟩ := mem_erase.mp hl'
  obtain ⟨li,hlC⟩ := mem_erase.mp hl''
  have hli := mem_erase.mpr ⟨li.symm,p.hi⟩
  have hsub : ({i,j,g} : Finset β) ⊆ C.erase l :=
    insert_subset hli (insert_subset (mem_erase.mpr ⟨lj.symm,hj⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨lg.symm,hg⟩)))
  have choice := Two.merge_choice hli p.ab p.other_sparse x (h.erase hlC)
  cases d
  · exact (choice.resolve_left hno).restrict (Subset.refl _) hsub
  · exact (choice.resolve_right hno).restrict (Subset.refl _) hsub

/-- Restore x as a singleton while keeping the original separating cut. -/
theorem Pivot.retained_cut {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C D : Finset β} {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (hi : i ∈ D) (d : Bool)
    (hd : Compatible X D (mergeAt M i x (if d then a else b))) :
    ∃ (H : Set (α → Bool)) (s : α → Bool), s ∈ H ∧
      (∀ r ∈ H, ∀ t ∈ H, Noncross X r t) ∧
      (∀ k ∈ D, ∀ e f : Fin 4, e ≠ f → ∃ t ∈ H, Separates X (M k) e f t) ∧
      Separates X (M i) a b s ∧ s x = d := by
  obtain ⟨H,hn,hd⟩ := hd
  obtain ⟨s,hs,sep⟩ := hd i hi a b p.ab
  have hax : a ≠ M i x := fun e => p.na (e.symm ▸ p.sx)
  have hbx : b ≠ M i x := fun e => p.nb (e.symm ▸ p.sx)
  have keep (u : α) (e : Fin 4) (he : M i u = e) (hne : e ≠ M i x) :
      mergeAt M i x (if d then a else b) i u = e := by
    have hux : u ≠ x := fun eq => hne (he.symm.trans (congrArg (M i) eq))
    simp [mergeAt,hux,he]
  refine ⟨{r | r ∈ H ∨ ThinCut X r},s,Or.inl hs,?_,?_,?_,?_⟩
  · intro r hr t ht
    rcases hr with hr | hr
    · rcases ht with ht | ht
      · exact hn _ hr _ ht
      · exact thin_noncross_right ht
    · exact thin_noncross_left hr
  · intro k hk e f hef
    by_cases ki : k = i
    · subst k
      by_cases ex : e = M i x
      · refine ⟨fun z => decide (M i z = e),Or.inr ⟨true,?_⟩,?_⟩
        · intro u hu v hv cu cv
          exact p.sx u hu v hv ((of_decide_eq_true cu).trans ex) ((of_decide_eq_true cv).trans ex)
        · intro u _
          constructor <;> intro h <;> simp [h,Ne.symm hef]
      by_cases fx : f = M i x
      · refine ⟨fun z => decide (M i z ≠ f),Or.inr ⟨false,?_⟩,?_⟩
        · intro u hu v hv cu cv
          exact p.sx u hu v hv (by simpa [← fx] using cu) (by simpa [← fx] using cv)
        · intro u _
          constructor <;> intro h <;> simp [h,hef]
      obtain ⟨r,hr,hr'⟩ := hd i hi e f hef
      exact ⟨r,Or.inl hr,fun u hu => ⟨fun h => (hr' u hu).1 (keep u e h ex),
        fun h => (hr' u hu).2 (keep u f h fx)⟩⟩
    · obtain ⟨r,hr,hr'⟩ := hd k hk e f hef
      rw [merge_other _ _ _ _ ki] at hr'
      exact ⟨r,Or.inl hr,hr'⟩
  · exact fun u hu => ⟨fun h => (sep u hu).1 (keep u a h hax),
      fun h => (sep u hu).2 (keep u b h hbx)⟩
  · cases d
    · exact (sep x p.hx).2 (by simp [mergeAt])
    · exact (sep x p.hx).1 (by simp [mergeAt])

theorem Pivot.allowed {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (h : First X C M) (hk : C.card = 7) (full : Full X C)
    {j g : β} (hj : j ∈ C) (hg : g ∈ C) (d : Bool) :
    ∃ (H : Set (α → Bool)) (s : α → Bool), s ∈ H ∧
      (∀ r ∈ H, ∀ t ∈ H, Noncross X r t) ∧
      (∀ k ∈ ({i,j,g} : Finset β), ∀ e f : Fin 4, e ≠ f → ∃ t ∈ H, Separates X (M k) e f t) ∧
      Separates X (M i) a b s ∧ s x = d :=
  p.retained_cut (mem_insert_self _ _) d (p.merge_three h hk full hj hg d)

theorem Pivot.allowed_sep {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (h : First X C M) (hk : C.card = 7) (full : Full X C)
    {j : β} (hj : j ∈ C) (d : Bool) :
    ∃ s : α → Bool, Separates X (M i) a b s ∧ s x = d ∧
      ∀ e f, e ≠ f → ∃ t, Noncross X s t ∧ Separates X (M j) e f t := by
  obtain ⟨H,s,hs,hn,hd,sep,sx⟩ := p.allowed h hk full hj hj d
  refine ⟨s,sep,sx,?_⟩
  intro e f hef
  obtain ⟨t,ht,ht'⟩ := hd j (by simp) e f hef
  exact ⟨t,hn s hs t ht,ht'⟩

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Trace -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

open Finset

namespace Traces

def pair {α : Type} (X : Finset α) (c : α → Fin 4) (a b : Fin 4) :=
  X.filter fun z => c z = a ∨ c z = b

theorem single_avoids {α : Type} {X : Finset α} {c : α → Fin 4} {a b : Fin 4}
    {t : α} (ht : t ∈ Singles X c)
    (na : ¬ SparseState X c a) (nb : ¬ SparseState X c b) :
    t ∉ pair X c a b := by
  have h : SparseState X c (c t) := (mem_singles.mp ht).2
  intro h'
  rcases (mem_filter.mp h').2 with e | e
  · exact na (e ▸ h)
  · exact nb (e ▸ h)

/-- Outside two nonsingleton states and one specified singleton, only
    one state remains available. -/
theorem rest {α : Type} [DecidableEq α] {X : Finset α} {c : α → Fin 4} {a b : Fin 4}
    {t z w : α} (ht : t ∈ Singles X c) (hab : a ≠ b)
    (na : ¬ SparseState X c a) (nb : ¬ SparseState X c b)
    (hz : z ∈ X) (hz' : z ∉ insert t (pair X c a b))
    (hw : w ∈ X) (hw' : w ∉ insert t (pair X c a b)) :
    c z = c w := by
  obtain ⟨htX, hst⟩ := mem_singles.mp ht
  have ta : c t ≠ a := fun e => na (e ▸ hst)
  have tb : c t ≠ b := fun e => nb (e ▸ hst)
  have avoid (v : α) (hv : v ∈ X) (hv' : v ∉ insert t (pair X c a b)) :
      c v ≠ a ∧ c v ≠ b ∧ c v ≠ c t :=
    ⟨fun e => hv' (mem_insert_of_mem (mem_filter.mpr ⟨hv, Or.inl e⟩)),
     fun e => hv' (mem_insert_of_mem (mem_filter.mpr ⟨hv, Or.inr e⟩)),
     fun e => hv' (mem_insert.mpr (Or.inl (hst v hv t htX e rfl)))⟩
  obtain ⟨za, zb, zt⟩ := avoid z hz hz'
  obtain ⟨wa, wb, wt⟩ := avoid w hw hw'
  by_contra zw
  have h := ({c z, c w, c t, a, b} : Finset (Fin 4)).card_le_univ
  simp [zw, za, zb, zt, wa, wb, wt, ta, tb, hab] at h

/-- In a column with two singleton states, the two nonsingleton states
    account for all but two taxa. -/
theorem large {α : Type} {X : Finset α} {c : α → Fin 4} {a b : Fin 4}
    (hab : a ≠ b) (na : ¬ SparseState X c a) (nb : ¬ SparseState X c b)
    (hs : 2 ≤ (Singles X c).card) : X.card ≤ (pair X c a b).card + 2 := by
  classical
  obtain ⟨t, ht, w, hw, htw⟩ := one_lt_card.mp hs
  obtain ⟨hwX, hsw⟩ := mem_singles.mp hw
  have hwo : w ∉ insert t (pair X c a b) := fun h =>
    single_avoids hw na nb ((mem_insert.mp h).resolve_left htw.symm)
  have hsub : X ⊆ insert w (insert t (pair X c a b)) := by
    intro z hz
    by_cases h : z ∈ insert t (pair X c a b)
    · exact mem_insert_of_mem h
    exact mem_insert.mpr (Or.inl (hsw z hz w hwX (rest ht hab na nb hz h hwX hwo) rfl))
  have := card_le_card hsub
  have := card_insert_le w (insert t (pair X c a b))
  have := card_insert_le t (pair X c a b)
  omega

/-- If a trace has at most four taxa, the remaining nonsingleton state
    misses at most five taxa, including x. Safety excludes this case. -/
theorem five {α : Type} {X : Finset α} {c : α → Fin 4} {a b : Fin 4}
    (hab : a ≠ b) (na : ¬ SparseState X c a) (nb : ¬ SparseState X c b)
    (hn : 13 ≤ X.card) (hs : 1 ≤ (Singles X c).card)
    (safe : (Singles X c).card ≤ 1 → ∀ d, Fat X c d → a = d) :
    5 ≤ (pair X c a b).card := by
  classical
  by_contra small
  have lone : (Singles X c).card ≤ 1 := by
    by_contra h
    have := large hab na nb (by omega)
    omega
  obtain ⟨t, ht⟩ := card_pos.mp hs
  have hle : (insert t (pair X c a b)).card ≤ 5 :=
    (card_insert_le _ _).trans (by omega)
  obtain ⟨w, hw, hwo⟩ := exists_mem_notMem_of_card_lt_card (show
    (insert t (pair X c a b)).card < X.card by omega)
  have hfat : Fat X c (c w) := by
    apply le_trans _ hle
    apply card_le_card
    intro z hz
    obtain ⟨hzX, he⟩ := mem_filter.mp hz
    by_contra hzo
    exact he (rest ht hab na nb hzX hzo hw hwo)
  exact hwo (mem_insert_of_mem (mem_filter.mpr ⟨hw, Or.inl (safe lone _ hfat).symm⟩))

end Traces

theorem traces_meet {α β : Type} {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    {i j g : β} {x y : α} {a b : Fin 4} (p : Pivot X C M i x y a b)
    (hs : Safe X C M i x y) (hn : 13 ≤ X.card) (hj : j ∈ C) (hg : g ∈ C)
    (hji : j ≠ i) (hgi : g ≠ i) (hjg : j ≠ g) {u v : Fin 4}
    (hu : u ≠ M j x) (hv : v ≠ M g x)
    (nu : ¬ SparseState X (M j) u) (nv : ¬ SparseState X (M g) v) :
    ∃ z ∈ X, z ≠ x ∧ z ≠ y ∧ (M j z = M j x ∨ M j z = u) ∧
      (M g z = M g x ∨ M g z = v) := by
  classical
  let S := Traces.pair X (M j) (M j x) u
  let T := Traces.pair X (M g) (M g x) v
  have n₁ := p.px j hj hji
  have n₂ := p.px g hg hgi
  have hS : 5 ≤ S.card := Traces.five hu.symm n₁ nu hn (hs.1 j hj)
    (fun h d hd => (hs.2.2 j hj hji h d hd).1)
  have hT : 5 ≤ T.card := Traces.five hv.symm n₂ nv hn (hs.1 g hg)
    (fun h d hd => (hs.2.2 g hg hgi h d hd).1)
  have sub : S ∪ T ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
  have hsum := card_union_add_card_inter S T
  have := card_le_card sub
  have hbig : 2 < (S ∩ T).card := by
    rcases hs.2.1 j hj g hg hjg with h | h
    · have h' : X.card ≤ S.card + 2 := Traces.large hu.symm n₁ nu h
      omega
    · have h' : X.card ≤ T.card + 2 := Traces.large hv.symm n₂ nv h
      omega
  have hxy : ({x, y} : Finset α).card = 2 := by simp [p.ne]
  obtain ⟨z, hz, hzo⟩ := exists_mem_notMem_of_card_lt_card (hxy ▸ hbig :
    ({x, y} : Finset α).card < (S ∩ T).card)
  obtain ⟨hzS, hzT⟩ := mem_inter.mp hz
  simp at hzo
  exact ⟨z, (mem_filter.mp hzS).1, hzo.1, hzo.2, (mem_filter.mp hzS).2, (mem_filter.mp hzT).2⟩

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Place -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

theorem Directed.flip {α : Type} {X : Finset α} {c e : α → Fin 4} {x y : α} {a b : Fin 4}
    (d : Directed X c e x y a b) : Directed X c e y x b a :=
  ⟨d.ne.symm,d.ry,d.rx,fun z hz zy zx => d.onlyY z hz zx zy,fun z hz zy zx => d.onlyX z hz zx zy⟩

theorem Along.flip {α : Type} {X : Finset α} {c e : α → Fin 4} {x y : α} {a b u : Fin 4}
    (d : Along X c e x y a b u) : Along X c e y x b a u :=
  ⟨d.eq.symm,fun e => d.ne (e.trans d.eq.symm),d.rb,d.ra,
    fun z hz zy zx h => d.only z hz zx zy (h.trans d.eq.symm)⟩

theorem Directed.either_side {α : Type} {X : Finset α} {c e : α → Fin 4} {x y : α} {a b : Fin 4}
    {H : Set (α → Bool)} {s : α → Bool}
    (d : Directed X c e x y a b) (hx : x ∈ X) (hy : y ∈ X) (hs : s ∈ H)
    (hnc : ∀ r ∈ H, ∀ t ∈ H, Noncross X r t) (hd : Bridge.Displays X H e)
    {l m : Bool} (hl : ∀ z ∈ X, c z = a → s z = l) (hm : ∀ z ∈ X, c z = b → s z = m) :
    s x = l ∨ s y = m := by
  obtain ⟨z,hz,ez,cz⟩ := d.rx
  obtain ⟨w,hw,ew,cw⟩ := d.ry
  by_cases ex : s x = l
  · exact Or.inl ex
  by_cases ey : s y = m
  · exact Or.inr ey
  exact (d.ne (Bridge.sole hnc hd hs ⟨x,hx,z,hz,rfl,ez,by rw [hl z hz cz]; exact ex⟩
    ⟨y,hy,w,hw,rfl,ew,by rw [hm w hw cw]; exact ey⟩)).elim

theorem Directed.place {α : Type} {X : Finset α} {c e : α → Fin 4} {x y : α} {a b : Fin 4}
    {H : Set (α → Bool)} {s : α → Bool}
    (d : Directed X c e x y a b) (hx : x ∈ X) (hy : y ∈ X) (hs : s ∈ H)
    (hnc : ∀ r ∈ H, ∀ t ∈ H, Noncross X r t) (hd : Bridge.Displays X H e)
    (hc : Separates X c a b s) :
    s x = true ∨ s y = false :=
  d.either_side hx hy hs hnc hd (fun z hz => (hc z hz).1) (fun z hz => (hc z hz).2)

theorem Along.place {α : Type} {X : Finset α} {c e : α → Fin 4} {x y : α} {a b :
    Fin 4} {u : Fin 4} {H : Set (α → Bool)} {s : α → Bool}
    (d : Along X c e x y a b u) (hx : x ∈ X) (hy : y ∈ X) (hs : s ∈ H)
    (hnc : ∀ r ∈ H, ∀ t ∈ H, Noncross X r t) (hd : Bridge.Displays X H e)
    (hc : Separates X c a b s) : s x = s y := by
  obtain ⟨z,hz,ez,cz⟩ := d.ra
  obtain ⟨w,hw,ew,cw⟩ := d.rb
  by_contra he
  have ne : s z ≠ s w := by simp [(hc z hz).1 cz, (hc w hw).2 cw]
  exact d.ne (Bridge.sole hnc hd hs ⟨z,hz,w,hw,ez,ew,ne⟩ ⟨x,hx,y,hy,rfl,d.eq.symm,he⟩)

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Opposite -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

/-- A shared taxon on the first shore excludes both ways in which the
second column could prevent the two private leaves from separating. -/
theorem Pivot.shared_trace {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (h : First X C M) (hk : C.card = 7) (full : Full X C)
    {j g : β} (hj : j ∈ C) (hg : g ∈ C)
    (d : Directed X (M i) (M j) x y a b) {z : α} (hz : z ∈ X) (za : M i z = a)
    (jz : M j z = M j x)
    (eg : (Directed X (M i) (M g) x y b a ∧ M g z = M g y) ∨
      Along X (M i) (M g) x y a b (M g z)) : False := by
  obtain ⟨H,s,hs,hnc,hd,sep,sx⟩ := p.allowed h hk full hj hg true
  have dj := hd j (by simp)
  have dg := hd g (by simp)
  obtain ⟨v,hv,jv,vb⟩ := d.ry
  have sxz := sx.trans ((sep z hz).1 za).symm
  have other {w} (hw : w ∈ X) (wb : M i w = b) : s x ≠ s w := by
    simp [sx,(sep w hw).2 wb]
  rcases eg with ⟨e,gz⟩ | e
  · obtain ⟨w,hw,gw,wb⟩ := e.rx
    have sy := (e.flip.place p.hy p.hx hs hnc dg sep).resolve_right (by simp [sx])
    exact conflict hs hnc dj dg p.hx p.hy hz hv hw (sx.trans sy.symm) sxz
      (other hv vb) (other hw wb) d.ne jz jv (fun t => e.ne (t.trans gz))
      (Or.inl ⟨gz.symm,gw⟩)
  · obtain ⟨w,hw,gw,wb⟩ := e.rb
    exact conflict hs hnc dj dg p.hx p.hy hz hv hw (e.place p.hx p.hy hs hnc dg sep) sxz
      (other hv vb) (other hw wb) d.ne jz jv e.ne.symm (Or.inr ⟨e.eq.symm,gw⟩)

/-- Two opposite directions cannot occur together. -/
theorem Pivot.opposite {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (h : First X C M) (hk : C.card = 7) (full : Full X C)
    (hs : Safe X C M i x y) (hn : 13 ≤ X.card)
    {j g : β} (hj : j ∈ C) (hg : g ∈ C) (hji : j ≠ i) (hgi : g ≠ i)
    (d : Directed X (M i) (M j) x y a b)
    (e : Directed X (M i) (M g) x y b a) : False := by
  have jg : j ≠ g := by
    rintro rfl
    obtain ⟨z,hz,jz,za⟩ := d.rx
    have zx : z ≠ x := by rintro rfl; exact p.na (za ▸ p.sx)
    have zy : z ≠ y := by rintro rfl; exact p.na (za ▸ p.sy)
    exact p.ab (za.symm.trans (e.onlyX z hz zx zy jz))
  obtain ⟨z,hz,zx,zy,jz,gz⟩ := traces_meet p hs hn hj hg hji hgi jg
    d.ne.symm e.ne.symm (p.py j hj hji) (p.py g hg hgi)
  rcases jz with jx | jy
  · have za := d.onlyX z hz zx zy jx
    have gy := gz.resolve_left (fun gx => p.ab (za.symm.trans (e.onlyX z hz zx zy gx)))
    exact p.shared_trace h hk full hj hg d hz za jx (Or.inl ⟨e,gy⟩)
  · have zb := d.onlyY z hz zx zy jy
    have gx := gz.resolve_right (fun gy => p.ab ((e.onlyY z hz zx zy gy).symm.trans zb))
    exact p.swap.flip.shared_trace h hk full hj hg d.flip hz zb jy (Or.inl ⟨e.flip,gx⟩)

/-- A directed column cannot occur with a column whose separate pair of
private leaves is opposed by a state spanning the two shores. -/
theorem Pivot.along {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (h : First X C M) (hk : C.card = 7) (full : Full X C)
    (hs : Safe X C M i x y) (hn : 13 ≤ X.card)
    {j g : β} (hj : j ∈ C) (hg : g ∈ C) (hji : j ≠ i) (hgi : g ≠ i)
    (d : Directed X (M i) (M j) x y a b)
    {u : Fin 4} (e : Along X (M i) (M g) x y a b u) : False := by
  have jg : j ≠ g := by rintro rfl; exact d.ne e.eq
  have nu : ¬ SparseState X (M g) u := by
    obtain ⟨r,hr,gr,ra⟩ := e.ra
    obtain ⟨t,ht,gt,tb⟩ := e.rb
    intro hsp
    exact p.ab (ra.symm.trans ((congrArg (M i) (hsp r hr t ht gr gt)).trans tb))
  obtain ⟨z,hz,zx,zy,jz,gz⟩ := traces_meet p hs hn hj hg hji hgi jg
    d.ne.symm e.ne (p.py j hj hji) nu
  have gu := gz.resolve_left (e.only z hz zx zy)
  subst u
  rcases jz with jx | jy
  · exact p.shared_trace h hk full hj hg d hz (d.onlyX z hz zx zy jx) jx (Or.inr e)
  · exact p.swap.flip.shared_trace h hk full hj hg d.flip hz (d.onlyY z hz zx zy jy)
      jy (Or.inr e.flip)

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Mixed -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

/-- The mixed placement obstruction can be read off directly from the
connected graph of states avoiding y. Any two other taxa on opposite shores
force a crossing state avoiding y. -/
theorem First.cross_avoiding {α β : Type} [DecidableEq α] {X : Finset α}
    {C : Finset β} {M : β → α → Fin 4} (h : First X C M) {s : α → Bool} {x y z : α}
    (hy : y ∈ X) (hx : x ∈ X) (hz : z ∈ X) (xy : x ≠ y) (zy : z ≠ y)
    (sx : s x = true) (sz : s z = false) :
    ∃ j ∈ C, ∃ u ∈ X, ∃ v ∈ X, s u = true ∧ s v = false ∧
      M j u = M j v ∧ M j u ≠ M j y := by
  by_contra hn
  have eq := avoid_connected hy h.bad (fun Y hY => h.row hY) s (by
    intro j hj u hu v hv e ne
    have hu' := (Finset.mem_erase.mp hu).2
    have hv' := (Finset.mem_erase.mp hv).2
    cases su : s u <;> cases sv : s v
    · rfl
    · exact (hn ⟨j,hj,v,hv',u,hu',sv,su,e.symm,fun f => ne (e.trans f)⟩).elim
    · exact (hn ⟨j,hj,u,hu',v,hv',su,sv,e,ne⟩).elim
    · rfl) x (Finset.mem_erase.mpr ⟨xy,hx⟩) z (Finset.mem_erase.mpr ⟨zy,hz⟩)
  simp [sx,sz] at eq

theorem First.no_mixed {α β : Type} [DecidableEq α] {X : Finset α}
    {C : Finset β} {M : β → α → Fin 4} (h : First X C M) {s : α → Bool} {y : α}
    (hy : y ∈ shore X s false) (hl : 2 ≤ (shore X s true).card)
    (hr : 2 ≤ (shore X s false).card)
    (hc : ∀ j ∈ C, ∀ u ∈ shore X s true, ∀ v ∈ shore X s false,
      M j u = M j v → M j u = M j y) : False := by
  obtain ⟨x,hx,xy⟩ := Finset.exists_mem_ne hl y
  obtain ⟨z,hz,zy⟩ := Finset.exists_mem_ne hr y
  obtain ⟨hx',sx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hz',sz⟩ := Finset.mem_filter.mp hz
  obtain ⟨j,hj,u,hu,v,hv,su,sv,e,ne⟩ := h.cross_avoiding (Finset.mem_filter.mp hy).1
    hx' hz' xy zy sx sz
  exact ne (hc j hj u (Finset.mem_filter.mpr ⟨hu,su⟩) v (Finset.mem_filter.mpr ⟨hv,sv⟩) e)

/-- For the order placing x with a and y with b, a column outside the
pivot must cross from the first side to b in a state avoiding y. -/
theorem Pivot.cross_mixed {α β : Type} [DecidableEq α] {X : Finset α}
    {C : Finset β} {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (h : First X C M) :
    ∃ j ∈ C, j ≠ i ∧ ∃ u ∈ X, ∃ v ∈ X, (u = x ∨ M i u = a) ∧ M i v = b ∧
      M j u = M j v ∧ M j u ≠ M j y := by
  let s := fun z => decide (M i z ≠ b)
  have xb : M i x ≠ b := fun e => p.nb (e ▸ p.sx)
  have yb : M i y ≠ b := fun e => p.nb (e ▸ p.sy)
  have zB : ∃ z ∈ X, M i z = b := by
    by_contra hn
    exact p.nb (fun z hz _ _ e _ => (hn ⟨z,hz,e⟩).elim)
  obtain ⟨z,hz,ez⟩ := zB
  have zy : z ≠ y := fun e => yb ((congrArg (M i) e).symm.trans ez)
  obtain ⟨j,hj,u,hu,v,hv,su,sv,e,ne⟩ :=
    h.cross_avoiding (s := s) p.hy p.hx hz p.ne zy (by simp [s,xb]) (by simp [s,ez])
  have vb : M i v = b := by simpa [s] using sv
  have ub : M i u ≠ b := of_decide_eq_true su
  have ji : j ≠ i := by
    rintro rfl
    exact ub (e.trans vb)
  refine ⟨j,hj,ji,u,hu,v,hv,?_,vb,e,ne⟩
  rcases p.parts u hu with ux|uy|ua|ub'
  · exact Or.inl ux
  · exact (ne (congrArg (M j) uy)).elim
  · exact Or.inr ua
  · exact (ub ub').elim

theorem Pivot.distinguished {α β : Type} [DecidableEq α] {X : Finset α}
    {C : Finset β} {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (h : First X C M) :
    ∃ j ∈ C, j ≠ i ∧ M j x ≠ M j y := by
  have zB : ∃ z ∈ X, M i z = b := by
    by_contra hn
    exact p.nb (fun z hz _ _ e _ => (hn ⟨z,hz,e⟩).elim)
  obtain ⟨z,hz,ez⟩ := zB
  have zy : z ≠ y := by rintro rfl; exact p.nb (ez ▸ p.sy)
  have zx : z ≠ x := by rintro rfl; exact p.nb (ez ▸ p.sx)
  obtain ⟨j,hj,u,hu,v,hv,su,sv,e,ne⟩ :=
    h.cross_avoiding (s := fun w => decide (w = x)) p.hy p.hx hz p.ne zy
      (by simp) (by simp [zx])
  have ux : u = x := of_decide_eq_true su
  subst u
  have vx : v ≠ x := by simpa using sv
  exact ⟨j,hj,fun ji => vx (p.sx v hv x p.hx (by simpa only [ji] using e.symm) rfl),ne⟩

namespace Mixed

/-- If x,y are distinguished, the state of x contains another taxon
outside the pair, which therefore belongs to one of the two large blocks. -/
theorem reaches_some {α β : Type} {X : Finset α}
    {C : Finset β} {M : β → α → Fin 4} {i j : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (hj : j ∈ C) (ji : j ≠ i) (ne : M j x ≠ M j y) :
    ∃ u ∈ X, u ≠ x ∧ u ≠ y ∧ M j u = M j x := by
  by_contra hn
  have uniq (z : α) (hz : z ∈ X) (ez : M j z = M j x) : z = x := by
    by_contra zx
    exact hn ⟨z,hz,zx,fun zy => ne (ez.symm.trans (congrArg (M j) zy)),ez⟩
  exact p.px j hj ji fun u hu v hv eu ev => (uniq _ hu eu).trans (uniq _ hv ev).symm

/-- The state of x, if it cannot reach both blocks, has a unique direction. -/
theorem has_side {α β : Type} {X : Finset α}
    {C : Finset β} {M : β → α → Fin 4} {i j : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (hj : j ∈ C) (ji : j ≠ i) (ne : M j x ≠ M j y)
    (noboth : Reaches X (M i) (M j) (M j x) a → Reaches X (M i) (M j) (M j x) b → False) :
    ∃ c, (c = a ∨ c = b) ∧ Reaches X (M i) (M j) (M j x) c ∧
      ∀ z ∈ X, z ≠ x → z ≠ y → M j z = M j x → M i z = c := by
  obtain ⟨u,hu,ux,uy,eu⟩ := reaches_some p hj ji ne
  have ha := ((p.parts u hu).resolve_left ux).resolve_left uy
  refine ⟨M i u,ha,⟨u,hu,eu,rfl⟩,?_⟩
  intro z hz zx zy ez
  have hb := ((p.parts z hz).resolve_left zx).resolve_left zy
  rcases ha with ua|ub <;> rcases hb with za|zb
  · exact za.trans ua.symm
  · exact (noboth ⟨u,hu,eu,ua⟩ ⟨z,hz,ez,zb⟩).elim
  · exact (noboth ⟨z,hz,ez,za⟩ ⟨u,hu,eu,ub⟩).elim
  · exact zb.trans ub.symm

/-- A spanning state different from that at x forces all other members
of the state at x to lie inside the omitted pair. -/
theorem confined {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    {i j : β} {x y : α} {a b u : Fin 4}
    (p : Pivot X C M i x y a b) (h : First X C M) (hk : C.card = 7)
    (full : Full X C) (hj : j ∈ C)
    (ra : Reaches X (M i) (M j) u a) (rb : Reaches X (M i) (M j) u b)
    (ne : u ≠ M j x) : ∀ z ∈ X, z ≠ x → z ≠ y → M j z ≠ M j x := by
  obtain ⟨v,hv,ev,va⟩ := ra
  obtain ⟨w,hw,ew,wb⟩ := rb
  intro z hz zx zy ez
  rcases ((p.parts z hz).resolve_left zx).resolve_left zy with za|zb
  · obtain ⟨s,hs,sx,ht⟩ := p.allowed_sep h hk full hj false
    obtain ⟨t,nc,sep⟩ := ht _ _ ne
    exact nc v hv z hz w hw x p.hx ((hs _ hv).1 va) ((hs _ hz).1 za)
      ((hs _ hw).2 wb) sx ((sep _ hv).1 ev) ((sep _ hz).2 ez)
      ((sep _ hw).1 ew) ((sep _ p.hx).2 rfl)
  · obtain ⟨s,hs,sx,ht⟩ := p.allowed_sep h hk full hj true
    obtain ⟨t,nc,sep⟩ := ht _ _ ne
    exact nc v hv x p.hx w hw z hz ((hs _ hv).1 va) sx ((hs _ hw).2 wb)
      ((hs _ hz).2 zb) ((sep _ hv).1 ev) ((sep _ p.hx).2 rfl)
      ((sep _ hw).1 ew) ((sep _ hz).2 ez)

theorem directed_of_ne {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    {i j : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (h : First X C M) (hk : C.card = 7)
    (full : Full X C) (hj : j ∈ C) (ji : j ≠ i) (ne : M j x ≠ M j y) :
    ∃ e f, (e = a ∨ e = b) ∧ (f = a ∨ f = b) ∧ Directed X (M i) (M j) x y e f := by
  have nox : Reaches X (M i) (M j) (M j x) a → Reaches X (M i) (M j) (M j x) b → False := by
    intro ra rb
    obtain ⟨z,hz,zy,zx,ez⟩ := reaches_some p.swap hj ji ne.symm
    exact confined p.swap h hk full hj ra rb ne z hz zy zx ez
  have noy : Reaches X (M i) (M j) (M j y) a → Reaches X (M i) (M j) (M j y) b → False := by
    intro ra rb
    obtain ⟨z,hz,zx,zy,ez⟩ := reaches_some p hj ji ne
    exact confined p h hk full hj ra rb ne.symm z hz zx zy ez
  obtain ⟨e,ea,rx,ox⟩ := has_side p hj ji ne nox
  obtain ⟨f,fb,ry,oy⟩ := has_side p.swap hj ji ne.symm noy
  exact ⟨e,f,ea,fb,ne,rx,ry,ox,fun z hz zx zy => oy z hz zy zx⟩

end Mixed

theorem Pivot.directions {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (h : First X C M) (hk : C.card = 7)
    (full : Full X C) :
    ∃ j ∈ C, j ≠ i ∧ (Directed X (M i) (M j) x y b a ∨
      Directed X (M i) (M j) x y b b ∨ ∃ u, Along X (M i) (M j) x y a b u) := by
  obtain ⟨j,hj,ji,u,hu,v,hv,ua,vb,eq,ne⟩ := p.cross_mixed h
  refine ⟨j,hj,ji,?_⟩
  by_cases ex : M j u = M j x
  · have xy : M j x ≠ M j y := fun e => ne (ex.trans e)
    obtain ⟨c,d,_,hd,dir⟩ := Mixed.directed_of_ne p h hk full hj ji xy
    have vx : v ≠ x := by rintro rfl; exact p.nb (vb ▸ p.sx)
    have vy : v ≠ y := by rintro rfl; exact p.nb (vb ▸ p.sy)
    have cb := (dir.onlyX v hv vx vy (eq.symm.trans ex)).symm.trans vb
    subst c
    rcases hd with rfl|rfl
    · exact Or.inl dir
    · exact Or.inr (Or.inl dir)
  · have ua' := ua.resolve_left (fun e => ex (congrArg (M j) e))
    have ra : Reaches X (M i) (M j) (M j u) a := ⟨u,hu,rfl,ua'⟩
    have rb : Reaches X (M i) (M j) (M j u) b := ⟨v,hv,eq.symm,vb⟩
    have only := Mixed.confined p h hk full hj ra rb ex
    have xy : M j x = M j y := by
      by_contra n
      obtain ⟨z,hz,zx,zy,ez⟩ := Mixed.reaches_some p hj ji n
      exact only z hz zx zy ez
    exact Or.inr (Or.inr ⟨_,xy,ex,ra,rb,only⟩)

theorem Pivot.distinguish {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (h : First X C M) (hk : C.card = 7)
    (full : Full X C) :
    ∃ j ∈ C, j ≠ i ∧ (Directed X (M i) (M j) x y a a ∨ Directed X (M i) (M j) x y a b ∨
      Directed X (M i) (M j) x y b a ∨ Directed X (M i) (M j) x y b b) := by
  obtain ⟨j,hj,ji,ne⟩ := p.distinguished h
  obtain ⟨c,d,hc,hd,dir⟩ := Mixed.directed_of_ne p h hk full hj ji ne
  refine ⟨j,hj,ji,?_⟩
  rcases hc with rfl|rfl <;> rcases hd with rfl|rfl
  · exact Or.inl dir
  · exact Or.inr (Or.inl dir)
  · exact Or.inr (Or.inr (Or.inl dir))
  · exact Or.inr (Or.inr (Or.inr dir))

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Seven -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

theorem Along.rev {α : Type} {X : Finset α} {c e : α → Fin 4} {x y : α} {a b u : Fin 4}
    (d : Along X c e x y a b u) : Along X c e x y b a u :=
  ⟨d.eq,d.ne,d.rb,d.ra,d.only⟩

theorem Pivot.no_same_along {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (h : First X C M) (hk : C.card = 7) (full : Full X C)
    {j g : β} (hj : j ∈ C) (hg : g ∈ C)
    (d : Directed X (M i) (M j) x y a a)
    {u : Fin 4} (e : Along X (M i) (M g) x y a b u) : False := by
  obtain ⟨H,s,hs,hnc,hd,hsep,hx⟩ := p.allowed h hk full hj hg false
  have he := e.place p.hx p.hy hs hnc (hd g (by simp)) hsep
  have hd' := d.either_side p.hx p.hy hs hnc (hd j (by simp))
    (fun z hz => (hsep z hz).1) (fun z hz => (hsep z hz).1)
  simp [← he,hx] at hd'

theorem Pivot.no_along {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (h : First X C M) (hk : C.card = 7) (full : Full X C)
    (hs : Safe X C M i x y) (hn : 13 ≤ X.card) {g : β} (hg : g ∈ C) (hgi : g ≠ i)
    {u : Fin 4} (e : Along X (M i) (M g) x y a b u) : False := by
  obtain ⟨j,hj,hji,d | d | d | d⟩ := p.distinguish h hk full
  · exact p.no_same_along h hk full hj hg d e
  · exact p.along h hk full hs hn hj hg hji hgi d e
  · exact p.flip.along h hk full hs hn hj hg hji hgi d e.rev
  · exact p.flip.no_same_along h hk full hj hg d e.rev

theorem Pivot.no_two_same {α β : Type}
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (hs : Safe X C M i x y) (hn : 13 ≤ X.card)
    {j g : β} (hj : j ∈ C) (hg : g ∈ C) (hji : j ≠ i) (hgi : g ≠ i)
    (d : Directed X (M i) (M j) x y a a)
    (e : Directed X (M i) (M g) x y b b) : False := by
  have jne : j ≠ g := by
    rintro rfl
    obtain ⟨z,hz,hzx,hza⟩ := d.rx
    have nx : z ≠ x := by rintro rfl; exact p.na (hza ▸ p.sx)
    have ny : z ≠ y := by rintro rfl; exact p.na (hza ▸ p.sy)
    exact p.ab (hza.symm.trans (e.onlyX z hz nx ny hzx))
  obtain ⟨z,hz,nx,ny,dz,ez⟩ := traces_meet p hs hn hj hg hji hgi jne d.ne.symm e.ne.symm
    (p.py j hj hji) (p.py g hg hgi)
  exact p.ab ((dz.elim (d.onlyX z hz nx ny) (d.onlyY z hz nx ny)).symm.trans
    (ez.elim (e.onlyX z hz nx ny) (e.onlyY z hz nx ny)))

theorem Pivot.no_mixed_same {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} {i : β} {x y : α} {a b : Fin 4}
    (p : Pivot X C M i x y a b) (h : First X C M) (hk : C.card = 7) (full : Full X C)
    {j g : β} (hj : j ∈ C) (hg : g ∈ C)
    (d : Directed X (M i) (M j) x y a b)
    (e : Directed X (M i) (M g) x y b b) : False := by
  obtain ⟨H,s,hs,hnc,hd,hsep,hy⟩ := p.swap.allowed h hk full hj hg true
  have hd' := d.place p.hx p.hy hs hnc (hd j (by simp)) hsep
  have he' := e.either_side p.hx p.hy hs hnc (hd g (by simp))
    (fun z hz => (hsep z hz).2) (fun z hz => (hsep z hz).2)
  simp [hy] at hd'
  simp [hy,hd'] at he'

/-- Seven columns on thirteen or more taxa would have a private singleton pair
with mutually incompatible requirements on its two possible directions. -/
theorem seven_bound {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (h : First X C M) (hk : C.card = 7) (full : Full X C) :
    X.card ≤ 12 := by
  classical
  by_contra! hn
  obtain ⟨i,x,y,a,b,p,hs⟩ := select_pivot h hk hn
  obtain ⟨j,hj,hji,d | d | ⟨u,d⟩⟩ := p.flip.directions h hk full
  · obtain ⟨g,hg,hgi,e | e | ⟨v,e⟩⟩ := p.directions h hk full
    · exact p.opposite h hk full hs hn hj hg hji hgi d e
    · exact p.no_mixed_same h hk full hj hg d e
    · exact p.no_along h hk full hs hn hg hgi e
  · obtain ⟨g,hg,hgi,e | e | ⟨v,e⟩⟩ := p.directions h hk full
    · exact p.flip.no_mixed_same h hk full hg hj e d
    · exact p.no_two_same hs hn hj hg hji hgi d e
    · exact p.no_along h hk full hs hn hg hgi e
  · exact p.flip.no_along h hk full hs hn hj hji d

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Unblocked -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

namespace PairReduction

/-- Expand a collapsed set of taxa, adding thin cuts for the singleton
states. Only nonsingleton states must preserve their labels under projection. -/
theorem expand {α β : Type} {X Y : Finset α} {C : Finset β} {M N : β → α → Fin 4}
    (p : α → α) (hmem : ∀ z ∈ X, p z ∈ Y)
    (hval : ∀ i ∈ C, ∀ z ∈ X, ¬ SparseState X (M i) (M i z) → N i (p z) = M i z)
    (hd : Compatible Y C N) : Compatible X C M := by
  obtain ⟨H,hnc,hsep⟩ := hd
  let K : Set (α → Bool) := {s | (∃ r ∈ H, s = r ∘ p) ∨ ThinCut X s}
  refine ⟨K,?_,?_⟩
  · rintro s (⟨r,hr,rfl⟩|hs) t ht
    · rcases ht with ⟨q,hq,rfl⟩|ht
      · intro u hu v hv w hw z hz
        exact hnc r hr q hq _ (hmem u hu) _ (hmem v hv) _ (hmem w hw) _ (hmem z hz)
      · exact thin_noncross_right ht
    · exact thin_noncross_left hs
  intro i hi a b hab
  by_cases ha : SparseState X (M i) a
  · refine ⟨fun z => decide (M i z = a), Or.inr ⟨true,?_⟩,?_⟩
    · intro u hu v hv au av
      exact ha u hu v hv (of_decide_eq_true au) (of_decide_eq_true av)
    · intro u _
      exact ⟨fun h => by simp [h],fun h => by simp [h, Ne.symm hab]⟩
  by_cases hb : SparseState X (M i) b
  · refine ⟨fun z => decide (M i z ≠ b), Or.inr ⟨false,?_⟩,?_⟩
    · intro u hu v hv bu bv
      exact hb u hu v hv (by simpa using bu) (by simpa using bv)
    · intro u _
      exact ⟨fun h => by simp [h,hab], fun h => by simp [h]⟩
  obtain ⟨r,hr,h⟩ := hsep i hi a b hab
  refine ⟨_,Or.inl ⟨r,hr,rfl⟩,?_⟩
  intro z hz
  exact ⟨fun e => (h _ (hmem z hz)).1 ((hval i hi z hz (e.symm ▸ ha)).trans e),
    fun e => (h _ (hmem z hz)).2 ((hval i hi z hz (e.symm ▸ hb)).trans e)⟩

end PairReduction

/-- Suppose x and y never occupy distinct nonsingleton states in a column.
If collapsing them is impossible, two disjoint states must extend from the
two taxa in opposite directions, each time leaving the other taxon isolated. -/
theorem First.disjoint_at_pair {α β : Type} [DecidableEq α] {X : Finset α}
    {C : Finset β} {M : β → α → Fin 4} {x y : α}
    (h : First X C M) (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (hcommon : ∀ i ∈ C, M i x ≠ M i y →
      SparseState X (M i) (M i x) ∨ SparseState X (M i) (M i y)) :
    ∃ j ∈ C, ∃ k ∈ C, SparseState X (M j) (M j x) ∧ SparseState X (M k) (M k y) ∧
      (∃ u ∈ X, u ≠ y ∧ M j u = M j y) ∧ (∃ v ∈ X, v ≠ x ∧ M k v = M k x) ∧
      ∀ z ∈ X, M j z = M j y → M k z ≠ M k x := by
  classical
  let r := fun i => if SparseState X (M i) (M i x) then M i y else M i x
  let N := fun i z => if z = x then r i else M i z
  let p := fun z => if z = y then x else z
  have px : ∀ z ∈ X, p z ∈ X.erase y := by
    intro z hz
    by_cases ez : z = y
    · simpa [p,ez] using Finset.mem_erase.mpr ⟨hxy,hx⟩
    · simpa [p,ez] using Finset.mem_erase.mpr ⟨ez,hz⟩
  have nv : ∀ i ∈ C, ∀ z ∈ X, ¬ SparseState X (M i) (M i z) → N i (p z) = M i z := by
    intro i hi z _ hn
    by_cases ez : z = y
    · subst z
      by_cases e : M i x = M i y
      · simp [N,p,r,e]
      · simp [N,p,r,(hcommon i hi e).resolve_right hn]
    by_cases ex : z = x
    · subst z
      simp [N,p,r,hn]
    · simp [N,p,ez,ex]
  by_contra no
  apply h.bad
  apply PairReduction.expand (N := N) p px nv
  apply h.rows _ (Finset.erase_ssubset hy)
  intro D hD hsize
  apply marker_of_intersect (M := M) hx (Finset.erase_subset y X)
    (fun _ _ _ _ e => by simp [N,e]) (h.test D hD hsize)
  intro i hi ni j hj nj
  have of_right {g} (hg : SparseState X (M g) (M g x)) :
      N g x = M g y := by simp [N,r,hg]
  have of_left {g} (hg : ¬ SparseState X (M g) (M g x)) :
      N g x = M g x := by simp [N,r,hg]
  have cross {l m} (hl : l ∈ D) (hm : m ∈ D)
      (nl : ∃ z ∈ X.erase y, z ≠ x ∧ N l z = N l x)
      (nm : ∃ z ∈ X.erase y, z ≠ x ∧ N m z = N m x)
      (sl : SparseState X (M l) (M l x)) (sm : ¬ SparseState X (M m) (M m x)) :
      ∃ z ∈ X, M l z = N l x ∧ M m z = N m x := by
    rw [of_right sl,of_left sm] at *
    by_contra hn
    have ne : M m x ≠ M m y := fun e => hn ⟨y,hy,rfl,e.symm⟩
    obtain ⟨u,hu,ux,eu⟩ := nl
    obtain ⟨v,hv,vx,ev⟩ := nm
    have hu' := Finset.mem_erase.mp hu
    have hv' := Finset.mem_erase.mp hv
    exact no ⟨l,hD hl,m,hD hm,sl,(hcommon m (hD hm) ne).resolve_left sm,
      ⟨u,hu'.2,hu'.1,by simpa only [N,if_neg ux] using eu⟩,
      ⟨v,hv'.2,vx,by simpa only [N,if_neg vx] using ev⟩,
      fun z hz ez fz => hn ⟨z,hz,ez,fz⟩⟩
  by_cases si : SparseState X (M i) (M i x)
  · by_cases sj : SparseState X (M j) (M j x)
    · exact ⟨y,hy,(of_right si).symm,(of_right sj).symm⟩
    · exact cross hi hj ni nj si sj
  · by_cases sj : SparseState X (M j) (M j x)
    · obtain ⟨z,hz,ez,fz⟩ := cross hj hi nj ni sj si
      exact ⟨z,hz,fz,ez⟩
    · exact ⟨x,hx,(of_left si).symm,(of_left sj).symm⟩

/-- A minimum nonsingleton state supplies a pair to which the preceding
reduction applies. The witnesses it produces force that state to have size two. -/
theorem First.pair_of_unblocked {α β : Type} [DecidableEq α] {X : Finset α}
    {C : Finset β} {M : β → α → Fin 4}
    (h : First X C M) (hthree : ∀ i ∈ C, Three X (M i))
    (hun : ∀ i ∈ C, ∀ a, ¬ Blocked X C M i a) :
    ∃ i ∈ C, ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ M i x = M i y ∧
      (∀ z ∈ X, M i z = M i x → z = x ∨ z = y) ∧
      ∃ j ∈ C, ∃ k ∈ C, SparseState X (M j) (M j x) ∧ SparseState X (M k) (M k y) ∧
      (∃ u ∈ X, u ≠ y ∧ M j u = M j y) ∧ (∃ v ∈ X, v ≠ x ∧ M k v = M k x) ∧
      ∀ z ∈ X, M j z = M j y → M k z ≠ M k x := by
  classical
  let S := (C ×ˢ (Finset.univ : Finset (Fin 4))).filter
    (fun t => ¬ SparseState X (M t.1) t.2)
  let A := fun (t : β × Fin 4) => X.filter fun z => M t.1 z = t.2
  have sne : S.Nonempty := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < C.card by have := h.size; omega)
    obtain ⟨a,_,_,_,_,_,ha,_⟩ := hthree i hi
    exact ⟨(i,a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,ha⟩⟩
  obtain ⟨⟨i,a⟩,hmem,hmin⟩ := Finset.exists_min_image S (fun t => (A t).card) sne
  have hi := (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1
  have hns : ¬ SparseState X (M i) a := (Finset.mem_filter.mp hmem).2
  unfold SparseState at hns
  push Not at hns
  obtain ⟨x,hx,y,hy,ex,ey,hxy⟩ := hns
  have common : ∀ u ∈ X, M i u = a → ∀ v ∈ X, M i v = a →
      ∀ j ∈ C, M j u ≠ M j v →
        SparseState X (M j) (M j u) ∨ SparseState X (M j) (M j v) := by
    intro u hu eu v hv ev j hj ne
    have cr {z w : α} (hz : z ∈ X) (ez : M i z = a) (hw : w ∈ X) (ew : M i w = a)
        (diff : M j z ≠ M j w) (hz' : ¬ SparseState X (M j) (M j z)) :
        Crosses X (M i) a (M j) (M j z) := by
      refine ⟨⟨z,hz,ez,rfl⟩,?_⟩
      by_contra hn
      have sub : A (j,M j z) ⊂ A (i,a) := by
        constructor
        · intro t ht
          obtain ⟨ht',et⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨ht', Classical.byContradiction
            fun hne => hn ⟨t,ht',hne,et⟩⟩
        · intro hsub
          exact diff (Finset.mem_filter.mp
            (hsub (show w ∈ A (i,a) from Finset.mem_filter.mpr ⟨hw,ew⟩))).2.symm
      have mem : (j,M j z) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩,hz'⟩
      exact Nat.not_lt.mpr (hmin _ mem) (Finset.card_lt_card sub)
    by_cases ns : SparseState X (M j) (M j u)
    · exact Or.inl ns
    right
    by_contra nt
    exact hun i hi a ⟨j,hj,_,_,ne,cr hu eu hv ev ne ns,cr hv ev hu eu ne.symm nt⟩
  obtain ⟨j,hj,k,hk,sj,sk,uj,vk,disj⟩ := h.disjoint_at_pair hx hy hxy (common x hx ex y hy ey)
  refine ⟨i,hi,x,hx,y,hy,hxy,ex.trans ey.symm,?_,j,hj,k,hk,sj,sk,uj,vk,disj⟩
  intro z hz e
  · have ez := e.trans ex
    by_cases zx : z = x
    · exact Or.inl zx
    by_cases zy : z = y
    · exact Or.inr zy
    have same {l : β} {p q : α} (hl : l ∈ C) (hp : p ∈ X)
        (ep : M i p = a) (hq : q ∈ X) (neq : z ≠ q)
        (sp : SparseState X (M l) (M l q)) (ns : ∃ w ∈ X, w ≠ p ∧ M l w = M l p) :
        M l z = M l p := by
      by_contra ne
      rcases common z hz ez p hp ep l hl ne with sz|st
      · exact neq (sp z hz q hq ((hthree l hl).unique sz sp) rfl)
      · obtain ⟨w,hw,wp,ew⟩ := ns
        exact wp (st w hw p hp ew rfl)
    exact (disj z hz (same hj hy ey hx zx sj uj) (same hk hx ex hy zy sk vk)).elim

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Spanning -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

namespace PairReduction

/-- A cut separating x,y from a state and another separating the class
of y from that same state together allow x to join the class of y. -/
theorem extend_cut {α : Type} {X : Finset α} {s t : α → Bool}
    {x y z : α} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hn : Noncross X t s) {d : Bool} (tx : t x = d) (ty : t y = d)
    (tz : t z = !d) (sy : s y = d) (sz : s z = !d) :
    ∃ r, (r = s ∨ r = t) ∧ r x = d ∧
      (∀ u ∈ X, s u = d → r u = d) ∧
      (∀ u ∈ X, s u = !d → t u = !d → r u = !d) := by
  by_cases ex : s x = d
  · exact ⟨s,Or.inl rfl,ex,fun _ _ h => h,fun _ _ h _ => h⟩
  refine ⟨t,Or.inr rfl,tx,?_,fun _ _ _ h => h⟩
  intro u hu su
  by_contra eu
  cases d
  · simp at tz sz ex eu
    exact hn z hz u hu x hx y hy tz eu tx ty sz su ex sy
  · simp at tz sz ex eu
    exact hn y hy x hx u hu z hz ty tx eu tz sy ex su sz

theorem merge_pair {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {D : Finset β} {M : β → α → Fin 4} {i j : β}
    (hi : i ∈ D) (hj : j ∈ D) {x y : α} (hx : x ∈ X) (hy : y ∈ X)
    (he : M i x = M i y) (hp : ∀ z ∈ X, M i z = M i x → z = x ∨ z = y)
    (hs : SparseState X (M j) (M j x))
    (ns : ∀ p ∈ X, ∀ q ∈ X, M j p = M j q → M j p ≠ M j x → M j p ≠ M j y →
      M i p = M i q)
    (hd : Compatible X D M) : Compatible X D (mergeAt M j x (M j y)) := by
  obtain ⟨H,hnc,hsep⟩ := hd
  let K : Set (α → Bool) := {s | s ∈ H ∨ ThinCut X s}
  refine ⟨K,?_,?_⟩
  · intro r hr t ht
    rcases hr with hr|hr
    · rcases ht with ht|ht
      · exact hnc r hr t ht
      · exact thin_noncross_right ht
    · exact thin_noncross_left hr
  intro k hk a b hab
  by_cases kj : k = j
  · subst k
    let N := mergeAt M j x (M j y) j
    have orig {z c} (hz : z ∈ X) (ne : c ≠ M j y) (ez : N z = c) :
        M j z = c ∧ M j z ≠ M j x := by
      by_cases zx : z = x
      · exact (ne (ez.symm.trans (by simp [N,mergeAt,zx]))).elim
      · have e : M j z = c := by simpa [N,mergeAt,zx] using ez
        exact ⟨e,fun h => zx (hs z hz x hx h rfl)⟩
    have same {z} (hz : z ∈ X) (ne : N z ≠ M j y) {u} (hu : u ∈ X) (e : N u = N z) :
        M i u = M i z := by
      have h₁ := orig hu ne e
      have h₂ := orig hz ne rfl
      exact ns u hu z hz (h₁.1.trans h₂.1.symm) h₁.2 (fun h => ne (h₁.1.symm.trans h))
    have away {z} (hz : z ∈ X) (ne : N z ≠ M j y) : M i z ≠ M i x := by
      intro e
      rcases hp z hz e with rfl|rfl <;> exact ne (by simp [N,mergeAt])
    have here {z} (e : N z = M j y) : z = x ∨ M j z = M j y := by
      by_cases zx : z = x
      · exact Or.inl zx
      · exact Or.inr (by simpa [N,mergeAt,zx] using e)
    obtain ⟨s,hsH,hsepS⟩ := hsep j hj a b hab
    by_cases ea : M j y = a
    · subst a
      by_cases hb : ∃ z ∈ X, N z = b
      · obtain ⟨z,hz,rfl⟩ := hb
        obtain ⟨t,htH,hsepT⟩ := hsep i hi _ _ (away hz hab.symm).symm
        obtain ⟨r,hr,rx,hu,hv⟩ := extend_cut hx hy hz (hnc t htH s hsH)
          (d := true) ((hsepT x hx).1 rfl) ((hsepT y hy).1 he.symm)
          ((hsepT z hz).2 rfl) ((hsepS y hy).1 rfl) ((hsepS z hz).2 (orig hz hab.symm rfl).1)
        refine ⟨r, Or.inl (hr.elim (fun e => e.symm ▸ hsH) (fun e => e.symm ▸ htH)),?_⟩
        intro u huX
        constructor
        · intro e
          rcases here e with rfl|h
          · exact rx
          · exact hu u huX ((hsepS u huX).1 h)
        · intro e
          exact hv u huX ((hsepS u huX).2 (orig huX hab.symm e).1)
            ((hsepT u huX).2 (same hz hab.symm huX e))
      · exact ⟨fun _ => true, Or.inr ⟨false,by simp⟩,
          fun z hz => ⟨fun _ => rfl,fun e => (hb ⟨z,hz,e⟩).elim⟩⟩
    by_cases eb : M j y = b
    · subst b
      by_cases ha : ∃ z ∈ X, N z = a
      · obtain ⟨z,hz,rfl⟩ := ha
        obtain ⟨t,htH,hsepT⟩ := hsep i hi _ _ (away hz hab)
        obtain ⟨r,hr,rx,hu,hv⟩ := extend_cut hx hy hz (hnc t htH s hsH)
          (d := false) ((hsepT x hx).2 rfl) ((hsepT y hy).2 he.symm)
          ((hsepT z hz).1 rfl) ((hsepS y hy).2 rfl) ((hsepS z hz).1 (orig hz hab rfl).1)
        refine ⟨r, Or.inl (hr.elim (fun e => e.symm ▸ hsH) (fun e => e.symm ▸ htH)),?_⟩
        intro u huX
        constructor
        · intro e
          exact hv u huX ((hsepS u huX).1 (orig huX hab e).1)
            ((hsepT u huX).1 (same hz hab huX e))
        · intro e
          rcases here e with rfl|h
          · exact rx
          · exact hu u huX ((hsepS u huX).2 h)
      · exact ⟨fun _ => false, Or.inr ⟨true,by simp⟩,
          fun z hz => ⟨fun e => (ha ⟨z,hz,e⟩).elim,fun _ => rfl⟩⟩
    exact ⟨s,Or.inl hsH,fun z hz => ⟨fun e => (hsepS z hz).1 (orig hz (Ne.symm ea) e).1,
      fun e => (hsepS z hz).2 (orig hz (Ne.symm eb) e).1⟩⟩
  · rw [merge_other _ _ _ _ kj]
    obtain ⟨s,hs',hsep'⟩ := hsep k hk a b hab
    exact ⟨s,Or.inl hs',hsep'⟩

end PairReduction

theorem exists_spanning {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    (h : First X C M) (hc : 10 ≤ C.card) {i j : β} (hi : i ∈ C) (hj : j ∈ C)
    {x y : α} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (he : M i x = M i y) (hp : ∀ z ∈ X, M i z = M i x → z = x ∨ z = y)
    (hs : SparseState X (M j) (M j x)) :
    ∃ p ∈ X, ∃ q ∈ X, M j p = M j q ∧ M j p ≠ M j x ∧ M j p ≠ M j y ∧ M i p ≠ M i q := by
  by_contra hn
  have ns : ∀ p ∈ X, ∀ q ∈ X, M j p = M j q → M j p ≠ M j x → M j p ≠ M j y →
      M i p = M i q := by
    intro p hup q huq e ne nf
    exact Classical.byContradiction fun n => hn ⟨p,hup,q,huq,e,ne,nf,n⟩
  have ne : M j y ≠ M j x := fun e => hxy (hs x hx y hy rfl e)
  have hk := merger_bound h hj hx (fun z hz e => hs z hz x hx e rfl)
    (Finset.mem_image_of_mem (M j) hy) ne (Finset.erase_subset i (C.erase j)) (by
      intro k hk
      obtain ⟨ki,hk⟩ := Finset.mem_erase.mp hk
      obtain ⟨kj,hk⟩ := Finset.mem_erase.mp hk
      exact PairReduction.merge_pair (Finset.mem_erase.mpr ⟨ki.symm,hi⟩)
        (Finset.mem_erase.mpr ⟨kj.symm,hj⟩) hx hy he hp hs ns (h.erase hk))
  have := Finset.card_erase_add_one hj
  have hlow : (C.erase j).card ≤ ((C.erase j).erase i).card + 1 := by
    by_cases e : i ∈ C.erase j
    · exact (Finset.card_erase_add_one e).symm.le
    · simp [e]
  omega

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Finish -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states
namespace FinalSplit

/-- A state which cuts the pair x,y cannot cut any further block of i. -/
theorem whole {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {i j : β} (hi : i ∈ C)
    {x y u : α} (hx : x ∈ X) (hy : y ∈ X) (hu : u ∈ X)
    (hxy : M i x = M i y) (hua : M i u ≠ M i x)
    (hd : M j x ≠ M j y) (e : M j u = M j y)
    (hn : ¬ Blocked X C M j (M j y)) :
    ∀ z ∈ X, M i z = M i u → M j z = M j y := by
  intro z hz ez
  by_contra he
  exact hn ⟨i, hi, M i u, M i x, hua, ⟨⟨u, hu, e, rfl⟩, z, hz, he, ez⟩,
    ⟨y, hy, rfl, hxy.symm⟩, x, hx, hd, rfl⟩

def Spans {α : Type} (X : Finset α) (f g : α → Fin 4) (x y : α) : Prop :=
  ∃ p ∈ X, ∃ q ∈ X, g p = g q ∧ g p ≠ g x ∧ g p ≠ g y ∧ f p ≠ f q

/-- A state spanning two blocks outside a and b must meet the given third
block c and the sole remaining block. Name its two witnesses accordingly. -/
theorem orient {α : Type} {X : Finset α} {f g : α → Fin 4}
    {x y : α} {a b c : Fin 4} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : ∀ z ∈ X, f z = a → z = x ∨ z = y)
    (hb : ∀ z ∈ X, f z = b → g z = g y)
    (he : Spans X f g x y) :
    ∃ p ∈ X, ∃ q ∈ X, f p = c ∧ f q ≠ a ∧ f q ≠ b ∧ f q ≠ c ∧
        g p = g q ∧ g p ≠ g x ∧ g p ≠ g y := by
  obtain ⟨p,hp,q,hq,epq,epx,epy,fpq⟩ := he
  have outside {z} (hz : z ∈ X) (ez : g p = g z) : f z ≠ a ∧ f z ≠ b := by
    constructor
    · intro ea
      rcases ha z hz ea with ex | ey
      · exact epx (ez.trans (congrArg g ex))
      · exact epy (ez.trans (congrArg g ey))
    · exact fun eb => epy (ez.trans (hb z hz eb))
  obtain ⟨pa,pb⟩ := outside hp rfl
  obtain ⟨qa,qb⟩ := outside hq epq
  by_cases pc : f p = c
  · exact ⟨p,hp,q,hq,pc,qa,qb,fun qc => fpq (pc.trans qc.symm),epq,epx,epy⟩
  have qc := (((Bridge.four _ _ _ _ ab ac pa.symm bc pb.symm (Ne.symm pc) (f q)).resolve_left qa).resolve_left
    qb).resolve_right fpq.symm
  exact ⟨q,hq,p,hp,qc,pa,pb,pc,epq.symm,
    fun t => epx (epq.trans t), fun t => epy (epq.trans t)⟩

/-- The two spanning states cannot both contain the same taxon of the
fourth block. That would make two different k-states cross the j-state. -/
theorem fourth {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {i j k : β} (hi : i ∈ C) (hk : k ∈ C)
    (hn : ∀ l ∈ C, ∀ a, ¬ Blocked X C M l a) (hj : j ∈ C)
    {x p q r w : α} (hx : x ∈ X) (hp : p ∈ X) (hq : q ∈ X)
    (hr : r ∈ X) (hw : w ∈ X)
    (jpq : M j p = M j q) (jpx : M j p ≠ M j x) (jpr : M j p ≠ M j r)
    (kpx : M k p = M k x) (krw : M k r = M k w) (krx : M k r ≠ M k x)
    (iwq : M i w = M i q) (irq : M i r ≠ M i q) :
    ∀ z ∈ X, M i z = M i r → M k z = M k r := by
  have kqr : M k q ≠ M k r := by
    intro eq
    exact hn j hj (M j p) ⟨k,hk,M k r,M k x,krx,
      ⟨⟨q,hq,jpq.symm,eq⟩,r,hr,jpr.symm,rfl⟩,⟨p,hp,rfl,kpx⟩,x,hx,jpx.symm,rfl⟩
  intro z hz iz
  by_contra kz
  exact hn k hk (M k r) ⟨i,hi,M i r,M i q,irq,
    ⟨⟨r,hr,rfl,rfl⟩,z,hz,kz,iz⟩,⟨w,hw,krw.symm,iwq⟩,q,hq,kqr,rfl⟩

/-- Any cut varying within b has the same value on the remaining blocks.
The state of k through x connects the first and third blocks, and that of
j through p connects the third and fourth. -/
theorem forced {α β : Type} {X : Finset α} {D : Finset β}
    {M : β → α → Fin 4} (hd : Compatible X D M)
    {i j k : β} (hi : i ∈ D) (hj : j ∈ D) (hk : k ∈ D)
    {x p q : α} (hx : x ∈ X) (hp : p ∈ X) (hq : q ∈ X)
    {b c e f : Fin 4} (ab : M i x ≠ b) (ac : M i x ≠ c) (bc : b ≠ c)
    (pc : M i p = c) (qa : M i q ≠ M i x) (qb : M i q ≠ b) (qc : M i q ≠ c)
    (jpq : M j p = M j q) (jpe : M j p ≠ e)
    (kpx : M k p = M k x) (kxf : M k x ≠ f)
    (je : ∀ z ∈ X, M i z = b → M j z = e)
    (kf : ∀ z ∈ X, M i z = b → M k z = f) :
    Exposes X D M (stateCut (M i) b) := by
  obtain ⟨H,hnc,hsep⟩ := hd
  apply expose_state hnc hsep
  intro s hs u hu v hv iu iv hne z hz w hw iz iw
  have di : Bridge.Divides X s (M i) b := ⟨u,hu,v,hv,iu,iv,hne⟩
  have dj : Bridge.Divides X s (M j) e := ⟨u,hu,v,hv,je u hu iu,je v hv iv,hne⟩
  have dk : Bridge.Divides X s (M k) f := ⟨u,hu,v,hv,kf u hu iu,kf v hv iv,hne⟩
  have sxp := Bridge.same hnc (hsep _ hk) hs dk hx hp kpx.symm kxf
  have spq := Bridge.same hnc (hsep _ hj) hs dj hp hq jpq jpe
  have chain (t : α) (ht : t ∈ X) (it : M i t ≠ b) : s t = s x := by
    have step {w : α} (hw : w ∈ X) := Bridge.same hnc (hsep _ hi) hs di ht hw
    rcases Bridge.four _ _ _ _ ab ac qa.symm bc qb.symm qc.symm (M i t)
      with ta | tb | tc | td
    · exact step hx ta it
    · exact (it tb).elim
    · exact (step hp (tc.trans pc.symm) it).trans sxp.symm
    · exact (step hq td it).trans (sxp.trans spq).symm
  exact (chain z hz iz).trans (chain w hw iw).symm

/-- Choose orientations of the two spanning states. The split of b is
available for any compatible subfamily containing i, j and k. -/
theorem fixed {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (hn : ∀ l ∈ C, ∀ a, ¬ Blocked X C M l a)
    {i j k : β} (hi : i ∈ C) (hj : j ∈ C) (hk : k ∈ C) {x y : α}
    (hx : x ∈ X) (ha : ∀ z ∈ X, M i z = M i x → z = x ∨ z = y)
    {b c : Fin 4} (ab : M i x ≠ b) (ac : M i x ≠ c) (bc : b ≠ c)
    (he : ∀ z ∈ X, M i z = b → M j z = M j y)
    (hf : ∀ z ∈ X, M i z = c → M k z = M k x)
    (sj : Spans X (M i) (M j) x y) (sk : Spans X (M i) (M k) y x)
    {D : Finset β} (di : i ∈ D) (dj : j ∈ D) (dk : k ∈ D) (hd : Compatible X D M) :
    Exposes X D M (stateCut (M i) b) := by
  obtain ⟨p,hp,q,hq,pc,qa,qb,qc,jpq,jpx,jpy⟩ := orient ab ac bc ha he sj
  obtain ⟨r,hr,w,hw,rb,wa,wc,wb,krw,_,krx⟩ :=
    orient ac ab bc.symm (fun z hz t => (ha z hz t).symm) hf sk
  have wq := (((Bridge.four _ _ _ _ ab ac qa.symm bc qb.symm qc.symm
    (M i w)).resolve_left wa).resolve_left wb).resolve_left wc
  have rq : M i r ≠ M i q := fun eq => qb (eq.symm.trans rb)
  have jpr : M j p ≠ M j r := fun eq => jpy (eq.trans (he r hr rb))
  have kpx := hf p hp pc
  have allr := fourth hi hk hn hj hx hp hq hr hw jpq jpx jpr kpx krw krx wq rq
  exact forced hd di dj dk hx hp hq ab ac bc pc qa qb qc jpq jpy kpx krx.symm he
    (fun z hz eq => allr z hz (eq.trans rb.symm))

/-- A state whose split is exposed whenever three specified columns are
retained cannot be nonsingleton in a first failure with ten or more columns. -/
theorem sparse_of_fixed {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    (h : First X C M) (hc : 10 ≤ C.card) {i j k : β}
    (hi : i ∈ C) (hj : j ∈ C) (hk : k ∈ C) (h3 : Three X (M i)) {a : Fin 4}
    (fixed_split : ∀ {D : Finset β}, i ∈ D → j ∈ D → k ∈ D → Compatible X D M →
      Exposes X D M (stateCut (M i) a)) : SparseState X (M i) a := by
  by_contra ha
  have sub := (Finset.erase_subset k ((C.erase i).erase j)).trans
    ((Finset.erase_subset j (C.erase i)).trans (Finset.erase_subset i C))
  have bound := exposure_bound h hi h3 ha sub (by
    intro l hl
    obtain ⟨lk,hl'⟩ := Finset.mem_erase.mp hl
    obtain ⟨lj,hl''⟩ := Finset.mem_erase.mp hl'
    obtain ⟨li,hlC⟩ := Finset.mem_erase.mp hl''
    exact fixed_split (Finset.mem_erase.mpr ⟨li.symm,hi⟩) (Finset.mem_erase.mpr ⟨lj.symm,hj⟩)
      (Finset.mem_erase.mpr ⟨lk.symm,hk⟩) (h.erase hlC))
  have h₁ := Finset.card_erase_add_one hi
  have h₂ := Finset.pred_card_le_card_erase (s := C.erase i) (a := j)
  have h₃ := Finset.pred_card_le_card_erase (s := (C.erase i).erase j) (a := k)
  omega

end FinalSplit

/-- The two disjoint crossing states pick out two different blocks of the
minimal column. Both splits are forced, but only one block can be sparse. -/
theorem First.unblocked_impossible {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4} (h : First X C M)
    (hc : 10 ≤ C.card) (hthree : ∀ i ∈ C, Three X (M i))
    (hn : ∀ i ∈ C, ∀ a, ¬ Blocked X C M i a) : False := by
  obtain ⟨i,hi,x,hx,y,hy,hxy,e,ha,j,hj,k,hk,sx,sy,
    ⟨u,hu,uy,ju⟩,⟨v,hv,vx,kv⟩,disj⟩ := h.pair_of_unblocked hthree hn
  have ha' (z : α) (hz : z ∈ X) (ez : M i z = M i y) : z = y ∨ z = x :=
    (ha z hz (ez.trans e.symm)).symm
  have jxy : M j x ≠ M j y := fun eq => disj x hx eq rfl
  have kyx : M k y ≠ M k x := disj y hy rfl
  have ua : M i u ≠ M i x := by
    intro eu
    have ux := (ha u hu eu).resolve_right uy
    exact jxy ((congrArg (M j) ux).symm.trans ju)
  have va : M i v ≠ M i y := by
    intro ev
    have vy := (ha' v hv ev).resolve_right vx
    exact kyx ((congrArg (M k) vy).symm.trans kv)
  have allu := FinalSplit.whole hi hx hy hu e ua jxy ju (hn j hj _)
  have allv := FinalSplit.whole hi hy hx hv e.symm va kyx kv (hn k hk _)
  have uv : M i u ≠ M i v := fun eq => disj u hu ju (allv u hu eq)
  have sj := exists_spanning h hc hi hj hx hy hxy e ha sx
  have sk := exists_spanning h hc hi hk hy hx hxy.symm e.symm ha' sy
  have su : SparseState X (M i) (M i u) :=
    FinalSplit.sparse_of_fixed h hc hi hj hk (hthree i hi)
      (FinalSplit.fixed hn hi hj hk hx ha ua.symm (fun t => va (t.symm.trans e))
        uv allu allv sj sk)
  have sv : SparseState X (M i) (M i v) :=
    FinalSplit.sparse_of_fixed h hc hi hk hj (hthree i hi)
      (FinalSplit.fixed hn hi hk hj hy ha' va.symm (fun t => ua (t.symm.trans e.symm))
        uv.symm allv allu sk sj)
  exact uv ((hthree i hi).unique su sv)

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Dense -/

namespace Bio.perfect_phylogeny_local_obstructions_four_states
open Finset

namespace Dense

private theorem outside {α : Type} {X : Finset α} {s : α → Bool} {b : Bool} {x : α}
    (hx : x ∈ X) (hn : x ∉ shore X s b) : x ∈ shore X s (!b) := by
  have hne : s x ≠ b := fun e => hn (mem_filter.mpr ⟨hx, e⟩)
  exact mem_filter.mpr ⟨hx, by cases b <;> simpa using hne⟩

/-- A cut separating two points on a shore has a strictly smaller shore
inside it, obtained by orienting the cut away from any exterior point. -/
private theorem inside {α : Type} {X : Finset α} {s t : α → Bool} {b : Bool}
    {u v x : α} (h : Noncross X s t) (hu : u ∈ shore X s b) (hv : v ∈ shore X s b)
    (hx : x ∈ shore X s (!b)) (tu : t u = true) (tv : t v = false) :
    shore X t (!(t x)) ⊂ shore X s b := by
  constructor
  · intro y hy
    obtain ⟨hy', ty⟩ := mem_filter.mp hy
    by_contra hn
    have heq := h.opposite_eq hu hv tu tv (outside hy' hn) hx
    simp [heq] at ty
  · intro hn
    have heq := (mem_filter.mp (hn hu)).2.trans (mem_filter.mp (hn hv)).2.symm
    simp [tu, tv] at heq

/-- When a state meets both shores of a cut, either shore containing
another label contains a whole state that is itself a shore of some cut. -/
theorem pure_shore {α : Type} {X : Finset α} {H : Set (α → Bool)} {c : α → Fin 4}
    (hnc : ∀ s ∈ H, ∀ t ∈ H, Noncross X s t)
    (hd : ∀ a d : Fin 4, a ≠ d → ∃ s ∈ H, Separates X c a d s)
    {s : α → Bool} (hs : s ∈ H) {b : Bool} {x y u : α}
    (hx : x ∈ shore X s (!b)) (hy : y ∈ shore X s b) (hu : u ∈ shore X s b)
    (he : c y = c x) (hne : c u ≠ c x) :
    ∃ w ∈ shore X s b, ∃ t ∈ H, ∃ d : Bool, shore X t d ⊆ shore X s b ∧
      ∀ z ∈ X, c z = c w ↔ z ∈ shore X t d := by
  classical
  have hxX := (mem_filter.mp hx).1
  have hxout : x ∉ shore X s b := by
    intro hx'
    have e := (mem_filter.mp hx').2
    simp [(mem_filter.mp hx).2] at e
  let whole (Z : Finset α) := ∃ w ∈ Z, ∀ z ∈ X, c z = c w → z ∈ Z
  let candidates := (shore X s b).powerset.filter fun Z =>
    (∃ t ∈ H, ∃ d, Z = shore X t d) ∧ whole Z
  have initial : candidates.Nonempty := by
    obtain ⟨t, ht, hp⟩ := hd _ _ hne
    have sub := inside (hnc s hs t ht) hu hy hx
      ((hp _ (mem_filter.mp hu).1).1 rfl) ((hp _ (mem_filter.mp hy).1).2 he)
    rw [(hp x hxX).2 rfl, Bool.not_false] at sub
    exact ⟨shore X t true, mem_filter.mpr ⟨mem_powerset.mpr sub.1, ⟨t, ht, true, rfl⟩, u,
      mem_filter.mpr ⟨(mem_filter.mp hu).1, (hp _ (mem_filter.mp hu).1).1 rfl⟩,
      fun z hz e => mem_filter.mpr ⟨hz, (hp z hz).1 e⟩⟩⟩
  obtain ⟨Z, hZ, hmin⟩ := exists_min_image candidates Finset.card initial
  obtain ⟨hsub, ⟨t, ht, d, rfl⟩, w, hw, hwhole⟩ := mem_filter.mp hZ
  have sub := mem_powerset.mp hsub
  refine ⟨w, sub hw, t, ht, d, sub, ?_⟩
  intro z hz
  refine ⟨hwhole z hz, ?_⟩
  intro hz'
  by_contra hzw
  -- A second label supplies a smaller shore. It contains all occurrences
  -- of one of the two labels, whichever lies opposite x.
  obtain ⟨q, hq, hp⟩ := hd _ _ hzw
  have hwin := (mem_filter.mp hw).1
  have smaller := inside (hnc t ht q hq) hz' hw (outside hxX (fun h => hxout (sub h)))
    ((hp z hz).1 rfl) ((hp w hwin).2 rfl)
  have hwit : whole (shore X q (!(q x))) := by
    cases qx : q x
    · exact ⟨z, mem_filter.mpr ⟨hz, (hp z hz).1 rfl⟩,
        fun v hv ev => mem_filter.mpr ⟨hv, (hp v hv).1 ev⟩⟩
    · exact ⟨w, mem_filter.mpr ⟨hwin, (hp w hwin).2 rfl⟩,
        fun v hv ev => mem_filter.mpr ⟨hv, (hp v hv).2 ev⟩⟩
  exact (Nat.not_le_of_lt (card_lt_card smaller))
    (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans smaller.1 sub),
      ⟨q, hq, _, rfl⟩, hwit⟩))

theorem leaf {α β : Type} {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    {H : Set (α → Bool)} {i : β} (hi : i ∈ C)
    (hnc : ∀ s ∈ H, ∀ t ∈ H, Noncross X s t)
    (hd : ∀ i ∈ C, ∀ a d : Fin 4, a ≠ d → ∃ s ∈ H, Separates X (M i) a d s)
    {s : α → Bool} (hs : s ∈ H) {b : Bool} {x y u : α}
    (hx : x ∈ shore X s (!b)) (hy : y ∈ shore X s b) (hu : u ∈ shore X s b)
    (he : M i y = M i x) (hne : M i u ≠ M i x) :
    ∃ w ∈ X, M i w ≠ M i x ∧ (∀ z ∈ X, M i z = M i w → s z = b) ∧
      Exposes X C M (stateCut (M i) (M i w)) := by
  obtain ⟨w, hw, t, ht, d, hsub, hstate⟩ := pure_shore hnc (hd i hi) hs hx hy hu he hne
  have hside : ∀ z ∈ X, M i z = M i w → s z = b :=
    fun z hz e => (mem_filter.mp (hsub ((hstate z hz).mp e))).2
  refine ⟨w, (mem_filter.mp hw).1, ?_, hside, expose_state hnc hd ?_⟩
  · intro e
    have sx := hside _ (mem_filter.mp hx).1 e.symm
    simp [(mem_filter.mp hx).2] at sx
  · intro r hr p hp q hq ep eq hdiff v hv z hz nv nz
    have hp' := (hstate p hp).mp ep
    have hq' := (hstate q hq).mp eq
    have hv' := outside hv (fun h => nv ((hstate v hv).mpr h))
    have hz' := outside hz (fun h => nz ((hstate z hz).mpr h))
    cases rp : r p <;> cases rq : r q
    · exact (hdiff (rp.trans rq.symm)).elim
    · exact (hnc t ht r hr).opposite_eq hq' hp' rq rp hv' hz'
    · exact (hnc t ht r hr).opposite_eq hp' hq' rp rq hv' hz'
    · exact (hdiff (rp.trans rq.symm)).elim

theorem double_count {α β : Type} (A : Finset α) (J : Finset β)
    (P : β → α → Prop) [∀ j, DecidablePred (P j)] {m : ℕ}
    (hl : ∀ j ∈ J, 2 ≤ (A.filter (P j)).card)
    (hu : ∀ a ∈ A, (J.filter (fun j => P j a)).card ≤ m) :
    J.card * 2 ≤ A.card * m := by
  calc
    J.card * 2 = ∑ _j ∈ J, 2 := by simp
    _ ≤ ∑ j ∈ J, (A.filter (P j)).card := sum_le_sum hl
    _ = ∑ a ∈ A, (J.filter (fun j => P j a)).card := by
      simp_rw [card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ ≤ ∑ _a ∈ A, m := sum_le_sum hu
    _ = A.card * m := by simp

end Dense

/-- A blocked class in a column with no singleton leaves only three labels
to supply two leaves at each omission retaining the column and its blocker. -/
theorem no_block_dense {α β : Type} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    (h : First X C M) (hk : 10 ≤ C.card) {i : β} (hi : i ∈ C) (h3 : Three X (M i))
    (hd : ∀ t ∈ X, ¬ SparseState X (M i) (M i t)) {a : Fin 4}
    (hb : Blocked X C M i a) : False := by
  classical
  obtain ⟨g, hg, p, q, hpq,
    ⟨⟨x, hx, xa, xp⟩, u, hu, ua, up⟩, ⟨y, hy, ya, yq⟩, v, hv, va, vq⟩ := hb
  let J := (C.erase i).erase g
  let A := (univ : Finset (Fin 4)).erase a
  let P := fun j z => ¬ SparseState X (M i) z ∧ Exposes X (C.erase j) M (stateCut (M i) z)
  have hl (j : β) (hj : j ∈ J) : 2 ≤ (A.filter (P j)).card := by
    obtain ⟨hjg, hj'⟩ := mem_erase.mp hj
    obtain ⟨hji, hjC⟩ := mem_erase.mp hj'
    have hi' := mem_erase.mpr ⟨hji.symm, hi⟩
    have hg' := mem_erase.mpr ⟨hjg.symm, hg⟩
    obtain ⟨H, hnc, hsep⟩ := h.erase hjC
    obtain ⟨s, hs, hcut⟩ := hsep g hg' p q hpq
    have ex : x ∈ shore X s true := mem_filter.mpr ⟨hx, (hcut x hx).1 xp⟩
    have ey : y ∈ shore X s false := mem_filter.mpr ⟨hy, (hcut y hy).2 yq⟩
    have eu : u ∈ shore X s true := mem_filter.mpr ⟨hu, (hcut u hu).1 up⟩
    have ev : v ∈ shore X s false := mem_filter.mpr ⟨hv, (hcut v hv).2 vq⟩
    obtain ⟨w, hw, nw, sw, ew⟩ := Dense.leaf hi' hnc hsep hs (b := true) ey ex eu
      (xa.trans ya.symm) (fun e => ua (e.trans ya))
    obtain ⟨z, hz, nz, sz, ez⟩ := Dense.leaf hi' hnc hsep hs (b := false) ex ey ev
      (ya.trans xa.symm) (fun e => va (e.trans xa))
    apply one_lt_card.mpr
    refine ⟨M i w, mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_univ _⟩, hd _ hw, ew⟩,
      M i z, mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_univ _⟩, hd _ hz, ez⟩, ?_⟩
    · exact fun e => nw (e.trans ya.symm)
    · exact fun e => nz (e.trans xa.symm)
    · exact fun e => Bool.noConfusion ((sw w hw rfl).symm.trans (sz w hw e))
  have hupp (z : Fin 4) (_hz : z ∈ A) : (J.filter fun j => P j z).card ≤ 5 := by
    by_cases hn : SparseState X (M i) z
    · simp [P, hn]
    · refine exposure_bound h hi h3 hn ?_ (fun _ hj => (mem_filter.mp hj).2.2)
      exact fun j hj => (mem_erase.mp (mem_erase.mp (mem_filter.mp hj).1).2).2
  have hcount := Dense.double_count A J P hl hupp
  have hA : A.card = 3 := by simp [A]
  have hJ : 8 ≤ J.card := by
    have h₁ := card_erase_add_one hi
    have h₂ := pred_card_le_card_erase (s := C.erase i) (a := g)
    unfold J
    omega
  omega

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Conclusion -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

theorem First.small_columns {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (h : First X C M) : C.card ≤ 9 := by
  classical
  by_contra! hk
  have many : ∀ i ∈ C, Three X (M i) := fun _ hi => three_nonsingletons h hk hi
  refine h.unblocked_impossible hk many ?_
  intro i hi a hb
  by_cases hs : ∃ t ∈ X, SparseState X (M i) (M i t)
  · obtain ⟨t,ht,hs⟩ := hs
    exact no_block_singleton h hk hi (many i hi) ht hs hb
  push Not at hs
  exact no_block_dense h hk hi (many i hi) hs hb

theorem First.row_budget {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (h : First X C M) {n : ℕ}
    (hc : ∀ i ∈ C, (Singles X (M i)).card ≤ n) : X.card ≤ C.card * n := by
  classical
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul C (fun i => Singles X (M i)) n hc)
  intro x hx
  obtain ⟨i,hi,hs⟩ := singleton_required h.bad (fun _ hY => h.row hY)
    (fun _ hi => h.erase hi) (le_trans (by decide) h.size) hx
  exact mem_biUnion.mpr ⟨i,hi,mem_singles.mpr ⟨hx,fun u hu v hv eu ev =>
    (hs u hu eu).trans (hs v hv ev).symm⟩⟩

/-- Unconditional and independent of the two external finite computations. -/
theorem finite_reduction {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (ht : LocalTest X C M 5) (hn : ¬ Compatible X C M) :
    ∃ k n : ℕ, 6 ≤ k ∧ k ≤ 9 ∧ n ≤ 2 * k ∧ ∃ N : Fin k → Fin n → Fin 4,
    LocalTest univ univ N 5 ∧ ¬ Compatible univ univ N := by
  classical
  obtain ⟨Y,_,D,_,N,h⟩ := minimal_failure ht hn
  have bound := h.row_budget (fun _ hi => singles_le h hi)
  exact ⟨D.card,Y.card,h.size,h.small_columns,by omega,pad h.test h.bad⟩

theorem First.twelve_rows {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} (h : First X C M) (he : EightTest) : X.card ≤ 12 := by
  classical
  have full := eight_full he X C
  by_cases hs : C.card ≤ 6
  · have bound := h.row_budget (fun _ hi => singles_le h hi)
    omega
  by_cases hk : C.card = 7
  · exact seven_bound h hk full
  have h₃ (i) (hi : i ∈ C) : Three X (M i) :=
    three_nonsingletons_of_full_arity h (by omega) hi full
  have bound : X.card ≤ C.card * 1 := by
    apply h.row_budget
    intro i hi
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu,su⟩ := mem_singles.mp hu
    obtain ⟨hv,sv⟩ := mem_singles.mp hv
    exact su u hu v hv rfl ((h₃ i hi).unique sv su)
  have := h.small_columns
  omega

def Sufficient (k : ℕ) : Prop :=
  ∀ {α β : Type} (X : Finset α) (C : Finset β) (M : β → α → Fin 4),
    Compatible X C M ↔ LocalTest X C M k

theorem lower_bound (k : ℕ) (h : Sufficient k) : 5 ≤ k := by
  by_contra! hk
  obtain ⟨M,hl,hn⟩ := sharp
  exact hn ((h _ _ M).mpr fun D hs hd => hl D hs (by omega))

/-- Both finite inputs are explicit premises. No search output is imported as an axiom. -/
theorem five_suffices (he : EightTest) (ht : TwelveTest) : Sufficient 5 := by
  intro α β X C M
  constructor
  · intro hc D hD _
    exact hc.restrict (Subset.refl _) hD
  · intro hl
    by_contra hn
    obtain ⟨Y,_,D,_,N,h⟩ := minimal_failure hl hn
    exact h.bad (twelve_small ht h (h.twelve_rows he) h.small_columns)

/-- The exact locality threshold, conditional only on the two specified finite tests. -/
theorem exact_threshold (he : EightTest) (ht : TwelveTest) :
    Sufficient 5 ∧ ∀ k, Sufficient k → 5 ≤ k :=
  ⟨five_suffices he ht, lower_bound⟩

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Hierarchy -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

/-- Rooted trees with taxa at the leaves, represented by their descendant sets.
The parent of a nonroot vertex is its least strict superset. -/
structure Hierarchy {α : Type} (X : Finset α) (F : Finset (Finset α)) : Prop where
  root : X ∈ F
  leaves : ∀ x ∈ X, ({x} : Finset α) ∈ F
  sub : ∀ U ∈ F, U ⊆ X
  live : ∀ U ∈ F, X.Nonempty → U.Nonempty
  nested : ∀ U ∈ F, ∀ V ∈ F, ∀ x ∈ U, x ∈ V → U ⊆ V ∨ V ⊆ U

def ClusterSep {α : Type} (X : Finset α) (F : Finset (Finset α)) (c : α → Fin 4) : Prop :=
  ∀ a b : Fin 4, a ≠ b → ∃ U ∈ F,
    ((∀ x ∈ X, c x = a → x ∈ U) ∧ (∀ x ∈ X, c x = b → x ∉ U)) ∨
    ((∀ x ∈ X, c x = b → x ∈ U) ∧ (∀ x ∈ X, c x = a → x ∉ U))

def ConnectedClass {α : Type} (F : Finset (Finset α)) (P : Finset α → Prop) : Prop :=
  ∀ U ∈ F, ∀ V ∈ F, P U → P V → ∃ W ∈ F, U ⊆ W ∧ V ⊆ W ∧
    ∀ Z ∈ F, Z ⊆ W → (U ⊆ Z ∨ V ⊆ Z) → P Z

def TreeDisplay {α β : Type} (X : Finset α) (C : Finset β) (M : β → α → Fin 4) : Prop :=
  ∃ F : Finset (Finset α), Hierarchy X F ∧ ∀ i ∈ C, ∃ g : Finset α → Fin 4,
    (∀ x ∈ X, g {x} = M i x) ∧ ∀ a, ConnectedClass F (fun U => g U = a)

def PartialLabels {α : Type} (X : Finset α) (F : Finset (Finset α)) (c : α → Fin 4)
    (P : Fin 4 → Finset α → Prop) : Prop :=
  (∀ x ∈ X, P (c x) {x}) ∧ (∀ a, ConnectedClass F (P a)) ∧
    ∀ U ∈ F, ∀ a b, P a U → P b U → a = b

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## TreeBuild -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

namespace TreeBuild

/-- The side of a cut away from the chosen root taxon. -/
def far {α : Type} (X : Finset α) (z : α) (s : α → Bool) : Finset α :=
  X.filter fun x => s x ≠ s z

/-- Two rooted sides with a common point must be nested. A failure of
nesting would supply two more points, and the root supplies the fourth. -/
theorem nesting {α : Type} {X : Finset α} {z : α} {s t : α → Bool}
    (hz : z ∈ X) (hn : Noncross X s t) :
    far X z s ⊆ far X z t ∨ far X z t ⊆ far X z s ∨ Disjoint (far X z s) (far X z t) := by
  by_cases st : far X z s ⊆ far X z t
  · exact Or.inl st
  by_cases ts : far X z t ⊆ far X z s
  · exact Or.inr (Or.inl ts)
  refine Or.inr (Or.inr ?_)
  by_contra nd
  obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp nd
  obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp st
  obtain ⟨w,hw,hw'⟩ := Finset.not_subset.mp ts
  obtain ⟨ux,su⟩ := mem_filter.mp hu
  obtain ⟨_,tu⟩ := mem_filter.mp hu'
  obtain ⟨vx,sv⟩ := mem_filter.mp hv
  obtain ⟨wx,tw⟩ := mem_filter.mp hw
  have tv : t v = t z := by
    by_contra ne
    exact hv' (mem_filter.mpr ⟨vx,ne⟩)
  have sw : s w = s z := by
    by_contra ne
    exact hw' (mem_filter.mpr ⟨wx,ne⟩)
  cases sz : s z <;> cases tz : t z <;>
    simp only [sz,tz,Bool.not_eq_false,Bool.not_eq_true] at su sv sw tu tv tw
  · exact hn u ux v vx w wx z hz su sv sw sz tu tv tw tz
  · exact hn v vx u ux z hz w wx sv su sz sw tv tu tz tw
  · exact hn w wx z hz u ux v vx sw sz su sv tw tz tu tv
  · exact hn z hz w wx v vx u ux sz sw sv su tz tw tv tu

/-- Keep the whole set, the pendant clusters and all nonempty sides
oriented away from the root taxon. -/
def keep {α : Type} (X : Finset α) (z : α) (H : Set (α → Bool)) (U : Finset α) : Prop :=
  U = X ∨ (∃ x, U = {x}) ∨ (U.Nonempty ∧ ∃ s ∈ H, U = far X z s)

theorem build {α β : Type} {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    {z : α} (hz : z ∈ X) (h : Compatible X C M) :
    ∃ F : Finset (Finset α), Hierarchy X F ∧ ∀ i ∈ C, ClusterSep X F (M i) := by
  classical
  obtain ⟨H,hn,hd⟩ := h
  let F := X.powerset.filter (keep X z H)
  have root : X ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),Or.inl rfl⟩
  have sub (U : Finset α) (hU : U ∈ F) : U ⊆ X :=
    mem_powerset.mp (mem_filter.mp hU).1
  refine ⟨F,⟨root,?_,sub,?_,?_⟩,?_⟩
  · intro x hx
    exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
      Or.inr (Or.inl ⟨x,rfl⟩)⟩
  · intro U hU hne
    rcases (mem_filter.mp hU).2 with rfl | ⟨x,rfl⟩ | ⟨hu,_⟩
    · exact hne
    · exact singleton_nonempty x
    · exact hu
  · intro U hU V hV x hx hx'
    rcases (mem_filter.mp hU).2 with rfl | ⟨u,rfl⟩ | ⟨_,s,hs,rfl⟩
    · exact Or.inr (sub _ hV)
    · exact Or.inl (singleton_subset_iff.mpr ((mem_singleton.mp hx) ▸ hx'))
    rcases (mem_filter.mp hV).2 with rfl | ⟨v,rfl⟩ | ⟨_,t,ht,rfl⟩
    · exact Or.inl (sub _ hU)
    · exact Or.inr (singleton_subset_iff.mpr ((mem_singleton.mp hx') ▸ hx))
    rcases nesting hz (hn s hs t ht) with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact (disjoint_left.mp e hx hx').elim
  · intro i hi a b hab
    obtain ⟨s,hs,sep⟩ := hd i hi a b hab
    by_cases ne : (far X z s).Nonempty
    · have mem : far X z s ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
        Or.inr (Or.inr ⟨ne,s,hs,rfl⟩)⟩
      refine ⟨_,mem,?_⟩
      cases sz : s z
      · left
        constructor
        · intro x hx e
          exact mem_filter.mpr ⟨hx,by simp [sz,(sep x hx).1 e]⟩
        · intro x hx e hm
          exact (mem_filter.mp hm).2 (((sep x hx).2 e).trans sz.symm)
      · right
        constructor
        · intro x hx e
          exact mem_filter.mpr ⟨hx,by simp [sz,(sep x hx).2 e]⟩
        · intro x hx e hm
          exact (mem_filter.mp hm).2 (((sep x hx).1 e).trans sz.symm)
    · -- If the far side is empty, the root separates the other label
      -- from a label with no observed taxon.
      refine ⟨X,root,?_⟩
      cases sz : s z
      · right
        refine ⟨fun _ hx _ => hx,?_⟩
        intro x hx e _
        exact ne ⟨x,mem_filter.mpr ⟨hx,by simp [sz,(sep x hx).1 e]⟩⟩
      · left
        refine ⟨fun _ hx _ => hx,?_⟩
        intro x hx e _
        exact ne ⟨x,mem_filter.mpr ⟨hx,by simp [sz,(sep x hx).2 e]⟩⟩

end TreeBuild

/-- Orient compatible cuts at a taxon and adjoin the root and leaves. -/
theorem hierarchy_of_compatible {α β : Type} {X : Finset α} {C : Finset β} {M : β → α → Fin 4}
    (h : Compatible X C M) :
    ∃ F : Finset (Finset α), Hierarchy X F ∧ ∀ i ∈ C, ClusterSep X F (M i) := by
  by_cases he : X.Nonempty
  · obtain ⟨z,hz⟩ := he
    exact TreeBuild.build hz h
  refine ⟨{X},⟨mem_singleton_self _,?_,?_,?_,?_⟩,?_⟩
  · intro x hx
    exact (he ⟨x,hx⟩).elim
  · intro U hu
    exact (mem_singleton.mp hu).subset
  · intro U _ hne
    exact (he hne).elim
  · intro U hu V hv x _ _
    exact Or.inl ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm).subset
  · intro i _ a b _
    exact ⟨X,mem_singleton_self _,Or.inl ⟨fun _ hx _ => hx,fun x hx => (he ⟨x,hx⟩).elim⟩⟩

/-- Each cluster has two orientations as an edge cut. A crossing would
give overlapping clusters with neither contained in the other. -/
theorem compatible_of_hierarchy {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} {F : Finset (Finset α)}
    (h : Hierarchy X F) (hc : ∀ i ∈ C, ClusterSep X F (M i)) : Compatible X C M := by
  classical
  let H : Set (α → Bool) :=
    {s | ∃ U ∈ F, ∃ d : Bool, ∀ x ∈ X, s x = d ↔ x ∈ U}
  refine ⟨H,?_,?_⟩
  · rintro s ⟨U,hu,d,hs⟩ t ⟨V,hv,e,ht⟩ x hx y hy z hz w hw sx sy sz sw tx ty tz tw
    have pick (p q : Bool) : ∃ u ∈ X, s u = p ∧ t u = q := by
      cases p <;> cases q
      · exact ⟨w,hw,sw,tw⟩
      · exact ⟨z,hz,sz,tz⟩
      · exact ⟨y,hy,sy,ty⟩
      · exact ⟨x,hx,sx,tx⟩
    obtain ⟨u,ux,su,tu⟩ := pick d e
    rcases h.nested U hu V hv u ((hs u ux).mp su) ((ht u ux).mp tu) with hUV | hVU
    · obtain ⟨v,vx,sv,tv⟩ := pick d (!e)
      have eq := (ht v vx).mpr (hUV ((hs v vx).mp sv))
      simp [eq] at tv
    · obtain ⟨v,vx,sv,tv⟩ := pick (!d) e
      have eq := (hs v vx).mpr (hVU ((ht v vx).mp tv))
      simp [eq] at sv
  · intro i hi a b hab
    obtain ⟨U,hu,hab'⟩ := hc i hi a b hab
    rcases hab' with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact ⟨fun x => decide (x ∈ U),⟨U,hu,true,fun x _ => by simp⟩,
        fun x hx => ⟨fun e => decide_eq_true (ha x hx e),fun e => decide_eq_false (hb x hx e)⟩⟩
    · refine ⟨fun x => decide (x ∉ U),⟨U,hu,false,fun x _ => by simp⟩,?_⟩
      intro x hx
      exact ⟨fun e => decide_eq_true (ha x hx e),fun e => by simp [hb x hx e]⟩

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Hulls -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

/-- A vertex of the state hull has a descendant carrying that state and is
below every cluster containing all the leaves of the state. -/
def stateHull {α : Type} (X : Finset α) (F : Finset (Finset α)) (c : α → Fin 4)
    (a : Fin 4) (U : Finset α) : Prop :=
  (∃ x ∈ U, c x = a) ∧
    ∀ W ∈ F, (∀ x ∈ X, c x = a → x ∈ W) → U ⊆ W

/-- The clusters that contain an observed state form a chain. A smallest
one by cardinality is the common ancestor used by its hull. -/
theorem Hierarchy.least_cover {α : Type} {X : Finset α} {F : Finset (Finset α)}
    (h : Hierarchy X F) {c : α → Fin 4} {a : Fin 4} {x : α} (hx : x ∈ X) (he : c x = a) :
    ∃ T ∈ F, (∀ y ∈ X, c y = a → y ∈ T) ∧
      ∀ W ∈ F, (∀ y ∈ X, c y = a → y ∈ W) → T ⊆ W := by
  classical
  let A := F.filter fun (W : Finset α) => ∀ y ∈ X, c y = a → y ∈ W
  have hA : A.Nonempty := ⟨X,mem_filter.mpr ⟨h.root,fun _ hy _ => hy⟩⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image A Finset.card hA
  obtain ⟨ht,hcov⟩ := mem_filter.mp hT
  refine ⟨T,ht,hcov,?_⟩
  intro W hw hw'
  rcases h.nested T ht W hw x (hcov _ hx he) (hw' _ hx he) with hle | hle
  · exact hle
  · have heq := eq_of_subset_of_card_le hle (hmin W (mem_filter.mpr ⟨hw,hw'⟩))
    exact heq.ge

theorem Hierarchy.hull_connected {α : Type} {X : Finset α} {F : Finset (Finset α)}
    (h : Hierarchy X F) (c : α → Fin 4) (a : Fin 4) :
    ConnectedClass F (stateHull X F c a) := by
  intro U hU V _ hu hv
  obtain ⟨⟨x,hx,ex⟩,hu⟩ := hu
  obtain ⟨⟨y,hy,ey⟩,hv⟩ := hv
  obtain ⟨T,hT,hcov,hmin⟩ := h.least_cover (h.sub U hU hx) ex
  refine ⟨T,hT,hu _ hT hcov,hv _ hT hcov,?_⟩
  intro Z _ hZT hbelow
  refine ⟨?_,fun W hw hw' => hZT.trans (hmin W hw hw')⟩
  rcases hbelow with hle | hle
  · exact ⟨x,hle hx,ex⟩
  · exact ⟨y,hle hy,ey⟩

/-- A separating cluster contains one state hull and is disjoint from
the other. Hence these partial labels cannot conflict. -/
theorem ClusterSep.partialLabels {α : Type} {X : Finset α} {F : Finset (Finset α)}
    {c : α → Fin 4} (sep : ClusterSep X F c) (h : Hierarchy X F) :
    PartialLabels X F c (stateHull X F c) := by
  refine ⟨?_,h.hull_connected c,?_⟩
  · intro x hx
    exact ⟨⟨x,mem_singleton_self _,rfl⟩,
      fun _ _ hc => singleton_subset_iff.mpr (hc x hx rfl)⟩
  intro U hU a b ha hb
  by_contra ne
  obtain ⟨⟨x,hx,ex⟩,ha⟩ := ha
  obtain ⟨⟨y,hy,ey⟩,hb⟩ := hb
  obtain ⟨W,hW,⟨inc,exc⟩ | ⟨inc,exc⟩⟩ := sep a b ne
  · exact exc y (h.sub U hU hy) ey (ha W hW inc hy)
  · exact exc x (h.sub U hU hx) ex (hb W hW inc hx)

theorem cluster_hulls {α : Type} {X : Finset α} {F : Finset (Finset α)}
    {c : α → Fin 4} (h : Hierarchy X F) (sep : ClusterSep X F c) :
    ∃ P, PartialLabels X F c P :=
  ⟨stateHull X F c,sep.partialLabels h⟩

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## TreeSep -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states
namespace TreeSep

/-- When a colour class contains a common ancestor of any two of its
vertices, a largest cluster of that colour contains all the others. -/
private theorem top_cluster {α : Type} {T : Finset (Finset α)}
    {L : Finset α → Fin 4} {a : Fin 4}
    (hne : ∃ U ∈ T, L U = a)
    (join : ∀ U ∈ T, ∀ V ∈ T, L U = a → L V = a →
      ∃ W ∈ T, U ⊆ W ∧ V ⊆ W ∧ L W = a) :
    ∃ U ∈ T, L U = a ∧ ∀ V ∈ T, L V = a → V ⊆ U := by
  obtain ⟨U,hU,hmax⟩ := exists_max_image (T.filter fun U => L U = a) Finset.card
    (filter_nonempty_iff.mpr hne)
  obtain ⟨hUT,eU⟩ := mem_filter.mp hU
  refine ⟨U,hUT,eU,?_⟩
  intro V hV eV
  obtain ⟨W,hW,hUW,hVW,eW⟩ := join U hUT V hV eU eV
  have e := eq_of_subset_of_card_le hUW (hmax W (mem_filter.mpr ⟨hW,eW⟩))
  exact e.symm ▸ hVW

end TreeSep

/-- Connected vertex labels separate every pair of states by a cluster.
For nested highest vertices the inner cluster cannot contain a leaf
of the outer label, since its path to the outer vertex passes through
the inner vertex. -/
theorem tree_to_hierarchy {α : Type} {X : Finset α} {F : Finset (Finset α)}
    {c : α → Fin 4} {g : Finset α → Fin 4} (h : Hierarchy X F)
    (he : ∀ x ∈ X, g {x} = c x)
    (hc : ∀ a, ConnectedClass F (fun U => g U = a)) : ClusterSep X F c := by
  have top (d : Fin 4) (hd : ∃ x ∈ X, c x = d) :
      ∃ U ∈ F, g U = d ∧ ∀ y ∈ X, c y = d → y ∈ U := by
    obtain ⟨x,hx,ex⟩ := hd
    have init : ∃ U ∈ F, g U = d := ⟨{x}, h.leaves x hx, (he x hx).trans ex⟩
    obtain ⟨U,hU,eU,hu⟩ := TreeSep.top_cluster init (by
      intro P hP Q hQ eP eQ
      obtain ⟨W,hW,pw,qw,hw⟩ := hc d P hP Q hQ eP eQ
      exact ⟨W,hW,pw,qw,hw W hW (Subset.refl _) (Or.inl pw)⟩)
    exact ⟨U,hU,eU, fun y hy ey =>
      singleton_subset_iff.mp (hu {y} (h.leaves y hy) ((he y hy).trans ey))⟩
  have exclude {U V : Finset α} {d : Fin 4} (hU : U ∈ F) (hV : V ∈ F)
      (eU : g U = d) (nV : g V ≠ d) (sub : V ⊆ U) :
      ∀ y ∈ X, c y = d → y ∉ V := by
    intro y hy ey hyV
    obtain ⟨W,hW,uw,_,hw⟩ := hc d U hU {y} (h.leaves y hy) eU ((he y hy).trans ey)
    exact nV (hw V hV (Subset.trans sub uw) (Or.inr (singleton_subset_iff.mpr hyV)))
  intro a b hab
  by_cases ha : ∃ x ∈ X, c x = a
  · by_cases hb : ∃ x ∈ X, c x = b
    · obtain ⟨U,hU,eU,hu⟩ := top a ha
      obtain ⟨V,hV,eV,hv⟩ := top b hb
      by_cases sub : V ⊆ U
      · exact ⟨V,hV,Or.inr ⟨hv,exclude hU hV eU (fun e => hab (e.symm.trans eV)) sub⟩⟩
      refine ⟨U,hU,Or.inl ⟨hu,?_⟩⟩
      intro x hx ex hxU
      have uv := (h.nested U hU V hV x hxU (hv x hx ex)).resolve_right sub
      exact exclude hV hU eV (fun e => hab (eU.symm.trans e)) uv x hx ex hxU
    · exact ⟨X,h.root,Or.inl ⟨fun _ hx _ => hx,fun x hx ex _ => hb ⟨x,hx,ex⟩⟩⟩
  · exact ⟨X,h.root,Or.inr ⟨fun _ hx _ => hx,fun x hx ex _ => ha ⟨x,hx,ex⟩⟩⟩

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Fill -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states
namespace Extension

theorem chain {α : Type} {X : Finset α} {F : Finset (Finset α)}
    (h : Hierarchy X F) (hx : X.Nonempty) {T A B : Finset α} (ht : T ∈ F)
    (ha : A ∈ F) (hb : B ∈ F) (ea : T ⊆ A) (eb : T ⊆ B) : A ⊆ B ∨ B ⊆ A := by
  obtain ⟨x,hm⟩ := h.live T ht hx
  exact h.nested A ha B hb x (ea hm) (eb hm)

theorem join_paths {α : Type} {X : Finset α} {F : Finset (Finset α)}
    (h : Hierarchy X F) (hx : X.Nonempty) {P : Finset α → Prop} {T : Finset α}
    (ht : T ∈ F) (paths : ∀ U ∈ F, P U → ∃ W ∈ F, U ⊆ W ∧ T ⊆ W ∧
      ∀ Z ∈ F, Z ⊆ W → (U ⊆ Z ∨ T ⊆ Z) → P Z) : ConnectedClass F P := by
  intro U hu V hv pu pv
  obtain ⟨A,ha,ua,ta,pa⟩ := paths U hu pu
  obtain ⟨B,hb,vb,tb,pb⟩ := paths V hv pv
  rcases chain h hx ht ha hb ta tb with ab | ba
  · refine ⟨B,hb,ua.trans ab,vb,?_⟩
    rintro Z hz zb (uz | vz)
    · rcases chain h hx hu hz ha uz ua with za | az
      · exact pa Z hz za (.inl uz)
      · exact pb Z hz zb (.inr (ta.trans az))
    · exact pb Z hz zb (.inl vz)
  · refine ⟨A,ha,ua,vb.trans ba,?_⟩
    rintro Z hz za (uz | vz)
    · exact pa Z hz za (.inl uz)
    · rcases chain h hx hv hz hb vz vb with zb | bz
      · exact pb Z hz zb (.inl vz)
      · exact pa Z hz za (.inr (tb.trans bz))

theorem grow {α : Type} {X : Finset α} {F : Finset (Finset α)}
    {c : α → Fin 4} {P : Fin 4 → Finset α → Prop}
    (h : Hierarchy X F) (hx : X.Nonempty) (hp : PartialLabels X F c P)
    {L R T : Finset α} {a : Fin 4} (hr : R ∈ F) (ht : T ∈ F)
    (lt' : L ⊆ T) (tr : T ⊆ R) (pt : P a T)
    (free : ∀ U ∈ F, L ⊆ U → U ⊆ R → ∀ b, P b U → b = a) :
    PartialLabels X F c (fun b U => P b U ∨ (b = a ∧ L ⊆ U ∧ U ⊆ R)) := by
  refine ⟨fun x hx' => .inl (hp.1 x hx'), ?_, ?_⟩
  · intro b
    by_cases e : b = a
    · subst b
      apply join_paths h hx ht
      rintro U hu (pu | ⟨_,lu,ur⟩)
      · obtain ⟨W,hw,uw,tw,pw⟩ := hp.2.1 a U hu T ht pu pt
        exact ⟨W,hw,uw,tw,fun Z hz zw uz => .inl (pw Z hz zw uz)⟩
      · refine ⟨R,hr,ur,tr,?_⟩
        intro Z _ zr uz
        exact .inr ⟨rfl,uz.elim lu.trans lt'.trans,zr⟩
    · simpa only [e,false_and,or_false] using (hp.2.1 b)
  · rintro U hu b d (pb | ⟨rfl,lu,ur⟩) (pd | ⟨rfl,lu',ur'⟩)
    · exact hp.2.2 U hu b d pb pd
    · exact free U hu lu' ur' b pb
    · exact (free U hu lu ur d pd).symm
    · rfl

theorem interval {α : Type} {X : Finset α} {F : Finset (Finset α)} {c : α → Fin 4}
    {P : Fin 4 → Finset α → Prop} (h : Hierarchy X F) (hx : X.Nonempty)
    (hp : PartialLabels X F c P) {V : Finset α} (_hv : V ∈ F) (free : ¬ ∃ b, P b V) :
    ∃ L R T : Finset α, ∃ a : Fin 4, R ∈ F ∧ T ∈ F ∧ L ⊆ T ∧ T ⊆ R ∧ P a T ∧
      (∀ U ∈ F, L ⊆ U → U ⊆ R → ∀ b, P b U → b = a) ∧
      ∃ Y ∈ F, L ⊆ Y ∧ Y ⊆ R ∧ ¬ ∃ b, P b Y := by
  classical
  by_cases root : ∃ a, P a X
  · let K := F.filter fun U => V ⊆ U ∧ ∃ b, P b U
    have hxK : X ∈ K := mem_filter.mpr ⟨h.root,h.sub _ _hv,root⟩
    obtain ⟨T,hT,least⟩ := exists_min_image K Finset.card ⟨X,hxK⟩
    obtain ⟨ht,vt,a,pa⟩ := mem_filter.mp hT
    refine ⟨V,T,T,a,ht,ht,vt,Subset.refl _,pa,?_,V,_hv,Subset.refl _,vt,free⟩
    intro U hu vu ut b pb
    have e := eq_of_subset_of_card_le ut (least U (mem_filter.mpr ⟨hu,vu,b,pb⟩))
    exact hp.2.2 T ht b a (e ▸ pb) pa
  · let K := F.filter fun U => ∃ b, P b U
    obtain ⟨x,hx'⟩ := hx
    have hk : ({x} : Finset α) ∈ K := mem_filter.mpr ⟨h.leaves _ hx',c x,hp.1 x hx'⟩
    obtain ⟨T,hT,most⟩ := exists_max_image K Finset.card ⟨_,hk⟩
    obtain ⟨ht,a,pa⟩ := mem_filter.mp hT
    have tx := h.sub _ ht
    refine ⟨T,X,T,a,h.root,ht,Subset.refl _,tx,pa,?_,X,h.root,tx,Subset.refl _,root⟩
    intro U hu tu _ b pb
    have e := eq_of_subset_of_card_le tu (most U (mem_filter.mpr ⟨hu,b,pb⟩))
    exact hp.2.2 U hu b a pb (e ▸ pa)

end Extension

theorem complete_labels {α : Type} {X : Finset α} {F : Finset (Finset α)} {c : α → Fin 4}
    (h : Hierarchy X F) (hc : ClusterSep X F c) :
    ∃ g : Finset α → Fin 4, (∀ x ∈ X, g {x} = c x) ∧
      ∀ a, ConnectedClass F (fun U => g U = a) := by
  classical
  by_cases hx : X.Nonempty
  case neg =>
    refine ⟨fun _ => 0,fun x hm => (hx ⟨x,hm⟩).elim,?_⟩
    intro a U hu V hv pu _
    exact ⟨X,h.root,h.sub U hu,h.sub V hv,fun _ _ _ _ => pu⟩
  let gaps (P : Fin 4 → Finset α → Prop) := F.filter fun U => ¬ ∃ a, P a U
  have gap (P : Fin 4 → Finset α → Prop) (A : Finset α) : A ∈ gaps P ↔ A ∈ F ∧ ¬ ∃ a, P a A := mem_filter
  obtain ⟨P,hp⟩ := cluster_hulls h hc
  have choices : ∃ n, ∃ Q, PartialLabels X F c Q ∧ (gaps Q).card = n :=
    ⟨_,P,hp,rfl⟩
  obtain ⟨Q,hq,hmin⟩ := Nat.find_spec choices
  have total (U : Finset α) (hu : U ∈ F) : ∃ a, Q a U := by
    by_contra hfree
    obtain ⟨L,R,T,a,hr,ht,lt',tr,pt,empty,Y,hy,ly,yr,hny⟩ :=
      Extension.interval h hx hq hu hfree
    let Q' := fun b Z => Q b Z ∨ (b = a ∧ L ⊆ Z ∧ Z ⊆ R)
    have good : PartialLabels X F c Q' := Extension.grow h hx hq hr ht lt' tr pt empty
    have ltg : gaps Q' ⊂ gaps Q := by
      constructor
      · intro A ha
        obtain ⟨hm,hg⟩ := (gap Q' A).mp ha
        exact mem_filter.mpr ⟨hm,fun ⟨b,hb⟩ => hg ⟨b,Or.inl hb⟩⟩
      · intro back
        have en : Y ∈ gaps Q := mem_filter.mpr ⟨hy,hny⟩
        exact ((gap Q' Y).mp (back en)).2 ⟨a,Or.inr ⟨rfl,ly,yr⟩⟩
    exact Nat.find_min choices ((card_lt_card ltg).trans_eq hmin) ⟨Q',good,rfl⟩
  let g := fun U => if hu : U ∈ F then Classical.choose (total U hu) else (0 : Fin 4)
  have key (U) (hu : U ∈ F) : Q (g U) U := by
    simp only [g,dif_pos hu]
    exact Classical.choose_spec (total U hu)
  refine ⟨g,fun x hm => hq.2.2 _ (h.leaves x hm) _ _ (key _ (h.leaves x hm)) (hq.1 x hm),?_⟩
  intro a U hu V hv eu ev
  have pu := key U hu
  have pv := key V hv
  rw [eu] at pu
  rw [ev] at pv
  obtain ⟨W,hw,uw,vw,pw⟩ := hq.2.1 a U hu V hv pu pv
  exact ⟨W,hw,uw,vw,fun Z hz zw uz => hq.2.2 Z hz _ _ (key Z hz) (pw Z hz zw uz)⟩

theorem compatible_iff_tree {α β : Type} {X : Finset α} {C : Finset β}
    {M : β → α → Fin 4} : Compatible X C M ↔ TreeDisplay X C M := by
  constructor
  · intro h
    obtain ⟨F,hf,hc⟩ := hierarchy_of_compatible h
    exact ⟨F,hf,fun i hi => complete_labels hf (hc i hi)⟩
  · rintro ⟨F,hf,hc⟩
    refine compatible_of_hierarchy hf ?_
    intro i hi
    obtain ⟨g,he,hg⟩ := hc i hi
    exact tree_to_hierarchy hf he hg

end Bio.perfect_phylogeny_local_obstructions_four_states

/-! ## Threshold -/

open Finset
namespace Bio.perfect_phylogeny_local_obstructions_four_states

/-- The original test on trees. It quantifies over arbitrary finite sets of
taxa and columns and permits fewer than four observed states. -/
def TreeSufficient (k : ℕ) : Prop :=
  ∀ {α β : Type} (X : Finset α) (C : Finset β) (M : β → α → Fin 4),
    TreeDisplay X C M ↔ ∀ D ⊆ C, D.card ≤ k → TreeDisplay X D M

theorem tree_threshold_iff (k : ℕ) : TreeSufficient k ↔ Sufficient k := by
  unfold TreeSufficient Sufficient LocalTest
  simp only [compatible_iff_tree]

/-- A separate, unconditional equivalence to one finite range.
No external test is used in the proof of this equivalence. -/
theorem bounded_iff : TreeSufficient 5 ↔ ∀ k n : ℕ, 6 ≤ k → k ≤ 9 → n ≤ 2 * k →
    ∀ M : Fin k → Fin n → Fin 4, LocalTest univ univ M 5 → Compatible univ univ M := by
  rw [tree_threshold_iff]
  constructor
  · intro h _ _ _ _ _ M
    exact (h _ _ M).mpr
  · intro h α β X C M
    constructor
    · intro hc D hs _
      exact hc.restrict (Subset.refl _) hs
    · intro hl
      by_contra hn
      obtain ⟨k,n,hk,hk',hs,N,ht,hn'⟩ := finite_reduction hl hn
      exact hn' (h k n hk hk' hs N ht)

/-- This tree formulation is the principal conditional result of the file. -/
theorem four_state_threshold (he : EightTest) (ht : TwelveTest) :
    TreeSufficient 5 ∧ ∀ k, TreeSufficient k → 5 ≤ k :=
  ⟨(tree_threshold_iff 5).mpr (five_suffices he ht),
    fun k h => lower_bound k ((tree_threshold_iff k).mp h)⟩

/-- An alternative entry point at the level of the actual rejection-set
searches. The ranking may be any function. For the large search the replay
uses the number of binary trees displaying the proposed pivot. -/
theorem threshold_from_covers (rank : (Fin 12 → Fin 4) → ℕ)
    (small : ∀ (p : Fin 8 → Fin 4) (A : Finset (Fin 8 → Fin 4)),
      (univ.image p).card ≤ 3 → A.card = 4 → ¬ Cover.SearchCover (fun _ => 0) p A)
    (large : ∀ (p : Fin 12 → Fin 4) (A : Finset (Fin 12 → Fin 4)),
      5 ≤ A.card → A.card ≤ 8 → ¬ Cover.SearchCover rank p A) :
    TreeSufficient 5 ∧ ∀ k, TreeSufficient k → 5 ≤ k := by
  apply four_state_threshold
  · by_contra e
    obtain ⟨p,A,hp,hA,hc⟩ := Cover.eight_iff.mp e
    exact small p A hp hA hc
  · by_contra e
    obtain ⟨p,A,hp,hA,hc⟩ := (Cover.twelve_iff rank).mp e
    exact large p A hp hA hc

end Bio.perfect_phylogeny_local_obstructions_four_states

open Bio.perfect_phylogeny_local_obstructions_four_states
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.sharp
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.finite_reduction
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.seven_bound
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.eight_full
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.exact_threshold
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.compatible_iff_tree
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.bounded_iff
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.four_state_threshold
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.Binary.compatible_iff_shape
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.Cover.eight_iff
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.Cover.twelve_iff
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.threshold_from_covers
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.Binary.compute_spec
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.Binary.search_iff
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.Binary.obstruction_iff_mem
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.Cover.obstruction_relabel
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.Cover.MinimalCover.branch
#print axioms Bio.perfect_phylogeny_local_obstructions_four_states.compatible_iff_resolved
