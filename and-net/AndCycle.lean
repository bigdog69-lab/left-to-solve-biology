import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# A twelve-variable AND-net with a 24-state attractive cycle and no local negative cycle

The witness and its bit numbering are from jaykobdetar, Left to Solve biology #56.
The family of optional inputs is from woud420, #318. The proof below gives a
four-flag rank and color argument for arbitrary states. The last section proves
a lower bound of 65,536 distinct labelled Boolean maps with a common orbit.
-/

/-! Signed conjunction networks. A true sign bit means negative. -/
namespace AndCycle

abbrev State (n : ℕ) := Fin n → Bool

/-- Positive and negated inputs to a single conjunction. -/
structure Row (n : ℕ) where
  pos : List (Fin n)
  neg : List (Fin n)

abbrev Net (n : ℕ) := Fin n → Row n

def IsAnd {n : ℕ} (g : Net n) : Prop :=
  ∀ i j, j ∈ (g i).pos → j ∉ (g i).neg

def Row.value {n : ℕ} (r : Row n) (s : State n) : Bool :=
  r.pos.all s && r.neg.all (fun j => !s j)

def update {n : ℕ} (g : Net n) (s : State n) : State n :=
  fun i => (g i).value s

def flip {n : ℕ} (s : State n) (u : Fin n) : State n :=
  fun j => if j = u then !s j else s j

/-- Flipping u changes the output at v. The change is negative exactly
when the old input and old output differ, since both bits flip. -/
def Arc {n : ℕ} (g : Net n) (s : State n) (u v : Fin n) (p : Bool) : Prop :=
  update g (flip s u) v ≠ update g s v ∧ p = (s u ^^ update g s v)

/-- Walk at one fixed state. Its sign bit is the parity of its negative edges. -/
inductive Walk {n : ℕ} (g : Net n) (s : State n) : Fin n → Fin n → Bool → Prop
  | nil (u : Fin n) : Walk g s u u false
  | step {u v w : Fin n} {p q : Bool} :
      Walk g s u v p → Arc g s v w q → Walk g s u w (p ^^ q)

/-- No negative closed walk at a fixed state, including walks with repetitions. -/
def NoLocalNegative {n : ℕ} (g : Net n) : Prop :=
  ∀ (s : State n) (i : Fin n), ¬ Walk g s i i true

/-- A cyclic list of distinct states. At each state the full update is
the next state and flips exactly one bit, so this is the unique enabled
asynchronous transition. Addition of one in Fin 24 wraps at the end. -/
def Attractive24 {n : ℕ} (g : Net n) (orbit : Fin 24 → State n) : Prop :=
  Function.Injective orbit ∧ ∀ t, ∃ u,
    update g (orbit t) = orbit (t + 1) ∧ orbit (t + 1) = flip (orbit t) u

/-- Existence of a counterexample to the proposed implication. -/
def Counterexample : Prop :=
  ∃ (g : Net 12) (orbit : Fin 24 → State 12),
    IsAnd g ∧ Attractive24 g orbit ∧ NoLocalNegative g

end AndCycle

namespace AndCycle

def Row.inputs {n : ℕ} (r : Row n) (p : Bool) := if p then r.neg else r.pos

theorem satisfied {n : ℕ} {r : Row n} {s : State n} :
    r.value s = true ↔
      (∀ j ∈ r.pos, s j = true) ∧ (∀ j ∈ r.neg, s j = false) := by
  simp [Row.value, List.all_eq_true]

/-- Choose the end of the input flip at which the conjunction is true.
It agrees with the original state away from the source. -/
theorem enabled {n : ℕ} {g : Net n} {s : State n} {u v : Fin n} {p : Bool}
    (h : Arc g s u v p) :
    u ∈ (g v).inputs p ∧ ∃ t : State n, (∀ j, j ≠ u → t j = s j) ∧
      (∀ j ∈ (g v).pos, t j = true) ∧ (∀ j ∈ (g v).neg, t j = false) := by
  obtain ⟨hd, rfl⟩ := h
  have used : u ∈ (g v).pos ∨ u ∈ (g v).neg := by
    by_contra hu
    have pos : ∀ j ∈ (g v).pos, flip s u j = s j := by
      intro j hj
      exact if_neg (fun he : j = u => hu (.inl (he ▸ hj)))
    have neg : ∀ j ∈ (g v).neg, flip s u j = s j := by
      intro j hj
      exact if_neg (fun he : j = u => hu (.inr (he ▸ hj)))
    apply hd
    apply Bool.eq_iff_iff.mpr
    simp only [update, satisfied]
    exact ⟨fun ⟨a,b⟩ => ⟨fun j hj => (pos j hj).symm.trans (a j hj),
      fun j hj => (neg j hj).symm.trans (b j hj)⟩,
      fun ⟨a,b⟩ => ⟨fun j hj => (pos j hj).trans (a j hj),
      fun j hj => (neg j hj).trans (b j hj)⟩⟩
  cases hv : update g s v with
  | true =>
    have hv' := satisfied.mp (show (g v).value s = true from hv)
    refine ⟨?_, s, fun _ _ => rfl, hv'⟩
    rcases used with hp | hn
    · simpa [Row.inputs, hv'.1 u hp] using hp
    · simpa [Row.inputs, hv'.2 u hn] using hn
  | false =>
    rw [hv] at hd
    have hv' := satisfied.mp (show (g v).value (flip s u) = true from
      Bool.eq_true_of_not_eq_false hd)
    refine ⟨?_, flip s u, fun j hj => if_neg hj, hv'⟩
    rcases used with hp | hn
    · have hx : s u = false := by simpa [flip] using hv'.1 u hp
      simpa [Row.inputs, hx] using hp
    · have hx : s u = true := by simpa [flip] using hv'.2 u hn
      simpa [Row.inputs, hx] using hn

/-- Edges rise strictly in rank or preserve rank and carry the XOR of
their endpoint colors. This rules out all negative closed walks. -/
def OrderedEdge {n : ℕ} (rank : Fin n → ℕ) (color : Fin n → Bool)
    (u v : Fin n) (p : Bool) : Prop :=
  rank u ≤ rank v ∧ (rank u = rank v → p = (color u ^^ color v))

theorem rank_certificate {n : ℕ} {g : Net n} {s : State n}
    (rank : Fin n → ℕ) (color : Fin n → Bool)
    (edges : ∀ u v p, Arc g s u v p → OrderedEdge rank color u v p)
    (i : Fin n) : ¬ Walk g s i i true := by
  have walk : ∀ u v p, Walk g s u v p → OrderedEdge rank color u v p := by
    intro u v p h
    induction h with
    | nil => exact ⟨le_rfl, fun _ => (Bool.xor_self _).symm⟩
    | @step v w p q _ hq ih =>
      have e := edges _ _ _ hq
      refine ⟨le_trans ih.1 e.1, fun he => ?_⟩
      have huv := le_antisymm ih.1 (e.1.trans_eq he.symm)
      rw [ih.2 huv, e.2 (huv.symm.trans he), Bool.xor_assoc, ← Bool.xor_assoc (color v)]
      simp
  intro h
  have e := (walk _ _ _ h).2 rfl
  simp at e

end AndCycle

/-! The original witness is jaykobdetar's biology PR #56. The optional
literals in the four-block family are from woud420's PR #318. -/
namespace AndCycle

abbrev I := Fin 4
abbrev V := Fin 12
abbrev Options := Fin 16

def X (i : I) : V := ⟨i.val, by omega⟩
def A (i : I) : V := ⟨4 + 2 * i.val, by omega⟩
def B (i : I) : V := ⟨5 + 2 * i.val, by omega⟩

def block (v : V) : I :=
  ⟨if v.val < 4 then v.val else (v.val - 4) / 2, by split <;> omega⟩

def optional (o : Options) (bit : ℕ) (j : V) : List V :=
  if o.val.testBit bit then [j] else []

/-- Four independent literal switches per block. With all switches on,
the bit numbering is exactly that of the original twelve-variable witness. -/
def rule (v : V) (o : Options) : Row 12 :=
  let i := block v
  let k := i + 2
  if v = X i then ⟨[], [A k, B k]⟩
  else if v = A i then ⟨[X i], [B (i+1), A k] ++ optional o 0 (B k)⟩
  else ⟨[A i] ++ optional o 1 (X i),
        [X k] ++ optional o 2 (A k) ++ optional o 3 (B k)⟩

def family (cfg : I → Options) : Net 12 := fun v => rule v (cfg (block v))

def original : Net 12 := family (fun _ => 15)

theorem family_and (cfg : I → Options) : IsAnd (family cfg) := by
  have hall : ∀ v o j, j ∈ (rule v o).pos → j ∉ (rule v o).neg := by decide +kernel
  exact fun v j => hall v _ j

theorem allowed : ∀ v o u p, u ∈ (rule v o).inputs p → u ∈ (rule v 15).inputs p := by
  decide +kernel

theorem essentials : ∀ (i : I) (o : Options),
    X i ∈ (rule (A i) o).pos ∧ A (i+2) ∈ (rule (A i) o).neg ∧
    A i ∈ (rule (B i) o).pos ∧ X (i+2) ∈ (rule (B i) o).neg := by decide +kernel

/-- The 24 masks in #56, starting at the least mask. -/
def mask (t : Fin 24) : ℕ :=
  match t.val with
  | 0 => 57 | 1 => 59 | 2 => 123 | 3 => 115 | 4 => 243 | 5 => 227
  | 6 => 195 | 7 => 199 | 8 => 455 | 9 => 454 | 10 => 966 | 11 => 902
  | 12 => 774 | 13 => 782 | 14 => 1806 | 15 => 1804 | 16 => 3852 | 17 => 3596
  | 18 => 3084 | 19 => 3085 | 20 => 3101 | 21 => 3097 | 22 => 3129 | _ => 2105

def cycle (t : Fin 24) : State 12 := fun j => (mask t).testBit j.val

theorem distinct_states : Function.Injective cycle := by
  have h : ∀ i j : Fin 24, i ≠ j → ∃ k, cycle i k ≠ cycle j k := by decide +kernel
  intro i j he
  by_contra hn
  obtain ⟨k, hk⟩ := h i j hn
  exact hk (congrFun he k)

theorem single_flip : ∀ t : Fin 24, ∃ u : V, ∀ j, cycle (t+1) j = flip (cycle t) u j := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem row_check : ∀ t : Fin 24, ∀ v o, (rule v o).value (cycle t) = cycle (t+1) v := by
  decide +kernel

theorem family_attractive (cfg : I → Options) : Attractive24 (family cfg) cycle := by
  refine ⟨distinct_states, fun t => ?_⟩
  obtain ⟨u, hu⟩ := single_flip t
  exact ⟨u, funext (fun v => row_check t v _), funext hu⟩


/-- If blocked s i holds, the row for bᵢ has two false literals,
aᵢ and ¬xᵢ₊₂. No single flip can turn it on. -/
def blocked (s : State 12) (i : I) : Bool := s (X (i+2)) && !s (A i)

theorem no_incoming {cfg : I → Options} {s : State 12} {u : V} {i : I} {p : Bool}
    (h : Arc (family cfg) s u (B i) p) : blocked s i = false := by
  obtain ⟨_, t, hs, hp, hn⟩ := enabled h
  have hA := hp _ (essentials i (cfg (block (B i)))).2.2.1
  have hX := hn _ (essentials i (cfg (block (B i)))).2.2.2
  by_cases ha : A i = u
  · have hne : X (i+2) ≠ u := by
      rw [← ha]
      exact (show ∀ k : I, X (k+2) ≠ A k by decide +kernel) i
    rw [hs _ hne] at hX
    simp [blocked, hX]
  · rw [hs _ ha] at hA
    simp [blocked, hA]

/-- An edge from bᵢ₊₁ into aᵢ forces xᵢ and ¬aᵢ₊₂ at the original
state, so it blocks every edge into bᵢ₊₂. -/
theorem cross_block {cfg : I → Options} {s : State 12} {i : I} {p : Bool}
    (h : Arc (family cfg) s (B (i+1)) (A i) p) : blocked s (i+2) = true := by
  obtain ⟨_, t, hs, hp, hn⟩ := enabled h
  have hX := hp _ (essentials i (cfg (block (A i)))).1
  have hA := hn _ (essentials i (cfg (block (A i)))).2.1
  have hh : ∀ k : I, X k ≠ B (k+1) ∧ A (k+2) ≠ B (k+1) ∧ k+2+2 = k := by decide +kernel
  rw [hs _ (hh i).1] at hX
  rw [hs _ (hh i).2.1] at hA
  simp [blocked, (hh i).2.2, hX, hA]

/-- Only the exceptional edges bᵢ → aᵢ₋₁ change block parity.
If an even source is unblocked and its successor is blocked, no odd
source can satisfy the same condition. Put the even pair first then.
A blocked b has rank zero because it has no incoming edges. -/
def rankOf (f : I → Bool) (v : V) : ℕ :=
  let i := block v
  let evenFirst := (!f 0 && f 1) || (!f 2 && f 3)
  if v = B i ∧ f i = true then 0
  else if (i.val % 2 == 0) == evenFirst then 1 else 2

/-- Opposite blocks have opposite colors. -/
def colorOf (v : V) : Bool := (block v).val < 2

def flags (a b c d : Bool) (i : I) : Bool :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | _ => d

theorem flags_exact (f : I → Bool) : flags (f 0) (f 1) (f 2) (f 3) = f := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
    (show ∀ j : I, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide +kernel) i
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/- The remaining finite check involves four Boolean flags and the
allowed signed input locations. No truth table of states is needed. -/
set_option maxHeartbeats 3000000 in
theorem rank_table (u v : V) (p : Bool) (f : I → Bool)
    (ha : u ∈ (rule v 15).inputs p)
    (hb : ∀ i, v = B i → f i = false)
    (hc : ∀ i, u = B (i+1) → v = A i → f (i+2) = true) :
    OrderedEdge (rankOf f) colorOf u v p := by
  have table : ∀ (j k : V) (q : Bool), j ∈ (rule k 15).inputs q →
      ∀ a b c d : Bool,
      (∀ i, k = B i → flags a b c d i = false) →
      (∀ i, j = B (i+1) → k = A i → flags a b c d (i+2) = true) →
      OrderedEdge (rankOf (flags a b c d)) colorOf j k q := by
    unfold OrderedEdge
    decide +kernel
  have ht := table u v p ha (f 0) (f 1) (f 2) (f 3)
  rw [flags_exact] at ht
  exact ht hb hc

theorem family_safe (cfg : I → Options) : NoLocalNegative (family cfg) := by
  intro s
  apply rank_certificate (rankOf (blocked s)) colorOf
  intro u v p h
  apply rank_table
  · exact allowed v (cfg (block v)) u p (enabled h).1
  · rintro i rfl
    exact no_incoming h
  · rintro i rfl rfl
    exact cross_block h

theorem family_result (cfg : I → Options) :
    IsAnd (family cfg) ∧ Attractive24 (family cfg) cycle ∧ NoLocalNegative (family cfg) :=
  ⟨family_and cfg, family_attractive cfg, family_safe cfg⟩

theorem counterexample : Counterexample :=
  ⟨original, cycle, family_result (fun _ => 15)⟩


theorem diagram : ∀ i : I, block (X i) = i ∧ block (A i) = i ∧ block (B i) = i ∧
    A i ≠ X i ∧ B i ≠ X i ∧ B i ≠ A i ∧ i+2+2 = i := by decide +kernel

theorem opt_all (o : Options) (k : ℕ) (j : V) (p : V → Bool) :
    (optional o k j).all p = (!o.val.testBit k || p j) := by
  unfold optional
  cases o.val.testBit k <;> simp

/-- At a fixed point all four optional literals are redundant in each block. -/
theorem fixed_eqs {cfg : I → Options} {s : State 12} (h : update (family cfg) s = s)
    (i : I) :
    (s (X i) = (!s (A (i+2)) && !s (B (i+2)))) ∧
    (s (A i) = (s (X i) && !s (B (i+1)))) ∧
    (s (B i) = (s (A i) && !s (X (i+2)))) := by
  obtain ⟨hx, ha, hb, hax, hbx, hba, _⟩ := diagram i
  have ex := congrFun h (X i)
  have ea := congrFun h (A i)
  have eb := congrFun h (B i)
  simp [update, family, rule, hx, ha, hb, hax, hbx, hba, Row.value, opt_all] at ex ea eb
  refine ⟨ex.symm, ?_⟩
  simp only [← eb, ← ea, ← ex]
  cases s (A (i+2)) <;> cases s (B (i+2)) <;> simp

/-- A fixed point would have bᵢ = aᵢ and xᵢ = ¬aᵢ₊₂. The four
remaining conjunctions on the a bits cannot hold simultaneously. -/
theorem family_fixed_free (cfg : I → Options) (s : State 12) :
    update (family cfg) s ≠ s := by
  intro h
  have ba (i : I) : s (B i) = s (A i) := by
    have ex := (fixed_eqs h (i+2)).1
    rw [(diagram i).2.2.2.2.2.2] at ex
    rw [(fixed_eqs h i).2.2, ex]
    cases s (A i) <;> simp
  have eq (i : I) : s (A i) = (!s (A (i+2)) && !s (A (i+1))) := by
    rw [(fixed_eqs h i).2.1, (fixed_eqs h i).1, ba, ba]
    simp
  have bad : ∀ a b c d : Bool,
      a = (!c && !b) → b = (!d && !c) → c = (!a && !d) → d = (!b && !a) → False := by
    decide +kernel
  exact bad (s (A 0)) (s (A 1)) (s (A 2)) (s (A 3)) (eq 0) (eq 1) (eq 2) (eq 3)

/-- A probe turns on just the indicated variables. Each probe isolates one
optional literal while satisfying all other inputs to the probed row. -/
def probe (onBits : List V) : State 12 := fun j => decide (j ∈ onBits)

def readBits (i : I) (a b : State 12 → Bool) : ℕ :=
  (if a (probe [X i, B (i+2)]) then 0 else 1) +
  (if b (probe [A i]) then 0 else 2) +
  (if b (probe [A i, X i, A (i+2)]) then 0 else 4) +
  (if b (probe [A i, X i, B (i+2)]) then 0 else 8)

def recover (f : State 12 → State 12) (i : I) : ℕ :=
  readBits i (fun s => f s (A i)) (fun s => f s (B i))

theorem recover_family (cfg : I → Options) (i : I) :
    recover (update (family cfg)) i = (cfg i).val := by
  have h : ∀ j : I, ∀ o : Options,
      readBits j (rule (A j) o).value (rule (B j) o).value = o.val := by decide +kernel
  simp only [recover, update, family, (diagram i).2.1, (diagram i).2.2.1]
  exact h i (cfg i)

/-- Distinct assignments of the sixteen optional literals give distinct
Boolean update functions, even when the literal lists are forgotten. -/
theorem family_injective : Function.Injective (fun cfg => update (family cfg)) := by
  intro c d he
  funext i
  apply Fin.ext
  rw [← recover_family, ← recover_family]
  exact congrArg (fun f => recover f i) he


/-- At an orbit state exactly one asynchronous coordinate can change. -/
theorem unique_move {n : ℕ} {g : Net n} {orbit : Fin 24 → State n}
    (h : Attractive24 g orbit) (t : Fin 24) :
    ∃! u, update g (orbit t) u ≠ orbit t u := by
  obtain ⟨u, hu, he⟩ := h.2 t
  rw [hu, he]
  refine ⟨u, by simp [flip], ?_⟩
  intro v hv
  by_contra hne
  exact hv (if_neg hne)

/-- A lower bound on distinct labelled Boolean maps. This does not
identify networks related by relabeling or establish minimal dimension. -/
theorem many :
    ∃ nets : Fin 65536 → Net 12,
      Function.Injective (fun k => update (nets k)) ∧
      ∀ k, IsAnd (nets k) ∧ Attractive24 (nets k) cycle ∧
        NoLocalNegative (nets k) ∧ ∀ s, update (nets k) s ≠ s := by
  have hc : Fintype.card (I → Options) = 65536 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rfl
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun k => family (e k), fun _ _ h => e.injective (family_injective h), fun k => ?_⟩
  exact ⟨family_and _, family_attractive _, family_safe _, family_fixed_free _⟩

end AndCycle

#print axioms AndCycle.counterexample
#print axioms AndCycle.family_result
#print axioms AndCycle.unique_move
#print axioms AndCycle.many
