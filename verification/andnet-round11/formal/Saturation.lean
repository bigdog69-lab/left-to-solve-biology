/-
  Local preservation under saturation of conjunction networks.
  Verification for Gavin Lewis's AND-net candidate #4000, "Two auxiliary networks".
  Self-contained Lean 4.33.1 proof with no imports. Key results:
  • saturation_for_cycles transports absence of fixed points and of negative
    simple cycles through all four steps under explicit structural premises.
  • two_step and no_directed_triangle justify directed graph pruning.
  • enabled_iff, has_option and sink_witness justify the maximal independent
    set test and its private sink witnesses.

  This file does not prove the exhaustive enumeration. The premises about
  clamping, original safety, and the ordering of twin labels are explicit.
  Safe uses negative closed walks. The last section proves its equivalence
  with the absence of a simple negative cycle at the same state.
-/
namespace AndNetSaturation

variable {V : Type}

/-- F i j b means that row j requires the input i to equal b.
The literal sign is true for a positive input and false for inhibition. -/
abbrev Net (V : Type) := V → V → Bool → Prop

def Consistent (F : Net V) : Prop :=
  ∀ ⦃i j a b⦄, F i j a → F i j b → a = b

def On (F : Net V) (s : V → Bool) (j : V) : Prop :=
  ∀ ⦃i b⦄, F i j b → s i = b

def Fixed (F : Net V) (s : V → Bool) : Prop :=
  ∀ j, s j = true ↔ On F s j

def Active (F : Net V) (s : V → Bool) (i j : V) (b : Bool) : Prop :=
  F i j b ∧ ∀ ⦃k c⦄, F k j c → k ≠ i → s k = c

/-- Link the side-literal rule to the actual Boolean truth values at the
two endpoints of a cube edge. The chosen value b records the sign. -/
def setBit [DecidableEq V] (s : V → Bool) (i : V) (b : Bool) : V → Bool :=
  fun k => if k = i then b else s k

theorem active_iff [DecidableEq V] {F : Net V} (ok : Consistent F)
    (s : V → Bool) (i j : V) (b : Bool) :
    Active F s i j b ↔ On F (setBit s i b) j ∧ ¬ On F (setBit s i (!b)) j := by
  constructor
  · rintro ⟨h, side⟩
    constructor
    · intro k c lit
      by_cases e : k = i
      · subst k
        simpa [setBit] using ok h lit
      · simpa only [setBit, if_neg e] using side lit e
    · intro bad
      have u := bad h
      cases b <;> simp [setBit] at u
  · rintro ⟨good, bad⟩
    have side : ∀ ⦃k c⦄, F k j c → k ≠ i → s k = c := by
      intro k c lit e
      simpa only [setBit, if_neg e] using good lit
    refine ⟨?_, side⟩
    apply Classical.byContradiction
    intro miss
    apply bad
    intro k c lit
    by_cases e : k = i
    · subst k
      have eq : b = c := by simpa [setBit] using good lit
      exact False.elim (miss (eq.symm ▸ lit))
    · simpa only [setBit, if_neg e] using side lit e

/-- Sign multiplication with true = +1. -/
def mul (a b : Bool) : Bool := a == b

private theorem assoc (a b c : Bool) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem comm (a b : Bool) : mul a b = mul b a := by
  cases a <;> cases b <;> rfl

@[simp] private theorem mulOne (a : Bool) : mul a true = a := by cases a <;> rfl
@[simp] private theorem oneMul (a : Bool) : mul true a = a := by cases a <;> rfl

/-- Every edge of a walk must be active at this same state s. -/
inductive Walk (F : Net V) (s : V → Bool) (i : V) : V → Bool → Prop where
  | refl : Walk F s i i true
  | snoc {j k : V} {b c : Bool} :
      Walk F s i j b → Active F s j k c → Walk F s i k (mul b c)

def Safe (F : Net V) (s : V → Bool) : Prop := ∀ i, ¬ Walk F s i i false

variable {F : Net V} {s : V → Bool} {i j k p q x : V} {a b c e : Bool}

theorem Active.single (h : Active F s i j b) : Walk F s i j b := by
  simpa only [oneMul] using Walk.snoc Walk.refl h

theorem Walk.join (u : Walk F s i j a) (v : Walk F s j k b) :
    Walk F s i k (mul a b) := by
  induction v with
  | refl => simpa only [mulOne] using u
  | snoc _ h ih => rw [← assoc]; exact ih.snoc h

/- Step 1. Replace each row by the conjunction of rows along every
positive ancestry path, including the row itself. -/

inductive Up (F : Net V) (i : V) : V → Prop where
  | refl : Up F i i
  | next {j k : V} : Up F i j → F j k true → Up F i k

def closure (F : Net V) : Net V :=
  fun i x b => ∃ z, Up F z x ∧ F i z b

theorem inClosure (lit : F i x b) : closure F i x b := ⟨x, .refl, lit⟩

theorem throughParent (lit : closure F i p b) (edge : F p x true) :
    closure F i x b := by
  obtain ⟨z, anc, h⟩ := lit
  exact ⟨z, anc.next edge, h⟩

theorem closure_fixed : Fixed (closure F) s ↔ Fixed F s := by
  constructor
  · intro fix x
    constructor
    · intro hx i b h
      exact (fix x).mp hx (inClosure h)
    · intro hot
      apply (fix x).mpr
      rintro i b ⟨z, anc, lit⟩
      cases anc with
      | refl => exact hot lit
      | @next p _ path edge =>
        exact (fix p).mp (hot edge) (show closure F i p b from ⟨z, path, lit⟩)
  · intro fix x
    constructor
    · intro hx
      rintro i b ⟨z, anc, lit⟩
      suffices src : s z = true from (fix z).mp src lit
      induction anc with
      | refl => exact hx
      | @next _ y _ edge ih => exact ih ((fix y).mp hx edge)
    · intro hot
      apply (fix x).mpr
      intro i b lit
      exact hot (inClosure lit)

/-- Traverse the positive ancestry path. If the source occurs again,
restart at that later occurrence. Otherwise the next arc is active. -/
private theorem liftAlong (ok : Consistent (closure F)) {z : V}
    (lit : F i z b) (anc : Up F z x)
    (side : ∀ ⦃k c⦄, closure F k x c → k ≠ i → s k = c) :
    Walk F s i x b := by
  induction anc with
  | refl =>
    exact Active.single ⟨lit, fun ⦃_ _⦄ h ne => side (inClosure h) ne⟩
  | @next p y hp edge ih =>
    by_cases h : F i y b
    · exact Active.single ⟨h, fun ⦃_ _⦄ g ne => side (inClosure g) ne⟩
    · have path := ih (fun ⦃_ _⦄ g ne => side (throughParent g edge) ne)
      have here : Active F s p y true := by
        refine ⟨edge, ?_⟩
        intro k c g _
        apply side (inClosure g)
        intro eq
        subst k
        have sign := ok (show closure F i y b from by
          exact ⟨z, hp.next edge, lit⟩) (inClosure g)
        exact h (sign.symm ▸ g)
      simpa only [mulOne] using path.snoc here

theorem closure_reflects (ok : Consistent (closure F)) (w : Walk (closure F) s i x b) :
    Walk F s i x b := by
  induction w with
  | refl => exact .refl
  | snoc _ edge ih =>
    obtain ⟨⟨z, path, lit⟩, side⟩ := edge
    exact ih.join (liftAlong ok lit path side)

theorem closure_safe (ok : Consistent (closure F)) (h : Safe F s) :
    Safe (closure F) s :=
  fun i w => h i (closure_reflects ok w)


/- A reusable shortcut principle for Steps 2 to 4. -/

/-- Insert one literal stating that q has value e in row x. -/
def add (F : Net V) (q x : V) (e : Bool) : Net V :=
  fun i j b => F i j b ∨ (i = q ∧ j = x ∧ b = e)

def Fresh (F : Net V) (q x : V) : Prop := ∀ b, ¬ F q x b

theorem add_consistent (ok : Consistent F) (fresh : Fresh F q x) :
    Consistent (add F q x e) := by
  intro i j a b ha hb
  rcases ha with h | ⟨rfl, rfl, rfl⟩
  · rcases hb with g | ⟨rfl, rfl, rfl⟩
    · exact ok h g
    · exact False.elim (fresh _ h)
  · rcases hb with g | ⟨_, _, rfl⟩
    · exact False.elim (fresh _ g)
    · rfl

/-- If enforcing q's own equation makes the new literal redundant whenever
the old row is on, then exactly the same states are fixed points. -/
private theorem add_fixed (ne : x ≠ q)
    (implied : (s q = true ↔ On F s q) → On F s x → s q = e) :
    Fixed (add F q x e) s ↔ Fixed F s := by
  have row (i : V) : On (add F q x e) s i ↔ On F s i ∧ (i = x → s q = e) := by
    constructor
    · intro h
      refine ⟨fun ⦃_ _⦄ lit => h (.inl lit), ?_⟩
      intro eq
      exact h (.inr ⟨rfl, eq, rfl⟩)
    · rintro ⟨old, extra⟩ j b (lit | ⟨rfl, rfl, rfl⟩)
      · exact old lit
      · exact extra rfl
  have same (hq : s q = true ↔ On F s q) (i : V) :
      On (add F q x e) s i ↔ On F s i := by
    rw [row]
    exact ⟨And.left, fun h => ⟨h, fun eq => implied hq (eq ▸ h)⟩⟩
  constructor
  · intro fix i
    have hq := fix q
    rw [row] at hq
    have qok : s q = true ↔ On F s q :=
      ⟨fun h => (hq.mp h).1, fun h => hq.mpr ⟨h, fun eq => False.elim (ne eq.symm)⟩⟩
    exact (fix i).trans (same qok i)
  · intro fix i
    exact (fix i).trans (same (fix q) i).symm

/-- Whenever q → x is active, all old inputs to x are satisfied. -/
private theorem edge_cases (fresh : Fresh F q x)
    (h : Active (add F q x e) s i j b) :
    Active F s i j b ∨ (i = q ∧ j = x ∧ b = e ∧ On F s x) := by
  obtain ⟨(lit | ⟨rfl, rfl, rfl⟩), side⟩ := h
  · exact .inl ⟨lit, fun ⦃_ _⦄ g ne => side (.inl g) ne⟩
  · right
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro k c h
    apply side (.inl h)
    intro eq
    subst k
    exact fresh _ h

/-- The old incoming edges at q can bypass q when x's old row is on. -/
def Shortcut (F : Net V) (s : V → Bool) (q x : V) (e : Bool) : Prop :=
  On F s x → ∀ ⦃j b⦄, Active F s j q b → Active F s j x (mul b e)

/-- A walk can entirely bypass the final inserted edge, unless it has no
predecessor for that edge. -/
private theorem finish (cut : Shortcut F s q x e)
    (onx : On F s x) (w : Walk F s i q b) :
    (i = q ∧ b = true) ∨ Walk F s i x (mul b e) := by
  cases w with
  | refl => exact .inl ⟨rfl, rfl⟩
  | snoc path edge =>
    right
    rw [assoc]
    exact path.snoc (cut onx edge)

/-- After shortcutting, only an initial inserted arc can remain.
Keep that possibility explicit to handle the seam of a closed walk. -/
private theorem simulate (ne : x ≠ q) (fresh : Fresh F q x)
    (cut : Shortcut F s q x e) (w : Walk (add F q x e) s i j b) :
    Walk F s i j b ∨
      (i = q ∧ On F s x ∧ ∃ a, Walk F s x j a ∧ b = mul e a) := by
  induction w with
  | refl => exact .inl .refl
  | @snoc k j a b _ edge ih =>
    rcases edge_cases fresh edge with old | ⟨rfl, rfl, rfl, onx⟩
    · rcases ih with path | ⟨eq, hot, d, path, ha⟩
      · exact .inl (path.snoc old)
      · exact .inr ⟨eq, hot, mul d b, path.snoc old, by rw [ha, assoc]⟩
    · rcases ih with path | ⟨eq, hot, d, path, ha⟩
      · rcases finish cut onx path with ⟨eq, ha⟩ | done
        · exact .inr ⟨eq, onx, true, .refl, by simp [ha]⟩
        · exact .inl done
      · rcases finish cut onx path with ⟨bad, _⟩ | done
        · exact False.elim (ne bad)
        · exact .inr ⟨eq, hot, _, done, by rw [ha, assoc]⟩

theorem add_safe (ne : x ≠ q) (fresh : Fresh F q x)
    (cut : Shortcut F s q x e) (safe : Safe F s) : Safe (add F q x e) s := by
  intro i w
  rcases simulate ne fresh cut w with path | ⟨rfl, onx, d, path, hsign⟩
  · exact safe i path
  · rcases finish cut onx path with ⟨bad, _⟩ | done
    · exact ne bad
    · rw [comm, ← hsign] at done
      exact safe _ done

/- Steps 2 and 3. A single proof works for either polarity of p:
  step 2 has p negative at x, positive at q
  step 3 has p positive at x, negative at q. -/

theorem inhibit_fixed (ne : x ≠ q) (px : F p x b) (pq : F p q (!b)) :
    Fixed (add F q x false) s ↔ Fixed F s := by
  apply add_fixed ne
  intro hq hot
  cases eq : s q with
  | false => rfl
  | true =>
    have h : b = !b := (hot px).symm.trans ((hq.mp eq) pq)
    cases b <;> contradiction

theorem inhibit_safe (ok : Consistent F) (ne : x ≠ q) (fresh : Fresh F q x)
    (px : F p x b) (pq : F p q (!b)) (safe : Safe F s) :
    Safe (add F q x false) s := by
  apply add_safe ne fresh _ safe
  intro hot j c edge
  have eq : p = j := by
    apply Classical.byContradiction
    intro notEq
    have h : b = !b := (hot px).symm.trans (edge.2 pq notEq)
    cases b <;> contradiction
  subst j
  have sign := ok edge.1 pq
  have key : mul c false = b := by rw [sign]; cases b <;> rfl
  rw [key]
  exact ⟨px, fun ⦃_ _⦄ h _ => hot h⟩

/- Step 4. Extend the positive ancestry relation by one implied parent. -/

/-- Every signed input at q also occurs with that sign at x. -/
def Contained (F : Net V) (q x : V) : Prop := ∀ ⦃i b⦄, F i q b → F i x b

theorem positive_fixed (ne : x ≠ q) (inc : Contained F q x) :
    Fixed (add F q x true) s ↔ Fixed F s := by
  apply add_fixed ne
  intro hq hot
  exact hq.mpr (fun ⦃_ _⦄ h => hot (inc h))

theorem positive_safe (ne : x ≠ q) (fresh : Fresh F q x) (inc : Contained F q x)
    (safe : Safe F s) : Safe (add F q x true) s := by
  apply add_safe ne fresh _ safe
  intro hot j c edge
  rw [mulOne]
  exact ⟨inc edge.1, fun ⦃_ _⦄ h _ => hot h⟩

/- Finite iteration of the local rules. A pair may be added in any order
for negative inputs. For positive ones we choose a minimal missing source. -/

def Subnet (F H : Net V) : Prop := ∀ ⦃i x b⦄, F i x b → H i x b

def Preserves (F H : Net V) : Prop :=
  (∀ s, Fixed H s ↔ Fixed F s) ∧ (∀ s, Safe F s → Safe H s)

variable {H L : Net V}

theorem Preserves.trans (u : Preserves F L) (v : Preserves L H) : Preserves F H :=
  ⟨fun s => (v.1 s).trans (u.1 s), fun s h => v.2 s (u.2 s h)⟩

theorem Consistent.mono (ok : Consistent H) (sub : Subnet L H) : Consistent L :=
  fun ⦃_ _ _ _⦄ a b => ok (sub a) (sub b)

private theorem fresh_of (ok : Consistent H) (sub : Subnet L H)
    (endLit : H i j b) (miss : ¬ L i j b) : Fresh L i j := by
  intro c lit
  have sign := ok (sub lit) endLit
  exact miss (sign ▸ lit)

private theorem minimal (R : V → V → Prop) (ir : ∀ x, ¬R x x)
    (tr : ∀ ⦃x y z⦄, R x y → R y z → R x z) (P : V → Prop)
    (vs : List V) (someP : ∃ x ∈ vs, P x) :
    ∃ x ∈ vs, P x ∧ ∀ j ∈ vs, P j → ¬R j x := by
  induction vs with
  | nil => simp at someP
  | cons v vs ih =>
    by_cases h : ∃ x ∈ vs, P x
    · obtain ⟨y, hy, py, low⟩ := ih h
      by_cases first : P v ∧ R v y
      · refine ⟨v, .head _, first.1, ?_⟩
        intro j hj pj edge
        rcases List.mem_cons.mp hj with rfl | tail
        · exact ir _ edge
        · exact low j tail pj (tr edge first.2)
      · refine ⟨y, .tail _ hy, py, ?_⟩
        intro j hj pj edge
        rcases List.mem_cons.mp hj with rfl | tail
        · exact first ⟨pj, edge⟩
        · exact low j tail pj edge
    · obtain ⟨y, hy, py⟩ := someP
      rcases List.mem_cons.mp hy with rfl | tail
      · refine ⟨_, .head _, py, ?_⟩
        intro j hj pj edge
        rcases List.mem_cons.mp hj with rfl | tail
        · exact ir _ edge
        · exact h ⟨j, tail, pj⟩
      · exact False.elim (h ⟨y, tail, py⟩)

private theorem fill (vs : List V) (full : ∀ v, v ∈ vs)
    (sub : Subnet F H) (e : Bool)
    (unchanged : ∀ ⦃i j b⦄, H i j b → b ≠ e → F i j b)
    (step : ∀ L, Subnet F L → Subnet L H → (∃ i j, H i j e ∧ ¬L i j e) →
      ∃ i j, H i j e ∧ ¬L i j e ∧ Preserves L (add L i j e)) :
    Preserves F H := by
  let pairs := vs.flatMap (fun i => vs.map (fun j => (i,j)))
  suffices aux : ∀ (n : Nat) (xs : List (V × V)), xs.length = n →
      ∀ L, Subnet F L → Subnet L H →
      (∀ i j, H i j e → ¬ L i j e → (i,j) ∈ xs) → Preserves L H by
    apply aux pairs.length pairs rfl F (fun ⦃_ _ _⦄ h => h) sub
    intro i j _ _
    exact List.mem_flatMap.mpr ⟨i, full i, List.mem_map.mpr ⟨j, full j, rfl⟩⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs len L low high all
    by_cases any : ∃ i j, H i j e ∧ ¬L i j e
    · obtain ⟨i,j,hit,miss,ok⟩ := step L low high any
      obtain ⟨u,v,eq,_⟩ := List.eq_append_cons_of_mem (all i j hit miss)
      have lt : (u ++ v).length < n := by
        rw [← len, eq]
        simp
      apply ok.trans
      apply ih _ lt _ rfl
      · exact fun ⦃_ _ _⦄ h => .inl (low h)
      · rintro a b c (h | ⟨rfl, rfl, rfl⟩)
        · exact high h
        · exact hit
      · intro a b h no
        have mem := all a b h (fun z => no (.inl z))
        rw [eq, List.mem_append, List.mem_cons] at mem
        rcases mem with left | eq' | right
        · exact List.mem_append.mpr (.inl left)
        · cases eq'
          exact False.elim (no (.inr ⟨rfl,rfl,rfl⟩))
        · exact List.mem_append.mpr (.inr right)
    · have eq : L = H := by
        funext i j b
        apply propext
        refine ⟨fun lit => high lit, ?_⟩
        intro lit
        by_cases he : b = e
        · subst b
          exact Classical.byContradiction (fun h => any ⟨i,j,lit,h⟩)
        · exact low (unchanged lit he)
      subst L
      exact ⟨fun _ => Iff.rfl, fun _ h => h⟩

private theorem fillNegative (vs : List V) (full : ∀ v, v ∈ vs)
    (sub : Subnet F H) (ok : Consistent H)
    (same : ∀ ⦃i j⦄, H i j true → F i j true)
    (opp : ∀ ⦃q x⦄, H q x false → ¬ F q x false →
        x ≠ q ∧ ∃ p b, F p x b ∧ F p q (!b)) :
    Preserves F H := by
  apply fill vs full sub false
  · intro i j b lit ne
    cases b with
    | false => exact False.elim (ne rfl)
    | true => exact same lit
  · rintro L low high ⟨q,x,hit,miss⟩
    obtain ⟨ne,p,b,px,pq⟩ := opp hit (fun h => miss (low h))
    exact ⟨q,x,hit,miss,fun _ => inhibit_fixed ne (low px) (low pq),
      fun _ => inhibit_safe (ok.mono high) ne (fresh_of ok high hit miss) (low px) (low pq)⟩

theorem fillPositive (vs : List V) (full : ∀ v, v ∈ vs)
    (sub : Subnet F H) (ok : Consistent H)
    (same : ∀ ⦃i j⦄, H i j false → F i j false)
    (ir : ∀ j, ¬H j j true)
    (tr : ∀ ⦃i j k b⦄, H i j b → H j k true → H i k b) :
    Preserves F H := by
  apply fill vs full sub true
  · intro i j b lit ne
    cases b with
    | false => exact same lit
    | true => exact False.elim (ne rfl)
  · rintro L low high ⟨i,x,hit,miss⟩
    let R := fun i j => H i j true
    let P := fun j => H j x true ∧ ¬L j x true
    obtain ⟨q,_,⟨goal,absent⟩,first⟩ :=
      minimal R ir (fun ⦃_ _ _⦄ a b => tr a b) P vs ⟨i, full i, hit, miss⟩
    have ne : x ≠ q := by intro eq; subst x; exact ir _ goal
    have inc : Contained L q x := by
      intro j b lit
      have h := tr (high lit) goal
      cases b with
      | false => exact low (same h)
      | true =>
        exact Classical.byContradiction (fun no => first j (full j) ⟨h, no⟩ (high lit))
    exact ⟨q,x,goal,absent,fun _ => positive_fixed ne inc,
      fun _ => positive_safe ne (fresh_of ok high goal absent) inc⟩

/- The original conflict graph. A source belongs to the ancestry of
the first endpoint and inhibits a row in the ancestry of the second. -/

def Anc (F : Net V) (p x : V) : Prop := closure F p x true

def Attack (F : Net V) (x y : V) : Prop :=
  ∃ p, Up F p x ∧ closure F p y false

def Apart (F : Net V) : Prop := ∀ x, ¬ Attack F x x

def Adj (F : Net V) (x y : V) : Prop :=
  Attack F x y ∨ Attack F y x

def Delta (F : Net V) (x y : V) : Prop :=
  Attack F x y ∧ ¬Attack F y x ∧ ∀ p, Anc F p x → ¬Adj F p y

/-- The residual inhibitor set of row x, written with the input i first. -/
def Inhib (F : Net V) (i x : V) : Prop :=
  Adj F x i ∧ ¬Delta F x i

def rows (pos neg : V → V → Prop) : Net V :=
  fun i j b => if b then pos i j else neg i j

private theorem rows_ok {P N : V → V → Prop}
    (dis : ∀ ⦃i x⦄, P i x → N i x → False) :
    Consistent (rows P N) := by
  intro i x a b ha hb
  cases a <;> cases b
  · rfl
  · exact False.elim (dis hb ha)
  · exact False.elim (dis ha hb)
  · rfl

theorem Up.trans (u : Up F i j) (v : Up F j k) : Up F i k := by
  induction v with
  | refl => exact u
  | next _ edge ih => exact ih.next edge

theorem Up.push (u : Up F i j) (h : closure F p i b) : closure F p j b := by
  obtain ⟨z, path, lit⟩ := h
  exact ⟨z, path.trans u, lit⟩

theorem Anc.up (h : Anc F p x) : Up F p x := by
  obtain ⟨z, path, lit⟩ := h
  exact (Up.refl.next lit).trans path

theorem Up.anc (u : Up F p x) (ne : p ≠ x) : Anc F p x := by
  induction u with
  | refl => exact False.elim (ne rfl)
  | @next j k _ edge ih =>
    by_cases eq : p = j
    · subst j
      exact inClosure edge
    · exact throughParent (ih eq) edge

theorem Attack.left (h : Attack F i j) (u : Up F i k) : Attack F k j := by
  obtain ⟨z, path, lit⟩ := h
  exact ⟨z, path.trans u, lit⟩

theorem Attack.right (h : Attack F i j) (u : Up F j k) : Attack F i k := by
  obtain ⟨z, path, lit⟩ := h
  exact ⟨z, path, u.push lit⟩

theorem Adj.symm (h : Adj F i j) : Adj F j i := Or.symm h

theorem Adj.left (h : Adj F i j) (u : Up F i k) : Adj F k j := by
  rcases h with a | a
  · exact .inl (a.left u)
  · exact .inr (a.right u)

theorem Apart.noLoop (sep : Apart F) (i : V) : ¬Adj F i i :=
  fun h => h.elim (sep i) (sep i)

theorem Apart.closure_ok (sep : Apart F) : Consistent (closure F) := by
  intro i j a b ha hb
  cases a <;> cases b
  · rfl
  · exact False.elim (sep j ⟨i, Anc.up hb, ha⟩)
  · exact False.elim (sep j ⟨i, Anc.up ha, hb⟩)
  · rfl

theorem Attack.inhib (a : Attack F i x) : Inhib F i x :=
  ⟨.inr a, fun h => h.2.1 a⟩

/-- Complete all attacks as direct inhibitions. -/
def attacksAdded (F : Net V) := rows (Anc F) (Attack F)

/-- Include precisely the reverse inhibitions prescribed by G and Δ. -/
def auxiliary (F : Net V) := rows (Anc F) (Inhib F)

theorem Apart.aux_ok (sep : Apart F) : Consistent (auxiliary F) := by
  apply rows_ok
  intro i x a inh
  exact sep.noLoop x (inh.1.symm.left a.up)

theorem attacks_sub : Subnet (attacksAdded F) (auxiliary F) := by
  intro i j b h
  cases b with
  | false => exact Attack.inhib h
  | true => exact h

theorem attacks_preserve (vs : List V) (full : ∀ v, v ∈ vs) (sep : Apart F) :
    Preserves (closure F) (attacksAdded F) := by
  apply fillNegative vs full _ (sep.aux_ok.mono attacks_sub)
  · intro i j h
    exact h
  · intro q x h no
    have atq : Attack F q x := h
    have ne : x ≠ q := by intro eq; subst x; exact sep _ atq
    obtain ⟨p, path, lit⟩ := atq
    have neq : p ≠ q := by intro eq; subst p; exact no lit
    exact ⟨ne, p, false, lit, path.anc neq⟩
  · intro i j b h
    cases b with
    | false => exact (show Attack F i j from ⟨i, .refl, h⟩)
    | true => exact h

theorem auxiliary_preserves (vs : List V) (full : ∀ v, v ∈ vs) (sep : Apart F) :
    Preserves F (auxiliary F) := by
  have first : Preserves F (closure F) :=
    ⟨fun _ => closure_fixed, fun _ h => closure_safe sep.closure_ok h⟩
  apply (first.trans (attacks_preserve vs full sep)).trans
  apply fillNegative vs full attacks_sub sep.aux_ok
  · intro i j h
    exact h
  · intro q x h no
    have inh : Inhib F q x := h
    have notqx : ¬ Attack F q x := no
    have xq : Attack F x q := inh.1.resolve_right notqx
    refine ⟨?_, ?_⟩
    · intro eq
      subst x
      exact sep _ xq
    · apply Classical.byContradiction
      intro none
      apply inh.2
      refine ⟨xq, notqx, ?_⟩
      intro p a g
      rcases g with pq | qp
      · exact none ⟨p, true, a, pq⟩
      · exact notqx (qp.right a.up)

/-- This generalizes A0 to any strict partial order extending the
original ancestry and respecting open-neighborhood inclusion. -/
structure OrderSpec (F : Net V) (A : V → V → Prop) : Prop where
  ir : ∀ j, ¬A j j
  tr : ∀ ⦃i j k⦄, A i j → A j k → A i k
  extendsAnc : ∀ ⦃i j⦄, Anc F i j → A i j
  mono : ∀ ⦃i j k⦄, A i j → Adj F i k → Adj F j k

def Positive (F : Net V) (A : V → V → Prop) (p x : V) : Prop :=
  A p x ∧ ∀ i, Adj F p i → ¬Delta F x i

def saturated (F : Net V) (A : V → V → Prop) := rows (Positive F A) (Inhib F)

variable {A : V → V → Prop}

theorem positive_extends (spec : OrderSpec F A) (h : Anc F p x) : Positive F A p x :=
  ⟨spec.extendsAnc h, fun _ adj d => d.2.2 _ h adj⟩

theorem saturated_ok (spec : OrderSpec F A) (sep : Apart F) :
    Consistent (saturated F A) := by
  apply rows_ok
  intro p x pos neg
  exact sep.noLoop x (spec.mono pos.1 neg.1.symm)

theorem positive_trans (spec : OrderSpec F A) (h : Positive F A i j) (g : Positive F A j k) :
    Positive F A i k :=
  ⟨spec.tr h.1 g.1, fun _ adj => g.2 _ (spec.mono h.1 adj)⟩

theorem inhib_trans (spec : OrderSpec F A) (h : Inhib F i j) (g : Positive F A j k) :
    Inhib F i k :=
  ⟨spec.mono g.1 h.1, g.2 _ h.1⟩

/-- Main saturation theorem. All base-graph predicates use the original
F, even when computing literals of either auxiliary network. -/
theorem saturation (vs : List V) (full : ∀ v, v ∈ vs)
    (sep : Apart F) (spec : OrderSpec F A) : Preserves F (saturated F A) := by
  apply (auxiliary_preserves vs full sep).trans
  apply fillPositive vs full _ (saturated_ok spec sep)
  · intro i j h
    exact h
  · intro j self
    exact spec.ir j (show Positive F A j j from self).1
  · intro i j k b h g
    cases b with
    | true => exact positive_trans spec h g
    | false => exact inhib_trans spec h g
  · intro i j b h
    cases b with
    | true => exact positive_extends spec h
    | false => exact h

/- Derive the no-internal-inhibition assumption from single-bit clamps
and verify the concrete A0 rule, including its tie convention. -/

def NoFixed (F : Net V) : Prop := ∀ s, ¬Fixed F s

def ClampZero (F : Net V) : Prop :=
  ∀ x, ∃ s, s x = false ∧ ∀ y, y ≠ x → (s y = true ↔ On F s y)

def LocallySafe (F : Net V) : Prop := ∀ s, Safe F s

private theorem throughOn (path : Up F p x)
    (hot : ∀ y, Up F y x → On F s y) : Walk F s p x true := by
  induction path with
  | refl => exact .refl
  | @next j k _ edge ih =>
    have w := ih (fun y u => hot y (u.next edge))
    have step : Active F s j k true :=
      ⟨edge, fun ⦃_ _⦄ h _ => hot k .refl h⟩
    exact w.snoc step

/-- Clamping x low leaves x as the sole unsatisfied equation. -/
theorem clamped_row (clamp : ClampZero F) (nof : NoFixed F) (x : V) :
    ∃ s, s x = false ∧ ∀ y, (s y = true ∨ y = x) ↔ On F s y := by
  obtain ⟨s,off,free⟩ := clamp x
  have onx : On F s x := by
    apply Classical.byContradiction
    intro noton
    apply nof s
    intro y
    by_cases eq : y = x
    · subst y
      simp [off, noton]
    · exact free y eq
  refine ⟨s, off, ?_⟩
  intro y
  by_cases eq : y = x
  · subst y
    simp [onx]
  · simpa [eq] using free y eq

theorem cone_on (free : ∀ y, s y = true → On F s y) (hot : On F s x)
    (path : Up F p x) : On F s p := by
  induction path with
  | refl => exact hot
  | @next j k _ edge ih => exact ih (free j (hot edge))

theorem closure_on (free : ∀ y, s y = true → On F s y) (hot : On F s x) :
    On (closure F) s x := by
  rintro i b ⟨z,path,h⟩
  exact cone_on free hot path h

theorem apart_of_clamps (clamp : ClampZero F) (nof : NoFixed F)
    (safe : LocallySafe F) : Apart F := by
  intro x bad
  obtain ⟨s,_,row⟩ := clamped_row clamp nof x
  have onx := (row x).mp (.inr rfl)
  have hot : ∀ y, Up F y x → On F s y :=
    fun _ path => cone_on (fun i h => (row i).mp (.inl h)) onx path
  obtain ⟨p,a,z,b,neg⟩ := bad
  have sp := hot z b neg
  have eq : p = x := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨t,path,lit⟩ := a.anc ne
    have h := hot t path lit
    rw [sp] at h
    contradiction
  subst p
  have edge : Active F s x z false :=
    ⟨neg,fun ⦃_ _⦄ h _ => hot z b h⟩
  exact safe s x (edge.single.join (throughOn b hot))

def Sender (F : Net V) (p : V) : Prop := ∃ z, F p z true

def SubN (F : Net V) (p x : V) : Prop := ∀ ⦃z⦄, Adj F p z → Adj F x z

theorem SubN.trans (u : SubN F i j) (v : SubN F j k) : SubN F i k :=
  fun ⦃_⦄ h => v (u h)

/-- Repeated neighborhoods use the index only for ties between senders. -/
def A0 (F : Net V) (idx : V → Nat) (p x : V) : Prop :=
  Sender F p ∧ SubN F p x ∧ (¬SubN F x p ∨ (Sender F x ∧ idx p < idx x))

theorem A0_spec (idx : V → Nat)
    (tie : ∀ ⦃p x⦄, Anc F p x → Sender F x → SubN F x p → idx p < idx x)
    (sink : ∀ x, ¬Sender F x → ∃ z, Delta F x z) :
    OrderSpec F (A0 F idx) := by
  constructor
  · rintro j ⟨_,_,bad | ⟨_,lt⟩⟩
    · exact bad (fun ⦃_⦄ h => h)
    · exact Nat.lt_irrefl _ lt
  · rintro i j k ⟨si, ij, u⟩ ⟨_, jk, v⟩
    refine ⟨si, ij.trans jk, ?_⟩
    by_cases back : SubN F k i
    · obtain ⟨_,a⟩ := u.resolve_left (fun bad => bad (jk.trans back))
      obtain ⟨sk,b⟩ := v.resolve_left (fun bad => bad (back.trans ij))
      exact .inr ⟨sk, Nat.lt_trans a b⟩
    · exact .inl back
  · intro p x h
    have sp : Sender F p := by
      obtain ⟨z,_,lit⟩ := h
      exact ⟨z,lit⟩
    refine ⟨sp, fun ⦃_⦄ g => g.left h.up, ?_⟩
    by_cases back : SubN F x p
    · have sx : Sender F x := by
        apply Classical.byContradiction
        intro no
        obtain ⟨z,d⟩ := sink x no
        exact d.2.2 p h (back (.inl d.1))
      exact .inr ⟨sx, tie h sx back⟩
    · exact .inl back
  · intro p x z h g
    exact h.2.1 g

theorem anc_ir (clamp : ClampZero F) (nof : NoFixed F) (x : V) : ¬Anc F x x := by
  obtain ⟨s,off,row⟩ := clamped_row clamp nof x
  intro pos
  have h := closure_on (fun i h => (row i).mp (.inl h)) ((row x).mp (.inr rfl)) pos
  rw [off] at h
  contradiction

theorem cone_excludes (free : ∀ y, s y = true → On F s y)
    (lit : s i = true) (hot : On F s j) : ¬Attack F i j := by
  rintro ⟨p, path, neg⟩
  have zero := closure_on free hot neg
  have one : s p = true := by
    by_cases eq : p = i
    · exact eq.symm ▸ lit
    · exact closure_on free (free i lit) (path.anc eq)
  rw [zero] at one
  contradiction

/-- A sink must inhibit some currently true row in a clamped state.
Otherwise raising the clamped bit gives a fixed point. -/
private theorem sink_inhibits_true (nof : NoFixed F) (sep : Apart F)
    (sink : ¬Sender F x) (off : s x = false)
    (row : ∀ y, (s y = true ∨ y = x) ↔ On F s y) :
    ∃ z, s z = true ∧ F x z false := by
  classical
    apply Classical.byContradiction
    intro none
    let t := setBit s x true
    have bit (i : V) : t i = true ↔ (s i = true ∨ i = x) := by
      by_cases eq : i = x <;> simp [t, setBit, eq]
    apply nof t
    intro i
    rw [bit, row i]
    constructor
    · intro hot j b lit
      by_cases eq : j = x
      · subst j
        cases b with
        | true => exact False.elim (sink ⟨i,lit⟩)
        | false =>
          rcases (row i).mpr hot with one | rfl
          · exact False.elim (none ⟨i,one,lit⟩)
          · exact False.elim (sep _ ⟨_,.refl,inClosure lit⟩)
      · simpa [t, setBit, eq] using hot lit
    · intro hot j b lit
      by_cases eq : j = x
      · subst j
        cases b with
        | true => exact False.elim (sink ⟨i,lit⟩)
        | false => exact off
      · simpa [t, setBit, eq] using hot lit

/-- Every sink has an outgoing Δ arrow. -/
theorem sink_arrow (clamp : ClampZero F) (nof : NoFixed F) (sep : Apart F)
    (x : V) (sink : ¬Sender F x) : ∃ z, Delta F x z := by
  obtain ⟨s,off,row⟩ := clamped_row clamp nof x
  have free : ∀ i, s i = true → On F s i := fun i h => (row i).mp (.inl h)
  have onx := (row x).mp (.inr rfl)
  have existsEdge := sink_inhibits_true nof sep sink off row
  obtain ⟨z,one,edge⟩ := existsEdge
  refine ⟨z, ⟨x,.refl,inClosure edge⟩, cone_excludes free one onx, ?_⟩
  intro p a g
  have hp := closure_on free onx a
  exact g.elim (cone_excludes free hp (free z one)) (cone_excludes free one (free p hp))

/-- Concrete saturation under the structural premises used by the search.
The label hypothesis concerns only comparable twins among senders. -/
theorem concrete_saturation (vs : List V) (full : ∀ v, v ∈ vs)
    (clamp : ClampZero F) (nof : NoFixed F) (safe : LocallySafe F)
    (idx : V → Nat)
    (tie : ∀ ⦃p x⦄, Anc F p x → Sender F x → SubN F x p → idx p < idx x) :
    NoFixed (saturated F (A0 F idx)) ∧ LocallySafe (saturated F (A0 F idx)) := by
  have sep := apart_of_clamps clamp nof safe
  have pr := saturation vs full sep (A0_spec idx tie (sink_arrow clamp nof sep))
  exact ⟨fun s h => nof s ((pr.1 s).mp h), fun s => pr.2 s (safe s)⟩

/- Directed pruning in the first auxiliary network. -/

theorem Delta.inherit (d : Delta F i j) (path : Up F p j) (adj : Adj F i p) :
    Delta F i p := by
  have no : ¬ Attack F p i := fun a => d.2.1 (a.left path)
  exact ⟨adj.resolve_right no, no, fun _ a g => d.2.2 _ a (g.symm.left path).symm⟩

theorem Delta.forwards (d : Delta F i j) (a : Anc F p i) : ¬Inhib F p j :=
  fun h => d.2.2 _ a h.1.symm

theorem Delta.backwards (d : Delta F i j) (a : Anc F p j) : ¬Inhib F p i :=
  fun h => h.2 (d.inherit a.up h.1)

/-- Set every strict ancestor of the three heads true, everything else
false. The hypotheses ensure that the three rows are simultaneously on. -/
private theorem triangle (sep : Apart F) (ij : Delta F i j) (jk : Delta F j k)
    (ki : Inhib F k i)
    (ikSide : ∀ p, Anc F p i → ¬Inhib F p k)
    (kiSide : ∀ p, Anc F p k → ¬Inhib F p i) :
    ∃ s, Walk (auxiliary F) s i i false := by
  classical
  let T := fun p => Anc F p i ∨ Anc F p j ∨ Anc F p k
  let v := fun p => if T p then true else false
  have self : ∀ ⦃p x⦄, Anc F p x → ¬Inhib F p x := by
    intro p x a h
    exact sep.noLoop x (h.1.symm.left a.up)
  have make : ∀ x, (∀ p, Anc F p x → T p) →
      (∀ p, T p → ¬Inhib F p x) → On (auxiliary F) v x := by
    intro x yes no p b lit
    cases b with
    | true => exact if_pos (yes p lit)
    | false => exact if_neg (fun h => no p h lit)
  have hi : On (auxiliary F) v i := by
    apply make i (fun _ h => .inl h)
    rintro p (a | a | a)
    · exact self a
    · exact ij.backwards a
    · exact kiSide _ a
  have hj : On (auxiliary F) v j := by
    apply make j (fun _ h => .inr (.inl h))
    rintro p (a | a | a)
    · exact ij.forwards a
    · exact self a
    · exact jk.backwards a
  have hk : On (auxiliary F) v k := by
    apply make k (fun _ h => .inr (.inr h))
    rintro p (a | a | a)
    · exact ikSide _ a
    · exact jk.forwards a
    · exact self a
  have e1 : Active (auxiliary F) v i j false :=
    ⟨ij.1.inhib, fun ⦃_ _⦄ h _ => hj h⟩
  have e2 : Active (auxiliary F) v j k false :=
    ⟨jk.1.inhib, fun ⦃_ _⦄ h _ => hk h⟩
  have e3 : Active (auxiliary F) v k i false :=
    ⟨ki, fun ⦃_ _⦄ h _ => hi h⟩
  exact ⟨v, (e1.single.snoc e2).snoc e3⟩

theorem no_directed_triangle (vs : List V) (full : ∀ v, v ∈ vs) (sep : Apart F)
    (safe : LocallySafe F) (ij : Delta F i j) (jk : Delta F j k) : ¬Delta F k i := by
  intro ki
  obtain ⟨s,w⟩ := triangle sep ij jk ki.1.inhib
    (fun _ a => ki.backwards a) (fun _ a => ki.forwards a)
  exact (auxiliary_preserves vs full sep).2 s (safe s) _ w

/-- The strengthened two-step rule. It remains valid with any overestimate
of the strict ancestor sets used in its two side conditions. -/
theorem two_step (vs : List V) (full : ∀ v, v ∈ vs)
    (clamp : ClampZero F) (nof : NoFixed F) (safe : LocallySafe F)
    (ij : Delta F i j) (jk : Delta F j k) (ik : Adj F i k)
    (fromI : ∀ p, Anc F p i → ¬Adj F p k)
    (fromK : ∀ p, Anc F p k → Adj F i p → Adj F j p) :
    Delta F i k := by
  apply Classical.byContradiction
  intro missing
  have sep := apart_of_clamps clamp nof safe
  let P := fun z => Up F z k ∧ Inhib F z i
  have seed : ∃ z ∈ vs, P z := ⟨k, full k, .refl, ik, missing⟩
  have tr : ∀ ⦃x y z⦄, Anc F x y → Anc F y z → Anc F x z :=
    fun ⦃_ _ _⦄ a b => b.up.push a
  obtain ⟨z,_,⟨path,zi⟩,first⟩ := minimal (Anc F) (anc_ir clamp nof) tr P vs seed
  have jz : Delta F j z := by
    by_cases eq : z = k
    · exact eq.symm ▸ jk
    · exact jk.inherit path (fromK z (path.anc eq) zi.1)
  obtain ⟨s,w⟩ := triangle sep ij jz zi
    (fun p a h => fromI p a (h.1.left path).symm)
    (fun p a h => first p (full p) ⟨a.up.trans path, h⟩ a)
  exact (auxiliary_preserves vs full sep).2 s (safe s) _ w

/- The maximal independent set test used in both search implementations.
Represent a set by its indicator s so that the statement can use On directly. -/

def Independent (F : Net V) (s : V → Bool) : Prop :=
  ∀ ⦃x y⦄, s x = true → s y = true → ¬Adj F x y

def Maximal (F : Net V) (s : V → Bool) : Prop :=
  Independent F s ∧ ∀ x, s x = false → ∃ y, s y = true ∧ Adj F x y

def Required (F : Net V) (s : V → Bool) (x : V) : Prop :=
  ∀ y, s y = true → Adj F x y → Delta F x y

theorem maximal_on (mis : Maximal F s) (bit : s x = true) : On F s x := by
  intro i b lit
  cases b with
  | false =>
    cases eq : s i with
    | false => rfl
    | true =>
      exact False.elim (mis.1 eq bit (.inl ⟨i, .refl, inClosure lit⟩))
  | true =>
    cases eq : s i with
    | true => rfl
    | false =>
      obtain ⟨y,hy,g⟩ := mis.2 i eq
      exact False.elim (mis.1 bit hy (g.left (.next .refl lit)))

theorem enabled_iff (mis : Maximal F s) (x : V) :
    On F s x ↔ Required F s x := by
  constructor
  · intro hot y bit adj
    have free : ∀ z, s z = true → On F s z := fun _ h => maximal_on mis h
    have no := cone_excludes free bit hot
    refine ⟨adj.resolve_right no, no, ?_⟩
    intro p a
    exact mis.1 (closure_on free hot a) bit
  · intro req i b lit
    cases b with
    | false =>
      cases eq : s i with
      | false => rfl
      | true =>
        have attack : Attack F i x := ⟨i, .refl, inClosure lit⟩
        exact False.elim ((req i eq (.inr attack)).2.1 attack)
    | true =>
      cases eq : s i with
      | true => rfl
      | false =>
        obtain ⟨y,hy,g⟩ := mis.2 i eq
        have d := req y hy (g.left (.next .refl lit))
        exact False.elim (d.2.2 i (inClosure lit) g)

/-- Each maximal independent set contributes at least one option to the
solver. Its required arrows are precisely the conflicts into that set. -/
theorem has_option (nof : NoFixed F) (mis : Maximal F s) :
    ∃ x, s x = false ∧ Required F s x := by
  apply Classical.byContradiction
  intro none
  apply nof s
  intro x
  refine ⟨fun one => maximal_on mis one, ?_⟩
  intro hot
  cases eq : s x with
  | true => rfl
  | false => exact False.elim (none ⟨x,eq,(enabled_iff mis x).mp hot⟩)

theorem sink_witness (vs : List V) (full : ∀ v, v ∈ vs)
    (clamp : ClampZero F) (nof : NoFixed F) (sep : Apart F)
    (x : V) (sink : ¬Sender F x) :
    ∃ s, Maximal F s ∧ s x = false ∧
      ∀ y, s y = false → (Required F s y ↔ y = x) := by
  obtain ⟨s,off,row⟩ := clamped_row clamp nof x
  have free : ∀ i, s i = true → On F s i := fun i h => (row i).mp (.inl h)
  have independent : Independent F s := by
    intro i j one two g
    exact g.elim (cone_excludes free one (free j two)) (cone_excludes free two (free i one))
  have conflict := sink_inhibits_true nof sep sink off row
  have mis : Maximal F s := by
    refine ⟨independent, ?_⟩
    intro i zero
    apply Classical.byContradiction
    intro no
    let P := fun j => s j = false ∧ ¬∃ y, s y = true ∧ Adj F j y
    have tr : ∀ ⦃a b c⦄, Anc F a b → Anc F b c → Anc F a c :=
      fun ⦃_ _ _⦄ a b => b.up.push a
    obtain ⟨j,_,⟨dark,isolated⟩,first⟩ := minimal (Anc F) (anc_ir clamp nof) tr P vs
      ⟨i,full i,zero,no⟩
    have hot : On F s j := by
      intro p b lit
      cases b with
      | false =>
        cases eq : s p with
        | false => rfl
        | true =>
          exact False.elim (isolated ⟨p,eq,.inr ⟨p,.refl,inClosure lit⟩⟩)
      | true =>
        cases eq : s p with
        | true => rfl
        | false =>
          exfalso
          apply first p (full p) _ (inClosure lit)
          refine ⟨eq, ?_⟩
          rintro ⟨y,hy,g⟩
          exact isolated ⟨y,hy,g.left (.next .refl lit)⟩
    have eq := ((row j).mpr hot).resolve_left (by simp [dark])
    subst j
    obtain ⟨z,one,neg⟩ := conflict
    exact isolated ⟨z,one,.inl ⟨x,.refl,inClosure neg⟩⟩
  refine ⟨s,mis,off,?_⟩
  intro y zero
  rw [← enabled_iff mis y, ← row y]
  simp [zero]

/- Reconcile negative closed walks with simple directed cycles. -/

/-- The list records each edge source in reverse order with no repetition.
When the last vertex equals the first, this is a simple cycle (or the
empty positive walk). A negative sign excludes the empty walk. -/
inductive Simple (F : Net V) (s : V → Bool) (i : V) : V → Bool → List V → Prop where
  | refl : Simple F s i i true []
  | snoc {j k : V} {b c : Bool} {xs : List V} :
      Simple F s i j b xs → Active F s j k c → j ∉ xs →
      Simple F s i k (mul b c) (j :: xs)

def NoNegativeCycle (F : Net V) (s : V → Bool) : Prop :=
  ∀ i xs, ¬Simple F s i i false xs

theorem Simple.walk {xs : List V} (h : Simple F s i j b xs) : Walk F s i j b := by
  induction h with
  | refl => exact .refl
  | snoc _ edge _ ih => exact ih.snoc edge

private theorem split_simple {xs : List V} (h : Simple F s i j b xs) (atP : p ∈ xs) :
    ∃ a c us vs, Simple F s i p a us ∧ Simple F s p j c vs ∧
      b = mul a c ∧ p ∉ us ∧ ∀ v, v ∈ vs → v ∈ xs := by
  induction h with
  | refl => simp at atP
  | @snoc k j a c xs path edge fresh ih =>
    rcases List.mem_cons.mp atP with eq | later
    · subst p
      refine ⟨a,mul true c,xs,[k],path,.snoc .refl edge (by simp),?_,fresh,?_⟩
      · simp
      · intro v mem
        have e : v = k := by simpa using mem
        exact List.mem_cons.mpr (.inl e)
    · obtain ⟨r,t,us,vs,u,v,eq,old,sub⟩ := ih later
      refine ⟨r,mul t c,us,k :: vs,u,v.snoc edge (fun h => fresh (sub k h)),?_,old,?_⟩
      · rw [eq, assoc]
      · intro z mem
        rcases List.mem_cons.mp mem with e | m
        · exact List.mem_cons.mpr (.inl e)
        · exact List.mem_cons.mpr (.inr (sub z m))

private theorem reduce_walk (no : NoNegativeCycle F s) (w : Walk F s i j b) :
    ∃ xs, Simple F s i j b xs := by
  induction w with
  | refl => exact ⟨_, .refl⟩
  | @snoc p j a c _ edge ih =>
    obtain ⟨xs,path⟩ := ih
    by_cases atP : p ∈ xs
    · obtain ⟨r,t,us,vs,u,v,eq,old,_⟩ := split_simple path atP
      cases t with
      | false => exact False.elim (no p vs v)
      | true =>
        rw [eq, mulOne]
        exact ⟨_,u.snoc edge old⟩
    · exact ⟨_,path.snoc edge atP⟩

theorem safe_iff_no_negative_cycle : Safe F s ↔ NoNegativeCycle F s := by
  constructor
  · exact fun safe v _ h => safe v h.walk
  · intro no i bad
    obtain ⟨xs,h⟩ := reduce_walk no bad
    exact no i xs h

theorem saturation_for_cycles (vs : List V) (full : ∀ v, v ∈ vs)
    (clamp : ClampZero F) (nof : NoFixed F)
    (safe : ∀ s, NoNegativeCycle F s) (idx : V → Nat)
    (tie : ∀ ⦃p x⦄, Anc F p x → Sender F x → SubN F x p → idx p < idx x) :
    NoFixed (saturated F (A0 F idx)) ∧
      ∀ s, NoNegativeCycle (saturated F (A0 F idx)) s := by
  have h := concrete_saturation vs full clamp nof
    (fun s => safe_iff_no_negative_cycle.mpr (safe s)) idx tie
  exact ⟨h.1, fun s => safe_iff_no_negative_cycle.mp (h.2 s)⟩

end AndNetSaturation

/- A separate pruning test for the modified verifier for candidate 4000.
P x p allows p as a strict ancestor of x. D x y requires Delta x y.
C x y permits it. All three refer to a single search column. -/
namespace AndNetSaturation

variable {V : Type} {F : Net V} {i j k p : V} {P D C : V → V → Prop}

/-- The two alternatives tested in the mask named safe. The last one
forbids a collision even using the current overestimates of both inputs. -/
def PairCheck (F : Net V) (P D : V → V → Prop) (i j : V) : Prop :=
  Adj F i j ∧ (D i j ∨ D j i ∨
    ((∀ p, P i p → Adj F j p → D j p) ∧
     (∀ p, P j p → Adj F i p → D i p)))

theorem PairCheck.disjoint (test : PairCheck F P D i j)
    (pos : ∀ ⦃x p⦄, Anc F p x → P x p)
    (low : ∀ ⦃x y⦄, D x y → Delta F x y) :
    (∀ p, Anc F p i → ¬ Inhib F p j) ∧
    (∀ p, Anc F p j → ¬ Inhib F p i) := by
  rcases test.2 with ij | ji | ⟨a,b⟩
  · exact ⟨fun _ h => (low ij).forwards h, fun _ h => (low ij).backwards h⟩
  · exact ⟨fun _ h => (low ji).backwards h, fun _ h => (low ji).forwards h⟩
  · exact ⟨fun p h n => n.2 (low (a p (pos h) n.1)),
      fun p h n => n.2 (low (b p (pos h) n.1))⟩

/-- The triangle_filter update. The two forced inhibitions need not be
known Delta arrows. It suffices to exclude the reverse Delta directions.
A missing conclusion would put all three negative arcs at one state. -/
theorem triangle_filter (vs : List V) (full : ∀ v, v ∈ vs)
    (clamp : ClampZero F) (nof : NoFixed F) (safe : LocallySafe F)
    (pos : ∀ ⦃x p⦄, Anc F p x → P x p)
    (low : ∀ ⦃x y⦄, D x y → Delta F x y)
    (high : ∀ ⦃x y⦄, Delta F x y → C x y)
    (ij : PairCheck F P D i j) (jk : PairCheck F P D j k)
    (ik : PairCheck F P D i k) (ji : ¬ C j i) (kj : ¬ C k j) :
    Delta F i k := by
  classical
  apply Classical.byContradiction
  intro missing
  have sep := apart_of_clamps clamp nof safe
  have a : Inhib F i j := ⟨ij.1.symm, fun d => ji (high d)⟩
  have b : Inhib F j k := ⟨jk.1.symm, fun d => kj (high d)⟩
  have c : Inhib F k i := ⟨ik.1, missing⟩
  have ab := ij.disjoint pos low
  have bc := jk.disjoint pos low
  have ac := ik.disjoint pos low
  let T := fun p => Anc F p i ∨ Anc F p j ∨ Anc F p k
  let s := fun p => if T p then true else false
  have diag : ∀ ⦃p x⦄, Anc F p x → ¬Inhib F p x := by
    intro p x h n
    exact sep.noLoop x (n.1.symm.left h.up)
  have onRow : ∀ x, (∀ p, Anc F p x → T p) →
      (∀ p, T p → ¬ Inhib F p x) → On (auxiliary F) s x := by
    intro x contains disjoint p sign lit
    cases sign with
    | true => exact if_pos (contains p lit)
    | false => exact if_neg (fun t => disjoint p t lit)
  have hi : On (auxiliary F) s i := by
    apply onRow i (fun _ g => .inl g)
    rintro p (h | h | h)
    · exact diag h
    · exact ab.2 p h
    · exact ac.2 p h
  have hj : On (auxiliary F) s j := by
    apply onRow j (fun _ g => .inr (.inl g))
    rintro p (h | h | h)
    · exact ab.1 p h
    · exact diag h
    · exact bc.2 p h
  have hk : On (auxiliary F) s k := by
    apply onRow k (fun _ g => .inr (.inr g))
    rintro p (h | h | h)
    · exact ac.1 p h
    · exact bc.1 p h
    · exact diag h
  have u : Active (auxiliary F) s i j false := ⟨a, fun ⦃_ _⦄ h _ => hj h⟩
  have v : Active (auxiliary F) s j k false := ⟨b, fun ⦃_ _⦄ h _ => hk h⟩
  have w : Active (auxiliary F) s k i false := ⟨c, fun ⦃_ _⦄ h _ => hi h⟩
  exact (auxiliary_preserves vs full sep).2 s (safe s) i ((u.single.snoc v).snoc w)

/-- Reusing a bound on descendant sinks preserves the ancestor bound.
B p x permits x as a descendant sink of p. -/
theorem intersect_sink_ancestors {B : V → V → Prop}
    (pos : ∀ ⦃x p⦄, Anc F p x → P x p)
    (desc : ∀ ⦃p x⦄, ¬Sender F x → Anc F p x → B p x)
    (a : Anc F p i) : P i p ∧ (¬Sender F i → B p i) :=
  ⟨pos a, fun sink => desc sink a⟩

/-- The checks used when narrowing the possible descendant sinks B.
Here can i p retains all true bits in a clamped witness for i. -/
theorem sink_bound_conditions {can : V → V → Prop}
    (clamp : ClampZero F) (nof : NoFixed F)
    (low : ∀ ⦃x y⦄, D x y → Delta F x y)
    (witness : ∀ s, s i = false →
      (∀ y, (s y = true ∨ y = i) ↔ On F s y) → ∀ p, s p = true → can i p)
    (a : Anc F p i) :
    can i p ∧ (∀ j, Adj F p j → ¬D i j) ∧ (∀ j, D p j → ¬D j i) := by
  obtain ⟨s, off, row⟩ := clamped_row clamp nof i
  have on := (row i).mp (.inr rfl)
  have one : s p = true :=
    closure_on (fun x h => (row x).mp (.inl h)) on a
  exact ⟨witness s off row p one, fun j g d => (low d).2.2 p a g,
    fun _ d e => (low e).2.1 ((low d).1.left a.up)⟩

end AndNetSaturation

/- Why the search may reuse the maximal-set masks to narrow the possible
ancestors of a sink. This argument works one column at a time. -/
namespace AndNetSaturation

variable {V : Type} {F : Net V} {i j p : V} {s : V → Bool}
variable {P E C D : V → V → Prop}

/-- The structural raw row assumption. A sink or any row lacking positive
inputs has at least two distinct source vertices. -/
def TwoInputs (F : Net V) : Prop :=
  ∀ x, (¬Sender F x ∨ (∀ a, ¬F a x true)) →
    ∃ a b u v, a ≠ b ∧ F a x u ∧ F b x v

/-- Masks overestimate strict ancestors, raw inhibitors and Delta, and
underestimate mandatory Delta arrows, respectively. -/
structure MaskBounds (F : Net V) (P E C D : V → V → Prop) : Prop where
  pos : ∀ ⦃x p⦄, Anc F p x → P x p
  neg : ∀ ⦃x p⦄, F p x false → E x p
  high : ∀ ⦃x y⦄, Delta F x y → C x y
  low : ∀ ⦃x y⦄, D x y → Delta F x y

def InputMask (P E : V → V → Prop) (s : V → Bool) (x p : V) : Prop :=
  (s p = true ∧ P x p) ∨ (s p = false ∧ E x p)

def ArrowMask (F : Net V) (R : V → V → Prop) (s : V → Bool) (x : V) : Prop :=
  s x = false ∧ ∀ y, s y = true → Adj F x y → R x y

/-- Candidate bit for an enabled row outside a maximal independent set. -/
def OptionMask (F : Net V) (P E C : V → V → Prop) (s : V → Bool) (x : V) : Prop :=
  ArrowMask F C s x ∧
    ((Sender F x ∧ ∃ p, s p = true ∧ P x p) ∨
     ∃ p q, p ≠ q ∧ InputMask P E s x p ∧ InputMask P E s x q)

/-- A possible sole enabled row. If another row is already forced,
this set cannot witness x. -/
def WitnessMask (F : Net V) (P E C D : V → V → Prop) (s : V → Bool) (x : V) : Prop :=
  Maximal F s ∧ OptionMask F P E C s x ∧ (∀ j, ArrowMask F D s j → j = x)

theorem option_mask (bounds : MaskBounds F P E C D) (two : TwoInputs F)
    (mis : Maximal F s) (off : s i = false) (req : Required F s i) :
    OptionMask F P E C s i := by
  have hot := (enabled_iff mis i).mpr req
  have hit : ∀ ⦃p b⦄, F p i b → InputMask P E s i p := by
    intro p b lit
    cases b with
    | false => exact .inr ⟨hot lit, bounds.neg lit⟩
    | true => exact .inl ⟨hot lit, bounds.pos (inClosure lit)⟩
  refine ⟨⟨off, fun y h g => bounds.high (req y h g)⟩, ?_⟩
  by_cases need : ¬Sender F i ∨ (∀ a, ¬F a i true)
  · obtain ⟨a,b,u,v,ne,one,other⟩ := two i need
    exact .inr ⟨a,b,ne,hit one,hit other⟩
  · left
    refine ⟨Classical.byContradiction (fun h => need (.inl h)), ?_⟩
    apply Classical.byContradiction
    intro none
    exact need (.inr (fun a lit => none ⟨a,hot lit,bounds.pos (inClosure lit)⟩))

/-- A sole candidate forces all its incident arrows into the set.
Taking the candidate as an existential also justifies rejecting an
empty option list. -/
theorem option_cover (bounds : MaskBounds F P E C D) (two : TwoInputs F)
    (nof : NoFixed F) (mis : Maximal F s) :
    ∃ x, OptionMask F P E C s x ∧ Required F s x := by
  obtain ⟨x,off,req⟩ := has_option nof mis
  exact ⟨x, option_mask bounds two mis off req, req⟩

theorem sole_option (bounds : MaskBounds F P E C D) (two : TwoInputs F)
    (nof : NoFixed F) (mis : Maximal F s)
    (sole : ∀ x, OptionMask F P E C s x → x = i) : Required F s i := by
  obtain ⟨x,possible,req⟩ := option_cover bounds two nof mis
  exact sole x possible ▸ req

/-- The selected set both contributes to the possible witness union
and contains all true strict ancestors of the sink. -/
theorem witness_cover (vs : List V) (full : ∀ v, v ∈ vs)
    (clamp : ClampZero F) (nof : NoFixed F) (safe : LocallySafe F)
    (bounds : MaskBounds F P E C D) (two : TwoInputs F) (sink : ¬Sender F i) :
    ∃ t, WitnessMask F P E C D t i ∧ Required F t i ∧
      ∀ p, Anc F p i → t p = true := by
  obtain ⟨t,mis,off,unique⟩ :=
    sink_witness vs full clamp nof (apart_of_clamps clamp nof safe) i sink
  have req := (unique i off).mpr rfl
  have hot := (enabled_iff mis i).mpr req
  refine ⟨t, ⟨mis, option_mask bounds two mis off req, ?_⟩, req, ?_⟩
  · intro x a
    exact (unique x a.1).mp (fun y bit g => bounds.low (a.2 y bit g))
  · intro p h
    exact closure_on (fun _ one => maximal_on mis one) hot h

/-- An adjacent vertex present in every possible sole witness must
receive a Delta arrow from the sink. -/
theorem witness_intersection (vs : List V) (full : ∀ v, v ∈ vs)
    (clamp : ClampZero F) (nof : NoFixed F) (safe : LocallySafe F)
    (bounds : MaskBounds F P E C D) (two : TwoInputs F) (sink : ¬Sender F i)
    (adj : Adj F i j) (all : ∀ t, WitnessMask F P E C D t i → t j = true) :
    Delta F i j := by
  obtain ⟨t,w,req,_⟩ := witness_cover vs full clamp nof safe bounds two sink
  exact req j (all t w) adj

/-- The conjunction used by advance when it updates B[p][i-k].
The first argument to the old descendant bound is p, unlike P i p. -/
theorem witness_descendant (vs : List V) (full : ∀ v, v ∈ vs)
    (clamp : ClampZero F) (nof : NoFixed F) (safe : LocallySafe F)
    (bounds : MaskBounds F P E C D) (two : TwoInputs F) (sink : ¬Sender F i)
    {B : V → V → Prop} (desc : ∀ ⦃q x⦄, ¬Sender F x → Anc F q x → B q x)
    (a : Anc F p i) :
    P i p ∧ B p i ∧ (∃ t, WitnessMask F P E C D t i ∧ t p = true) ∧
      (∀ j, Adj F p j → ¬D i j) ∧ (∀ j, D p j → ¬D j i) := by
  obtain ⟨t,w,_,members⟩ := witness_cover vs full clamp nof safe bounds two sink
  exact ⟨bounds.pos a, desc sink a, ⟨t,w,members p a⟩,
    fun _ g d => (bounds.low d).2.2 p a g,
    fun _ d e => (bounds.low e).2.1 ((bounds.low d).1.left a.up)⟩

end AndNetSaturation
