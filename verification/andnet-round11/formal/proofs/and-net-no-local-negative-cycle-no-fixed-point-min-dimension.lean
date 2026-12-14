import Statements.«and-net-no-local-negative-cycle-no-fixed-point-min-dimension»

/-
Retained-coordinate reduction for Boolean networks.
The proof extends the five-coordinate argument of Gavin Lewis (LTS desk 4000).
A coordinate that appears on just one side among the *side* literals can be
eliminated. We never assume that global and local interaction graphs coincide.
-/
namespace Retained

@[simp] theorem atPut {V : Type} [DecidableEq V] (x : State V) (i : V) (a : Bool) :
    put x i a i = a := by simp [put]

theorem off {V : Type} [DecidableEq V] (x : State V) {i j : V} (a : Bool) (h : j ≠ i) :
    put x i a j = x j := by simp [put, h]

@[simp] theorem putSame {V : Type} [DecidableEq V] (x : State V) (i : V) :
    put x i (x i) = x := by funext j; by_cases h : j = i <;> simp [put, h]

@[simp] theorem putTwice {V : Type} [DecidableEq V] (x : State V) (i : V) (a b : Bool) :
    put (put x i a) i b = put x i b := by
  funext j; by_cases h : j = i <;> simp [put, h]

theorem commute {V : Type} [DecidableEq V] (x : State V) {i j : V} (h : i ≠ j) (a b : Bool) :
    put (put x i a) j b = put (put x j b) i a := by
  funext u
  by_cases hi : u = i
  · subst u; simp [put, h]
  · simp [put, hi]

theorem reverseBits {V : Type} [DecidableEq V] {f : Net V} {x : State V} {i j : V} {a b : Bool}
    (h : Arc f x i a j b) : Arc f x i (!a) j (!b) :=
  ⟨h.2, by simpa using h.1⟩

def Agree {V : Type} (R : V → Prop) (x y : State V) := ∀ v, R v → x v = y v

def Fiber {V : Type} [DecidableEq V] (R : V → Prop) (f : Net V) (x : State V) : Signed V := fun i a j b =>
  ∃ y, Agree R x y ∧ Arc f y i a j b

def Safe {V : Type} [DecidableEq V] (R : V → Prop) (f : Net V) : Prop :=
  ∀ x i a, ¬ Walk (Fiber R f x) i a i (!a)

theorem transport {V : Type} {E D : Signed V}
    (edge : ∀ i a j b, E i a j b → Walk D i a j b)
    {i j : V} {a b : Bool} (w : Walk E i a j b) : Walk D i a j b := by
  induction w with
  | step h => exact edge _ _ _ _ h
  | join _ _ l r => exact .join l r

theorem flipWalk {V : Type} [DecidableEq V] {R : V → Prop} {f : Net V} {x : State V}
    {i j : V} {a b : Bool} (w : Walk (Fiber R f x) i a j b) :
    Walk (Fiber R f x) i (!a) j (!b) := by
  induction w with
  | step h =>
    obtain ⟨y, ha, e⟩ := h
    exact .step ⟨y, ha, reverseBits e⟩
  | join _ _ l r => exact .join l r

theorem agreePut {V : Type} [DecidableEq V] {R : V → Prop} {x y : State V} {v : V}
    (h : Agree R x y) (hv : ¬ R v) (a : Bool) : Agree R x (put y v a) := by
  intro j hj
  have ne : j ≠ v := fun e => hv (e ▸ hj)
  rw [off y a ne]
  exact h j hj

def low {V : Type} [DecidableEq V] (f : Net V) (v : V) (x : State V) := f (put x v false) v

def fill {V : Type} [DecidableEq V] (f : Net V) (v : V) (x : State V) := put x v (low f v x)

/-- Frozen coordinates are represented by a constant zero output. -/
def drop {V : Type} [DecidableEq V] (f : Net V) (v : V) : Net V := fun x => put (f (fill f v x)) v false

@[simp] theorem fillPut {V : Type} [DecidableEq V] (f : Net V) (v : V) (x : State V) (a : Bool) :
    fill f v (put x v a) = fill f v x := by simp [fill, low]

theorem lowSolves {V : Type} [DecidableEq V] {R : V → Prop} {f : Net V} (hs : Safe R f) (v : V) (x : State V) :
    f (fill f v x) v = low f v x := by
  unfold fill
  cases h : low f v x with
  | false => exact h
  | true =>
    cases h₁ : f (put x v true) v with
    | true => rfl
    | false =>
      exact False.elim (hs x v false (.step ⟨x, fun _ _ => rfl, h, h₁⟩))

theorem liftFixed {V : Type} [DecidableEq V] {R : V → Prop} {f : Net V} (hs : Safe R f)
    (v : V) (h : Fixed (drop f v)) : Fixed f := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fill f v x, ?_⟩
  funext j
  by_cases hj : j = v
  · subst j; exact (lowSolves hs v x).trans (atPut x v (low f v x)).symm
  · have eq := congrFun hx j
    unfold drop at eq
    rw [off _ _ hj] at eq
    exact eq.trans (off x (low f v x) hj).symm

theorem boolOther {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- Interpolation must keep the retained bits frozen. We start the
derivative at the actual input bit, then transport both sheets. -/
theorem atActual {V : Type} [DecidableEq V] {R : V → Prop} {f : Net V} {v : V} (hv : ¬ R v)
    {x y : State V} (ha : Agree R x y)
    {i j : V} {b : Bool} (e : Arc (drop f v) y i (y i) j b) :
    Walk (Fiber R f x) i (y i) j b := by
  obtain ⟨left, right⟩ := e
  rw [putSame] at left
  have hi : i ≠ v := by
    intro iv
    subst i
    simp only [drop, fillPut] at left right
    rw [left] at right
    exact (by cases b <;> contradiction : False)
  have hj : j ≠ v := by
    intro jv
    subst j
    simp only [drop, atPut] at left right
    rw [left] at right
    exact (by cases b <;> contradiction : False)
  unfold drop at left right
  rw [off _ _ hj] at left right
  let z := put y i (!(y i))
  let t := low f v y
  let u := low f v z
  change f (put y v t) j = b at left
  change f (put z v u) j = !b at right
  by_cases mid : f (put y v u) j = b
  · refine .step ⟨put y v u, agreePut ha hv u, ?_, ?_⟩
    · rw [commute y hi.symm, putSame]
      exact mid
    · rw [commute y hi.symm]
      exact right
  · have ut : u = !t := boolOther (by intro eq; rw [eq] at mid; contradiction)
    refine .join (j := v) (b := t) (.step ⟨put y v false, agreePut ha hv false, ?_, ?_⟩)
      (.step ⟨y, ha, left, ?_⟩)
    · rw [commute y hi.symm, putSame]; rfl
    · rw [commute y hi.symm]; exact ut
    · rw [← ut]; exact boolOther mid

theorem keepSafe {V : Type} [DecidableEq V] {R : V → Prop} {f : Net V} {v : V} (hv : ¬ R v)
    (hs : Safe R f) : Safe R (drop f v) := by
  intro x i a w
  apply hs x i a
  refine transport ?_ w
  rintro p c q d ⟨y, ha, e⟩
  by_cases hc : c = y p
  · subst c; exact atActual hv ha e
  · have flip := reverseBits e
    have eq : (!c) = y p := by rw [boolOther hc, Bool.not_not]
    rw [eq] at flip
    have back := flipWalk (atActual hv ha flip)
    rw [← eq, Bool.not_not, Bool.not_not] at back
    exact back

def Silent {V : Type} [DecidableEq V] (f : Net V) (i : V) : Prop :=
  (∀ x a, f (put x i a) = f x) ∧ (∀ x, f x i = false)

theorem dropSilent {V : Type} [DecidableEq V] (f : Net V) (v : V) : Silent (drop f v) v := by
  constructor
  · intro x a; simp [drop]
  · intro x; simp [drop]

theorem stillSilent {V : Type} [DecidableEq V] {f : Net V} {i : V} (h : Silent f i) (v : V) :
    Silent (drop f v) i := by
  by_cases hi : i = v
  · subst i; exact dropSilent _ _
  constructor
  · intro x a
    have hl : low f v (put x i a) = low f v x := by
      unfold low; rw [commute x hi, h.1]
    unfold drop fill
    rw [hl, commute x hi, h.1]
  · intro x; unfold drop; rw [off _ _ hi]; exact h.2 _

theorem eliminate {V : Type} [DecidableEq V] {R : V → Prop} {f : Net V} (hs : Safe R f)
    (s : List V) (h : ∀ v, v ∈ s → ¬ R v) :
    ∃ g : Net V, Safe R g ∧ (Fixed g → Fixed f) ∧ ∀ i, i ∈ s → Silent g i := by
  induction s with
  | nil => exact ⟨f, hs, id, by simp⟩
  | cons v l ih =>
    obtain ⟨g, hg, ext, quiet⟩ := ih fun i hin => h i (List.mem_cons_of_mem v hin)
    refine ⟨drop g v, keepSafe (h v (by simp)) hg, fun hx => ext (liftFixed hg v hx), ?_⟩
    intro i hin
    rcases List.mem_cons.mp hin with h' | h'
    · subst i; exact dropSilent _ _
    · exact stillSilent (quiet i h') v

section Projection

def expand {V : Type} (R : V → Prop) [DecidablePred R] (x : State (Subtype R)) : State V := fun v => if h : R v then x ⟨v,h⟩ else false

def restrictNet {V : Type} (R : V → Prop) [DecidablePred R] (f : Net V) : Net (Subtype R) := fun x v => f (expand R x) v.val

theorem expandPut {V : Type} [DecidableEq V] (R : V → Prop) [DecidablePred R] (x : State (Subtype R)) (i : Subtype R) (a : Bool) :
    expand R (put x i a) = put (expand R x) i.val a := by
  funext j
  by_cases he : j = i.val
  · subst j; simp [expand, i.property]
  · rw [off _ _ he]
    by_cases hj : R j
    · have ne : (⟨j,hj⟩ : Subtype R) ≠ i := fun h => he (congrArg Subtype.val h)
      simp [expand, hj, off x a ne]
    · simp [expand, hj]

theorem expandWalk {V : Type} [DecidableEq V] (R : V → Prop) [DecidablePred R] {g : Net V} {x : State (Subtype R)}
    {i j : Subtype R} {a b : Bool} (w : Walk (Arc (restrictNet R g) x) i a j b) :
    Walk (Fiber R g (expand R x)) i.val a j.val b := by
  induction w with
  | step h =>
    apply Walk.step
    refine ⟨expand R x, fun _ _ => rfl, ?_⟩
    simpa only [Arc, restrictNet, expandPut] using h
  | join _ _ l r => exact .join l r

theorem reduceToCore {V : Type} [DecidableEq V] (R : V → Prop) [DecidablePred R] {f : Net V} (hs : Safe R f)
    (s : List V) (cover : ∀ v, v ∈ s ↔ ¬ R v) :
    ∃ g : Net (Subtype R), Local g ∧ (Fixed g → Fixed f) := by
  obtain ⟨g, hg, lift, quiet⟩ := eliminate hs s fun v h => (cover v).mp h
  refine ⟨restrictNet R g, fun x i a w => hg _ i.val a (expandWalk R w), ?_⟩
  rintro ⟨x, hx⟩
  apply lift
  refine ⟨expand R x, ?_⟩
  funext j
  by_cases hj : R j
  · have eq := congrFun hx ⟨j,hj⟩
    change g (expand R x) j = x ⟨j,hj⟩ at eq
    exact eq.trans (by simp [expand, hj])
  · rw [(quiet j ((cover _).mpr hj)).2]
    simp [expand, hj]

end Projection

theorem sideData {V : Type} [DecidableEq V] {L : Rows V} {f : Net V} (hf : Realizes L f)
    {x : State V} {i j : V} {a b : Bool} (e : Arc f x i a j b) :
    (∃ d, L j i = some d) ∧ (∀ k c, k ≠ i → L j k = some c → x k = c) := by
  obtain ⟨t, ht⟩ : ∃ t, f (put x i t) j = true := by
    cases hb : b
    · exact ⟨!a, by rw [e.2, hb]; rfl⟩
    · exact ⟨a, e.1.trans hb⟩
  have side : ∀ k c, k ≠ i → L j k = some c → x k = c := by
    intro k c hk lit
    exact (off x t hk).symm.trans ((hf _ _).mp ht k c lit)
  refine ⟨?_, side⟩
  cases h : L j i with
  | some d => exact ⟨d,rfl⟩
  | none =>
    have allOn (u : Bool) : f (put x i u) j = true := by
      apply (hf _ _).mpr
      intro k c lit
      by_cases hk : k = i
      · subst k; rw [h] at lit; contradiction
      · exact (off x u hk).trans (side k c hk lit)
    have h₁ := e.1.symm.trans (allOn a)
    have h₂ := e.2.symm.trans (allOn (!a))
    rw [h₁] at h₂
    contradiction

theorem changeSides {V : Type} [DecidableEq V] {L : Rows V} {f : Net V} (hf : Realizes L f)
    {x z : State V} {i j : V} {a b : Bool} (e : Arc f x i a j b)
    (hz : ∀ k c, k ≠ i → L j k = some c → z k = c) :
    Arc f z i a j b := by
  have hx := (sideData hf e).2
  have eq (u : Bool) : f (put z i u) j = f (put x i u) j := by
    have same : f (put z i u) j = true ↔ f (put x i u) j = true := by
      rw [hf, hf]
      constructor
      · intro h k c lit
        by_cases hk : k = i
        · subst k; simpa only [atPut] using h i c lit
        · exact (off x u hk).trans (hx k c hk lit)
      · intro h k c lit
        by_cases hk : k = i
        · subst k; simpa only [atPut] using h i c lit
        · exact (off z u hk).trans (hz k c hk lit)
    exact Bool.eq_iff_iff.mpr same
  exact ⟨(eq a).trans e.1, (eq (!a)).trans e.2⟩

/-- A union over a fiber needs only one actual state. If an unfrozen
coordinate occurs among side conditions it can have only one polarity. -/
theorem unionState {V : Type} [DecidableEq V] {L : Rows V} {f : Net V} (hf : Realizes L f)
    {R : V → Prop} (hc : ∀ k, Mixed L k → R k) (x : State V) :
    ∃ z : State V, ∀ i a j b, Fiber R f x i a j b → Arc f z i a j b := by
  classical
  let z : State V := fun k => if R k then x k else decide (Side L k true)
  refine ⟨z, ?_⟩
  rintro i a j b ⟨y, hy, e⟩
  obtain ⟨⟨d, hd⟩, hs⟩ := sideData hf e
  apply changeSides hf e
  intro k c ne lit
  have sc : Side L k c := ⟨j,i,d,Ne.symm ne,hd,lit⟩
  by_cases h : R k
  · exact (if_pos h : z k = x k).trans ((hy k h).trans (hs k c ne lit))
  · cases c with
    | true => simp [z,h,sc]
    | false =>
      have nt : ¬ Side L k true := fun t => h (hc k ⟨t,sc⟩)
      simp [z,h,nt]

theorem safeMixed {V : Type} [DecidableEq V] {L : Rows V} {f : Net V} (hf : Realizes L f) (hl : Local f)
    {R : V → Prop} (hc : ∀ k, Mixed L k → R k) : Safe R f := by
  intro x i a w
  obtain ⟨z, hz⟩ := unionState hf hc x
  exact hl z i a (transport (fun k c j b e => .step (hz k c j b e)) w)

/-- Any counterexample projects to an unrestricted Boolean counterexample
on the retained coordinates. The input list may repeat entries. -/
theorem projectCounterexample {V : Type} [DecidableEq V] {L : Rows V} {f : Net V}
    (hf : Realizes L f) (hl : Local f) (hn : ¬ Fixed f)
    (R : V → Prop) (hc : ∀ k, Mixed L k → R k)
    (vertices : List V) (allV : ∀ i, i ∈ vertices) :
    ∃ g : Net (Subtype R), Local g ∧ ¬ Fixed g := by
  classical
  let s := vertices.filter (fun i => decide (¬ R i))
  have hv : ∀ i, i ∈ s ↔ ¬ R i := by intro i; simp [s,allV i]
  obtain ⟨g,hg,h⟩ := reduceToCore R (safeMixed hf hl hc) s hv
  exact ⟨g,hg,fun e => hn (h e)⟩

theorem sixMixed {V : Type} [DecidableEq V] (small : SmallCases) {L : Rows V} {f : Net V}
    (hf : Realizes L f) (hl : Local f) (hn : ¬ Fixed f)
    (vertices : List V) (allV : ∀ i, i ∈ vertices)
    (xs : List V) (core : ∀ k, Mixed L k → k ∈ xs) :
    6 ≤ xs.length := by
  apply Classical.byContradiction
  intro h
  obtain ⟨g,hg,hng⟩ := projectCounterexample hf hl hn (fun i => i ∈ xs) core vertices allV
  exact hng (small _ xs.attach (by rw [List.length_attach]; omega) (List.mem_attach xs) g hg)

theorem notSafeIfSmall {V : Type} [DecidableEq V] (small : SmallCases) {f : Net V} (hn : ¬ Fixed f)
    (vertices : List V) (allV : ∀ i, i ∈ vertices)
    (xs : List V) (short : xs.length ≤ 5) :
    ¬ Safe (fun i => i ∈ xs) f := by
  intro hs
  let R := fun i => i ∈ xs
  let s := vertices.filter (fun i => decide (¬ i ∈ xs))
  have hv : ∀ i, i ∈ s ↔ ¬ R i := by intro i; simp [s,R,allV i]
  obtain ⟨g,hg,lift⟩ := reduceToCore (fun i => i ∈ xs) hs s hv
  exact hn (lift (small _ xs.attach (by simpa using short) (List.mem_attach xs) g hg))

/-- In the tight case, forgetting even one retained bit creates a negative
walk in the union. On either half of the very same fiber no such walk exists. -/
theorem indispensable {V : Type} [DecidableEq V] (small : SmallCases) {L : Rows V} {f : Net V}
    (hf : Realizes L f) (hl : Local f) (hn : ¬ Fixed f)
    (vertices : List V) (allV : ∀ i, i ∈ vertices)
    (xs : List V) (core : ∀ k, Mixed L k → k ∈ xs)
    (six : xs.length = 6) (p : V) (hp : p ∈ xs) :
    Mixed L p ∧ ¬ Safe (fun i => i ∈ xs.erase p) f ∧
      Safe (fun i => i ∈ xs.erase p ∨ i = p) f := by
  have cut := notSafeIfSmall small hn vertices allV (xs.erase p)
    (by rw [List.length_erase_of_mem hp, six]; decide)
  have keep : ∀ i, Mixed L i → i ∈ xs.erase p ∨ i = p := by
    intro i mix
    by_cases eq : i = p
    · exact .inr eq
    · exact .inl ((List.mem_erase_of_ne eq).mpr (core i mix))
  refine ⟨?_, cut, safeMixed hf hl keep⟩
  apply Classical.byContradiction
  intro neg
  apply cut
  apply safeMixed hf hl
  intro i mix
  exact (keep i mix).resolve_right fun h => neg (h ▸ mix)

end Retained

/-
  The sink obstruction for AND-nets, formalized from the reduction of
  Gavin Lewis (Left to Solve biology desk candidate 4000).

  Bits are represented by propositions. P i j and N i j mean that i is
  respectively a positive or negative input of row j. This proof includes
  a direct fixed point construction from a bipartition. It uses neither
  the five-variable theorem nor the exhaustive search.

  The single-site clamping hypothesis expresses the consequence of
  minimality needed here. The local obstruction only needs negative
  feedback consisting of one inhibitory arc and a positive return path.
  Positive return paths cannot repeat a vertex by the acyclicity lemma.
-/
namespace AndNetSinks

/-- Reflexive transitive closure. -/
inductive Path {V : Type} (R : V → V → Prop) : V → V → Prop where
  | refl (i : V) : Path R i i
  | step {i j k : V} : R i j → Path R j k → Path R i k

theorem Path.single {V : Type} {R : V → V → Prop} {i j : V}
    (e : R i j) : Path R i j :=
  .step e (.refl j)

theorem Path.join {V : Type} {R : V → V → Prop} {i j k : V}
    (p : Path R i j) (q : Path R j k) : Path R i k := by
  induction p with
  | refl => exact q
  | step e _ ih => exact .step e (ih q)

/-- Either clamped bit value admits a solution of all the remaining rows. -/
def Clamps {V : Type} (P N : V → V → Prop) : Prop :=
  ∀ j (b : Prop), ∃ x : V → Prop, (x j ↔ b) ∧ ∀ k, k ≠ j → (x k ↔ On P N x k)

def NoOneMinus {V : Type} (P N : V → V → Prop) : Prop :=
  ∀ (x : V → Prop) (b a : V), N b a → Active P N x b a →
    Path (fun i j => P i j ∧ Active P N x i j) a b → False

def Sink {V : Type} (P : V → V → Prop) (s : V) : Prop :=
  ∀ j, ¬ P s j

/-- One of the two directions of a conflict of positive ancestor sets. -/
def Attack {V : Type} (P N : V → V → Prop) (a b : V) : Prop :=
  ∃ i j, Path P i a ∧ Path P j b ∧ N i j

def Conflict {V : Type} (P N : V → V → Prop) (a b : V) : Prop :=
  Attack P N a b ∨ Attack P N b a

def Proper {V : Type} (P N : V → V → Prop) (c : V → Prop) : Prop :=
  ∀ a b, Sink P a → Sink P b → Conflict P N a b → ¬ (c a ↔ c b)

/-- Expose the only equation violated by a clamped solution. -/
theorem pin_zero {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N) (s : V) :
    ∃ x, ¬ x s ∧ On P N x s ∧ ∀ k, k ≠ s → (x k ↔ On P N x k) := by
  obtain ⟨x, hx, rest⟩ := pin s False
  refine ⟨x, hx.mp, ?_, rest⟩
  apply Classical.byContradiction
  intro off
  apply bad x
  intro k
  by_cases e : k = s
  · subst k
    exact ⟨fun h => (hx.mp h).elim, fun h => (off h).elim⟩
  · exact rest k e

/-- In a zero-clamp at s, all positive ancestors of s have outputs true. -/
theorem ancestor_on {V : Type} {P N : V → V → Prop}
    {s : V} {x : V → Prop} (hs : On P N x s)
    (rest : ∀ k, k ≠ s → (x k ↔ On P N x k))
    {i : V} (p : Path P i s) : On P N x i := by
  induction p with
  | refl => exact hs
  | @step i j t e _ ih =>
    by_cases h : i = t
    · subst i
      exact hs
    · exact (rest i h).mp ((ih hs rest).1 i e)

/-- A positive edge cannot have a positive return path, including a loop. -/
theorem acyclic {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    {i j : V} (e : P i j) (p : Path P j i) : False := by
  obtain ⟨x, off, hs, rest⟩ := pin_zero bad pin i
  exact off ((ancestor_on hs rest p).1 i e)

theorem literal_active {V : Type} {P N : V → V → Prop} {x : V → Prop}
    {i j : V} (hj : On P N x j) (e : P i j ∨ N i j) : Active P N x i j := by
  intro eq
  have h' := eq.mp hj
  cases e with
  | inl ep =>
    rcases h'.1 i ep with h | h
    · exact h.2 (hj.1 i ep)
    · exact h.1 rfl
  | inr en => exact h'.2 i en (.inl ⟨rfl, hj.2 i en⟩)

theorem ancestor_active {V : Type} {P N : V → V → Prop}
    {s : V} {x : V → Prop} (hs : On P N x s)
    (rest : ∀ k, k ≠ s → (x k ↔ On P N x k))
    {i : V} (p : Path P i s) :
    Path (fun u v => P u v ∧ Active P N x u v) i s := by
  induction p with
  | refl => exact .refl _
  | step e q ih =>
    exact .step ⟨e, literal_active (ancestor_on hs rest q) (.inl e)⟩ (ih hs rest)

/-- No inhibitory edge lies inside one positive ancestry cone. -/
theorem no_self_conflict {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    (localNeg : NoOneMinus P N) (s : V) : ¬ Conflict P N s s := by
  intro h
  obtain ⟨x, _, hs, rest⟩ := pin_zero bad pin s
  obtain ⟨a, b, pa, pb, e⟩ := h.elim id id
  have hb := ancestor_on hs rest pb
  by_cases eq : a = s
  · subst a
    exact localNeg x s b e (literal_active hb (.inr e)) (ancestor_active hs rest pb)
  · exact hb.2 a e ((rest a eq).mpr (ancestor_on hs rest pa))

/-- Choose a reachable maximal element by one pass over a finite cover.
    This version does not even require antisymmetry. -/
theorem maximal {V : Type} (R : V → V → Prop) (r : ∀ i, R i i)
    (t : ∀ i j k, R i j → R j k → R i k) (l : List V) (start : V) :
    ∃ u, R start u ∧ ∀ v, v ∈ l → R u v → R v u := by
  induction l with
  | nil => exact ⟨start, r start, by simp⟩
  | cons a l ih =>
    obtain ⟨u, h, top⟩ := ih
    by_cases e : R u a
    · refine ⟨a, t _ _ _ h e, ?_⟩
      intro v hv av
      rcases List.mem_cons.mp hv with eq | hv
      · subst v
        exact r a
      · exact t _ _ _ (top v hv (t _ _ _ e av)) e
    · refine ⟨u, h, ?_⟩
      intro v hv uv
      rcases List.mem_cons.mp hv with eq | hv
      · subst v
        exact (e uv).elim
      · exact top v hv uv

theorem sink_above {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    {l : List V} (all : ∀ i, i ∈ l) (i : V) : ∃ s, Sink P s ∧ Path P i s := by
  obtain ⟨s, p, top⟩ := maximal (Path P) Path.refl (fun _ _ _ => Path.join) l i
  exact ⟨s, fun j e => acyclic bad pin e (top j (all j) (.single e)), p⟩

/-- Each vertex has a positive ancestor receiving an inhibitory input. -/
theorem inhibited_below {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    {l : List V} (all : ∀ i, i ∈ l) (i : V) :
    ∃ j k, Path P j i ∧ N k j := by
  obtain ⟨j, p, bot⟩ := maximal (fun a b => Path P b a) Path.refl
    (fun _ _ _ f g => g.join f) l i
  have root : ∀ a, ¬ P a j :=
    fun a e => acyclic bad pin e (bot a (all a) (.single e))
  apply Classical.byContradiction
  intro missing
  obtain ⟨x, hx, rest⟩ := pin j True
  have onj : On P N x j :=
    ⟨fun a e => (root a e).elim, fun a e => (missing ⟨j, a, p, e⟩).elim⟩
  apply bad x
  intro a
  by_cases eq : a = j
  · subst a
    exact ⟨fun _ => onj, fun _ => hx.mpr trivial⟩
  · exact rest a eq

/-- Coverage by conflict neighbors that are sinks is automatic. -/
theorem sink_neighbor {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    {l : List V} (all : ∀ i, i ∈ l) (i : V) :
    ∃ s, Sink P s ∧ Attack P N s i := by
  obtain ⟨j,k,p,e⟩ := inhibited_below bad pin all i
  obtain ⟨s,hs,q⟩ := sink_above bad pin all k
  exact ⟨s, hs, k, j, q, p, e⟩

/-- Every descendant sink of one vertex must have the same color. -/
theorem same_color {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    {l : List V} (all : ∀ i, i ∈ l) {c : V → Prop} (proper : Proper P N c)
    {i a b : V} (ha : Sink P a) (hb : Sink P b)
    (pa : Path P i a) (pb : Path P i b) (ca : c a) : c b := by
  obtain ⟨s, hs, k, j, q, p, e⟩ := sink_neighbor bad pin all i
  have sa := proper s a hs ha (.inl ⟨k, j, q, p.join pa, e⟩)
  have sb := proper s b hs hb (.inl ⟨k, j, q, p.join pb, e⟩)
  have ns : ¬ c s := fun cs => sa ⟨fun _ => ca, fun _ => cs⟩
  apply Classical.byContradiction
  intro nb
  exact sb ⟨fun h => (ns h).elim, fun h => (nb h).elim⟩

def Pull {V : Type} (P : V → V → Prop) (c : V → Prop) (i : V) : Prop :=
  ∃ s, Sink P s ∧ Path P i s ∧ c s

/-- Direct construction. Positive inputs of a selected vertex are selected.
    An unselected vertex either has an unselected positive input or receives
    a negative input from a selected vertex. -/
theorem fixed_from_coloring {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    {l : List V} (all : ∀ i, i ∈ l) {c : V → Prop} (proper : Proper P N c) :
    Fixed P N (Pull P c) := by
  intro i
  constructor
  · rintro ⟨s, hs, p, cs⟩
    constructor
    · intro j e
      exact ⟨s, hs, .step e p, cs⟩
    · rintro j e ⟨t, ht, q, ct⟩
      exact proper t s ht hs (.inl ⟨j, i, q, p, e⟩) ⟨fun _ => cs, fun _ => ct⟩
  · intro on
    obtain ⟨s, hs, p⟩ := sink_above bad pin all i
    refine ⟨s, hs, p, ?_⟩
    by_cases pred : ∃ j, P j i
    · obtain ⟨j, e⟩ := pred
      obtain ⟨t, ht, q, ct⟩ := on.1 j e
      exact same_color bad pin all proper ht hs q (.step e p) ct
    · obtain ⟨j, k, q, e⟩ := inhibited_below bad pin all i
      have eq : j = i := by
        have last : ∀ {u v}, Path P u v → u = v ∨ ∃ w, P w v := by
          intro u v r
          induction r with
          | refl => exact .inl rfl
          | @step u w v f _ ih =>
            rcases ih with he | he
            · subst w
              exact .inr ⟨u, f⟩
            · exact .inr he
        exact (last q).resolve_right pred
      subst j
      obtain ⟨t, ht, r⟩ := sink_above bad pin all k
      have nt : ¬ c t := fun ct => on.2 k e ⟨t,ht,r,ct⟩
      apply Classical.byContradiction
      intro ns
      exact proper t s ht hs (.inl ⟨k, i, r, p, e⟩)
        ⟨fun h => (nt h).elim, fun h => (ns h).elim⟩

/-- A fixed-point-free network with solvable clamps has no proper
    two-coloring of the sink conflict graph. -/
theorem nonbipartite {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    {l : List V} (all : ∀ i, i ∈ l) (c : V → Prop) : ¬ Proper P N c :=
  fun proper => bad _ (fixed_from_coloring bad pin all proper)

theorem monochrome_edge {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    (localNeg : NoOneMinus P N) {l : List V} (all : ∀ i, i ∈ l)
    (c : V → Prop) :
    ∃ a b, Sink P a ∧ Sink P b ∧ a ≠ b ∧ Conflict P N a b ∧ (c a ↔ c b) := by
  apply Classical.byContradiction
  intro none
  apply nonbipartite bad pin all c
  intro a b ha hb edge eq
  have ne : a ≠ b := by
    intro h
    subst b
    exact no_self_conflict bad pin localNeg a edge
  exact none ⟨a,b,ha,hb,ne,edge,eq⟩

/-- Deleting any one vertex leaves a genuine edge between two sinks. -/
theorem away_edge {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    (localNeg : NoOneMinus P N) {l : List V} (all : ∀ i, i ∈ l)
    (s : V) :
    ∃ a b, Sink P a ∧ Sink P b ∧ a ≠ b ∧ a ≠ s ∧ b ≠ s ∧ Conflict P N a b := by
  obtain ⟨a,b,ha,hb,ne,e,eq⟩ := monochrome_edge bad pin localNeg all (fun i => i = s)
  exact ⟨a,b,ha,hb,ne,fun h => ne (h.trans (eq.mp h).symm),
    fun h => ne ((eq.mpr h).trans h.symm),e⟩

/-- At least three distinct variables have no positive outgoing arc. -/
theorem three_sinks {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    (localNeg : NoOneMinus P N) {l : List V} (all : ∀ i, i ∈ l) :
    ∃ a b s, Sink P a ∧ Sink P b ∧ Sink P s ∧ a ≠ b ∧ a ≠ s ∧ b ≠ s := by
  obtain ⟨s,_,hs,_⟩ := monochrome_edge bad pin localNeg all (fun _ => False)
  obtain ⟨a,b,ha,hb,ab,as',bs,_⟩ := away_edge bad pin localNeg all s
  exact ⟨a,b,s,ha,hb,hs,ab,as',bs⟩

/-!
## Why a minimum counterexample admits every single-site clamp

For an input clamped to one bit, remove every row forced to zero and
propagate these zeros through positive inputs. The remaining system is a
literal induced subnet. At the corresponding extended state, every local
edge of that subnet has the same sign in the original, so negative closed
walks lift. No constant-zero gates or contradictory gate literals are
needed in the reduced instance.
-/

theorem one_minus_of_clean {V : Type} {P N : V → V → Prop}
    (h : Clean P N) : NoOneMinus P N := by
  intro x b a e act q
  have positive : ∀ {i j}, Path (fun u v => P u v ∧ Active P N x u v) i j →
      Walk P N x i j false := by
    intro i j p
    induction p with
    | refl => exact .nil _
    | step f _ ih => exact .pos f.1 f.2 ih
  exact h x b (.neg e act (positive q))

def OnSet {V : Type} (R : V → V → Prop) (Q : V → Prop) (i j : Subtype Q) : Prop :=
  R i.val j.val

theorem disjoint_subset {V : Type} {P N : V → V → Prop} (d : Disjoint P N)
    (Q : V → Prop) : Disjoint (OnSet P Q) (OnSet N Q) :=
  fun i j => d i.val j.val

/-- A consequence of dimension minimality, restricted to proper induced
    AND-nets. This does not assert that every induced subnet is clean. -/
def Minimal {V : Type} (P N : V → V → Prop) : Prop :=
  ∀ Q : V → Prop, (∃ i, ¬ Q i) → Disjoint (OnSet P Q) (OnSet N Q) →
    Clean (OnSet P Q) (OnSet N Q) → ∃ x, Fixed (OnSet P Q) (OnSet N Q) x

inductive Forced {V : Type} (P N : V → V → Prop) (v : V) (b : Prop) : V → Prop where
  | pos {j : V} : j ≠ v → P v j → ¬ b → Forced P N v b j
  | neg {j : V} : j ≠ v → N v j → b → Forced P N v b j
  | step {i j : V} : j ≠ v → P i j → Forced P N v b i → Forced P N v b j

def Keep {V : Type} (P N : V → V → Prop) (v : V) (b : Prop) (j : V) : Prop :=
  j ≠ v ∧ ¬ Forced P N v b j

def Extend {V : Type} {Q : V → Prop} (v : V) (b : Prop) (x : Subtype Q → Prop)
    (j : V) : Prop :=
  (j = v ∧ b) ∨ ∃ h : Q j, x ⟨j,h⟩

theorem ext_out {V : Type} {Q : V → Prop} {v j : V} {b : Prop}
    (x : Subtype Q → Prop) (ho : ¬ Q j) :
    Extend v b x j ↔ j = v ∧ b := by
  constructor
  · rintro (h | ⟨h,_⟩)
    · exact h
    · exact (ho h).elim
  · exact .inl

theorem ext_in {V : Type} {Q : V → Prop} {v : V} {b : Prop}
    (x : Subtype Q → Prop) (i : Subtype Q) (h : ∀ j, Q j → j ≠ v) :
    Extend v b x i.val ↔ x i := by
  constructor
  · rintro (⟨eq,_⟩ | ⟨_,hi⟩)
    · exact (h i.val i.property eq).elim
    · exact hi
  · exact fun hi => .inr ⟨i.property, hi⟩

theorem ext_clamp {V : Type} {P N : V → V → Prop} {v : V} {b : Prop}
    (x : Subtype (Keep P N v b) → Prop) : Extend v b x v ↔ b := by
  rw [ext_out x (fun h => h.1 rfl)]
  exact ⟨And.right, fun h => ⟨rfl,h⟩⟩

theorem ext_forced {V : Type} {P N : V → V → Prop} {v j : V} {b : Prop}
    (x : Subtype (Keep P N v b) → Prop) (f : Forced P N v b j) :
    ¬ Extend v b x j := by
  have ne : j ≠ v := by
    cases f with
    | pos h _ _ => exact h
    | neg h _ _ => exact h
    | step h _ _ => exact h
  rw [ext_out x (fun h => h.2 f)]
  exact fun h => ne h.1

theorem ext_forced_off {V : Type} {P N : V → V → Prop} {v j : V} {b : Prop}
    (x : Subtype (Keep P N v b) → Prop) (f : Forced P N v b j) :
    ¬ On P N (Extend v b x) j := by
  intro row
  cases f with
  | pos _ e nb => exact nb ((ext_clamp x).mp (row.1 _ e))
  | neg _ e hb => exact row.2 _ e ((ext_clamp x).mpr hb)
  | step _ e g => exact ext_forced x g (row.1 _ e)

theorem ext_toggle {V : Type} {Q : V → Prop} {v : V} (b : Prop)
    (x : Subtype Q → Prop) (i : Subtype Q) (h : ∀ j, Q j → j ≠ v) :
    Extend v b (Toggle x i) = Toggle (Extend v b x) i.val := by
  funext j
  apply propext
  by_cases k : Q j
  · let y : Subtype Q := ⟨j,k⟩
    change Extend v b (Toggle x i) y.val ↔ Toggle (Extend v b x) i.val y.val
    rw [ext_in _ y h]
    simp only [Toggle, ne_eq, Subtype.ext_iff, ext_in x y h]
  · have ne : j ≠ i.val := by
      intro eq
      subst j
      exact k i.property
    simp [Toggle, ne, ext_out _ k]

/-- Truth of a retained row is unchanged by inserting the clamped bit
    and the forced zeros. -/
theorem ext_row {V : Type} {P N : V → V → Prop} {v : V} {b : Prop}
    (x : Subtype (Keep P N v b) → Prop) (j : Subtype (Keep P N v b)) :
    On P N (Extend v b x) j.val ↔
      On (OnSet P (Keep P N v b)) (OnSet N (Keep P N v b)) x j := by
  have skipPin : ∀ i, Keep P N v b i → i ≠ v := fun _ h => h.1
  constructor
  · intro old
    exact ⟨fun i e => (ext_in x i skipPin).mp (old.1 _ e),
           fun i e hi => old.2 _ e ((ext_in x i skipPin).mpr hi)⟩
  · intro row
    constructor
    · intro i e
      by_cases eq : i = v
      · subst i
        apply (ext_clamp x).mpr
        exact Classical.byContradiction (fun nb => j.property.2 (.pos j.property.1 e nb))
      · have k : Keep P N v b i :=
          ⟨eq, fun f => j.property.2 (.step j.property.1 e f)⟩
        exact .inr ⟨k, row.1 ⟨i,k⟩ e⟩
    · rintro i e (⟨eq,hb⟩ | ⟨k,hi⟩)
      · subst i
        exact j.property.2 (.neg j.property.1 e hb)
      · exact row.2 ⟨i,k⟩ e hi

theorem ext_active {V : Type} {P N : V → V → Prop} {v : V} {b : Prop}
    (x : Subtype (Keep P N v b) → Prop) (i j : Subtype (Keep P N v b))
    (e : Active (OnSet P (Keep P N v b)) (OnSet N (Keep P N v b)) x i j) :
    Active P N (Extend v b x) i.val j.val := by
  intro eq
  rw [← ext_toggle b x i (fun _ h => h.1), ext_row, ext_row] at eq
  exact e eq

theorem ext_walk {V : Type} {P N : V → V → Prop} {v : V} {b : Prop}
    (x : Subtype (Keep P N v b) → Prop) {i j : Subtype (Keep P N v b)}
    {d : Bool}
    (w : Walk (OnSet P (Keep P N v b)) (OnSet N (Keep P N v b)) x i j d) :
    Walk P N (Extend v b x) i.val j.val d := by
  induction w with
  | nil => exact .nil _
  | pos e a _ ih => exact .pos e (ext_active x _ _ a) ih
  | neg e a _ ih => exact .neg e (ext_active x _ _ a) ih

theorem clamps_of_minimal {V : Type} {P N : V → V → Prop}
    (d : Disjoint P N) (clean : Clean P N) (small : Minimal P N) : Clamps P N := by
  intro v b
  have skipPin : ∀ i, Keep P N v b i → i ≠ v := fun _ h => h.1
  have sub : Clean (OnSet P (Keep P N v b)) (OnSet N (Keep P N v b)) := by
    intro x i w
    exact clean (Extend v b x) i.val (ext_walk x w)
  obtain ⟨x,h⟩ := small (Keep P N v b) ⟨v, fun k => k.1 rfl⟩ (disjoint_subset d _) sub
  refine ⟨Extend v b x, ext_clamp x, ?_⟩
  intro j ne
  by_cases f : Forced P N v b j
  · exact ⟨fun a => (ext_forced x f a).elim, fun a => (ext_forced_off x f a).elim⟩
  · let i : Subtype (Keep P N v b) := ⟨j, ne, f⟩
    exact (ext_in x i skipPin).trans ((h i).trans (ext_row x i).symm)

/-- Main reduction, starting with any finite AND-net minimal among its
    clean induced counterexamples. -/
theorem sink_reduction {V : Type} {P N : V → V → Prop}
    (d : Disjoint P N) (clean : Clean P N) (bad : ∀ x, ¬ Fixed P N x)
    (small : Minimal P N) {l : List V} (all : ∀ i, i ∈ l) :
    (∀ c, ¬ Proper P N c) ∧
    ∃ a b s, Sink P a ∧ Sink P b ∧ Sink P s ∧ a ≠ b ∧ a ≠ s ∧ b ≠ s := by
  have pin := clamps_of_minimal d clean small
  exact ⟨nonbipartite bad pin all, three_sinks bad pin (one_minus_of_clean clean) all⟩

end AndNetSinks

namespace AndNetSinks

theorem Trace.forget {V : Type} {P N : V → V → Prop} {x : V → Prop}
    {i j : V} {l : List V} {s : Bool} (t : Trace P N x i j l s) :
    Walk P N x i j s := by
  induction t with
  | nil => exact .nil _
  | @step i j k s t l e _ ih =>
    cases s
    · have eq : (false != t) = t := by cases t <;> rfl
      rw [eq]
      exact .pos e.2 e.1 ih
    · have eq : (true != t) = !t := by cases t <;> rfl
      rw [eq]
      exact .neg e.2 e.1 ih

theorem Walk.annotate {V : Type} {P N : V → V → Prop} {x : V → Prop}
    {i j : V} {s : Bool} (w : Walk P N x i j s) :
    ∃ l, Trace P N x i j l s := by
  induction w with
  | nil => exact ⟨[], .nil _⟩
  | @pos i j k t edge active _ ih =>
    obtain ⟨l,p⟩ := ih
    have arc : Edge P N x i j false := ⟨active, edge⟩
    have eq : (false != t) = t := by cases t <;> rfl
    exact ⟨i :: l, eq ▸ Trace.step arc p⟩
  | @neg i j k t edge active _ ih =>
    obtain ⟨l,p⟩ := ih
    have arc : Edge P N x i j true := ⟨active, edge⟩
    have eq : (true != t) = !t := by cases t <;> rfl
    exact ⟨i :: l, eq ▸ Trace.step arc p⟩

/-- Cut a trace just before an occurrence of a specified source. The
    suffix is nonempty because the source has its own outgoing step. -/
theorem Trace.cut {V : Type} {P N : V → V → Prop} {x : V → Prop}
    {i j : V} {l : List V} {s : Bool}
    (t : Trace P N x i j l s) {a : V} (mem : a ∈ l) :
    ∃ p q b c, Trace P N x i a p b ∧ Trace P N x a j q c ∧
      p.length + q.length = l.length ∧ 0 < q.length ∧ s = (b != c) := by
  induction t with
  | nil => simp at mem
  | @step i j k u v l e tail ih =>
    rcases List.mem_cons.mp mem with h | h
    · subst a
      refine ⟨[],i :: l,false,(u != v),.nil _,.step e tail,?_,?_,?_⟩
      · simp
      · simp
      · cases u <;> cases v <;> rfl
    · obtain ⟨p,q,b,c,left,right,len,pos,eq⟩ := ih h
      refine ⟨i :: p,q,(u != b),c,.step e left,right,?_,pos,?_⟩
      · simp only [List.length_cons]
        omega
      · rw [eq]
        cases u <;> cases b <;> cases c <;> rfl

/-- Peel a closed subwalk from a repetition, preserving both endpoints
    on the residual trace. Both fragments are nonempty. -/
theorem Trace.split_repeat {V : Type} {P N : V → V → Prop} {x : V → Prop}
    {i j : V} {l : List V} {s : Bool} (t : Trace P N x i j l s)
    (rep : ¬ l.Nodup) :
    ∃ a p q b c, Trace P N x a a p b ∧ Trace P N x i j q c ∧
      p.length + q.length = l.length ∧ 0 < p.length ∧ 0 < q.length ∧
      s = (b != c) := by
  induction t with
  | nil => exact (rep (by simp)).elim
  | @step i j k u v l e tail ih =>
    by_cases mem : i ∈ l
    · obtain ⟨p,q,b,c,left,right,len,pos,eq⟩ := tail.cut mem
      refine ⟨i,i :: p,q,(u != b),c,.step e left,right,?_,by simp,pos,?_⟩
      · simp only [List.length_cons]
        omega
      · rw [eq]
        cases u <;> cases b <;> cases c <;> rfl
    · have rest : ¬ l.Nodup := fun h => rep (List.nodup_cons.mpr ⟨mem,h⟩)
      obtain ⟨a,p,q,b,c,loop,r,len,pp,pq,eq⟩ := ih rest
      refine ⟨a,p,i :: q,b,(u != c),loop,.step e r,?_,pp,by simp,?_⟩
      · simp only [List.length_cons]
        omega
      · rw [eq]
        cases u <;> cases b <;> cases c <;> rfl

/-- Extract a simple negative cycle at the very same state. -/
theorem negative_simple {V : Type} {P N : V → V → Prop} {x : V → Prop}
    {i : V} {l : List V} (t : Trace P N x i i l true) :
    ∃ j p, p.Nodup ∧ Trace P N x j j p true := by
  have aux : ∀ n, ∀ a q, Trace P N x a a q true → q.length = n →
      ∃ j p, p.Nodup ∧ Trace P N x j j p true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a q r len
      by_cases nd : q.Nodup
      · exact ⟨a,q,nd,r⟩
      · obtain ⟨k,p,w,b,c,cycle,rest,sum,pp,pw,eq⟩ := r.split_repeat nd
        have one : b = true ∨ c = true := by
          cases b <;> cases c <;> first | contradiction | exact .inl rfl | exact .inr rfl
        rcases one with h | h
        · subst b
          exact ih p.length (by omega) k p cycle rfl
        · subst c
          exact ih w.length (by omega) a w rest rfl
  exact aux l.length i l t rfl

theorem clean_iff_no_simple {V : Type} {P N : V → V → Prop} :
    Clean P N ↔ NoSimpleNegativeCycle P N := by
  constructor
  · exact fun h x i _ _ t => h x i t.forget
  · intro h x i w
    obtain ⟨_,t⟩ := w.annotate
    obtain ⟨j,p,distinct,cycle⟩ := negative_simple t
    exact h x j p distinct cycle

end AndNetSinks

namespace AndNetSinks

/-- A proper subtype has a shorter finite cover. The original cover
    need not be duplicate-free. -/
theorem shorter_cover {V : Type} [DecidableEq V] (Q : V → Prop)
    (proper : ∃ v, ¬ Q v) (vs : List V) (allV : ∀ i, i ∈ vs) :
    ∃ ws : List (Subtype Q), ws.length < vs.length ∧ ∀ j, j ∈ ws := by
  classical
  obtain ⟨v,hv⟩ := proper
  let keep : V → Option (Subtype Q) :=
    fun j => if h : Q j then some ⟨j,h⟩ else none
  refine ⟨(vs.erase v).filterMap keep, ?_, ?_⟩
  · have le := List.length_filterMap_le keep (vs.erase v)
    rw [List.length_erase_of_mem (allV v)] at le
    have pos := List.length_pos_of_mem (allV v)
    omega
  · intro j
    have ne : j.val ≠ v := fun e => hv (e ▸ j.property)
    exact List.mem_filterMap.mpr ⟨j.val, (List.mem_erase_of_ne ne).mpr (allV _),
      by simp [keep, j.property]⟩

/-- A lower bound on minimal clean counterexamples holds without a
    minimality hypothesis. The induction applies to arbitrary index
    types so the smaller network can use its actual subtype. -/
theorem lift_bound {bound : Nat}
    (lower : ∀ {U : Type} [DecidableEq U] {A B : U → U → Prop},
      Disjoint A B → Clean A B → (∀ x, ¬ Fixed A B x) → Minimal A B →
      (us : List U) → (∀ i, i ∈ us) → bound ≤ us.length)
    {V : Type} [DecidableEq V] {P N : V → V → Prop}
    (d : Disjoint P N) (clean : Clean P N) (bad : ∀ x, ¬ Fixed P N x)
    (vertices : List V) (allV : ∀ i, i ∈ vertices) : bound ≤ vertices.length := by
  have aux : ∀ n, ∀ {U : Type} [DecidableEq U] {A B : U → U → Prop},
      Disjoint A B → Clean A B → (∀ x, ¬ Fixed A B x) →
      (us : List U) → (∀ i, i ∈ us) → us.length = n → bound ≤ n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind k ih =>
      intro U inst A B hd hc hb us cover size
      apply Classical.byContradiction
      intro tooShort
      have minimal : Minimal A B := by
        intro Q proper dd cc
        apply Classical.byContradiction
        intro none
        obtain ⟨ws, lt, coverW⟩ := shorter_cover Q proper us cover
        apply tooShort
        have ltK : ws.length < k := size ▸ lt
        exact Nat.le_trans (ih ws.length ltK dd cc (fun x h => none ⟨x,h⟩) ws coverW rfl) (Nat.le_of_lt ltK)
      exact tooShort (size ▸ lower hd hc hb minimal us cover)
  exact aux vertices.length d clean bad vertices allV rfl

end AndNetSinks

/- Interface between the two-sheet Boolean graph and signed AND gates.
The small-dimensional Boolean theorem is the only external mathematical
input to the numerical bound below. -/
namespace Combined
open AndNetSinks

noncomputable def rows {V : Type} (P N : V → V → Prop) : Retained.Rows V := by
  classical
  exact fun j i => if P i j then some true else if N i j then some false else none

noncomputable def net {V : Type} (P N : V → V → Prop) : Retained.Net V := by
  classical
  exact fun x j => decide (On P N (fun k => x k = true) j)

theorem eval {V : Type} (P N : V → V → Prop) (x : Retained.State V) (j : V) :
    net P N x j = true ↔ On P N (fun k => x k = true) j := by
  classical
  simp only [net,decide_eq_true_eq]

theorem litT {V : Type} {P N : V → V → Prop} {j i : V} : rows P N j i = some true ↔ P i j := by
  classical
  unfold rows
  split <;> simp_all

theorem litF {V : Type} {P N : V → V → Prop} (d : Disjoint P N) {j i : V} : rows P N j i = some false ↔ N i j := by
  classical
  by_cases h : P i j
  · simp [rows, h, d i j h]
  · simp [rows, h]

theorem realizes {V : Type} {P N : V → V → Prop} (d : Disjoint P N) : Retained.Realizes (rows P N) (net P N) := by
  intro x j
  rw [eval]
  constructor
  · intro on k c lit
    cases c with
    | true => exact on.1 k (litT.mp lit)
    | false => exact (Bool.not_eq_true _).mp (on.2 k ((litF d).mp lit))
  · intro h
    exact ⟨fun i e => h i true (litT.mpr e),
           fun i e => (Bool.not_eq_true _).mpr (h i false ((litF d).mpr e))⟩

theorem noFixed {V : Type} {P N : V → V → Prop} (bad : ∀ x, ¬ Fixed P N x) : ¬ Retained.Fixed (net P N) := by
  rintro ⟨x,h⟩
  apply bad (fun i => x i = true)
  intro j
  exact (iff_of_eq (congrArg (fun b => b = true) (congrFun h j).symm)).trans (eval P N x j)

theorem toggle {V : Type} [DecidableEq V] (x : Retained.State V) (i : V) :
    (fun k => Retained.put x i (!(x i)) k = true) =
      Toggle (fun k => x k = true) i := by
  funext j
  apply propext
  by_cases e : j = i
  · subst j; cases h : x i <;> simp [Toggle,h]
  · simp [Toggle, Retained.off _ _ e, e]

theorem active {V : Type} [DecidableEq V] {P N : V → V → Prop} {x : Retained.State V} {i j : V} {a b : Bool}
    (e : Retained.Arc (net P N) x i a j b) :
    Active P N (fun k => x k = true) i j := by
  intro eq
  rw [← toggle, ← eval, ← eval] at eq
  have same := Bool.eq_iff_iff.mpr eq
  have jump : net P N (Retained.put x i a) j ≠ net P N (Retained.put x i (!a)) j := by
    rw [e.1,e.2]; cases b <;> decide
  apply jump
  by_cases h : a = x i
  · rw [h,Retained.putSame]; exact same
  · rw [Retained.boolOther h, Bool.not_not, Retained.putSame]
    exact same.symm

theorem inputSign {V : Type} [DecidableEq V] {P N : V → V → Prop} (d : Disjoint P N) {x : Retained.State V} {i j : V} {a b : Bool}
    (e : Retained.Arc (net P N) x i a j b) : rows P N j i = some (a == b) := by
  obtain ⟨⟨c,hc⟩,_⟩ := Retained.sideData (realizes d) e
  have side (t : Bool) (on : net P N (Retained.put x i t) j = true) : t = c :=
    (Retained.atPut x i t).symm.trans (((realizes d) _ _).mp on i c hc)
  cases b with
  | true => rw [hc, ← side a e.1]; cases a <;> rfl
  | false => rw [hc, ← side (!a) e.2]; cases a <;> rfl

theorem cat {V : Type} {P N : V → V → Prop} {x : V → Prop} {i j k : V} {a b : Bool}
    (p : Walk P N x i j a) (q : Walk P N x j k b) : Walk P N x i k (a != b) := by
  induction p with
  | nil => cases b <;> exact q
  | pos e t _ ih => exact .pos e t (ih q)
  | @neg i j m c e t _ ih =>
    have rule : ((!c) != b) = (!(c != b)) := by cases c <;> cases b <;> rfl
    rw [rule]
    exact .neg e t (ih q)

theorem toSigned {V : Type} [DecidableEq V] {P N : V → V → Prop} (d : Disjoint P N) {x : Retained.State V} {i j : V} {a b : Bool}
    (w : Retained.Walk (Retained.Arc (net P N) x) i a j b) :
    Walk P N (fun k => x k = true) i j (a != b) := by
  induction w with
  | @step i j a b h =>
    have lit := inputSign d h
    have act := active h
    cases a <;> cases b
    · exact .pos (litT.mp lit) act (.nil _)
    · exact .neg ((litF d).mp lit) act (.nil _)
    · exact .neg ((litF d).mp lit) act (.nil _)
    · exact .pos (litT.mp lit) act (.nil _)
  | @join i j k a b c _ _ l r =>
    have rule : ((a != b) != (b != c)) = (a != c) := by cases a <;> cases b <;> cases c <;> rfl
    rw [← rule]
    exact cat l r

theorem localNet {V : Type} [DecidableEq V] {P N : V → V → Prop} (d : Disjoint P N) (clean : Clean P N) : Retained.Local (net P N) := by
  intro x i a w
  apply clean (fun k => x k = true) i
  have h := toSigned d w
  cases a <;> exact h

/-- Every cover of the variables used in both polarities as side inputs
has at least six entries, and three sinks can all be excluded from it. -/
theorem minimalBound {V : Type} [DecidableEq V] {P N : V → V → Prop} (small : Retained.SmallCases)
    (d : Disjoint P N) (clean : Clean P N) (bad : ∀ x, ¬ Fixed P N x)
    (minim : Minimal P N) (vertices : List V) (allV : ∀ i, i ∈ vertices) :
    9 ≤ vertices.length := by
  obtain ⟨_,a,b,s,ha,hb,hs,ab,as',bs⟩ := sink_reduction d clean bad minim allV
  let xs := ((vertices.erase a).erase b).erase s
  have core (i : V) (mix : Retained.Mixed (rows P N) i) : i ∈ xs := by
    obtain ⟨j,k,c,_,_,h⟩ := mix.1
    have pos := litT.mp h
    have avoid (v : V) (sink : Sink P v) : i ≠ v := fun e => sink j (e ▸ pos)
    unfold xs
    rw [List.mem_erase_of_ne (avoid s hs),
      List.mem_erase_of_ne (avoid b hb), List.mem_erase_of_ne (avoid a ha)]
    exact allV i
  have bound := Retained.sixMixed small (realizes d) (localNet d clean)
    (noFixed bad) vertices allV xs core
  have mb : b ∈ vertices.erase a := (List.mem_erase_of_ne ab.symm).mpr (allV b)
  have ms : s ∈ (vertices.erase a).erase b := (List.mem_erase_of_ne bs.symm).mpr
    ((List.mem_erase_of_ne as'.symm).mpr (allV s))
  unfold xs at bound
  rw [List.length_erase_of_mem ms, List.length_erase_of_mem mb,
    List.length_erase_of_mem (allV a)] at bound
  omega

end Combined

namespace Combined
open AndNetSinks

/-- This is a bound on *all* counterexamples, without a minimality condition. -/
theorem lowerNine (small : Retained.SmallCases)
    {V : Type} [DecidableEq V] {P N : V → V → Prop}
    (d : Disjoint P N) (clean : Clean P N) (bad : ∀ x, ¬ Fixed P N x)
    (vertices : List V) (allV : ∀ i, i ∈ vertices) : 9 ≤ vertices.length :=
  AndNetSinks.lift_bound (minimalBound small) d clean bad vertices allV

theorem lowerNineFin (small : Retained.SmallCases)
    {n : Nat} {P N : Fin n → Fin n → Prop}
    (d : Disjoint P N) (clean : Clean P N) (bad : ∀ x, ¬ Fixed P N x) : 9 ≤ n := by
  simpa using lowerNine small d clean bad (List.finRange n) List.mem_finRange

end Combined

/-
Ruet's 12-vertex example. We construct a consistent sign coloring at
each state, using the four live blocks. No state table is precomputed.
-/
namespace Ruet
open AndNetSinks

def X (i : Fin 4) : Fin 12 := ⟨i.val, by omega⟩
def B (i : Fin 4) : Fin 12 := ⟨i.val + 4, by omega⟩
def A (i : Fin 4) : Fin 12 := ⟨i.val + 8, by omega⟩

def P (u v : Fin 12) :=
  (∃ i, u = X i ∧ v = B i) ∨ (∃ i, (u = X i ∨ u = B i) ∧ v = A i)

def N (u v : Fin 12) :=
  ∃ i, v = X i ∧ (u = A (i+3) ∨ u = X (i+2) ∨ u = B (i+2))

theorem disjoint : Disjoint P N := by
  rintro u v (⟨i,_,hi⟩ | ⟨i,_,hi⟩) ⟨j,hj,_⟩ <;> have E := hi.symm.trans hj <;> simp [A,B,X,Fin.ext_iff] at E <;> omega

theorem on_x (z : Fin 12 → Prop) (i : Fin 4) :
    On P N z (X i) ↔ ¬z (A (i+3)) ∧ ¬z (X (i+2)) ∧ ¬z (B (i+2)) := by
  constructor
  · intro h
    exact ⟨h.2 _ ⟨i,rfl,.inl rfl⟩,h.2 _ ⟨i,rfl,.inr (.inl rfl)⟩,
      h.2 _ ⟨i,rfl,.inr (.inr rfl)⟩⟩
  · rintro ⟨ha,hx,hb⟩
    constructor
    · rintro u (⟨k,_,h⟩ | ⟨k,_,h⟩) <;> simp [X,A,B,Fin.ext_iff] at h <;> omega
    · rintro u ⟨k,h,hk⟩
      have : k = i := by simp [X,Fin.ext_iff] at h; omega
      subst k
      rcases hk with rfl | rfl | rfl
      · exact ha
      · exact hx
      · exact hb

theorem on_b (z : Fin 12 → Prop) (i : Fin 4) : On P N z (B i) ↔ z (X i) := by
  constructor
  · exact fun h => h.1 _ (.inl ⟨i,rfl,rfl⟩)
  · intro hx
    constructor
    · rintro u (⟨k,rfl,h⟩ | ⟨k,_,h⟩)
      · have : k = i := by simp [B,Fin.ext_iff] at h; omega
        rwa [this]
      · simp [A,B,Fin.ext_iff] at h; omega
    · rintro u ⟨k,h,_⟩; simp [X,B,Fin.ext_iff] at h; omega

theorem on_a (z : Fin 12 → Prop) (i : Fin 4) : On P N z (A i) ↔ z (X i) ∧ z (B i) := by
  constructor
  · intro h; exact ⟨h.1 _ (.inr ⟨i,.inl rfl,rfl⟩),h.1 _ (.inr ⟨i,.inr rfl,rfl⟩)⟩
  · rintro ⟨hx,hb⟩
    constructor
    · rintro u (⟨k,_,h⟩ | ⟨k,hk,h⟩)
      · simp [A,B,Fin.ext_iff] at h; omega
      · have : k = i := by simp [A,Fin.ext_iff] at h; omega
        subst k
        rcases hk with rfl | rfl
        · exact hx
        · exact hb
    · rintro u ⟨k,h,_⟩; simp [X,A,Fin.ext_iff] at h; omega

theorem no_fixed (z : Fin 12 → Prop) : ¬ Fixed P N z := by
  intro h
  have bb (i : Fin 4) := (h (B i)).trans (on_b z i)
  have aa (i : Fin 4) : z (A i) ↔ z (X i) := by rw [h (A i),on_a,bb,and_self]
  have xx (i : Fin 4) : z (X i) ↔ ¬z (X (i+3)) ∧ ¬z (X (i+2)) := by
    rw [h (X i),on_x,aa,bb,and_self]
  have h0 : z (X 0) ↔ ¬ z (X 3) ∧ ¬ z (X 2) := xx 0
  have h1 : z (X 1) ↔ ¬ z (X 0) ∧ ¬ z (X 3) := xx 1
  have h2 : z (X 2) ↔ ¬ z (X 1) ∧ ¬ z (X 0) := xx 2
  have h3 : z (X 3) ↔ ¬ z (X 2) ∧ ¬ z (X 1) := xx 3
  grind only

def Live (z : Fin 12 → Prop) (i : Fin 4) := z (X i) ∨ z (B i)

def Phase (z : Fin 12 → Prop) :=
  (Live z 0 ∧ ¬ Live z 3) ∨ (Live z 2 ∧ ¬ Live z 1)

def Hue (z : Fin 12 → Prop) (i : Fin 4) :=
  match i.val with
  | 0 => False
  | 1 => Phase z
  | 2 => True
  | _ => ¬ Phase z

theorem four : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem opposite (z : Fin 12 → Prop) (i : Fin 4) : ¬ (Hue z (i+2) ↔ Hue z i) := by
  rcases four i with rfl | rfl | rfl | rfl
  · change ¬ (True ↔ False); simp
  · change ¬ ((¬ Phase z) ↔ Phase z); grind only
  · change ¬ (False ↔ True); simp
  · change ¬ (Phase z ↔ ¬ Phase z); grind only

theorem adjacent (z : Fin 12 → Prop) (i : Fin 4) :
    Live z (i+3) → ¬ Live z (i+2) → ¬ (Hue z (i+3) ↔ Hue z i) := by
  rcases four i with rfl | rfl | rfl | rfl
  · change Live z 3 → ¬ Live z 2 → ¬ ((¬ Phase z) ↔ False)
    unfold Phase; grind only
  · change Live z 0 → ¬ Live z 3 → ¬ (False ↔ Phase z)
    unfold Phase; grind only
  · change Live z 1 → ¬ Live z 0 → ¬ (Phase z ↔ True)
    unfold Phase; grind only
  · change Live z 2 → ¬ Live z 1 → ¬ (True ↔ ¬ Phase z)
    unfold Phase; grind only

def idx (v : Fin 12) : Fin 4 := ⟨v.val % 4, Nat.mod_lt _ (by decide)⟩
def Color (z : Fin 12 → Prop) (v : Fin 12) : Prop :=
  ((v.val < 8 ∨ Live z (idx v)) ∧ Hue z (idx v)) ∨
  (8 ≤ v.val ∧ ¬Live z (idx v) ∧ ¬Hue z (idx v + 1))

theorem cx (z : Fin 12 → Prop) (i : Fin 4) : Color z (X i) ↔ Hue z i := by
  have r : ∀ k, idx (X k) = k := by decide
  have lt : ∀ k, (X k).val < 8 := by decide
  simp [Color, r, lt i, Nat.not_le.mpr (lt i)]

theorem cb (z : Fin 12 → Prop) (i : Fin 4) : Color z (B i) ↔ Hue z i := by
  have r : ∀ k, idx (B k) = k := by decide
  have lt : ∀ k, (B k).val < 8 := by decide
  simp [Color, r, lt i, Nat.not_le.mpr (lt i)]

theorem ca (z : Fin 12 → Prop) (i : Fin 4) : Color z (A i) ↔
    (Live z i ∧ Hue z i) ∨ (¬Live z i ∧ ¬ Hue z (i+1)) := by
  have r : ∀ k, idx (A k) = k := by decide
  have le : ∀ k, 8 ≤ (A k).val := by decide
  simp [Color, r, le i, Nat.not_lt.mpr (le i)]

theorem otherOn {u v w : Fin 12} {z : Fin 12 → Prop}
    (act : Active P N z u v) (ne : w ≠ u) :
    (P w v → z w) ∧ (N w v → ¬z w) := by
  by_cases h : On P N z v
  · exact ⟨h.1 w,h.2 w⟩
  · have t : On P N (Toggle z u) v := by
      apply Classical.byContradiction
      intro no
      exact act ⟨fun a => (h a).elim,fun a => (no a).elim⟩
    exact ⟨fun p => ((t.1 w p).resolve_left (fun bad => ne bad.1)).2,
      fun n hw => t.2 w n (.inr ⟨ne,hw⟩)⟩

theorem xb : ∀ i j, X i ≠ B j := by decide
theorem xa : ∀ i j, X i ≠ A j := by decide
theorem ba : ∀ i j, B i ≠ A j := by decide

theorem positive {u v : Fin 12} {z : Fin 12 → Prop}
    (e : P u v) (act : Active P N z u v) : Color z u ↔ Color z v := by
  rcases e with ⟨i,rfl,rfl⟩ | ⟨i,hu,rfl⟩
  · rw [cx,cb]
  · rcases hu with rfl | rfl
    · have live : Live z i := .inr ((otherOn act (xb i i).symm).1 (.inr ⟨i,.inr rfl,rfl⟩))
      simp [cx,ca,live]
    · have live : Live z i := .inl ((otherOn act (xb i i)).1 (.inr ⟨i,.inl rfl,rfl⟩))
      simp [cb,ca,live]

theorem negative {u v : Fin 12} {z : Fin 12 → Prop}
    (e : N u v) (act : Active P N z u v) : ¬ (Color z u ↔ Color z v) := by
  obtain ⟨i,rfl,h⟩ := e
  rcases h with rfl | rfl | rfl
  · have nx := (otherOn act (xa (i+2) (i+3))).2 ⟨i,rfl,.inr (.inl rfl)⟩
    have nb := (otherOn act (ba (i+2) (i+3))).2 ⟨i,rfl,.inr (.inr rfl)⟩
    have dead : ¬ Live z (i+2) := fun l => l.elim nx nb
    have prev : ∀ k : Fin 4, k+3+1 = k := by decide
    rw [ca,cx,prev]
    have adj := adjacent z i
    grind only
  · rw [cx,cx]; exact opposite z i
  · rw [cb,cx]; exact opposite z i

theorem clean : Clean P N := by
  intro z i cyc
  have color_walk : ∀ {a b d}, Walk P N z a b d →
      (d = true ↔ ¬ (Color z a ↔ Color z b)) := by
    intro a b d w
    induction w with
    | nil => simp
    | pos e act _ ih => rw [positive e act]; exact ih
    | neg e act _ ih =>
      have ne := negative e act
      grind only
  exact (color_walk cyc).mp rfl Iff.rfl

theorem witness : ∃ p n : Fin 12 → Fin 12 → Prop,
    Disjoint p n ∧ NoSimpleNegativeCycle p n ∧ ∀ x, ¬ Fixed p n x :=
  ⟨P,N,disjoint,clean_iff_no_simple.mp clean,no_fixed⟩
end Ruet

namespace AndNetSinks

/-- Conflict independence, with loops excluded on the selected vertices. -/
def Independent {V : Type} (P N : V → V → Prop) (x : V → Prop) : Prop :=
  ∀ i j, x i → x j → ¬ Conflict P N i j

/-- Maximal independent set in the equivalent dominating-set form. -/
def MaxIndependent {V : Type} (P N : V → V → Prop) (x : V → Prop) : Prop :=
  Independent P N x ∧ ∀ i, ¬ x i → ∃ j, x j ∧ Conflict P N i j

theorem closed_down {V : Type} {P N : V → V → Prop} {x : V → Prop}
    (on : ∀ i, x i → On P N x i) {i j : V} (p : Path P i j) (hj : x j) : x i := by
  induction p with
  | refl => exact hj
  | step e _ ih => exact (on _ (ih hj)).1 _ e

theorem independent_of_on {V : Type} {P N : V → V → Prop} {x : V → Prop}
    (on : ∀ i, x i → On P N x i) : Independent P N x := by
  have noAttack : ∀ i j, x i → x j → ¬ Attack P N i j := by
    rintro i j hi hj ⟨a,b,p,q,e⟩
    exact (on b (closed_down on q hj)).2 a e (closed_down on p hi)
  intro i j hi hj edge
  exact edge.elim (noAttack i j hi hj) (noAttack j i hj hi)

/-- Raising the clamped sink would give a fixed point unless that sink
    directly inhibits a selected vertex. -/
theorem sink_hits_true {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) {s : V} (sink : Sink P s) (loop : ¬ N s s)
    {x : V → Prop} (hs : On P N x s)
    (rest : ∀ i, i ≠ s → (x i ↔ On P N x i)) :
    ∃ i, N s i ∧ x i := by
  apply Classical.byContradiction
  intro none
  apply bad (fun i => i = s ∨ x i)
  intro i
  constructor
  · intro hi
    have old : On P N x i := by
      by_cases eq : i = s
      · subst i
        exact hs
      · exact (rest i eq).mp (hi.resolve_left eq)
    refine ⟨fun j e => .inr (old.1 j e), ?_⟩
    rintro j e (eq | h)
    · subst j
      by_cases a : i = s
      · subst i
        exact loop e
      · exact none ⟨i, e, hi.resolve_left a⟩
    · exact old.2 j e h
  · intro row
    by_cases eq : i = s
    · exact .inl eq
    refine .inr ((rest i eq).mpr ⟨?_, fun j e h => row.2 j e (.inr h)⟩)
    intro j e
    exact (row.1 j e).resolve_left (fun h => sink i (h ▸ e))

/-- From a false, non-clamped coordinate, trace backwards to a true
    inhibitor of a positive ancestor. -/
theorem false_witness {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    {l : List V} (allV : ∀ i, i ∈ l)
    {s : V} (sink : Sink P s) {x : V → Prop}
    (rest : ∀ j, j ≠ s → (x j ↔ On P N x j))
    (i : V) (hi : ¬ x i) (ne : i ≠ s) :
    ∃ j, x j ∧ Attack P N j i := by
  let R := fun u v => u = v ∨ (¬ x v ∧ Path P v u)
  have trans : ∀ u v w, R u v → R v w → R u w := by
    rintro u v w (rfl | ⟨_,p⟩) h
    · exact h
    · rcases h with rfl | ⟨f,q⟩
      · exact .inr ⟨by assumption,p⟩
      · exact .inr ⟨f,q.join p⟩
  obtain ⟨a, ha, bottom⟩ := maximal R (fun _ => .inl rfl) trans l i
  have fa : ¬ x a ∧ Path P a i := ha.elim (fun eq => eq ▸ And.intro hi (Path.refl i)) id
  have diff : a ≠ s := by
    intro eq
    subst a
    have only : ∀ {u v}, Path P u v → Sink P u → v = u := by
      intro u v p h
      cases p with
      | refl => rfl
      | step e _ => exact (h _ e).elim
    exact ne (only fa.2 sink)
  apply Classical.byContradiction
  intro none
  apply fa.1
  apply (rest a diff).mpr
  constructor
  · intro b e
    apply Classical.byContradiction
    intro fb
    have h := bottom b (allV b) (.inr ⟨fb, .single e⟩)
    have p : Path P a b := h.elim (fun eq => eq ▸ Path.refl b) And.right
    exact acyclic bad pin e p
  · intro j e hj
    exact none ⟨j,hj,j,a,.refl j,fa.2,e⟩

/-- Every sink has its own maximal independent set in which it is the
    unique enabled outsider. -/
theorem sink_witness {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    (localNeg : NoOneMinus P N) {l : List V} (allV : ∀ i, i ∈ l)
    {s : V} (sink : Sink P s) :
    ∃ x, MaxIndependent P N x ∧ (∀ i, (¬ x i ∧ On P N x i) ↔ i = s) ∧
      ∃ j, x j ∧ N s j ∧ ∀ a, a ≠ s → Path P a s → ¬ Conflict P N a j := by
  obtain ⟨x,off,hs,rest⟩ := pin_zero bad pin s
  have on : ∀ i, x i → On P N x i := by
    intro i h
    by_cases eq : i = s
    · subst i
      exact hs
    · exact (rest i eq).mp h
  have ind := independent_of_on on
  have loop : ¬ N s s :=
    fun e => no_self_conflict bad pin localNeg s (.inl ⟨s,s,.refl s,.refl s,e⟩)
  obtain ⟨j,e,hj⟩ := sink_hits_true bad sink loop hs rest
  refine ⟨x, ⟨ind,?_⟩, ?_, j, hj, e, ?_⟩
  · intro i hi
    by_cases eq : i = s
    · subst i
      exact ⟨j,hj,.inl ⟨s,j,.refl s,.refl j,e⟩⟩
    · obtain ⟨k,hk,a⟩ := false_witness bad pin allV sink rest i hi eq
      exact ⟨k,hk,.inr a⟩
  · intro i
    constructor
    · rintro ⟨fi,oi⟩
      exact Classical.byContradiction (fun ne => fi ((rest i ne).mpr oi))
    · rintro rfl
      exact ⟨off,hs⟩
  · intro a ne p
    exact ind a j ((rest a ne).mpr (ancestor_on hs rest p)) hj

/-- Every sink has a neighbor outside the union of the neighborhoods
    of ALL its strict ancestors. This is the sink sieve in candidate 4000. -/
theorem private_neighbor {V : Type} {P N : V → V → Prop}
    (d : Disjoint P N) (clean : Clean P N) (bad : ∀ x, ¬ Fixed P N x)
    (small : Minimal P N) {l : List V} (allV : ∀ i, i ∈ l)
    {s : V} (sink : Sink P s) :
    ∃ j, Conflict P N s j ∧ ∀ a, a ≠ s → Path P a s → ¬ Conflict P N a j := by
  obtain ⟨_,_,_,j,_,e,priv⟩ := sink_witness bad (clamps_of_minimal d clean small)
    (one_minus_of_clean clean) allV sink
  exact ⟨j,.inl ⟨s,j,.refl s,.refl j,e⟩,priv⟩

end AndNetSinks

namespace AndNetSinks

def Remove {V : Type} (N : V → V → Prop) (s y i j : V) : Prop :=
  N i j ∧ (i ≠ s ∨ j ≠ y)

def Clear {V : Type} (s : V) (x : V → Prop) (i : V) : Prop := i ≠ s ∧ x i

theorem toggle_cancel {V : Type} (x : V → Prop) (i : V) :
    Toggle (Toggle x i) i = x := by
  classical
  funext j
  by_cases h : j = i <;> simp [Toggle,h]

theorem clear_toggle {V : Type} (x : V → Prop) (s i : V) :
    Clear s (Toggle x i) = Clear s x ∨ Clear s (Toggle x i) = Toggle (Clear s x) i := by
  by_cases e : i = s
  · subst i
    left
    funext j
    by_cases h : j = s <;> simp [Toggle,Clear,h]
  · right
    funext j
    by_cases h : j = i
    · subst j
      simp [Toggle,Clear,e]
    · simp [Toggle,Clear,h]

theorem clear_on {V : Type} {P N : V → V → Prop} {s y j : V} {x : V → Prop}
    (sink : Sink P s) (old : On P (Remove N s y) x j) :
    On P N (Clear s x) j := by
  constructor
  · intro i p
    exact ⟨fun eq => sink j (eq ▸ p),old.1 i p⟩
  · intro i n h
    exact old.2 i ⟨n,.inl h.1⟩ h.2

theorem clear_active {V : Type} {P N : V → V → Prop} {s y i j : V} {x : V → Prop}
    (sink : Sink P s) (lit : P i j ∨ N i j)
    (act : Active P (Remove N s y) x i j) : Active P N (Clear s x) i j := by
  by_cases r : On P (Remove N s y) x j
  · exact literal_active (clear_on sink r) lit
  have t : On P (Remove N s y) (Toggle x i) j := by
    apply Classical.byContradiction
    intro f
    exact act ⟨fun h => (r h).elim,fun h => (f h).elim⟩
  have a := literal_active (clear_on sink t) lit
  rcases clear_toggle x s i with eq | eq
  · rw [eq] at a
    exact a
  · rw [eq] at a
    intro same
    apply a
    rw [toggle_cancel]
    exact same.symm

/-- A local negative closed walk after deleting an inhibitory edge from
    a positive sink would already occur at the state with that sink off. -/
theorem deletion_clean {V : Type} {P N : V → V → Prop} {s : V}
    (clean : Clean P N) (sink : Sink P s) (y : V) :
    Clean P (Remove N s y) := by
  have lift : ∀ x i j d, Walk P (Remove N s y) x i j d → Walk P N (Clear s x) i j d := by
    intro x i j d w
    induction w with
    | nil => exact .nil _
    | pos e a _ ih => exact .pos e (clear_active sink (.inl e) a) ih
    | neg e a _ ih => exact .neg e.1 (clear_active sink (.inr e.1) a) ih
  exact fun x i w => clean _ _ (lift x i i true w)

/-- Minimality in the number of arcs, only for single negative deletions. -/
def ArcMinimal {V : Type} (P N : V → V → Prop) : Prop :=
  ∀ s y, N s y → Clean P (Remove N s y) → ∃ x, Fixed P (Remove N s y) x

/-- Removing a sink's inhibition leaves no crossing in either direction
    between the two positive ancestry cones. -/
theorem unique_crossing {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (clean : Clean P N) (small : ArcMinimal P N)
    {s y : V} (sink : Sink P s) (e : N s y) :
    ¬ Conflict P (Remove N s y) s y := by
  obtain ⟨x,h⟩ := small s y e (deletion_clean clean sink y)
  have changed : x s ∧ x y := by
    apply Classical.byContradiction
    intro none
    apply bad x
    intro i
    constructor
    · intro hi
      have r := (h i).mp hi
      refine ⟨r.1,?_⟩
      intro j n hj
      by_cases u : j = s
      · subst j
        by_cases v : i = y
        · subst i
          exact none ⟨hj,hi⟩
        · exact r.2 s ⟨n,.inr v⟩ hj
      · exact r.2 j ⟨n,.inl u⟩ hj
    · intro row
      exact (h i).mpr ⟨row.1,fun j n => row.2 j n.1⟩
  exact independent_of_on (fun i => (h i).mp) s y changed.1 changed.2

end AndNetSinks

namespace AndNetSinks

theorem paths_antisymm {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    {a b : V} (p : Path P a b) (q : Path P b a) : a = b := by
  cases p with
  | refl => rfl
  | step e r => exact (acyclic bad pin e (r.join q)).elim

theorem sink_path {V : Type} {P : V → V → Prop} {s i : V}
    (hs : Sink P s) (p : Path P s i) : s = i := by
  cases p with
  | refl => rfl
  | step e _ => exact (hs _ e).elim

/-- Every negative input originating from a sink is a primitive
    conflict. Neither strict ancestor cone already sees the other side. -/
theorem primitive {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    (clean : Clean P N) (small : ArcMinimal P N)
    {s y : V} (hs : Sink P s) (e : N s y) :
    (∀ a, a ≠ s → Path P a s → ¬ Conflict P N a y) ∧
    (∀ b, b ≠ y → Path P b y → ¬ Conflict P N s b) := by
  have uniq := unique_crossing bad clean small hs e
  have ne : s ≠ y := by
    intro eq
    subst y
    exact no_self_conflict bad pin (one_minus_of_clean clean) s
      (.inl ⟨s,s,.refl _,.refl _,e⟩)
  constructor
  · rintro a diff p (⟨i,j,r,t,n⟩ | ⟨i,j,r,t,n⟩)
    · have own : i ≠ s := fun eq => diff (sink_path hs (eq ▸ r)).symm
      exact uniq (.inl ⟨i,j,r.join p,t,n,.inl own⟩)
    · have own : i ≠ s := fun eq => ne (sink_path hs (eq ▸ r))
      exact uniq (.inr ⟨i,j,r,t.join p,n,.inl own⟩)
  · rintro b diff p (⟨i,j,r,t,n⟩ | ⟨i,j,r,t,n⟩)
    · have trg : j ≠ y := fun eq => diff (paths_antisymm bad pin p (eq ▸ t))
      exact uniq (.inl ⟨i,j,r,t.join p,n,.inr trg⟩)
    · have own : i ≠ s := fun eq => ne (sink_path hs ((eq ▸ r : Path P s b).join p))
      exact uniq (.inr ⟨i,j,r.join p,t,n,.inl own⟩)

end AndNetSinks

namespace AndNetSinks

/-- A useful consequence of uniqueness. Any positive sink reachable
    from a target inhibited by h cannot itself inhibit h. -/
theorem sink_cannot_return {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    (clean : Clean P N) (small : ArcMinimal P N)
    {h q s : V} (out : N h q) (hs : Sink P s) (p : Path P q s) : ¬ N s h := by
  intro back
  have diff : h ≠ s := by
    intro eq
    subst h
    exact no_self_conflict bad pin (one_minus_of_clean clean) s
      (.inl ⟨s,s,.refl _,.refl _,back⟩)
  exact unique_crossing bad clean small hs back
    (.inr ⟨h,q,.refl _,p,out,.inl diff⟩)

/-- Minimum degree three from the normalized root hypotheses. Every
    vertex inherits two neighbors from a root's inhibitors. A sink above
    any negative use of that root supplies a third distinct neighbor. -/
theorem min_degree_three {V : Type} {P N : V → V → Prop}
    (bad : ∀ x, ¬ Fixed P N x) (pin : Clamps P N)
    (clean : Clean P N) (small : ArcMinimal P N)
    {l : List V} (allV : ∀ i, i ∈ l)
    (roots : ∀ h, (∀ j, ¬ P j h) → ∃ a b q, a ≠ b ∧ N a h ∧ N b h ∧ N h q)
    (i : V) :
    ∃ a b s, Conflict P N i a ∧ Conflict P N i b ∧ Conflict P N i s ∧
      a ≠ b ∧ a ≠ s ∧ b ≠ s ∧ Sink P s := by
  obtain ⟨h, p, bot⟩ := maximal (fun a b => Path P b a) Path.refl
    (fun _ _ _ f g => g.join f) l i
  have root : ∀ a, ¬ P a h :=
    fun a e => acyclic bad pin e (bot a (allV a) (.single e))
  obtain ⟨a,b,q,ne,na,nb,out⟩ := roots h root
  obtain ⟨s,hs,r⟩ := sink_above bad pin allV q
  have noBack := sink_cannot_return bad pin clean small out hs r
  exact ⟨a,b,s,.inr ⟨a,h,.refl _,p,na⟩,.inr ⟨b,h,.refl _,p,nb⟩,
    .inl ⟨h,q,p,r,out⟩,ne,fun eq => noBack (eq ▸ na),fun eq => noBack (eq ▸ nb),hs⟩

end AndNetSinks

theorem Bio.and_net_no_local_negative_cycle_no_fixed_point_min_dimension.proof : type_of% @Bio.and_net_no_local_negative_cycle_no_fixed_point_min_dimension.statement := by
  constructor
  · intro V inst L f hf hl hn R hc vs hall
    exact Retained.projectCounterexample hf hl hn R hc vs hall
  · exact ⟨fun small _ _ _ d h bad => Combined.lowerNineFin small d
      (AndNetSinks.clean_iff_no_simple.mpr h) bad, Ruet.witness⟩
