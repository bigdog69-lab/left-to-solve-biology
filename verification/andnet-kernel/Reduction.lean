/-
Retained-coordinate reduction for Boolean networks.
The proof extends the five-coordinate argument of Gavin Lewis (LTS desk 4000).
A coordinate that appears on just one side among the *side* literals can be
eliminated. We never assume that global and local interaction graphs coincide.
-/
namespace Retained

abbrev State (V : Type) := V → Bool
abbrev Net (V : Type) := State V → State V
abbrev Signed (V : Type) := V → Bool → V → Bool → Prop

variable {V : Type} [DecidableEq V]

def put (x : State V) (i : V) (a : Bool) : State V :=
  fun j => if j = i then a else x j

@[simp] theorem atPut (x : State V) (i : V) (a : Bool) :
    put x i a i = a := by simp [put]

theorem off (x : State V) {i j : V} (a : Bool) (h : j ≠ i) :
    put x i a j = x j := by simp [put, h]

@[simp] theorem putSame (x : State V) (i : V) :
    put x i (x i) = x := by funext j; by_cases h : j = i <;> simp [put, h]

@[simp] theorem putTwice (x : State V) (i : V) (a b : Bool) :
    put (put x i a) i b = put x i b := by
  funext j; by_cases h : j = i <;> simp [put, h]

theorem commute (x : State V) {i j : V} (h : i ≠ j) (a b : Bool) :
    put (put x i a) j b = put (put x j b) i a := by
  funext u
  by_cases hi : u = i
  · subst u; simp [put, h]
  · simp [put, hi]

/-- Signed two-sheet graph. The edge is positive iff a = b.
The two tests evaluate exactly the endpoints of the i-edge through x. -/
def Arc (f : Net V) (x : State V) : Signed V := fun i a j b =>
  f (put x i a) j = b ∧ f (put x i (!a)) j = !b

theorem reverseBits {f : Net V} {x : State V} {i j : V} {a b : Bool}
    (h : Arc f x i a j b) : Arc f x i (!a) j (!b) :=
  ⟨h.2, by simpa using h.1⟩

inductive Walk (E : Signed V) : Signed V where
  | step {i j : V} {a b : Bool} : E i a j b → Walk E i a j b
  | join {i j k : V} {a b c : Bool} :
      Walk E i a j b → Walk E j b k c → Walk E i a k c

/-- A negative closed walk contains a negative cycle by splitting at repeats. -/
def Local (f : Net V) : Prop := ∀ x i a, ¬ Walk (Arc f x) i a i (!a)

def Fixed (f : Net V) : Prop := ∃ x, f x = x

def Agree (R : V → Prop) (x y : State V) := ∀ v, R v → x v = y v

def Fiber (R : V → Prop) (f : Net V) (x : State V) : Signed V := fun i a j b =>
  ∃ y, Agree R x y ∧ Arc f y i a j b

def Safe (R : V → Prop) (f : Net V) : Prop :=
  ∀ x i a, ¬ Walk (Fiber R f x) i a i (!a)

omit [DecidableEq V] in
theorem transport {E D : Signed V}
    (edge : ∀ i a j b, E i a j b → Walk D i a j b)
    {i j : V} {a b : Bool} (w : Walk E i a j b) : Walk D i a j b := by
  induction w with
  | step h => exact edge _ _ _ _ h
  | join _ _ l r => exact .join l r

theorem flipWalk {R : V → Prop} {f : Net V} {x : State V}
    {i j : V} {a b : Bool} (w : Walk (Fiber R f x) i a j b) :
    Walk (Fiber R f x) i (!a) j (!b) := by
  induction w with
  | step h =>
    obtain ⟨y, ha, e⟩ := h
    exact .step ⟨y, ha, reverseBits e⟩
  | join _ _ l r => exact .join l r

theorem agreePut {R : V → Prop} {x y : State V} {v : V}
    (h : Agree R x y) (hv : ¬ R v) (a : Bool) : Agree R x (put y v a) := by
  intro j hj
  have ne : j ≠ v := fun e => hv (e ▸ hj)
  rw [off y a ne]
  exact h j hj

def low (f : Net V) (v : V) (x : State V) := f (put x v false) v

def fill (f : Net V) (v : V) (x : State V) := put x v (low f v x)

/-- Frozen coordinates are represented by a constant zero output. -/
def drop (f : Net V) (v : V) : Net V := fun x => put (f (fill f v x)) v false

@[simp] theorem fillPut (f : Net V) (v : V) (x : State V) (a : Bool) :
    fill f v (put x v a) = fill f v x := by simp [fill, low]

theorem lowSolves {R : V → Prop} {f : Net V} (hs : Safe R f) (v : V) (x : State V) :
    f (fill f v x) v = low f v x := by
  unfold fill
  cases h : low f v x with
  | false => exact h
  | true =>
    cases h₁ : f (put x v true) v with
    | true => rfl
    | false =>
      exact False.elim (hs x v false (.step ⟨x, fun _ _ => rfl, h, h₁⟩))

theorem liftFixed {R : V → Prop} {f : Net V} (hs : Safe R f)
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
theorem atActual {R : V → Prop} {f : Net V} {v : V} (hv : ¬ R v)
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

theorem keepSafe {R : V → Prop} {f : Net V} {v : V} (hv : ¬ R v)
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

def Silent (f : Net V) (i : V) : Prop :=
  (∀ x a, f (put x i a) = f x) ∧ (∀ x, f x i = false)

theorem dropSilent (f : Net V) (v : V) : Silent (drop f v) v := by
  constructor
  · intro x a; simp [drop]
  · intro x; simp [drop]

theorem stillSilent {f : Net V} {i : V} (h : Silent f i) (v : V) :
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

theorem eliminate {R : V → Prop} {f : Net V} (hs : Safe R f)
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
variable (R : V → Prop) [DecidablePred R]

def expand (x : State (Subtype R)) : State V := fun v => if h : R v then x ⟨v,h⟩ else false

def restrictNet (f : Net V) : Net (Subtype R) := fun x v => f (expand R x) v.val

theorem expandPut (x : State (Subtype R)) (i : Subtype R) (a : Bool) :
    expand R (put x i a) = put (expand R x) i.val a := by
  funext j
  by_cases he : j = i.val
  · subst j; simp [expand, i.property]
  · rw [off _ _ he]
    by_cases hj : R j
    · have ne : (⟨j,hj⟩ : Subtype R) ≠ i := fun h => he (congrArg Subtype.val h)
      simp [expand, hj, off x a ne]
    · simp [expand, hj]

theorem expandWalk {g : Net V} {x : State (Subtype R)}
    {i j : Subtype R} {a b : Bool} (w : Walk (Arc (restrictNet R g) x) i a j b) :
    Walk (Fiber R g (expand R x)) i.val a j.val b := by
  induction w with
  | step h =>
    apply Walk.step
    refine ⟨expand R x, fun _ _ => rfl, ?_⟩
    simpa only [Arc, restrictNet, expandPut] using h
  | join _ _ l r => exact .join l r

theorem reduceToCore {f : Net V} (hs : Safe R f)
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

/-- A row is a partial sign assignment, so a variable cannot appear with
both polarities in one row. Empty conjunctions are allowed. -/
abbrev Rows (V : Type) := V → V → Option Bool

omit [DecidableEq V] in
def Realizes (L : Rows V) (f : Net V) : Prop :=
  ∀ x j, f x j = true ↔ ∀ k c, L j k = some c → x k = c

def Side (L : Rows V) (k : V) (c : Bool) : Prop :=
  ∃ j i d, i ≠ k ∧ L j i = some d ∧ L j k = some c

def Mixed (L : Rows V) (k : V) := Side L k true ∧ Side L k false

theorem sideData {L : Rows V} {f : Net V} (hf : Realizes L f)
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

theorem changeSides {L : Rows V} {f : Net V} (hf : Realizes L f)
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
theorem unionState {L : Rows V} {f : Net V} (hf : Realizes L f)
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

theorem safeMixed {L : Rows V} {f : Net V} (hf : Realizes L f) (hl : Local f)
    {R : V → Prop} (hc : ∀ k, Mixed L k → R k) : Safe R f := by
  intro x i a w
  obtain ⟨z, hz⟩ := unionState hf hc x
  exact hl z i a (transport (fun k c j b e => .step (hz k c j b e)) w)

/-- Any counterexample projects to an unrestricted Boolean counterexample
on the retained coordinates. The input list may repeat entries. -/
theorem projectCounterexample {L : Rows V} {f : Net V}
    (hf : Realizes L f) (hl : Local f) (hn : ¬ Fixed f)
    (R : V → Prop) (hc : ∀ k, Mixed L k → R k)
    (vertices : List V) (allV : ∀ i, i ∈ vertices) :
    ∃ g : Net (Subtype R), Local g ∧ ¬ Fixed g := by
  classical
  let s := vertices.filter (fun i => decide (¬ R i))
  have hv : ∀ i, i ∈ s ↔ ¬ R i := by intro i; simp [s,allV i]
  obtain ⟨g,hg,h⟩ := reduceToCore R (safeMixed hf hl hc) s hv
  exact ⟨g,hg,fun e => hn (h e)⟩

/-- The small-dimensional input from Tonello, Farcot and Chaouiya (2018).
This is an explicit hypothesis, never an axiom or a computed answer. -/
def SmallCases : Prop :=
  ∀ (U : Type) [DecidableEq U] (us : List U), us.length ≤ 5 → (∀ i, i ∈ us) →
    ∀ g : Net U, Local g → Fixed g

theorem sixMixed (small : SmallCases) {L : Rows V} {f : Net V}
    (hf : Realizes L f) (hl : Local f) (hn : ¬ Fixed f)
    (vertices : List V) (allV : ∀ i, i ∈ vertices)
    (xs : List V) (core : ∀ k, Mixed L k → k ∈ xs) :
    6 ≤ xs.length := by
  apply Classical.byContradiction
  intro h
  obtain ⟨g,hg,hng⟩ := projectCounterexample hf hl hn (fun i => i ∈ xs) core vertices allV
  exact hng (small _ xs.attach (by rw [List.length_attach]; omega) (List.mem_attach xs) g hg)

theorem notSafeIfSmall (small : SmallCases) {f : Net V} (hn : ¬ Fixed f)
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
theorem indispensable (small : SmallCases) {L : Rows V} {f : Net V}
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
