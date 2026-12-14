/-
  One-vertex deletion obstruction for AND-network conflict graphs.

  The abstract theorem uses just two properties of the conflict graph
  reduction of Gavin Lewis (desk candidate 4000). It also has an AND
  specialization below, proved from clamping and two inhibitors below
  each vertex without assuming the directed search or saturation.

  Colors are predicates, so agreement of colors is logical equivalence.
  Everything uses Lean core only.
-/
namespace RobustConflict

variable {V : Type} {G D : V → V → Prop}

/-- Every vertex has a conflict outside D avoiding any prescribed vertex.
    For a finite simple graph this just says that there are two such neighbors. -/
def Blockers (G D : V → V → Prop) : Prop :=
  ∀ x v, ∃ y, y ≠ v ∧ G x y ∧ ¬ D x y

/-- Weak form of the independent-set condition. An outsider only needs
    to send D to each of its neighbors in the set. -/
def Witnesses (G D : V → V → Prop) : Prop :=
  ∀ T : V → Prop, (∃ y, T y) → (∀ i j, T i → T j → ¬ G i j) →
    ∃ x, ¬ T x ∧ ∀ y, T y → G x y → D x y

def ProperOff (G : V → V → Prop) (v : V) (c : V → Prop) : Prop :=
  ∀ x y, x ≠ v → y ≠ v → G x y → ¬ (c x ↔ c y)

/-- For the two colors, two successive changes preserve the color. -/
theorem color_back {a b c : Prop} (h : ¬ (a ↔ b)) (k : ¬ (a ↔ c)) : b ↔ c := by
  by_cases ha : a
  · exact ⟨fun hb => (h ⟨fun _ => hb, fun _ => ha⟩).elim,
           fun hc => (k ⟨fun _ => hc, fun _ => ha⟩).elim⟩
  · have force : ∀ p : Prop, ¬ (a ↔ p) → p := by
      intro p hp
      apply Classical.byContradiction
      intro np
      exact hp ⟨fun h => (ha h).elim, fun h => (np h).elim⟩
    exact ⟨fun _ => force c k, fun _ => force b h⟩

/-- The whole conflict graph has no odd-cycle transversal of size one.
    Take the color of a blocker of v. Its witness cannot be v. A blocker
    of the witness, chosen away from v, has the original color. -/
theorem nonbipartite_after_deletion (block : Blockers G D) (wit : Witnesses G D)
    (v : V) (c : V → Prop) : ¬ ProperOff G v c := by
  intro proper
  obtain ⟨y, hyv, vy, nd⟩ := block v v
  let T : V → Prop := fun i => i ≠ v ∧ (c i ↔ c y)
  have ty : T y := ⟨hyv, Iff.rfl⟩
  have indep : ∀ i j, T i → T j → ¬ G i j := by
    intro i j hi hj e
    exact proper i j hi.1 hj.1 e (hi.2.trans hj.2.symm)
  obtain ⟨x, out, sends⟩ := wit T ⟨y, ty⟩ indep
  have xv : x ≠ v := by
    intro eq
    subst x
    exact nd (sends y ty vy)
  obtain ⟨z, zv, xz, blocked⟩ := block x v
  have diff : ¬ (c x ↔ c y) := fun eq => out ⟨xv, eq⟩
  exact blocked (sends z ⟨zv, color_back (proper x z xv zv xz) diff⟩ xz)

/-- If deleting the sink v makes the sink graph bipartite, some
    nonsink has v as its only possible descendant sink. S denotes
    sinks and R the allowed lift from a vertex to its descendant. -/
theorem sole_sink {v : V} (obstruction : ∀ c, ¬ ProperOff G v c)
    (S : V → Prop) (R : V → V → Prop)
    (covers : ∀ i, ∃ s, S s ∧ R i s)
    (self : ∀ s, S s → R s s)
    (lift : ∀ i j s t, G i j → R i s → R j t → G s t)
    (c : V → Prop)
    (proper : ∀ s t, S s → S t → s ≠ v → t ≠ v → G s t → ¬ (c s ↔ c t)) :
    ∃ p, p ≠ v ∧ ¬ S p ∧ R p v ∧ ∀ t, S t → R p t → t = v := by
  apply Classical.byContradiction
  intro none
  have alt : ∀ i, i ≠ v → ∃ s, S s ∧ R i s ∧ s ≠ v := by
    intro i iv
    apply Classical.byContradiction
    intro isolated
    have unique : ∀ t, S t → R i t → t = v := by
      intro t st rit
      exact Classical.byContradiction (fun tv => isolated ⟨t, st, rit, tv⟩)
    obtain ⟨s, ss, ris⟩ := covers i
    have si : ¬ S i := fun h => iv (unique i h (self i h))
    exact none ⟨i, iv, si, (unique s ss ris) ▸ ris, unique⟩
  let pull : V → Prop := fun i => ∃ s, S s ∧ R i s ∧ s ≠ v ∧ c s
  apply obstruction pull
  intro i j iv jv edge eq
  by_cases yes : pull i
  · obtain ⟨s, ss, ris, sv, cs⟩ := yes
    obtain ⟨t, st, rjt, tv, ct⟩ := eq.mp ⟨s, ss, ris, sv, cs⟩
    exact proper s t ss st sv tv (lift i j s t edge ris rjt) ⟨fun _ => ct, fun _ => cs⟩
  · obtain ⟨s, ss, ris, sv⟩ := alt i iv
    obtain ⟨t, st, rjt, tv⟩ := alt j jv
    exact proper s t ss st sv tv (lift i j s t edge ris rjt)
      ⟨fun cs => (yes ⟨s, ss, ris, sv, cs⟩).elim,
       fun ct => (yes (eq.mpr ⟨t, st, rjt, tv, ct⟩)).elim⟩

/-! Specialization to the original AND rows. Here P i j means that i
    is a positive input of j, and similarly N for a negative input.
    We use attack in the direction *into* a row's positive ancestry.
    The relevant D x y is simply the absence of an attack from y to x. -/

variable {P N : V → V → Prop}

inductive Path (P : V → V → Prop) : V → V → Prop where
  | refl (x) : Path P x x
  | snoc {x y z} : Path P x y → P y z → Path P x z

theorem Path.trans {x y z : V} (a : Path P x y) (b : Path P y z) : Path P x z := by
  induction b with
  | refl => exact a
  | snoc _ e ih => exact .snoc ih e

def Attack (P N : V → V → Prop) (x y : V) : Prop :=
  ∃ i j, Path P i x ∧ Path P j y ∧ N i j

def Conflict (P N : V → V → Prop) (x y : V) : Prop :=
  Attack P N x y ∨ Attack P N y x

def Sink (P : V → V → Prop) (i : V) : Prop := ∀ j, ¬ P i j

def On (P N : V → V → Prop) (s : V → Prop) (x : V) : Prop :=
  (∀ y, P y x → s y) ∧ (∀ y, N y x → ¬ s y)

def Fixed (P N : V → V → Prop) (s : V → Prop) : Prop :=
  ∀ i, s i ↔ On P N s i

/-- Minimality in dimension yields a solution on the free coordinates
    after clamping a nonempty set. -/
def Clamp (P N : V → V → Prop) : Prop :=
  ∀ (C b : V → Prop), (∃ i, C i) →
    ∃ s : V → Prop, (∀ i, C i → (s i ↔ b i)) ∧ (∀ i, ¬ C i → (s i ↔ On P N s i))

/-- The hypothesis used for two blockers. It follows by choosing a
    root below x and one of its two distinct inhibitors away from v. -/
def TwoBelow (P N : V → V → Prop) : Prop :=
  ∀ x v, ∃ j a, Path P j x ∧ N a j ∧ a ≠ v

theorem two_from_roots (root : ∀ x, ∃ r, Path P r x ∧ ∀ i, ¬ P i r)
    (two : ∀ r, (∀ i, ¬ P i r) → ∃ a b, N a r ∧ N b r ∧ a ≠ b) :
    TwoBelow P N := by
  intro x v
  obtain ⟨r, path, start⟩ := root x
  obtain ⟨a, b, ha, hb, diff⟩ := two r start
  by_cases eq : a = v
  · exact ⟨r, b, path, hb, fun bv => diff (eq.trans bv.symm)⟩
  · exact ⟨r, a, path, ha, eq⟩

theorem conflict_lift (i j s t : V) (edge : Conflict P N i j)
    (p : Path P i s) (q : Path P j t) : Conflict P N s t := by
  rcases edge with ⟨a, b, h, k, e⟩ | ⟨a, b, h, k, e⟩
  · exact .inl ⟨a, b, h.trans p, k.trans q, e⟩
  · exact .inr ⟨a, b, h.trans q, k.trans p, e⟩

theorem blockers_of_two (two : TwoBelow P N) :
    Blockers (Conflict P N) (fun x y => ¬ Attack P N y x) := by
  intro x v
  obtain ⟨j, a, path, neg, diff⟩ := two x v
  have att : Attack P N a x := ⟨a, j, .refl _, path, neg⟩
  exact ⟨a, diff, .inr att, fun nope => nope att⟩

/-- A nonempty independent set T cannot attack every outsider with
    which it conflicts. Otherwise fix its ancestors high and every
    attacked vertex low. No choice of free bits disturbs those pins. -/
theorem witnesses_of_clamp (bad : ∀ s, ¬ Fixed P N s) (pin : Clamp P N) :
    Witnesses (Conflict P N) (fun x y => ¬ Attack P N y x) := by
  intro T ne independent
  apply Classical.byContradiction
  intro none
  let up : V → Prop := fun i => ∃ t, T t ∧ Path P i t
  let down : V → Prop := fun i => ∃ t, T t ∧ Attack P N t i
  have disjoint : ∀ i, down i → ¬ up i := by
    rintro i ⟨t, ht, a, b, pa, pb, e⟩ ⟨u, hu, q⟩
    exact independent t u ht hu (.inl ⟨a, b, pa, pb.trans q, e⟩)
  have dominated : ∀ i t, T t → Conflict P N i t → down i := by
    intro i t ht adj
    apply Classical.byContradiction
    intro outside
    exact none ⟨i, fun hi => independent i t hi ht adj,
      fun y hy _ e => outside ⟨y, hy, e⟩⟩
  let C : V → Prop := fun i => up i ∨ down i
  obtain ⟨t, ht⟩ := ne
  obtain ⟨s, held, free⟩ := pin C up ⟨t, .inl ⟨t, ht, .refl _⟩⟩
  have high : ∀ i, up i → s i := fun i h => (held i (.inl h)).mpr h
  have low : ∀ i, down i → ¬ s i :=
    fun i h si => disjoint i h ((held i (.inr h)).mp si)
  apply bad s
  intro i
  by_cases fixed : C i
  · rcases fixed with h | h
    · refine ⟨fun _ => ?_, fun _ => high i h⟩
      obtain ⟨u, hu, p⟩ := h
      constructor
      · intro j pos
        exact high j ⟨u, hu, (Path.snoc (.refl _) pos).trans p⟩
      · intro j neg
        exact low j (dominated j u hu (.inl ⟨j, i, .refl _, p, neg⟩))
    · refine ⟨fun si => (low i h si).elim, fun on => ?_⟩
      obtain ⟨u, hu, a, b, pa, pb, neg⟩ := h
      cases pb with
      | refl => exact (on.2 a neg (high a ⟨u, hu, pa⟩)).elim
      | snoc q e =>
        exact (low _ ⟨u, hu, a, b, pa, q, neg⟩ (on.1 _ e)).elim
  · exact free i fixed

/-- Network-level result. The no-local-negative-cycle and minimum-size
    arguments are used upstream to obtain the stated hypotheses. -/
theorem and_deletion (bad : ∀ s, ¬ Fixed P N s) (pin : Clamp P N)
    (two : TwoBelow P N) (v : V) (c : V → Prop) :
    ¬ ProperOff (Conflict P N) v c :=
  nonbipartite_after_deletion (blockers_of_two two) (witnesses_of_clamp bad pin) v c

theorem and_sole_sink (bad : ∀ s, ¬ Fixed P N s) (pin : Clamp P N)
    (two : TwoBelow P N) (above : ∀ i, ∃ t, Sink P t ∧ Path P i t)
    {v : V} (c : V → Prop)
    (proper : ∀ s t, Sink P s → Sink P t → s ≠ v → t ≠ v →
      Conflict P N s t → ¬ (c s ↔ c t)) :
    ∃ p, p ≠ v ∧ ¬ Sink P p ∧ Path P p v ∧ ∀ t, Sink P t → Path P p t → t = v :=
  sole_sink (and_deletion bad pin two v) (Sink P) (Path P) above
    (fun i _ => .refl i) conflict_lift c proper

/-! Stronger direct route. No clamping or independent-set hypothesis
    is needed. Solve on the two color classes outside a silent site.
    If the omitted site has an external positive child, project the
    coloring to the whole graph first. -/

/-- U is closed under taking positive parents. For each of its
    vertices there is an inhibitor from U somewhere below it. -/
theorem solve_colors (U c : V → Prop)
    (closed : ∀ i j, P i j → U j → U i)
    (below : ∀ x, U x → ∃ j a, Path P j x ∧ N a j ∧ U a)
    (proper : ∀ i j, U i → U j → Conflict P N i j → ¬ (c i ↔ c j)) :
    ∀ x, U x → ((U x ∧ c x) ↔ On P N (fun i => U i ∧ c i) x) := by
  have same : ∀ i j, P i j → U j → (c i ↔ c j) := by
    intro i j p uj
    have ui := closed i j p uj
    obtain ⟨b, a, path, neg, ua⟩ := below i ui
    have ai : Conflict P N a i := .inl ⟨a, b, .refl _, path, neg⟩
    have aj : Conflict P N a j := .inl ⟨a, b, .refl _, .snoc path p, neg⟩
    exact color_back (proper a i ua ui ai) (proper a j ua uj aj)
  intro x ux
  constructor
  · rintro ⟨_, cx⟩
    constructor
    · exact fun i p => ⟨closed i x p ux, (same i x p ux).mpr cx⟩
    · rintro i n ⟨ui, ci⟩
      exact proper i x ui ux (.inl ⟨i, x, .refl _, .refl _, n⟩)
        ⟨fun _ => cx, fun _ => ci⟩
  · intro on
    refine ⟨ux, ?_⟩
    obtain ⟨j, a, path, neg, ua⟩ := below x ux
    cases path with
    | snoc _ p => exact (same _ _ p ux).mp (on.1 _ p).2
    | refl =>
      apply Classical.byContradiction
      intro no
      exact proper a x ua ux (.inl ⟨a, x, .refl _, .refl _, neg⟩)
        ⟨fun ca => (on.2 _ neg ⟨ua, ca⟩).elim, fun cx => (no cx).elim⟩

/-- A two-coloring away from any one site gives an explicit witness
    to fixed-point existence. No dimension or minimality assumption. -/
theorem fixed_after_coloring (two : TwoBelow P N) (v : V) (c : V → Prop)
    (proper : ProperOff (Conflict P N) v c) : ∃ s, Fixed P N s := by
  classical
  by_cases child : ∃ w, w ≠ v ∧ P v w
  · obtain ⟨w, wv, p⟩ := child
    let f : V → V := fun i => if i = v then w else i
    have outside : ∀ i, f i ≠ v := by
      intro i
      by_cases e : i = v
      · simpa [f, e] using wv
      · simp [f, e]
    have lift : ∀ i, Path P i (f i) := by
      intro i
      by_cases e : i = v
      · subst i
        exact (show f v = w by simp [f]).symm ▸ (Path.snoc (.refl v) p)
      · simpa [f, e] using (Path.refl (P := P) i)
    have allBelow : ∀ x : V, True → ∃ j a, Path P j x ∧ N a j ∧ True := by
      intro x _
      obtain ⟨j, a, r, n, _⟩ := two x v
      exact ⟨j, a, r, n, trivial⟩
    exact ⟨fun i => True ∧ c (f i), fun x =>
      solve_colors (fun _ => True) (fun i => c (f i)) (fun _ _ _ _ => trivial)
        allBelow (fun i j _ _ e => proper (f i) (f j) (outside i) (outside j)
          (conflict_lift i j (f i) (f j) e (lift i) (lift j))) x trivial⟩
  · let U := fun i => i ≠ v
    have closed : ∀ i j, P i j → U j → U i := by
      intro i j p uj iv
      subst i
      exact child ⟨j, uj, p⟩
    have complete : ∀ d : V → Prop, ProperOff (Conflict P N) v d →
        ¬ On P N (fun i => U i ∧ d i) v → ∃ s, Fixed P N s := by
      intro d hd off
      refine ⟨fun i => U i ∧ d i, ?_⟩
      intro x
      by_cases xv : x = v
      · subst x
        exact ⟨fun h => (h.1 rfl).elim, fun h => (off h).elim⟩
      · exact solve_colors U d closed (fun i _ => two i v) hd x xv
    by_cases on : On P N (fun i => U i ∧ c i) v
    · apply complete (fun i => ¬ c i)
      · intro i j hi hj e eq
        apply proper i j hi hj e
        exact ⟨fun ci => Classical.byContradiction (fun nj => eq.mpr nj ci),
               fun cj => Classical.byContradiction (fun ni => eq.mp ni cj)⟩
      · intro other
        obtain ⟨j, a, path, neg, av⟩ := two v v
        cases path with
        | snoc _ p => exact (other.1 _ p).2 (on.1 _ p).2
        | refl => exact other.2 a neg ⟨av, fun ca => on.2 a neg ⟨av, ca⟩⟩
    · exact complete c proper on

theorem direct_deletion (bad : ∀ s, ¬ Fixed P N s) (two : TwoBelow P N)
    (v : V) (c : V → Prop) : ¬ ProperOff (Conflict P N) v c := by
  intro proper
  obtain ⟨s, hs⟩ := fixed_after_coloring two v c proper
  exact bad s hs

theorem direct_sole_sink (bad : ∀ s, ¬ Fixed P N s)
    (two : TwoBelow P N) (above : ∀ i, ∃ t, Sink P t ∧ Path P i t)
    {v : V} (c : V → Prop)
    (proper : ∀ s t, Sink P s → Sink P t → s ≠ v → t ≠ v →
      Conflict P N s t → ¬ (c s ↔ c t)) :
    ∃ p, p ≠ v ∧ ¬ Sink P p ∧ Path P p v ∧ ∀ t, Sink P t → Path P p t → t = v :=
  sole_sink (direct_deletion bad two v) (Sink P) (Path P) above
    (fun i _ => .refl i) conflict_lift c proper

end RobustConflict
