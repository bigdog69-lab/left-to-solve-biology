import Reduction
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

/-- One AND gate, including the empty conjunction. -/
def On {V : Type} (P N : V → V → Prop) (x : V → Prop) (j : V) : Prop :=
  (∀ i, P i j → x i) ∧ (∀ i, N i j → ¬ x i)

def Fixed {V : Type} (P N : V → V → Prop) (x : V → Prop) : Prop :=
  ∀ j, x j ↔ On P N x j

/-- Either clamped bit value admits a solution of all the remaining rows. -/
def Clamps {V : Type} (P N : V → V → Prop) : Prop :=
  ∀ j (b : Prop), ∃ x : V → Prop, (x j ↔ b) ∧ ∀ k, k ≠ j → (x k ↔ On P N x k)

def Toggle {V : Type} (x : V → Prop) (i j : V) : Prop :=
  (j = i ∧ ¬ x j) ∨ (j ≠ i ∧ x j)

/-- The finite-difference test for a local arc. -/
def Active {V : Type} (P N : V → V → Prop) (x : V → Prop) (i j : V) : Prop :=
  ¬ (On P N x j ↔ On P N (Toggle x i) j)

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

/-- The Boolean index is true exactly for an odd number of negative arcs. -/
inductive Walk {V : Type} (P N : V → V → Prop) (x : V → Prop) :
    V → V → Bool → Prop where
  | nil (i : V) : Walk P N x i i false
  | pos {i j k : V} {d : Bool} : P i j → Active P N x i j →
      Walk P N x j k d → Walk P N x i k d
  | neg {i j k : V} {d : Bool} : N i j → Active P N x i j →
      Walk P N x j k d → Walk P N x i k (!d)

/-- Absence of local negative closed walks, equivalently absence of local
    negative cycles by splitting a walk at a repeated vertex. -/
def Clean {V : Type} (P N : V → V → Prop) : Prop :=
  ∀ (x : V → Prop) (i : V), ¬ Walk P N x i i true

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

def Disjoint {V : Type} (P N : V → V → Prop) : Prop :=
  ∀ (i j : V), P i j → ¬ N i j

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

variable {V : Type} [DecidableEq V] {P N : V → V → Prop}

noncomputable def rows (P N : V → V → Prop) : Retained.Rows V := by
  classical
  exact fun j i => if P i j then some true else if N i j then some false else none

noncomputable def net (P N : V → V → Prop) : Retained.Net V := by
  classical
  exact fun x j => decide (On P N (fun k => x k = true) j)

omit [DecidableEq V] in
theorem eval (P N : V → V → Prop) (x : Retained.State V) (j : V) :
    net P N x j = true ↔ On P N (fun k => x k = true) j := by
  classical
  simp only [net,decide_eq_true_eq]

omit [DecidableEq V] in
theorem litT {j i : V} : rows P N j i = some true ↔ P i j := by
  classical
  unfold rows
  split <;> simp_all

omit [DecidableEq V] in
theorem litF (d : Disjoint P N) {j i : V} : rows P N j i = some false ↔ N i j := by
  classical
  by_cases h : P i j
  · simp [rows, h, d i j h]
  · simp [rows, h]

omit [DecidableEq V] in
theorem realizes (d : Disjoint P N) : Retained.Realizes (rows P N) (net P N) := by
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

omit [DecidableEq V] in
theorem noFixed (bad : ∀ x, ¬ Fixed P N x) : ¬ Retained.Fixed (net P N) := by
  rintro ⟨x,h⟩
  apply bad (fun i => x i = true)
  intro j
  exact (iff_of_eq (congrArg (fun b => b = true) (congrFun h j).symm)).trans (eval P N x j)

theorem toggle (x : Retained.State V) (i : V) :
    (fun k => Retained.put x i (!(x i)) k = true) =
      Toggle (fun k => x k = true) i := by
  funext j
  apply propext
  by_cases e : j = i
  · subst j; cases h : x i <;> simp [Toggle,h]
  · simp [Toggle, Retained.off _ _ e, e]

theorem active {x : Retained.State V} {i j : V} {a b : Bool}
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

theorem inputSign (d : Disjoint P N) {x : Retained.State V} {i j : V} {a b : Bool}
    (e : Retained.Arc (net P N) x i a j b) : rows P N j i = some (a == b) := by
  obtain ⟨⟨c,hc⟩,_⟩ := Retained.sideData (realizes d) e
  have side (t : Bool) (on : net P N (Retained.put x i t) j = true) : t = c :=
    (Retained.atPut x i t).symm.trans (((realizes d) _ _).mp on i c hc)
  cases b with
  | true => rw [hc, ← side a e.1]; cases a <;> rfl
  | false => rw [hc, ← side (!a) e.2]; cases a <;> rfl

omit [DecidableEq V] in
theorem cat {x : V → Prop} {i j k : V} {a b : Bool}
    (p : Walk P N x i j a) (q : Walk P N x j k b) : Walk P N x i k (a != b) := by
  induction p with
  | nil => cases b <;> exact q
  | pos e t _ ih => exact .pos e t (ih q)
  | @neg i j m c e t _ ih =>
    have rule : ((!c) != b) = (!(c != b)) := by cases c <;> cases b <;> rfl
    rw [rule]
    exact .neg e t (ih q)

theorem toSigned (d : Disjoint P N) {x : Retained.State V} {i j : V} {a b : Bool}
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

theorem localNet (d : Disjoint P N) (clean : Clean P N) : Retained.Local (net P N) := by
  intro x i a w
  apply clean (fun k => x k = true) i
  have h := toSigned d w
  cases a <;> exact h

/-- Every cover of the variables used in both polarities as side inputs
has at least six entries, and three sinks can all be excluded from it. -/
theorem minimalBound (small : Retained.SmallCases)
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

namespace AndNetSinks

/-- One local signed arc. True denotes an inhibitory arc. -/
def Edge {V : Type} (P N : V → V → Prop) (x : V → Prop)
    (i j : V) (s : Bool) : Prop :=
  Active P N x i j ∧ (if s then N i j else P i j)

/-- Record each traversed arc's source in order, excluding the last
    endpoint. For a closed walk, the trace is simple exactly when
    that list is duplicate-free. Sign parity uses Boolean inequality. -/
inductive Trace {V : Type} (P N : V → V → Prop) (x : V → Prop) :
    V → V → List V → Bool → Prop where
  | nil (i : V) : Trace P N x i i [] false
  | step {i j k : V} {s t : Bool} {l : List V} :
      Edge P N x i j s → Trace P N x j k l t → Trace P N x i k (i :: l) (s != t)

def NoSimpleNegativeCycle {V : Type} (P N : V → V → Prop) : Prop :=
  ∀ (x : V → Prop) (i : V) (l : List V), l.Nodup → ¬ Trace P N x i i l true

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

/- Link the package's independent finite Boolean and saturation developments.
   Signs: AndNetSinks.Walk carries parity (true means negative);
   AndNetSaturation.Walk carries the sign itself (false means negative). -/
namespace Eleven
open AndNetSinks
variable {V : Type} {P N : V → V → Prop}

def Small (b : Nat) : Prop :=
  ∀ (U : Type) [DecidableEq U] (us : List U), us.length ≤ b → (∀ i, i ∈ us) →
    ∀ g : Retained.Net U, Retained.Local g → Retained.Fixed g

theorem senders_large [DecidableEq V] {b : Nat} (small : Small b)
    (d : Disjoint P N) (clean : Clean P N) (bad : ∀ x, ¬ Fixed P N x)
    (vs : List V) (allV : ∀ i, i ∈ vs)
    (xs : List V) (covers : ∀ i, ¬ Sink P i → i ∈ xs) :
    b + 1 ≤ xs.length := by
  have mixed : ∀ i, Retained.Mixed (Combined.rows P N) i → i ∈ xs := by
    intro i mix
    obtain ⟨j,k,c,_,_,h⟩ := mix.1
    exact covers i (fun sink => sink j (Combined.litT.mp h))
  obtain ⟨g,hg,hng⟩ := Retained.projectCounterexample (Combined.realizes d)
    (Combined.localNet d clean) (Combined.noFixed bad) (fun i => i ∈ xs) mixed vs allV
  apply Classical.byContradiction
  intro hn
  exact hng (small _ xs.attach (by rw [List.length_attach]; omega) (List.mem_attach xs) g hg)

theorem lower [DecidableEq V] {b : Nat} (small : Small b)
    (d : Disjoint P N) (clean : Clean P N) (bad : ∀ x, ¬ Fixed P N x)
    (vs : List V) (allV : ∀ i, i ∈ vs) : b + 4 ≤ vs.length := by
  refine lift_bound ?_ d clean bad vs allV
  intro U inst P N d clean bad min vs allV
  obtain ⟨_,a,c,s,ha,hc,hs,ac,as',cs⟩ := sink_reduction d clean bad min allV
  let xs := ((vs.erase a).erase c).erase s
  have cover (i : U) (h : ¬ Sink P i) : i ∈ xs := by
    have avoid (v : U) (sink : Sink P v) : i ≠ v := fun e => h (e.symm ▸ sink)
    unfold xs
    rw [List.mem_erase_of_ne (avoid s hs),
      List.mem_erase_of_ne (avoid c hc), List.mem_erase_of_ne (avoid a ha)]
    exact allV i
  have bound := senders_large small d clean bad vs allV xs cover
  have mc : c ∈ vs.erase a := (List.mem_erase_of_ne ac.symm).mpr (allV c)
  have ms : s ∈ (vs.erase a).erase c := (List.mem_erase_of_ne cs.symm).mpr
    ((List.mem_erase_of_ne as'.symm).mpr (allV s))
  unfold xs at bound
  rw [List.length_erase_of_mem ms, List.length_erase_of_mem mc,
    List.length_erase_of_mem (allV a)] at bound
  omega

/-- Generalized clamping: U lists the coordinates left free, c the
prescription for the other coordinates. -/
def clamp (U c : V → Prop) (x : Subtype U → Prop) (j : V) :=
  (¬ U j ∧ c j) ∨ ∃ h : U j, x ⟨j,h⟩

theorem cin {U c : V → Prop} (x : Subtype U → Prop) (j : Subtype U) :
    clamp U c x j.val ↔ x j := by simp [clamp,j.property]

theorem cout {U c : V → Prop} (x : Subtype U → Prop) {j : V} (nj : ¬ U j) :
    clamp U c x j ↔ c j := by simp [clamp,nj]

theorem ctog {U c : V → Prop} (x : Subtype U → Prop) (i : Subtype U) :
    clamp U c (Toggle x i) = Toggle (clamp U c x) i.val := by
  funext j
  apply propext
  by_cases h : U j
  · let y : Subtype U := ⟨j,h⟩
    change clamp U c (Toggle x i) y.val ↔ Toggle (clamp U c x) i.val y.val
    rw [cin]
    simp only [Toggle, ne_eq, Subtype.ext_iff, cin]
  · have ne : j ≠ i.val := fun e => h (e.symm ▸ i.property)
    simp [Toggle,ne,cout _ h]

/-- A minimal counterexample has no invariant proper coordinate face,
provided fixed coordinates supply the requested inputs of all free rows. -/
theorem no_face (d : Disjoint P N) (cl : Clean P N)
    (bad : ∀ x, ¬ Fixed P N x) (minim : Minimal P N)
    (U c : V → Prop) (proper : ∃ j, ¬ U j)
    (neutral : ∀ i j, ¬ U i → U j → (P i j → c i) ∧ (N i j → ¬ c i))
    (stable : ∀ x i, ¬ U i → (c i ↔ On P N (clamp U c x) i)) : False := by
  have row (x : Subtype U → Prop) (j : Subtype U) :
      On P N (clamp U c x) j.val ↔ On (OnSet P U) (OnSet N U) x j := by
    constructor
    · intro h
      exact ⟨fun i e => (cin x i).mp (h.1 i.val e),fun i e a => h.2 i.val e ((cin x i).mpr a)⟩
    · intro h
      constructor
      · intro i e
        by_cases u : U i
        · exact .inr ⟨u,h.1 ⟨i,u⟩ e⟩
        · exact .inl ⟨u,(neutral i _ u j.property).1 e⟩
      · rintro i e (⟨u,hc⟩|⟨u,hi⟩)
        · exact (neutral _ _ u j.property).2 e hc
        · exact h.2 ⟨i,u⟩ e hi
  have act (x : Subtype U → Prop) (i j : Subtype U)
      (a : Active (OnSet P U) (OnSet N U) x i j) :
      Active P N (clamp U c x) i.val j.val := by
    intro eq
    rw [← ctog,row,row] at eq
    exact a eq
  have sub : Clean (OnSet P U) (OnSet N U) := by
    intro x i w
    have lift : ∀ {i j b}, Walk (OnSet P U) (OnSet N U) x i j b →
        Walk P N (clamp U c x) i.val j.val b := by
      intro i j b q
      induction q with
      | nil => exact .nil _
      | pos e a _ ih => exact .pos e (act _ _ _ a) ih
      | neg e a _ ih => exact .neg e (act _ _ _ a) ih
    exact cl _ _ (lift w)
  obtain ⟨x,hx⟩ := minim U proper (disjoint_subset d U) sub
  apply bad (clamp U c x)
  intro j
  by_cases u : U j
  · exact (cin x ⟨j,u⟩).trans ((hx ⟨j,u⟩).trans (row _ _).symm)
  · exact (cout x u).trans (stable x j u)

theorem last {i j : V} (q : Path P i j) : i = j ∨ ∃ z, Path P i z ∧ P z j := by
  induction q with
  | refl => exact .inl rfl
  | @step i j k e _ ih =>
    rcases ih with rfl | ⟨z,path,f⟩
    · exact .inr ⟨i,.refl _,e⟩
    · exact .inr ⟨z,.step e path,f⟩

/-- Strengthening of the maximal-set test. Even an arbitrary nonempty
independent set has some neighbor not attacked by the set. -/
theorem open_neighbor (d : Disjoint P N) (cl : Clean P N)
    (bad : ∀ x, ¬ Fixed P N x) (minim : Minimal P N)
    (T : V → Prop) (nonempty : ∃ j, T j)
    (ind : ∀ i j, T i → T j → ¬Conflict P N i j) :
    ∃ x, (∃ j, T j ∧ Conflict P N x j) ∧ ∀ j, T j → ¬ Attack P N j x := by
  let c := fun x => ∃ j, T j ∧ Path P x j
  let B := fun x => ∃ j, T j ∧ Conflict P N x j
  let U := fun x => ¬ c x ∧ ¬ B x
  have sep (x : V) : c x → ¬ B x := by
    rintro ⟨i,hi,u⟩ ⟨j,hj,e⟩
    apply ind i j hi hj
    rcases e with ⟨a,b,p,q,f⟩|⟨a,b,p,q,f⟩
    · exact .inl ⟨a,b,p.join u,q,f⟩
    · exact .inr ⟨a,b,p,q.join u,f⟩
  have up {i j : V} (e : P i j) : B i → B j := by
    rintro ⟨t,ht,hit⟩
    refine ⟨t,ht,?_⟩
    rcases hit with ⟨a,b,p,q,f⟩|⟨a,b,p,q,f⟩
    · exact .inl ⟨a,b,p.join (.single e),q,f⟩
    · exact .inr ⟨a,b,p,q.join (.single e),f⟩
  have hit {i j : V} (e : N i j) : c i → B j := by
    rintro ⟨t,ht,p⟩
    exact ⟨t,ht,.inr ⟨i,j,p,.refl _,e⟩⟩
  apply Classical.byContradiction
  intro none
  obtain ⟨i,hi⟩ := nonempty
  apply no_face d cl bad minim U c ⟨i,fun h => h.1 ⟨i,hi,.refl _⟩⟩
  · intro i j ui uj
    exact ⟨fun e => Classical.byContradiction (fun no => ui ⟨no,fun b => uj.2 (up e b)⟩),
      fun e a => uj.2 (hit e a)⟩
  · intro x j uj
    constructor
    · rintro ⟨t,ht,p⟩
      constructor
      · intro y e
        have a : c y := ⟨t,ht,.step e p⟩
        exact .inl ⟨fun u => u.1 a,a⟩
      · intro y e
        have a : B y := ⟨t,ht,.inl ⟨y,j,.refl _,p,e⟩⟩
        rintro (⟨_,h⟩|⟨u,_⟩)
        · exact sep y h a
        · exact u.2 a
    · intro hot
      apply Classical.byContradiction
      intro off
      have bj : B j := Classical.byContradiction (fun h => uj ⟨off,h⟩)
      apply none
      refine ⟨j,bj,?_⟩
      rintro t ht ⟨a,b,q,r,e⟩
      rcases last r with eq | ⟨y,ry,f⟩
      · subst b
        exact hot.2 a e (.inl ⟨fun h => h.1 ⟨t,ht,q⟩,⟨t,ht,q⟩⟩)
      · have by' : B y := ⟨t,ht,.inr ⟨a,b,q,ry,e⟩⟩
        rcases hot.1 y f with ⟨_,h⟩|⟨u,_⟩
        · exact sep y h by'
        · exact u.2 by'

end Eleven

namespace Eleven
open AndNetSaturation
variable {V : Type} {P N : V → V → Prop} {i j k x p : V}

theorem consistent (d : AndNetSinks.Disjoint P N) : Consistent (rows P N) := by
  intro i j a b l m
  cases a <;> cases b
  · rfl
  · exact False.elim (d _ _ m l)
  · exact False.elim (d _ _ l m)
  · rfl

theorem on_iff {t : V → Bool} :
    On (rows P N) t j ↔ AndNetSinks.On P N (fun i => t i = true) j := by
  constructor
  · intro h
    exact ⟨fun _ e => h (b:=true) e, fun i e => (Bool.not_eq_true _).mpr (h (b:=false) e)⟩
  · intro h i b e
    cases b with
    | true => exact h.1 i e
    | false => exact (Bool.not_eq_true _).mp (h.2 i e)

theorem no_fixed (bad : ∀ t, ¬ AndNetSinks.Fixed P N t) : NoFixed (rows P N) := by
  intro s h
  exact bad _ (fun i => (h i).trans on_iff)

theorem pin (h : AndNetSinks.Clamps P N) : ClampZero (rows P N) := by
  classical
  intro i
  obtain ⟨s,off,free⟩ := h i False
  let t := fun i => decide (s i)
  have eq : (fun i => t i = true) = s := by funext j; simp [t]
  refine ⟨t,by simp [t,off],?_⟩
  intro j ne
  rw [on_iff,eq]
  simpa [t] using free j ne

theorem live (d : AndNetSinks.Disjoint P N) {s : V → Bool} {b : Bool}
    (h : Active (rows P N) s i j b) :
    AndNetSinks.Active P N (fun i => s i = true) i j := by
  classical
  obtain ⟨good,bad⟩ := (active_iff (consistent d) _ _ _ _).mp h
  rw [on_iff] at good bad
  have a : (fun k => setBit s i (s i) k = true) = (fun k => s k = true) := by
    funext k
    by_cases eq : k=i <;> simp [setBit,eq]
  have e : (fun k => setBit s i (!s i) k = true) =
      AndNetSinks.Toggle (fun k => s k = true) i := by
    funext k
    by_cases eq : k=i
    · subst k; cases hi : s i <;> simp [setBit,AndNetSinks.Toggle,hi]
    · simp [setBit,AndNetSinks.Toggle,eq]
  intro iff
  by_cases eq : b = s i
  · rw [eq,a] at good
    rw [eq,e] at bad
    exact bad (iff.mp good)
  · rw [Retained.boolOther eq,e] at good
    rw [Retained.boolOther eq,Bool.not_not,a] at bad
    exact bad (iff.mpr good)

theorem bridge (d : AndNetSinks.Disjoint P N)
    (h : AndNetSinks.Clean P N) : LocallySafe (rows P N) := by
  intro s i w
  have walk : ∀ {j b}, Walk (rows P N) s i j b →
      AndNetSinks.Walk P N (fun k => s k = true) i j (!b) := by
    intro j b r
    induction r with
    | refl => exact .nil _
    | @snoc j k b c _ a ih =>
      have edge : AndNetSinks.Walk P N (fun k => s k = true) j k (!c) := by
        cases c with
        | true => exact .pos a.1 (live d a) (.nil _)
        | false => exact .neg a.1 (live d a) (.nil _)
      have e : (!mul b c) = ((!b) != (!c)) := by cases b <;> cases c <;> rfl
      rw [e]
      exact Combined.cat ih edge
  exact h _ _ (walk w)

theorem path_iff :
    Up (rows P N) i j ↔ AndNetSinks.Path P i j := by
  constructor
  · intro u
    induction u with
    | refl => exact .refl _
    | next _ e ih => exact ih.join (.single e)
  · intro h
    induction h with
    | refl => exact .refl
    | step e _ ih => exact (Up.refl.next e).trans ih

theorem attack_iff : Attack (rows P N) i j ↔ AndNetSinks.Attack P N i j := by
  constructor
  · rintro ⟨a,r,b,s,h⟩
    exact ⟨a,b,path_iff.mp r,path_iff.mp s,h⟩
  · rintro ⟨a,b,r,s,h⟩
    exact ⟨a,path_iff.mpr r,b,path_iff.mpr s,h⟩

theorem adj_iff : Adj (rows P N) i j ↔ AndNetSinks.Conflict P N i j :=
  or_congr attack_iff attack_iff

theorem sink_iff : ¬Sender (rows P N) i ↔ AndNetSinks.Sink P i :=
  ⟨fun h j e => h ⟨j,e⟩, fun h e => e.elim (fun j f => h j f)⟩

theorem sinks_above (clamp : AndNetSinks.Clamps P N) (bad : ∀ t, ¬ AndNetSinks.Fixed P N t)
    (vs : List V) (full : ∀ i, i ∈ vs) (send : Sender (rows P N) i) :
    ∃ j, ¬ Sender (rows P N) j ∧ Anc (rows P N) i j := by
  obtain ⟨j,s,q⟩ := AndNetSinks.sink_above bad clamp full i
  exact ⟨j,sink_iff.mpr s,(path_iff.mpr q).anc (fun eq => sink_iff.mpr s (eq ▸ send))⟩

theorem all_sets (d : AndNetSinks.Disjoint P N) (cl : AndNetSinks.Clean P N)
    (bad : ∀ s, ¬ AndNetSinks.Fixed P N s) (mi : AndNetSinks.Minimal P N)
    (vs : List V) (full : ∀ i, i ∈ vs)
    (T : V → Prop) (nonempty : ∃ i, T i)
    (ind : ∀ i j, T i → T j → ¬ Adj (rows P N) i j) :
    ∃ x, (∃ j, T j ∧ Adj (rows P N) x j) ∧
      ∀ y, T y → Adj (rows P N) x y → Delta (rows P N) x y := by
  let F := rows P N
  have clamp := pin (AndNetSinks.clamps_of_minimal d cl mi)
  have nof := no_fixed bad
  obtain ⟨x,⟨t,ht,hx⟩,free⟩ := open_neighbor d cl bad mi T nonempty
    (fun i j a b e => ind i j a b (adj_iff.mpr e))
  let Q := fun i => ∃ y, T y ∧ Adj F i y
  let R := fun i j => i = j ∨ (Q j ∧ Up F j i)
  have trans : ∀ i j k, R i j → R j k → R i k := by
    rintro i j k (rfl | ⟨_,h⟩) u
    · exact u
    · rcases u with rfl | ⟨q,w⟩
      · exact .inr ⟨by assumption,h⟩
      · exact .inr ⟨q,w.trans h⟩
  obtain ⟨z,h,top⟩ := AndNetSinks.maximal R (fun _ => .inl rfl) trans vs x
  have key : Q z ∧ Up F z x := by
    rcases h with rfl|a
    · exact ⟨⟨t,ht,adj_iff.mpr hx⟩,.refl⟩
    · exact a
  refine ⟨z,key.1,?_⟩
  intro y hy g
  have no : ¬ Attack F y z := fun u => free y hy (attack_iff.mp (u.right key.2))
  refine ⟨g.resolve_right no,no,?_⟩
  intro p a v
  have h' := top p (full p) (.inr ⟨⟨y,hy,v⟩,a.up⟩)
  have path : Up F z p := h'.elim (fun e => e ▸ Up.refl) And.right
  exact anc_ir clamp nof p (path.push a)

end Eleven

namespace Eleven

variable {V : Type}

theorem shrink [DecidableEq V] (vs : List V) :
    ∃ ws : List V, ws.Nodup ∧ ws.length ≤ vs.length ∧ ∀ i : V, i ∈ vs → i ∈ ws := by
  induction vs with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨w,u,s,c⟩ := ih
    by_cases h : a ∈ w
    · refine ⟨w,u,by simp;omega,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|h'
      · exact h
      · exact c i h'
    · refine ⟨a::w,List.nodup_cons.mpr ⟨h,u⟩,by simpa using s,?_⟩
      intro i hi
      exact List.mem_cons.mpr ((List.mem_cons.mp hi).imp id (c i))

theorem more {p q : V → Bool} (vs : List V)
    (sub : ∀ x, p x = true → q x = true)
    (strict : ∃ i ∈ vs, p i = false ∧ q i = true) :
    (vs.filter p).length < (vs.filter q).length := by
  have le (l : List V) : (l.filter p).length ≤ (l.filter q).length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      cases hp : p a with
      | true => simp [hp,sub a hp,ih]
      | false => cases hq : q a <;> simp [hp,hq] <;> omega
  induction vs with
  | nil => simp at strict
  | cons a l ih =>
    obtain ⟨i,hi,hp,hq⟩ := strict
    rcases List.mem_cons.mp hi with rfl | m
    · simpa [List.filter_cons,hp,hq] using (Nat.lt_succ_of_le (le l))
    have t := ih ⟨i,m,hp,hq⟩
    cases h : p a with
    | true => simp [h,sub a h,t]
    | false => cases h' : q a <;> simp [h,h'] <;> omega

theorem unique_label {vs : List V} (h : vs.Nodup)
    (i j : Fin vs.length) (e : vs.get i = vs.get j) : i = j := by
  have pw := List.pairwise_iff_getElem.mp (show vs.Pairwise (· ≠ ·) from h)
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with a|a|a
  · exact False.elim (pw _ _ i.isLt j.isLt a e)
  · exact a
  · exact False.elim (pw _ _ j.isLt i.isLt a e.symm)

open AndNetSaturation
variable {P N : V → V → Prop} {F : Net V}

structure Labels (F : Net V) (n m : Nat) (e : Fin n → V) : Prop where
  onto : ∀ v, ∃ i, e i = v
  inj : ∀ i j, e i = e j → i = j
  send : ∀ i, Sender F (e i) ↔ m ≤ i.val
  dec : ∀ i j, Anc F (e i) (e j) → j.val < i.val

theorem rank_order (clamp : ClampZero F) (nof : NoFixed F)
    (vs : List V) (full : ∀ i, i ∈ vs) : ∃ rank : V → Nat,
    ∀ i j, Anc F i j → rank j < rank i := by
  classical
  let desc := fun i j => decide (Anc F i j)
  refine ⟨fun i => (vs.filter (desc i)).length,?_⟩
  intro i j a
  apply more
  · intro k h
    have t : Anc F j k := of_decide_eq_true h
    exact decide_eq_true (show Anc F i k from t.up.push a)
  · exact ⟨j,full j,decide_eq_false (anc_ir clamp nof j),decide_eq_true a⟩

theorem canonical [DecidableEq V] {b : Nat} (small : Small b)
    (d : AndNetSinks.Disjoint P N) (cl : AndNetSinks.Clean P N)
    (bad : ∀ x, ¬AndNetSinks.Fixed P N x) (mi : AndNetSinks.Minimal P N)
    (vs : List V) (full : ∀ i, i ∈ vs) :
    ∃ n m, n ≤ vs.length ∧ 3 ≤ m ∧ b+1+m ≤ n ∧
      ∃ e : Fin n → V, Labels (rows P N) n m e := by
  classical
  let F := rows P N
  obtain ⟨ws,nd,le,cover⟩ := shrink vs
  have allW (i : V) := cover i (full i)
  obtain ⟨rank,lt⟩ := rank_order (pin (AndNetSinks.clamps_of_minimal d cl mi)) (no_fixed bad) vs full
  let t := fun i => decide (¬Sender F i)
  let ss := ws.filter t
  let ns := ws.filter (fun i => ! t i)
  let r := fun i j => decide (rank i ≤ rank j)
  let sort := ns.mergeSort r
  let L := ss ++ sort
  have p : sort.Perm ns := List.mergeSort_perm ns r
  have perm : L.Perm ws := (p.append_left ss).trans (List.filter_append_perm t ws)
  have nso (i : V) : i ∈ ns ↔ Sender F i := by simp [ns,allW,t]
  have sso (i : V) : i ∈ ss ↔ ¬Sender F i := by simp [ss,allW,t]
  have sendCov (i : V) (h : ¬ AndNetSinks.Sink P i) : i ∈ ns :=
    (nso i).mpr (Classical.byContradiction (fun a => h (sink_iff.mp a)))
  have sl := senders_large small d cl bad vs full ns sendCov
  have mins : 3 ≤ ss.length := by
    obtain ⟨_,a,c,s,ha,hc,hs,ac,as',cs⟩ := AndNetSinks.sink_reduction d cl bad mi full
    have ma := (sso a).mpr (sink_iff.mpr ha)
    have mc : c ∈ ss.erase a := (List.mem_erase_of_ne ac.symm).mpr ((sso c).mpr (sink_iff.mpr hc))
    have ms : s ∈ (ss.erase a).erase c := (List.mem_erase_of_ne cs.symm).mpr
      ((List.mem_erase_of_ne as'.symm).mpr ((sso s).mpr (sink_iff.mpr hs)))
    have pos := List.length_pos_of_mem ms
    rw [List.length_erase_of_mem mc,List.length_erase_of_mem ma] at pos
    omega
  have length : L.length = ss.length + ns.length := by rw [show L = ss ++ sort from rfl,List.length_append,p.length_eq]
  have on (i : Fin L.length) : Sender F (L.get i) ↔ ss.length ≤ i.val := by
    change Sender F (ss ++ sort)[i.val] ↔ _
    by_cases e : i.val < ss.length
    · rw [List.getElem_append_left e]
      exact iff_of_false ((sso _).mp (List.getElem_mem e)) (Nat.not_le_of_lt e)
    · have g := Nat.le_of_not_gt e
      rw [List.getElem_append_right g]
      exact iff_of_true ((nso _).mp (p.mem_iff.mp (List.getElem_mem _))) g
  refine ⟨L.length,ss.length,perm.length_eq ▸ le,mins,by omega,L.get,
    fun x => List.mem_iff_get.mp (perm.mem_iff.mpr (allW x)),
    unique_label (perm.nodup_iff.mpr nd),on,?_⟩
  intro i j a
  have si : Sender F (L.get i) := by obtain ⟨z,_,e⟩ := a; exact ⟨z,e⟩
  have ri := (on i).mp si
  have badOrder := lt _ _ a
  rcases Nat.lt_trichotomy i.val j.val with h|h|h
  · have rj : ss.length ≤ j.val := by omega
    have sorted : sort.Pairwise (fun i j => r i j = true) :=
      List.pairwise_mergeSort (le:=r)
        (fun a b c f g => decide_eq_true (Nat.le_trans (of_decide_eq_true f) (of_decide_eq_true g)))
        (fun a b => by simp [r]; exact Nat.le_total _ _) ns
    have h₁ : i.val - ss.length < sort.length := by have := p.length_eq; omega
    have h₂ : j.val - ss.length < sort.length := by have := p.length_eq; omega
    have ord := List.pairwise_iff_getElem.mp sorted _ _ h₁ h₂ (by omega)
    change rank (ss ++ sort)[j.val] < rank (ss ++ sort)[i.val] at badOrder
    rw [List.getElem_append_right ri,List.getElem_append_right rj] at badOrder
    exact False.elim (Nat.not_le_of_lt badOrder (of_decide_eq_true ord))
  · rw [Fin.ext h] at badOrder
    exact False.elim (Nat.lt_irrefl _ badOrder)
  · exact h

end Eleven


/- A finite conflict-graph screen for dimensions 9..11.
   The three unknown tables A,G,D are strict positive ancestry, undirected
   conflict and asymmetric attack (Delta). Rows of B represent incoming
   inhibition by their FIRST argument. All constraints are necessary.
   No claim that a surviving table would itself be a counterexample. -/
namespace Eleven
open AndNetSaturation
variable {V : Type} {n m : Nat} {P N : V → V → Prop}

abbrev Rel (n : Nat) := Fin n → Fin n → Prop

def B (G D : Rel n) (i j : Fin n) := G i j ∧ ¬D j i

def Side (A G D : Rel n) (x y : Fin n) := ∃ t, A t x ∧ B G D t y

def Forced (A G D : Rel n) (x y : Fin n) := ¬ Side A G D x y ∧ ¬ Side A G D y x

def Choice (G D : Rel n) (T : Fin n → Prop) (x : Fin n) :=
  ∀ y, T y → ¬B G D y x

def Ind (G : Rel n) (T : Fin n → Prop) := ∀ x y, T x → T y → ¬G x y

/-- Finite SAT obligations. In the cycle tests the arrow i → j is a
negative literal of row j unless explicitly called positive. -/
structure Screen (n m : Nat) (A G D : Rel n) : Prop where
  order : ∀ i j, A i j → m ≤ i.val ∧ j.val < i.val
  above : ∀ i, m ≤ i.val → ∃ j, j.val < m ∧ A i j
  trans : ∀ i j h, A i j → A j h → A i h
  gsym : ∀ i j, G i j → G j i
  gir : ∀ i, ¬G i i
  gap : ∀ i j, A i j → ¬G i j
  mono : ∀ i j h, A i j → G i h → G j h
  sub : ∀ i j, D i j → G i j
  asymm : ∀ i j, D i j → ¬D j i
  forward : ∀ i j k, D i j → A k i → ¬G k j
  back : ∀ i j k, D i j → A k j → ¬B G D k i
  route : ∀ i j k, A i j → D i k → ¬D k j
  sinkOut : ∀ i, i.val < m → ∃ j, D i j
  incoming : ∀ i, ∃ j, D j i
  triangle : ∀ i j k, D i j → D j k → ¬D k i
  shortcut : ∀ i j k, D i j → D j k → G i k →
    (∀ p, A p i → ¬G p k) → (∀ p, A p k → G i p → G j p) → D i k
  collision : ∀ i j k, B G D i j → B G D j k → B G D k i →
    Forced A G D i j → Forced A G D j k → Forced A G D i k → False
  witnesses : ∀ T, (∃ i, T i) → Ind G T →
    ∃ x, (∃ j, T j ∧ G x j) ∧ Choice G D T x
  privateSet : ∀ i, i.val < m → ∃ T, Ind G T ∧ ¬ T i ∧
    (∀ p, A p i → T p) ∧ Choice G D T i ∧
    ∀ j, j ≠ i → ¬T j → ∃ z, T z ∧ B G D z j
  edgeAway : ∀ i, ∃ x y, x.val < m ∧ y.val < m ∧ x ≠ i ∧ y ≠ i ∧ G x y
  cycles : LocallySafe (rows A (B G D))

section
variable {F : Net V} {e : Fin n → V}

theorem pullSafe (lab : Labels F n m e)
    (safe : LocallySafe (auxiliary F)) :
    LocallySafe (rows (fun i j => Anc F (e i) (e j))
      (B (fun i j => Adj F (e i) (e j)) (fun i j => Delta F (e i) (e j)))) := by
  classical
  let H := rows (fun i j => Anc F (e i) (e j))
      (B (fun i j => Adj F (e i) (e j)) (fun i j => Delta F (e i) (e j)))
  have same (i j : Fin n) (b : Bool) : H i j b ↔ auxiliary F (e i) (e j) b := by
    cases b with
    | true => exact Iff.rfl
    | false =>
      change (Adj F (e i) (e j) ∧ ¬ Delta F (e j) (e i)) ↔ Inhib F (e i) (e j)
      exact and_congr_left (fun _ => ⟨Adj.symm,Adj.symm⟩)
  intro s i w
  let t : V → Bool := fun x => s (Classical.choose (lab.onto x))
  have eq (k : Fin n) : t (e k) = s k :=
    congrArg s (lab.inj _ k (Classical.choose_spec (lab.onto (e k))))
  have active {x y : Fin n} {b : Bool} (h : Active H s x y b) :
      Active (auxiliary F) t (e x) (e y) b := by
    refine ⟨(same x y b).mp h.1,?_⟩
    intro k c l ne
    obtain ⟨z,rfl⟩ := lab.onto k
    exact (eq z).trans (h.2 ((same z y c).mpr l) (fun p => ne (congrArg e p)))
  have lift {j b} (q : Walk H s i j b) : Walk (auxiliary F) t (e i) (e j) b := by
    induction q with
    | refl => exact .refl
    | snoc _ h ih => exact ih.snoc (active h)
  exact safe t _ (lift w)

theorem forced_check (lab : Labels F n m e) {i j : Fin n}
    (g : Adj F (e i) (e j))
    (h : Forced (fun i j => Anc F (e i) (e j))
      (fun i j => Adj F (e i) (e j)) (fun i j => Delta F (e i) (e j)) i j) :
    PairCheck F (fun x p => Anc F p x) (Delta F) (e i) (e j) := by
  refine ⟨g,.inr (.inr ⟨?_,?_⟩)⟩
  · intro p a u
    obtain ⟨z,rfl⟩ := lab.onto p
    exact Classical.byContradiction (fun no => h.1 ⟨z,a,u.symm,no⟩)
  · intro p a u
    obtain ⟨z,rfl⟩ := lab.onto p
    exact Classical.byContradiction (fun no => h.2 ⟨z,a,u.symm,no⟩)

end

theorem screen (d : AndNetSinks.Disjoint P N) (cl : AndNetSinks.Clean P N)
    (bad : ∀ x, ¬AndNetSinks.Fixed P N x) (mi : AndNetSinks.Minimal P N)
    (vs : List V) (full : ∀ i, i ∈ vs)
    (e : Fin n → V) (lab : Labels (rows P N) n m e) :
    ∃ A G D : Rel n, Screen n m A G D := by
  classical
  let F := rows P N
  let A := fun i j => Anc F (e i) (e j)
  let G := fun i j => Adj F (e i) (e j)
  let D := fun i j => Delta F (e i) (e j)
  have pin0 := AndNetSinks.clamps_of_minimal d cl mi
  have cz := pin pin0
  have nf := no_fixed bad
  have safe := bridge d cl
  have sep := apart_of_clamps cz nf safe
  have origin (i : Fin n) : ¬Sender F (e i) ↔ i.val < m := by rw [lab.send]; omega
  have incoming (i : Fin n) : ∃ j, D j i := by
    obtain ⟨x,⟨j,eq,h⟩,u⟩ := all_sets d cl bad mi vs full (fun t => t = e i)
      ⟨e i,rfl⟩ (by rintro _ _ rfl rfl; exact sep.noLoop _)
    obtain ⟨q,rfl⟩ := lab.onto x
    exact ⟨q,show Delta F (e q) (e i) from eq ▸ u j eq h⟩
  have gsym (i j : Fin n) (g : G i j) : G j i := Adj.symm g
  refine ⟨A,G,D,?_,?_,?_,gsym,fun i => sep.noLoop (e i),?_,?_,?_,?_,?_,?_,?_,?_,
    incoming,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j a
    obtain ⟨z,_,h⟩ := show Anc F (e i) (e j) from a
    exact ⟨(lab.send i).mp ⟨z,h⟩,lab.dec i j a⟩
  · intro i h
    obtain ⟨s,u,r⟩ := sinks_above pin0 bad vs full ((lab.send i).mpr h)
    obtain ⟨j,rfl⟩ := lab.onto s
    exact ⟨j,(origin j).mp u,r⟩
  · exact fun _ _ _ a b => Up.push (Anc.up b) a
  · exact fun i j a g => sep.noLoop (e j) (Adj.left g (Anc.up a))
  · exact fun _ _ _ a g => Adj.left g (Anc.up a)
  · exact fun _ _ h => .inl h.1
  · exact fun _ _ h u => h.2.1 u.1
  · exact fun _ _ _ h a => h.2.2 _ a
  · exact fun _ _ _ h a u => Delta.backwards h a ⟨Adj.symm u.1,u.2⟩
  · exact fun _ _ _ a h t => t.2.1 (Attack.left h.1 (Anc.up a))
  · intro i h
    obtain ⟨z,hit⟩ := sink_arrow cz nf sep _ ((origin i).mpr h)
    obtain ⟨j,rfl⟩ := lab.onto z
    exact ⟨j,hit⟩
  · exact fun _ _ _ ij jk => no_directed_triangle vs full sep safe ij jk
  · intro i j k ij jk ik u v
    apply two_step vs full cz nf safe ij jk ik
    · intro z
      obtain ⟨p,rfl⟩ := lab.onto z
      exact u p
    · intro z
      obtain ⟨p,rfl⟩ := lab.onto z
      exact v p
  · intro i j k ij jk ki a b c
    apply ki.2
    exact triangle_filter vs full cz nf safe
      (fun ⦃_ _⦄ h => h) (fun ⦃_ _⦄ h => h) (fun ⦃_ _⦄ h => h)
      (forced_check lab ij.1 a) (forced_check lab jk.1 b) (forced_check lab (gsym k i ki.1) c)
      ij.2 jk.2
  · intro T h indep
    let T' := fun z => ∃ i, T i ∧ e i = z
    obtain ⟨i,hi⟩ := h
    have independent : ∀ x y, T' x → T' y → ¬ Adj F x y := by
      rintro x y ⟨i,t,rfl⟩ ⟨j,s,rfl⟩
      exact indep i j t s
    obtain ⟨x,⟨y,⟨j,t,rfl⟩,g⟩,u⟩ := all_sets d cl bad mi vs full T' ⟨e i,i,hi,rfl⟩ independent
    obtain ⟨a,rfl⟩ := lab.onto x
    exact ⟨a,⟨j,t,g⟩,fun z tz bz => bz.2 (u (e z) ⟨z,tz,rfl⟩ (gsym _ _ bz.1))⟩
  · intro i hi
    obtain ⟨s,mis,off,req⟩ := sink_witness vs full cz nf sep _ ((origin i).mpr hi)
    have ri := (req _ off).mpr rfl
    have hot := (enabled_iff mis _).mpr ri
    have ancestor := closure_on (fun _ t => maximal_on mis t) hot
    refine ⟨fun j => s (e j) = true,fun _ _ u v => mis.1 u v,by simp [off],
      fun _ a => ancestor a,fun z h b => b.2 (ri _ h (gsym _ _ b.1)),?_⟩
    intro j ne f
    have z := (Bool.not_eq_true _).mp f
    apply Classical.byContradiction
    intro none
    apply ne
    apply lab.inj
    apply (req _ z).mp
    intro q t g
    obtain ⟨a,rfl⟩ := lab.onto q
    exact Classical.byContradiction (fun miss => none ⟨a,t,Adj.symm g,miss⟩)
  · intro i
    obtain ⟨u,v,su,sv,_,ne,nv,g⟩ :=
      AndNetSinks.away_edge bad pin0 (AndNetSinks.one_minus_of_clean cl) full (e i)
    obtain ⟨a,rfl⟩ := lab.onto u
    obtain ⟨b,rfl⟩ := lab.onto v
    exact ⟨a,b,(origin a).mp (sink_iff.mpr su),(origin b).mp (sink_iff.mpr sv),
      fun h => ne (congrArg e h),fun h => nv (congrArg e h),adj_iff.mpr g⟩
  · exact pullSafe lab (fun t => (auxiliary_preserves vs full sep).2 t (safe t))

end Eleven


namespace Eleven
open AndNetSinks

def Reject (n m : Nat) := ∀ A G D : Rel n, ¬Screen n m A G D

/-- An explicit separation of dimension and graph search. No evaluation
of a Boolean network occurs in the remaining constraints. -/
theorem dimension {b bound : Nat} (small : Small b)
    (exclude : ∀ n m, n < bound → 3 ≤ m → b + 1 + m ≤ n → Reject n m)
    {V : Type} [DecidableEq V] {P N : V → V → Prop}
    (d : Disjoint P N) (clean : Clean P N) (bad : ∀ x, ¬ Fixed P N x)
    (vs : List V) (allV : ∀ i, i ∈ vs) : bound ≤ vs.length := by
  refine lift_bound ?_ d clean bad vs allV
  intro V inst P N d clean bad mi vs allV
  obtain ⟨n,m,le,lo,hi,e,lab⟩ := canonical small d clean bad mi vs allV
  obtain ⟨A,G,D,h⟩ := screen d clean bad mi vs allV e lab
  exact Classical.byContradiction (fun no => exclude n m (by omega) lo hi A G D h)

def MinimumTwelve : Prop :=
  (∀ (n : Nat) (P N : Fin n → Fin n → Prop), Disjoint P N →
    NoSimpleNegativeCycle P N → (∀ x, ¬ Fixed P N x) → 12 ≤ n) ∧
  (∃ P N : Fin 12 → Fin 12 → Prop,
    Disjoint P N ∧ NoSimpleNegativeCycle P N ∧ ∀ x, ¬ Fixed P N x)

theorem six_cases (small : Small 5)
    (q93 : Reject 9 3)
    (q103 : Reject 10 3) (q104 : Reject 10 4)
    (q113 : Reject 11 3) (q114 : Reject 11 4) (q115 : Reject 11 5) :
    MinimumTwelve := by
  refine ⟨?_,Ruet.witness⟩
  intro n P N d h bad
  have e : ∀ n m, n < 12 → 3 ≤ m → 5+1+m ≤ n → Reject n m := by
    intro n m a b c
    have cases : n=9 ∧ m=3 ∨ n=10 ∧ m=3 ∨ n=10 ∧ m=4 ∨
        n=11 ∧ m=3 ∨ n=11 ∧ m=4 ∨ n=11 ∧ m=5 := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  simpa using dimension small e d (clean_iff_no_simple.mpr h) bad
    (List.finRange n) List.mem_finRange

theorem lower_fin {b : Nat} (small : Small b)
    {n : Nat} {P N : Fin n → Fin n → Prop} (d : Disjoint P N)
    (h : NoSimpleNegativeCycle P N) (bad : ∀ x, ¬ Fixed P N x) :
    b + 4 ≤ n := by
  simpa using lower small d (clean_iff_no_simple.mpr h) bad (List.finRange n) List.mem_finRange
end Eleven
