import Reduction
namespace Five
open Retained
set_option autoImplicit false
def SmallCasesFor (k : Nat) : Prop :=
  ∀ (U : Type) [DecidableEq U] (us : List U), us.length ≤ k → (∀ i, i ∈ us) →
    ∀ g : Net U, Local g → Fixed g

abbrev Table := Nat → Nat → Bool

/-- An active coordinate has an output different from the input. In coordinates
centred at x, active destinations receive negative arcs. -/
def Changes (t : Table) (x i j : Nat) := t (x ^^^ 2^i) j ≠ t x j

inductive Chain (t : Table) (x : Nat) : Nat → Nat → Bool → Prop where
| nil (i : Nat) : Chain t x i i false
| step {i j k : Nat} {b : Bool} :
    Chain t x i j b → j ≠ k → Changes t x j k → Chain t x i k (b ^^ t x k)

structure GoodNet (n : Nat) (t : Table) : Prop where
  moving : ∀ x, ∃ i, i < n ∧ t x i = true
  loop : ∀ x i, t x i = true → t (x ^^^ 2^i) i = false
  clean : ∀ x i, ¬ Chain t x i i true

variable {V : Type} [DecidableEq V]

structure Code (n : Nat) (V : Type) where
  pos : V → Nat
  lt : ∀ i, pos i < n
  inj : ∀ ⦃i j⦄, pos i = pos j → i = j

variable {n : Nat}
omit [DecidableEq V] in
def atState (d : Code n V) (z : State V) (x : Nat) : State V :=
  fun i => z i ^^ x.testBit (d.pos i)

omit [DecidableEq V] in
def label (g : Net V) (v : State V) (i : V) := v i ^^ g v i

omit [DecidableEq V] in
noncomputable def tab (d : Code n V) (g : Net V) (z : State V) : Table := by
  classical
  exact fun x i => decide (∃ j, d.pos j = i ∧ label g (atState d z x) j = true)

omit [DecidableEq V] in
theorem tabPos (d : Code n V) (g : Net V) (z : State V) (x : Nat) (i : V) :
    tab d g z x (d.pos i) = label g (atState d z x) i := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [tab,decide_eq_true_eq]
  exact ⟨fun ⟨j,h,l⟩ => d.inj h ▸ l,fun h => ⟨_,rfl,h⟩⟩

omit [DecidableEq V] in
theorem represented (d : Code n V) (g : Net V) (z : State V) {x i j : Nat}
    (h : Changes (tab d g z) x i j) : (∃ a, d.pos a = i) ∧ (∃ b, d.pos b = j) := by
  classical
  constructor
  · apply Classical.byContradiction
    intro hi
    have e : atState d z (x ^^^ 2^i) = atState d z x := by
      funext a
      have ne : i ≠ d.pos a := fun e => hi ⟨_,e.symm⟩
      simp [atState,Nat.testBit_xor,ne]
    exact h (by simp only [tab,e])
  · apply Classical.byContradiction
    intro hj
    have ne (a : V) : d.pos a ≠ j := fun e => hj ⟨_,e⟩
    exact h (by simp [tab,ne])

theorem neigh (d : Code n V) (z : State V) (x : Nat) (i : V) :
    atState d z (x ^^^ 2^d.pos i) = put (atState d z x) i (!(atState d z x i)) := by
  funext j
  by_cases h : j = i
  · subst j; simp [atState,Nat.testBit_xor]
  · have ne : d.pos i ≠ d.pos j := fun e => h (d.inj e).symm
    rw [off _ _ h]
    simp [atState,Nat.testBit_xor,ne]

theorem arc (d : Code n V) (g : Net V) (z : State V) {x : Nat} (i j : V)
    (ne : d.pos i ≠ d.pos j) (hc : Changes (tab d g z) x (d.pos i) (d.pos j)) (b : Bool) :
    let v := atState d z x
    Arc g v i (v i ^^ b) j (v j ^^ (b ^^ tab d g z x (d.pos j))) := by
  have ij : j ≠ i := fun h => ne (congrArg _ h.symm)
  unfold Changes at hc
  rewrite [tabPos,tabPos,neigh] at hc
  dsimp only
  rw [tabPos]
  let v := atState d z x
  unfold label at hc ⊢
  rw [off _ _ ij] at hc
  change (v j ^^ g (put v i (!(v i))) j) ≠ (v j ^^ g v j) at hc
  have changeOut : g (put v i (!(v i))) j = !(g v j) := by
    apply boolOther
    intro h
    apply hc
    rw [h]
  change Arc g v i (v i ^^ b) j (v j ^^ (b ^^ (v j ^^ g v j)))
  have out : (v j ^^ (b ^^ (v j ^^ g v j))) = (g v j ^^ b) := by
    cases v j <;> cases b <;> cases g v j <;> rfl
  rw [out]
  cases b <;> simp [Arc,changeOut]

theorem chainWalk (d : Code n V) (g : Net V) (z : State V) {x i j : Nat} {b : Bool}
    (hc : Chain (tab d g z) x i j b) (u v : V) (hi : d.pos u = i) (hj : d.pos v = j) :
    (u = v ∧ b = false) ∨
       Walk (Arc g (atState d z x)) u (atState d z x u) v (atState d z x v ^^ b) := by
  induction hc generalizing v with
  | nil => exact .inl ⟨d.inj (hi.trans hj.symm),rfl⟩
  | @step j k b _ ne h ih =>
    obtain ⟨w,hw⟩ := (represented d g z h).1
    subst j; subst k
    have e := arc d g z w v ne h b
    right
    rcases ih w rfl with ⟨rfl,rfl⟩|w'
    · apply Walk.step; simpa using e
    · exact .join w' (.step e)

omit [DecidableEq V] in
theorem hasMove (g : Net V) (nf : ¬Fixed g) (v : State V) : ∃ i, label g v i = true := by
  apply Classical.byContradiction
  intro no
  apply nf
  refine ⟨v,?_⟩
  funext i
  apply Classical.byContradiction
  intro ne
  apply no
  refine ⟨i,?_⟩
  unfold label
  rw [boolOther ne]
  cases v i <;> rfl

theorem makeGood (d : Code n V) (g : Net V) (z : State V) (loc : Local g)
    (nf : ¬Fixed g) : GoodNet n (tab d g z) := by
  classical
  constructor
  · intro x
    obtain ⟨i,h⟩ := hasMove g nf (atState d z x)
    exact ⟨d.pos i,d.lt i,(tabPos d g z x i).trans h⟩
  · intro x i h
    obtain ⟨j,hj,_⟩ := of_decide_eq_true h
    subst i
    rw [tabPos,neigh]
    rw [tabPos] at h
    apply Bool.eq_false_iff.mpr
    intro h'
    let v := atState d z x
    apply loc v j (v j)
    apply Walk.step
    rw [Arc,putSame]
    change (v j ^^ g v j) = true at h
    change ((put v j (!(v j))) j ^^ g (put v j (!(v j))) j) = true at h'
    rw [atPut] at h'
    cases hv : v j <;> rw [hv] at h h'
    all_goals simp_all
  · intro x i h
    have hu : ∃ u, d.pos u = i := by
      generalize he : true = b at h
      cases h with
      | nil => contradiction
      | step _ _ e => exact (represented d g z e).2
    obtain ⟨u,hu⟩ := hu
    rcases chainWalk d g z h u u hu hu with ⟨_,bad⟩ | w
    · contradiction
    · apply loc (atState d z x) u (atState d z x u)
      simpa using w

def rename (d : Code n V) (i : V) (a : Nat) (ha : a < n) : Code n V where
  pos j := if d.pos j = a then d.pos i else if d.pos j = d.pos i then a else d.pos j
  lt j := by split <;> first | exact d.lt _ | split <;> first | exact ha | exact d.lt _
  inj := by
    intro u v e
    apply d.inj
    split at e <;> split at e <;> try split at e <;> try split at e
    all_goals omega

def initial (n : Nat) (us : List V) (sz : us.length ≤ n) (cover : ∀ i, i ∈ us) : Code n V where
  pos := fun i => us.idxOf i
  lt i := Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr (cover i)) sz
  inj := by
    intro i j e
    have a := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (cover i))
    have b := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (cover j))
    simp only [e] at a
    exact a.symm.trans b

def First (t : Table) := t 0 0 = true ∧ (∀ i, i ≠ 0 → t 0 i = false) ∧ t 1 1 = true
def Many (n : Nat) (t : Table) := ∀ x i, ∃ j, j < n ∧ j ≠ i ∧ t x j = true

theorem finish (hn : 1 < n)
    (first : ∀ t, GoodNet n t → First t → False)
    (many : ∀ t, GoodNet n t → Many n t → False) : SmallCasesFor n := by
  intro U inst us sz cv g loc
  classical
  apply Classical.byContradiction
  intro nf
  let d := initial n us sz cv
  by_cases h : ∃ z i, ∀ j : U, label g z j = true → j = i
  · obtain ⟨z,i,one⟩ := h
    have hi : label g z i = true := by
      obtain ⟨j,hj⟩ := hasMove g nf z
      rw [←one j hj]; exact hj
    obtain ⟨j,hj⟩ := hasMove g nf (put z i (!(z i)))
    have hne : i ≠ j := by
      intro e
      subst j
      apply loc z i (z i) (.step ?_)
      unfold label at hi hj
      rw [atPut] at hj
      rw [Arc,putSame]
      cases h : z i <;> rw [h] at hi hj <;> simp_all
    let a := rename d i 0 (by omega)
    have ai : a.pos i = 0 := by simp [a,rename]
    let b := rename a j 1 hn
    have bi : b.pos i = 0 := by
      have ne : a.pos i ≠ a.pos j := fun e => hne (a.inj e)
      show (if a.pos i = 1 then _ else if a.pos i = a.pos j then _ else _) = 0
      rw [if_neg (by omega),if_neg ne,ai]
    have bj : b.pos j = 1 := by simp [b,rename]
    have z0 : atState b z 0 = z := by funext k; simp [atState]
    apply first _ (makeGood b g z loc nf)
    refine ⟨?_,?_,?_⟩
    · simpa only [bi,z0] using (tabPos b g z 0 i).trans (by rw [z0]; exact hi)
    · intro q nq
      apply Bool.eq_false_iff.mpr
      intro hq
      obtain ⟨u,hu,h⟩ := of_decide_eq_true hq
      rw [z0] at h
      exact nq (hu.symm.trans ((congrArg _ (one u h)).trans bi))
    · have z1 : atState b z 1 = put z i (!(z i)) := by
        have e := neigh b z 0 i
        simpa [bi,z0] using e
      simpa only [bj,z1] using (tabPos b g z 1 j).trans (by rw [z1]; exact hj)
  · apply many _ (makeGood d g (fun _ => false) loc nf)
    intro x i
    let v := atState d (fun _ => false) x
    obtain ⟨j,hj⟩ := hasMove g nf v
    apply Classical.byContradiction
    intro no
    have eq (k : U) (hh : label g v k = true) : d.pos k = i := by
      apply Classical.byContradiction
      intro ne
      exact no ⟨d.pos k,d.lt k,ne,(tabPos _ _ _ _ k).trans hh⟩
    exact h ⟨v,j,fun k hk => d.inj ((eq k hk).trans (eq j hj).symm)⟩

def idx (n x i : Nat) (b : Bool) := 2*(n*x+i) + b.toNat
def lit (n x i : Nat) (b : Bool) := 2^(idx n x i b)
def Yes (n : Nat) (t : Table) (c : Nat) : Prop :=
  ∃ (x i : Nat) (b : Bool), i < n ∧ t x i = b ∧ c.testBit (idx n x i b) = true

variable {t : Table} {c a : Nat}

theorem one {x i : Nat} {b : Bool} (hi : i < n) (h : t x i = b) :
    Yes n t (lit n x i b) :=
  ⟨x,i,b,hi,h,by simp [lit]⟩

theorem left (h : Yes n t c) : Yes n t (c ||| a) := by
  obtain ⟨x,i,b,hi,u,h⟩ := h
  exact ⟨x,i,b,hi,u,by simp [Nat.testBit_or,h]⟩

theorem right (h : Yes n t c) : Yes n t (a ||| c) := by
  obtain ⟨x,i,b,hi,u,h⟩ := h
  exact ⟨x,i,b,hi,u,by simp [Nat.testBit_or,h]⟩

theorem close (h : Yes n t 0) : False := by
  obtain ⟨x,i,b,_,_,z⟩ := h
  simp at z

variable {i j x y : Nat} {b d : Bool}
theorem unique (h : i < n) (h' : j < n) (u : idx n x i b = idx n y j d) :
    x = y ∧ i = j ∧ b = d := by
  have z : n*x+i = n*y+j := by unfold idx at u; cases b <;> cases d <;> simp_all <;> omega
  have xy : x = y := by
    have h1 := congrArg (fun m => m/n) z
    simpa [Nat.mul_add_div (Nat.zero_lt_of_lt h),Nat.div_eq_of_lt h,Nat.div_eq_of_lt h'] using h1
  subst y
  have ij : i = j := by omega
  subst j
  cases b <;> cases d <;> simp_all [idx]

def comb (x y p : Nat) := (x ^^^ 2^p) ||| (y ^^^ 2^(p ^^^ 1))

theorem opp {x i : Nat} {b : Bool} : (idx n x i b ^^^ 1) = idx n x i (!b) := by
  unfold idx
  generalize n*x+i = m
  have base : 2*m ^^^ 1 = 2*m + 1 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor]
    cases j with
    | zero => simp [Nat.testBit_zero, Nat.mul_add_mod]
    | succ j => rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ]; simp [Nat.mul_add_div]
  cases b
  · simpa using base
  · simpa [←base,Nat.xor_assoc]

theorem res (p : Nat) (u : Yes n t c) (v : Yes n t a) : Yes n t (comb c a p) := by
  obtain ⟨x,i,b,hi,hx,e⟩ := u
  obtain ⟨y,j,d,hj,hy,e'⟩ := v
  unfold comb
  by_cases h : p = idx n x i b
  · have ne : (p ^^^ 1) ≠ idx n y j d := by
      rw [h,opp]
      intro eq
      obtain ⟨rfl,rfl,q⟩ := unique hi hj eq
      rw [←hy,←hx] at q; simp at q
    exact right ⟨y,j,d,hj,hy,by simp [Nat.testBit_xor,e',ne]⟩
  · exact left ⟨x,i,b,hi,hx,by simp [Nat.testBit_xor,e,h]⟩

theorem loop (g : GoodNet n t) (x i : Nat) (hi : i < n) :
    Yes n t (lit n x i false ||| lit n (x ^^^ 2^i) i false) := by
  cases h : t x i with
  | false => exact left (one hi h)
  | true => exact right (one hi (g.loop x i h))

def Progress (n : Nat) (t : Table) (x i j : Nat) (b : Bool) (c : Nat) :=
  Yes n t c ∨ Chain t x i j b

theorem start (n : Nat) (t : Table) (x i : Nat) : Progress n t x i i false 0 :=
  .inr (.nil i)

variable {k : Nat}
theorem add (k : Nat) (d : Bool) (hk : k < n) (ne : j ≠ k)
    (h : Progress n t x i j b c) :
    Progress n t x i k (b ^^ d) (c ||| (lit n x k (!d) ||| lit n (x ^^^ 2^j) k d)) := by
  rcases h with sat | chain
  · exact .inl (left sat)
  by_cases hd : t x k = d
  · by_cases he : t (x ^^^ 2^j) k = d
    · exact .inl (right (right (one hk he)))
    · subst d; exact .inr (.step chain ne he)
  · exact .inl (right (left (one hk (boolOther hd))))

theorem done (g : GoodNet n t) (h : Progress n t x i i true c) : Yes n t c :=
  Or.resolve_right h (g.clean x i)

def need (n x exceptI : Nat) : Nat → Nat
| 0 => 0
| m+1 => if m = exceptI then need n x exceptI m else need n x exceptI m ||| lit n x m true

theorem choose {e : Nat} (hi : i < n) (hne : i ≠ e) (h : t x i = true) (m : Nat) (hm : i < m) :
    Yes n t (need n x e m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [need]
    split
    · exact ih (by omega)
    · by_cases he : i = m
      · subst m; exact right (one hi h)
      · exact left (ih (by omega))

theorem moving (g : GoodNet n t) (x : Nat) : Yes n t (need n x n n) := by
  obtain ⟨i,h,u⟩ := g.moving x
  exact choose h (Nat.ne_of_lt h) u n h

theorem many (h : Many n t) (x i : Nat) : Yes n t (need n x i n) := by
  obtain ⟨j,hj,hn,e⟩ := h x i
  exact choose hj hn e n hj
end Five
