import Five
namespace Five
set_option autoImplicit false
variable {t : Table}

/-- A seed for one directed cycle. Each nibble carries one
destination and its stipulated activity at the centre. -/
def cycleMask (x i j : Nat) (b : Bool) (c steps : Nat) : Nat → Nat
| 0 => if j == i && b then c else need 5 x 5 5
| len+1 =>
  let k := (steps >>> 1) &&& 7
  let d := (steps &&& 1) == 1
  if k < 5 ∧ j ≠ k then
    cycleMask x i k (b ^^ d) (c ||| (lit 5 x k (!d) ||| lit 5 (x ^^^ 2^j) k d))
      (steps >>> 4) len
  else need 5 x 5 5

theorem cycleOK (g : GoodNet 5 t) (x i j : Nat) (b : Bool) (c s len : Nat)
    (h : Progress 5 t x i j b c) :
    Yes 5 t (cycleMask x i j b c s len) := by
  induction len generalizing j b c s with
  | zero =>
    rw [cycleMask]
    split
    · rename_i q; simp at q
      obtain ⟨rfl,rfl⟩ := q
      exact done g h
    · exact moving g _
  | succ len ih =>
    rw [cycleMask]
    split
    · rename_i p
      exact ih _ _ _ _ (add _ _ p.1 p.2 h)
    · exact moving g _

/-- A seed can encode a centre with at least one move, a negative
self-loop exclusion, a longer cycle, or the chosen symmetry branch. -/
def seed (manyMode : Bool) (s : Nat) : Nat :=
  let x := s &&& 31
  let i := (s >>> 5) &&& 7
  let mode := (s >>> 8) &&& 15
  if mode == 0 then need 5 x 5 5
  else if mode == 1 then
    if i < 5 then lit 5 x i false ||| lit 5 (x ^^^ 2^i) i false
    else need 5 x 5 5
  else if mode == 2 then
    if manyMode then need 5 x i 5 else
    if i == 0 then lit 5 0 0 true else
    if i < 5 then lit 5 0 i false else lit 5 1 1 true
  else cycleMask x i i false 0 (s >>> 12) (mode - 3)

variable {m : Bool}
def Branch (m : Bool) (t : Table) := if m then Many 5 t else First t

theorem seedOK (g : GoodNet 5 t) (h : Branch m t) (s : Nat) : Yes 5 t (seed m s) := by
  unfold seed; dsimp only
  split
  · exact moving g _
  split
  · split
    · exact loop g _ _ (by assumption)
    · exact moving g _
  split
  · cases m
    · change First t at h
      simp only [Bool.false_eq_true,if_false]
      split
      · exact one (by decide) h.1
      · rename_i p
        split
        · exact one (by assumption) (h.2.1 _ (by simpa using p))
        · exact one (by decide) h.2.2
    · exact many h _ _
  · exact cycleOK g _ _ _ _ _ _ _ (start _ _ _ _)

abbrev DB := Nat → Nat
def piece (w j : Nat) := (w >>> ((j &&& 255) * 320)) &&& (2^320 - 1)
def fork (k : Nat) (r s : DB) (i : Nat) : Nat := if i < k then r i else s i
def read (db : DB) (i j : Nat) : Nat := db (if j < i then j else 0)

/-- One instruction carries a 17-bit parent reference and a 9-bit pivot. -/
def resolveSeq (db : DB) (i : Nat) (s r : Nat) : Nat → Nat
| 0 => r
| n+1 => resolveSeq db i (s >>> 26)
    (comb r (read db i (s &&& 131071)) ((s >>> 17) &&& 511)) n

def compute (db : DB) (m : Bool) (i recd : Nat) : Nat :=
  if recd &&& 1 == 0 then seed m (recd >>> 1)
  else resolveSeq db i (recd >>> 26) (read db i ((recd >>> 9) &&& 131071))
    ((recd >>> 1) &&& 255)

def check (db : DB) (m : Bool) (i : Nat) : List Nat → Bool
| [] => true
| r::rs => (compute db m i r == db i) && check db m (i+1) rs

variable {db : DB}
def Before (t : Table) (db : DB) (i : Nat) := ∀ j, j < i → Yes 5 t (db j)
def Span (m : Bool) (db : DB) (i j : Nat) :=
  ∀ t, GoodNet 5 t → Branch m t → Before t db i → Before t db j

theorem stepOK {i : Nat} (pos : 0 < i) (h : Before t db i) (j : Nat) :
    Yes 5 t (read db i j) := by
  unfold read
  apply h
  split <;> assumption

theorem computeOK (g : GoodNet 5 t) (h : Branch m t) {i : Nat} (pos : 0 < i)
    (prior : Before t db i) (r : Nat) : Yes 5 t (compute db m i r) := by
  rw [compute]
  split
  · exact seedOK g h _
  · suffices ∀ (l s a : Nat), Yes 5 t a → Yes 5 t (resolveSeq db i s a l) from
      this _ _ _ (stepOK pos prior _)
    intro l
    induction l with
    | zero => exact fun _ _ p => p
    | succ l ih =>
      intro s a p
      rw [resolveSeq]
      exact ih _ _ (res _ p (stepOK pos prior _))

theorem checkpoint (m : Bool) (db : DB) (i j : Nat) (data : List Nat)
    (pos : 0 < i) (len : i + data.length = j) (passed : check db m i data = true) :
    Span m db i j := by
  intro t g h prev
  subst j
  induction data generalizing i with
  | nil => exact prev
  | cons r rs ih =>
    rw [check,Bool.and_eq_true,beq_iff_eq] at passed
    rw [List.length_cons,←Nat.add_assoc,Nat.add_right_comm i _ 1]
    apply ih (i+1) (by omega) passed.2
    intro k hk
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hlt
    · rw [← passed.1]
      exact computeOK g h pos prev _
    · exact prev k hlt

theorem fuse {a b c : Nat} (h : Span m db a b) (k : Span m db b c) : Span m db a c :=
  fun t g v prev => k t g v (h t g v prev)

theorem contradiction {k : Nat} (u : Span m db 1 (k+1))
    (base : db 0 = need 5 0 5 5) (empty : db k = 0) (t : Table)
    (g : GoodNet 5 t) (h : Branch m t) : False := by
  have init : Before t db 1 := by
    intro i p
    have : i = 0 := by omega
    rw [this,base]
    exact moving g 0
  have z := u t g h init k (by omega)
  rw [empty] at z
  exact close z
end Five
