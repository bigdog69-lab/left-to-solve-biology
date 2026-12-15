namespace Resolution
set_option autoImplicit false
abbrev Assignment := Nat → Bool
def idx (i : Nat) (b : Bool) := 2*i + b.toNat
def lit (i : Nat) (b : Bool) := 2^(2*i+b.toNat)
def Yes (t : Assignment) (c : Nat) : Prop :=
  ∃ (i : Nat) (b : Bool), t i = b ∧ c.testBit (2*i+b.toNat) = true
variable {t : Assignment} {c a : Nat} {i j : Nat} {b d : Bool}
theorem one (h : t i = b) : Yes t (lit i b) :=
  ⟨i,b,h,by simp [lit]⟩
theorem taut (t : Assignment) : Yes t 3 := by
  refine ⟨0,t 0,rfl,?_⟩
  cases t 0 <;> decide
theorem left (h : Yes t c) : Yes t (c ||| a) := by
  obtain ⟨i,b,u,h⟩ := h
  exact ⟨i,b,u,by simp [Nat.testBit_or,h]⟩

theorem right (h : Yes t c) : Yes t (a ||| c) := by
  obtain ⟨i,b,u,h⟩ := h
  exact ⟨i,b,u,by simp [Nat.testBit_or,h]⟩

theorem close (h : Yes t 0) : False := by
  obtain ⟨i,b,_,z⟩ := h
  simp at z

theorem unique (u : idx i b = idx j d) :
    i = j ∧ b = d := by
  unfold idx at u
  cases b <;> cases d <;> simp_all <;> omega

def comb (x y p : Nat) := (x ^^^ 2^p) ||| (y ^^^ 2^(p ^^^ 1))

theorem opp {i : Nat} {b : Bool} : (idx i b ^^^ 1) = idx i (!b) := by
  unfold idx
  generalize i = m
  have base : 2*m ^^^ 1 = 2*m + 1 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor]
    cases j with
    | zero => simp [Nat.testBit_zero]
    | succ j => rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ]; simp [Nat.mul_add_div]
  cases b
  · simpa using base
  · simp [←base,Nat.xor_assoc]

theorem res (p : Nat) (u : Yes t c) (v : Yes t a) : Yes t (comb c a p) := by
  obtain ⟨i,b,hx,e⟩ := u
  obtain ⟨j,d,hy,e'⟩ := v
  unfold comb
  by_cases h : p = idx i b
  · have ne : (p ^^^ 1) ≠ idx j d := by
      rw [h,opp]
      intro eq
      obtain ⟨rfl,q⟩ := unique eq
      rw [←hy,←hx] at q; simp at q
    exact right ⟨j,d,hy,by unfold idx at ne; simp [Nat.testBit_xor,e',ne]⟩
  · exact left ⟨i,b,hx,by unfold idx at h; simp [Nat.testBit_xor,e,h]⟩


/-- Fixed-width packed masks. Width and slot count only affect computation.
No soundness lemma assumes anything about packing. -/
abbrev DB := Nat → Nat
def piece (w width slotMask j : Nat) := (w >>> ((j &&& slotMask) * width)) &&& (2^width - 1)
def fork (k : Nat) (r s : DB) (i : Nat) : Nat := if i < k then r i else s i
def read (db : DB) (i j : Nat) : Nat := db (if j < i then j else 0)

/-- One instruction carries an 18-bit parent reference and a 16-bit pivot. -/
def resolveSeq (db : DB) (i : Nat) (s r : Nat) : Nat → Nat
| 0 => r
| n+1 => resolveSeq db i (s >>> 34)
    (comb r (read db i (s &&& 262143)) ((s >>> 18) &&& 65535)) n

def compute (db : DB) (seeds : DB) (i recd : Nat) : Nat :=
  if recd &&& 1 == 0 then seeds (recd >>> 1)
  else resolveSeq db i (recd >>> 34) (read db i ((recd >>> 16) &&& 262143))
    ((recd >>> 1) &&& 32767)

def check (db : DB) (seeds : DB) (i : Nat) : List Nat → Bool
| [] => true
| r::rs => (compute db seeds i r == db i) && check db seeds (i+1) rs

variable {db seeds : DB}
def Before (t : Assignment) (db : DB) (i : Nat) := ∀ j, j < i → Yes t (db j)
def Span (seeds : DB) (db : DB) (i j : Nat) :=
  ∀ t, (∀ i, Yes t (seeds i)) → Before t db i → Before t db j

theorem stepOK {i : Nat} (pos : 0 < i) (h : Before t db i) (j : Nat) :
    Yes t (read db i j) := by
  unfold read
  apply h
  split <;> assumption

theorem computeOK (h : ∀ i, Yes t (seeds i)) {i : Nat} (pos : 0 < i)
    (prior : Before t db i) (r : Nat) : Yes t (compute db seeds i r) := by
  rw [compute]
  split
  · exact h _
  · suffices ∀ (l s a : Nat), Yes t a → Yes t (resolveSeq db i s a l) from
      this _ _ _ (stepOK pos prior _)
    intro l
    induction l with
    | zero => exact fun _ _ p => p
    | succ l ih =>
      intro s a p
      rw [resolveSeq]
      exact ih _ _ (res _ p (stepOK pos prior _))

theorem checkpoint (seeds : DB) (db : DB) (i j : Nat) (data : List Nat)
    (pos : 0 < i) (len : i + data.length = j) (passed : check db seeds i data = true) :
    Span seeds db i j := by
  intro t h prev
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
      exact computeOK h pos prev _
    · exact prev k hlt

theorem fuse {a b c : Nat} (h : Span seeds db a b) (k : Span seeds db b c) : Span seeds db a c :=
  fun t v prev => k t v (h t v prev)

theorem contradiction {k : Nat} (u : Span seeds db 1 (k+1))
    (base : db 0 = 3) (empty : db k = 0) (t : Assignment)
    (h : ∀ i, Yes t (seeds i)) : False := by
  have init : Before t db 1 := by
    intro i p
    have : i = 0 := by omega
    rw [this,base]
    exact taut t
  have z := u t h init k (by omega)
  rw [empty] at z
  exact close z
end Resolution
