import QuickResolution
import ImplicitPivot

/-! Wide traces use 20-bit row numbers and compute their pivots.
The proof reuses the same binary resolution theorem, seed hypotheses
and prefix invariant as the narrow checker. -/
namespace WideResolution
open Resolution
noncomputable section
variable {db seeds : DB} {t : Assignment}

def fetch (db : DB) (k : Nat) := @Nat.rec (fun _ => Nat) (db 0) (fun j _ => db (Nat.succ j)) k
theorem fetchEq (db : DB) (k : Nat) : fetch db k = db k := by cases k <;> rfl
def useParent (db : DB) (i j : Nat) : Nat := fetch db (@Bool.rec (fun _ => Nat) j 0 (Nat.ble i j))
theorem useParentEq (db : DB) (i j : Nat) : useParent db i j = read db i j := by
  unfold useParent Resolution.read
  rw [fetchEq]
  by_cases h : i ≤ j
  · rw [Nat.ble_eq.mpr h,if_neg (Nat.not_lt_of_ge h)]
  · have h' : Nat.ble i j = false := by exact Bool.eq_false_iff.mpr (fun z => h (Nat.ble_eq.mp z))
    rw [h', if_pos (Nat.lt_of_not_ge h)]

/-- Mask with ones in even positions. No proof assumes the choice of width. -/
def even : Nat := Nat.div (Nat.sub (Nat.pow 2 14574) 1) 3

/-- Cold DB rows share a compact sparse representation. The checker
validates their decoded mask in exactly the same way as a dense row. -/
def decode (w : Nat) : Nat → Nat
| 0 => 0
| n+1 => Nat.lor (Nat.pow 2 (Nat.land w 16383)) (decode (Nat.shiftRight w 14) n)
def coldPair (lo hi lenLo lenHi i : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) (decode lo lenLo) (decode hi lenHi) (Nat.beq (Nat.land i 1) 1)

def chain (db : DB) (i : Nat) (s r : Nat) : Nat → Nat
| 0 => r
| n+1 => chain db i (Nat.shiftRight s 20)
    (AutoPivot.join r (useParent db i (Nat.land s 1048575)) even) n

def calcRow (db seeds : DB) (i s : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
    (chain db i (Nat.shiftRight s 36)
      (useParent db i (Nat.land (Nat.shiftRight s 16) 1048575))
      (Nat.land (Nat.shiftRight s 1) 32767))
    (seeds (Nat.shiftRight s 1))
    ((Nat.land s 1) == (0 : Nat))

def test (db seeds : DB) (i : Nat) : List Nat → Bool
| [] => true
| r::rs => @Bool.rec (fun _ => Bool) false (test db seeds (Nat.succ i) rs)
    ((calcRow db seeds i r) == (db i))

theorem chainOK {i : Nat} (pos : 0 < i) (prior : Before t db i) (n s r : Nat)
    (ok : Yes t r) : Yes t (chain db i s r n) := by
  induction n generalizing s r with
  | zero => exact ok
  | succ n ih =>
    rw [chain,useParentEq]
    apply ih
    exact AutoPivot.sound even ok (stepOK pos prior _)

theorem calcOK (h : ∀ i, Yes t (seeds i)) {i : Nat} (pos : 0 < i)
    (prior : Before t db i) (r : Nat) : Yes t (calcRow db seeds i r) := by
  unfold calcRow
  cases ((Nat.land r 1) == (0 : Nat)) with
  | true => exact h _
  | false =>
    rw [useParentEq]
    exact chainOK pos prior _ _ _ (stepOK pos prior _)

theorem next {r i : Nat} {rs : List Nat} (h : test db seeds i (r::rs) = true) :
    calcRow db seeds i r = db i ∧ test db seeds (i+1) rs = true := by
  rw [test] at h
  cases e : (calcRow db seeds i r == db i) with
  | false => rw [e] at h; contradiction
  | true => rw [e] at h; exact ⟨beq_iff_eq.mp e,h⟩

theorem verified (seeds db : DB) (i j : Nat) (rows : List Nat)
    (pos : 0 < i) (len : i + rows.length = j) (passed : test db seeds i rows = true) :
    Span seeds db i j := by
  intro t h prev
  subst j
  induction rows generalizing i with
  | nil => exact prev
  | cons r rs ih =>
    have step := next passed
    rw [List.length_cons,←Nat.add_assoc,Nat.add_right_comm i _ 1]
    apply ih (i+1) (by omega) step.2
    intro k hk
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hlt
    · rw [←step.1]
      exact calcOK h pos prev _
    · exact prev k hlt
end
end WideResolution
#print axioms WideResolution.verified
