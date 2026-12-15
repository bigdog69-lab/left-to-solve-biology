import Resolution
namespace ResolutionFast
noncomputable section
def select (k : Nat) (r s : Resolution.DB) (i : Nat) : Nat := @Bool.rec (fun _ => Nat) (r i) (s i) (Nat.ble k i)
def unpack (w width slotMask j : Nat) := Nat.land (Nat.shiftRight w (Nat.mul (Nat.land j slotMask) width)) (Nat.sub (Nat.pow 2 width) 1)
open Resolution
def useParent (db : DB) (i j : Nat) : Nat := db (@Bool.rec (fun _ => Nat) j 0 (Nat.ble i j))
theorem useParentEq (db : DB) (i j : Nat) : useParent db i j = read db i j := by
  unfold useParent Resolution.read
  by_cases h : i ≤ j
  · rw [Nat.ble_eq.mpr h,if_neg (Nat.not_lt_of_ge h)]
  · have h' : Nat.ble i j = false := by exact Bool.eq_false_iff.mpr (fun z => h (Nat.ble_eq.mp z))
    rw [h', if_pos (Nat.lt_of_not_ge h)]
def chain (db : DB) (i : Nat) (s r : Nat) : Nat → Nat
| 0 => r
| n+1 => chain db i (Nat.shiftRight s 34)
   (Nat.lor
      (Nat.xor r (Nat.pow 2 (Nat.land (Nat.shiftRight s 18) 65535)))
      (Nat.xor (useParent db i (Nat.land s 262143))
               (Nat.pow 2 (Nat.xor (Nat.land (Nat.shiftRight s 18) 65535) 1)))) n
theorem chainEq (db : DB) (i s r n : Nat) :
    chain db i s r n = resolveSeq db i s r n := by
  induction n generalizing s r with
  | zero => rfl
  | succ n h => rw [chain,h,useParentEq]; rfl
def calcRow (db seeds : DB) (i s : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
    (chain db i (Nat.shiftRight s 34)
      (useParent db i (Nat.land (Nat.shiftRight s 16) 262143))
      (Nat.land (Nat.shiftRight s 1) 32767))
    (seeds (Nat.shiftRight s 1))
    ((Nat.land s 1) == (0 : Nat))
theorem calcEq (db seeds : DB) (i s : Nat) : calcRow db seeds i s = compute db seeds i s := by
  unfold calcRow compute
  rw [chainEq,useParentEq]
  generalize e : ((Nat.land s 1) == (0 : Nat)) = b
  cases b <;> rfl
def test (db seeds : DB) (i : Nat) : List Nat → Bool
| [] => true
| r::rs => @Bool.rec (fun _ => Bool) false (test db seeds (Nat.succ i) rs)
    ((calcRow db seeds i r) == (db i))
theorem testEq (db seeds : DB) (i : Nat) (d : List Nat) : test db seeds i d = check db seeds i d := by
  induction d generalizing i with
  | nil => rfl
  | cons r rs h =>
    rw [test,check,h,calcEq]
    change Bool.rec (motive:=fun _ => Bool) false (check db seeds (Nat.succ i) rs) (compute db seeds i r == db i) = _
    cases (compute db seeds i r == db i) <;> rfl
theorem verified (seeds : DB) (db : DB) (i j : Nat) (data : List Nat)
    (pos : 0 < i) (len : i + data.length = j) (passed : test db seeds i data = true) :
    Span seeds db i j := checkpoint seeds db i j data pos len (by rw [←testEq]; exact passed)
end
end ResolutionFast
