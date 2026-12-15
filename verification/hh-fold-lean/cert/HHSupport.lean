import HHSelectOut
/-!
The sparse matrix has five column types. State inputs and the current
appear in the arc panels. Tangent inputs repeat a state column. Fixed
matching coefficients, the normalization, and absent entries are exact.
-/
namespace HHRaw
open HHBound (I V e)
open HHShooting HHJet
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

def active (k b : Nat) : Prop := b = 3 ∨ (k = 0 ∧ b < 7) ∨
  (k ≠ 0 ∧ 7+8*(k-1) ≤ b ∧ b < 15+8*(k-1))
instance (k b : Nat) : Decidable (active k b) := by unfold active; infer_instance

def stepOf (a : Nat) := if a < 376 then a/8 else 47
def link (a : Nat) := if a < 376 then 7+a else if a < 379 then a-376 else if a < 382 then 4+(a-379) else 6
def reverseLink (b : Nat) := if b < 3 then 376+b else if b < 7 then 379+(b-4) else b-7
def slice (b : Nat) : Sparse := cells[b]?.getD []

def possible (b x : Nat) := decide (active (stepOf (idx x)) b ∨ b = link (idx x))
def testColumn (b : Nat) : Bool :=
  (slice b).all (possible b) &&
  decide (pick 382 (slice b) = if b = 6 then (O,0,0) else (0,0,0)) &&
  (if b = 3 then true else decide (pick (reverseLink b) (slice b) = (0,O,0)))

def testCopy (k i j : Nat) : Bool :=
  if k = 0 ∧ j = 0 ∨ k = 47 ∧ i = 0 then true
  else decide (pick (dst k i 0) (slice (slot k j)) = (0,0,0)) &&
    decide (pick (dst k i 1) (slice (slot k j)) = pull k i j 0)

theorem colOK : (List.range 383).all testColumn = true := by decide +kernel
theorem copyOK : (List.range 48).all (fun k => (List.range 4).all (fun i =>
    (List.range 4).all (testCopy k i))) = true := by decide +kernel

theorem source_copy {k i j : Nat} (hk : k < 48) (hi : i < 4) (hj : j < 4)
    (hg : ¬(k = 0 ∧ j = 0)) (he : ¬(k = 47 ∧ i = 0)) :
    pick (dst k i 0) (slice (slot k j)) = (0,0,0) ∧
    pick (dst k i 1) (slice (slot k j)) = pull k i j 0 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp copyOK k
    (List.mem_range.mpr hk)) i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simpa only [testCopy, if_neg (not_or.mpr ⟨hg,he⟩),Bool.and_eq_true,decide_eq_true_eq] using h

theorem info (b : I) : (slice b.val).all (possible b.val) = true ∧
    pick 382 (slice b.val) = (if b.val = 6 then (O,0,0) else (0,0,0)) ∧
    (b.val ≠ 3 → pick (reverseLink b.val) (slice b.val) = (0,O,0)) := by
  have h := List.all_eq_true.mp colOK b.val (List.mem_range.mpr b.isLt)
  simp only [testColumn,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,fun he => of_decide_eq_true (by simpa only [if_neg he] using h.2)⟩

private theorem absent (b a : Nat) (ha : ¬active (stepOf a) b) (hb : b ≠ link a)
    (s : Sparse) (ok : s.all (possible b) = true) : pick a s = (0,0,0) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    simp only [List.all_cons,Bool.and_eq_true,possible,decide_eq_true_eq] at ok
    have ne : a ≠ idx x := by
      intro eq
      rw [← eq] at ok
      exact ok.1.elim ha hb
    rw [pick,if_neg ne]
    exact ih ok.2

theorem inactive_entry {a : Nat} (ha : a < 382) (b : I) (hb : ¬active (stepOf a) b.val) :
    pick a (slice b.val) = if b.val = link a then (0,O,0) else (0,0,0) := by
  split
  · rename_i eq
    have he : b.val ≠ 3 := fun h => hb (Or.inl h)
    have hr : reverseLink b.val = a := by
      unfold reverseLink
      unfold link at eq
      split_ifs at * <;> omega
    exact hr ▸ (info b).2.2 he
  · rename_i ne
    exact absent _ _ hb ne _ (info b).1

theorem active_cases {k b : Nat} (h : active k b) :
    (∃ j, j < 5 ∧ ¬(k = 0 ∧ j = 0) ∧ b = src k j) ∨
    (∃ j, j < 4 ∧ ¬(k = 0 ∧ j = 0) ∧ b = slot k j) := by
  by_cases current : b = 3
  · exact Or.inl ⟨4,by decide,by omega,current⟩
  rcases h with h|⟨h,h'⟩|⟨h,h',h''⟩
  · exact Or.inl ⟨4,by decide,by omega,h⟩
  · subst k
    by_cases low : b < 3
    · exact Or.inl ⟨b+1,by omega,by omega,by unfold src; split_ifs <;> omega⟩
    · exact Or.inr ⟨b-3,by omega,by omega,by unfold slot; split_ifs <;> omega⟩
  · by_cases low : b < 11+8*(k-1)
    · exact Or.inl ⟨b-(7+8*(k-1)),by omega,by omega,by unfold src; split_ifs <;> omega⟩
    · exact Or.inr ⟨b-(11+8*(k-1)),by omega,by omega,by unfold slot; split_ifs <;> omega⟩

#print axioms HHRaw.inactive_entry
#print axioms HHRaw.source_copy
end HHRaw
