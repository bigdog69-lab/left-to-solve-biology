import Family

namespace Eleven
open AndNetSaturation FamilyProof

/-- Both sender and sink adjacency rows may be sorted in descending order.
Comparability of two sender labels already implies the needed inequality. -/
def StrongLex {n : Nat} (m : Nat) (G : Rel n) := ∀ i j k : Fin n,
    j.val = i.val + 1 → i.val+1 ≠ m → k ≠ i → k ≠ j →
    (∀ z : Fin n, z ≠ i → z ≠ j → z.val < k.val → G i z → G j z) → G j k → G i k

theorem strongMax {n m : Nat} (hn : n ≤ 12) {V : Type} {F : Net V} (e : Fin n → V) (h : Labels F n m e) :
    ∃ f : Fin n → V, Labels F n m f ∧ StrongLex m (fun i j => Adj F (f i) (f j)) := by
  let graph (f : Fin n → V) := fun i j => ¬ Adj F (f i) (f j)
  have sym (f : Fin n → V) (i j : Fin n) : graph f i j ↔ graph f j i :=
    not_congr ⟨Adj.symm,Adj.symm⟩
  obtain ⟨f,lab,minimal⟩ := best (Labels F n m) (fun f => grid (graph f)) ⟨e,h⟩ 144
  refine ⟨f,lab,?_⟩
  intro i j k succ skip ki kj prev jk
  by_cases free : Anc F (f j) (f i)
  · exact jk.left free.up
  apply Classical.byContradiction
  intro neg
  suffices graph f j k from this jk
  refine firstDiff i j (graph f) ?_ k ki kj (fun z u v w x y => x (prev z u v w y)) neg
  intro z zi zj seen g
  let f' := fun x => f (sw i j x)
  have new : Labels F n m f' := swapped lab i j succ skip free
  let t := min (i.val*12+z.val) (z.val*12+i.val)
  have len : t < 144 := by unfold t; omega
  have hb : grid (graph f) t := (spot hn _ (sym f) i z zi).mpr g
  have hm := minimal f' new t len (earlier (graph f) (sym f) i j z succ seen) hb
  have ans := (spot hn _ (sym f') i z zi).mp hm
  change graph f (sw i j i) (sw i j z) at ans
  rwa [si,sn i j z zi zj] at ans

end Eleven
#print axioms Eleven.strongMax
