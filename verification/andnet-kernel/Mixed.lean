import Family
namespace Eleven
open AndNetSaturation FamilyProof

/-- Minimise first on sink conflicts and sender-to-sink ancestry, then on
the remaining conflicts. Complementing the conflict bit means that true
precedes false there, in agreement with the ancestry order. -/
def LayerA {n : Nat} (m : Nat) (A G : Rel n) (x y : Fin n) : Prop :=
  if x.val < m then (if y.val < m then ¬G x y else A y x)
  else (if y.val < m then A x y else False)

def LayerB {n : Nat} (m : Nat) (G : Rel n) (x y : Fin n) : Prop :=
  if x.val < m ∧ y.val < m then False else ¬G x y

def MixedLex {n : Nat} (m : Nat) (A G : Rel n) :=
  (∀ i j k : Fin n, j.val = i.val + 1 → i.val+1 ≠ m → k ≠ i → k ≠ j →
    (∀ z : Fin n, z ≠ i → z ≠ j → z.val < k.val → LayerA m A G j z → LayerA m A G i z) →
    LayerA m A G i k → LayerA m A G j k) ∧
  (∀ i j k : Fin n, j.val = i.val + 1 → i.val+1 ≠ m → k ≠ i → k ≠ j →
    (∀ z : Fin n, z ≠ i → z ≠ j → LayerA m A G j z → LayerA m A G i z) →
    (∀ z : Fin n, z ≠ i → z ≠ j → z.val < k.val → LayerB m G j z → LayerB m G i z) →
    LayerB m G i k → LayerB m G j k)

namespace MixedProof
theorem allBits {n : Nat} (G : Rel n) (sym : ∀ x y, G x y ↔ G y x) (i j : Fin n)
    (succ : j.val = i.val + 1)
    (eq : ∀ z : Fin n, z ≠ i → z ≠ j → (G i z ↔ G j z))
    (t : Nat) :
    grid G t ↔ grid (fun x y => G (sw i j x) (sw i j y)) t := by
  have ne : i ≠ j := by omega
  have same (x y : Fin n) (xy : x ≠ y) (txy : x.val*12+y.val=t) :
      G x y ↔ G (sw i j x) (sw i j y) := by
    by_cases xi : x = i
    · subst x
      rw [si]
      by_cases yj : y = j
      · subst y; rw [sj i j ne]; exact sym _ _
      rw [sn i j y (Ne.symm xy) yj]
      exact eq y (Ne.symm xy) yj
    by_cases xj : x = j
    · subst x
      rw [sj i j ne]
      by_cases yi : y = i
      · subst y; rw [si]; exact sym _ _
      rw [sn i j y yi (Ne.symm xy)]
      exact (eq y yi (Ne.symm xy)).symm
    rw [sn i j x xi xj]
    by_cases yi : y = i
    · subst y
      rw [si]
      exact (sym _ _).trans ((eq x xi xj).trans (sym _ _))
    by_cases yj : y = j
    · subst y
      rw [sj i j ne]
      exact (sym _ _).trans ((eq x xi xj).symm.trans (sym _ _))
    rw [sn i j y yi yj]
  constructor
  · rintro ⟨x,y,xy,c,g⟩
    exact ⟨x,y,xy,c,(same x y xy c).mp g⟩
  · rintro ⟨x,y,xy,c,g⟩
    exact ⟨x,y,xy,c,(same x y xy c).mpr g⟩

theorem same {n m : Nat} {i j : Fin n} (succ : j.val = i.val+1) (skip : i.val+1 ≠ m)
    (x : Fin n) : (sw i j x).val < m ↔ x.val < m := by
  unfold sw
  split <;> (try split) <;> omega
end MixedProof

open MixedProof

set_option maxHeartbeats 600000 in
theorem mixedMax {n m : Nat} (hn : n ≤ 12) {V : Type} {F : Net V} (e : Fin n → V) (h : Labels F n m e) :
    ∃ f : Fin n → V, Labels F n m f ∧ MixedLex m (fun i j => Anc F (f i) (f j))
      (fun i j => Adj F (f i) (f j)) := by
  let A (f : Fin n → V) := fun i j => Anc F (f i) (f j)
  let G (f : Fin n → V) := fun i j => Adj F (f i) (f j)
  let L (f : Fin n → V) := LayerA m (A f) (G f)
  let R (f : Fin n → V) := LayerB m (G f)
  have sym (f : Fin n → V) (i j : Fin n) : G f i j ↔ G f j i := ⟨Adj.symm,Adj.symm⟩
  have syL (f : Fin n → V) (i j : Fin n) : L f i j ↔ L f j i := by
    by_cases u : i.val < m <;> by_cases v : j.val < m <;> simp [L,LayerA,u,v]
    exact not_congr (sym _ _ _)
  have syR (f : Fin n → V) (i j : Fin n) : R f i j ↔ R f j i := by
    by_cases u : i.val < m <;> by_cases v : j.val < m <;> simp [R,LayerB,u,v] <;>
      exact not_congr (sym _ _ _)
  let bits (f : Fin n → V) (t : Nat) := if t < 144 then grid (L f) t else grid (R f) (t-144)
  obtain ⟨f,lab,minimal⟩ := best (Labels F n m) bits ⟨e,h⟩ 288
  have altL (i j : Fin n) (s : j.val = i.val+1) (p : i.val+1 ≠ m) :
      L (fun x => f (sw i j x)) = fun x y => L f (sw i j x) (sw i j y) := by
    funext x y
    simp only [L,LayerA,G,A,same s p]
  have altR (i j : Fin n) (s : j.val = i.val+1) (p : i.val+1 ≠ m) :
      R (fun x => f (sw i j x)) = fun x y => R f (sw i j x) (sw i j y) := by
    funext x y
    simp only [R,LayerB,G,same s p]
  have first : ∀ i j k : Fin n, j.val = i.val+1 → i.val+1 ≠ m → k ≠ i → k ≠ j →
      (∀ z : Fin n, z ≠ i → z ≠ j → z.val < k.val → L f j z → L f i z) → L f i k → L f j k := by
    intro i j k s p ki kj prev
    by_cases free : Anc F (f j) (f i)
    · have sj := (lab.send j).mp (show Sender F (f j) from by
        obtain ⟨t,_,lit⟩ := free
        exact ⟨t,lit⟩)
      have si : m ≤ i.val := by omega
      unfold L LayerA A
      simp only [if_neg (Nat.not_lt.mpr si),if_neg (Nat.not_lt.mpr sj)]
      split
      · intro a
        exact (free.up.trans (Anc.up a)).anc (fun eq => kj ((lab.inj _ _ eq).symm))
      · exact id
    refine firstDiff i j (L f) ?_ k ki kj prev
    intro z zi zj seen g
    let f' := fun x => f (sw i j x)
    have new : Labels F n m f' := swapped lab i j s p free
    let t := min (i.val*12+z.val) (z.val*12+i.val)
    have len : t < 144 := by unfold t; omega
    have eq (r : Nat) (lt : r < t) : bits f r ↔ bits f' r := by
      simp only [bits,if_pos (show r<144 by omega),f',altL i j s p]
      exact earlier (L f) (syL f) i j z s seen r lt
    have base : bits f t := by
      rw [show bits f t = grid (L f) t from if_pos len]
      exact (spot hn _ (syL f) i z zi).mpr g
    have ans := minimal f' new t (by omega) eq base
    rw [show bits f' t = grid (L f') t from if_pos len] at ans
    have fin := (spot hn _ (syL f') i z zi).mp ans
    simpa only [f',altL i j s p,si,sn i j z zi zj] using fin
  refine ⟨f,lab,first,?_⟩
  intro i j k s p ki kj prev top
  by_cases free : Anc F (f j) (f i)
  · unfold LayerB
    by_cases u : j.val < m
    · have v : i.val < m := by omega
      simp only [u,v,true_and]
      split
      · exact id
      · exact fun neg a => neg (a.left free.up)
    · have v : ¬i.val < m := by omega
      simp only [u,v,false_and,if_false]
      exact fun neg a => neg (a.left free.up)
  have leftEq (z : Fin n) (zi : z ≠ i) (zj : z ≠ j) : L f i z ↔ L f j z :=
    ⟨first i j z s p zi zj (fun t ti tj _ => prev t ti tj),prev z zi zj⟩
  refine firstDiff i j (R f) ?_ k ki kj top
  intro z zi zj seen g
  let f' := fun x => f (sw i j x)
  have new : Labels F n m f' := swapped lab i j s p free
  let t := min (i.val*12+z.val) (z.val*12+i.val)
  have len : t < 144 := by unfold t; omega
  have eq (r : Nat) (lt : r < t+144) : bits f r ↔ bits f' r := by
    by_cases phase : r < 144
    · simp only [bits,if_pos phase,f',altL i j s p]
      exact allBits (L f) (syL f) i j s leftEq r
    · simp only [bits,if_neg phase,f',altR i j s p]
      exact earlier (R f) (syR f) i j z s seen (r-144) (show r-144<t by omega)
  have tail (v : Fin n → V) : bits v (t+144) = grid (R v) t := by
    simp [bits,show ¬t+144<144 by omega]
  have base : bits f (t+144) := by
    rw [tail]
    exact (spot hn _ (syR f) i z zi).mpr g
  have ans := minimal f' new (t+144) (by omega) eq base
  rw [tail] at ans
  have fin := (spot hn _ (syR f') i z zi).mp ans
  simpa only [f',altR i j s p,si,sn i j z zi zj] using fin

end Eleven
#print axioms Eleven.mixedMax
