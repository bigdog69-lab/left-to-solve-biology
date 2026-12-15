import SixCases

/-! Lexicographic symmetry reduction for sizes through twelve.
The minimization is over the finite set of *positions*, independently
of enumerating or evaluating any network. -/
namespace Eleven
open AndNetSaturation

def FamilyLex {n : Nat} (m : Nat) (A G : Rel n) := ∀ i j k : Fin n, j.val = i.val + 1 → i.val+1 ≠ m →
    ¬ A j i → k ≠ i → k ≠ j →
    (∀ z : Fin n, z ≠ i → z ≠ j → z.val < k.val → G j z → G i z) → G i k → G j k

namespace FamilyProof

/-- Prefixwise minimization with false preceding true. -/
theorem best {α : Type} (P : α → Prop) (bit : α → Nat → Prop)
    (ne : ∃ a, P a) (n : Nat) :
    ∃ a, P a ∧ ∀ b, P b → ∀ t, t < n →
      (∀ r, r < t → (bit a r ↔ bit b r)) → bit a t → bit b t := by
  classical
  induction n with
  | zero =>
    obtain ⟨a,h⟩ := ne
    exact ⟨a,h,fun _ _ _ h' => False.elim (Nat.not_lt_zero _ h')⟩
  | succ n ih =>
    obtain ⟨a,ha,good⟩ := ih
    by_cases h : ∃ b, P b ∧ (∀ r, r < n → (bit a r ↔ bit b r)) ∧ ¬ bit b n
    · obtain ⟨b,hb,eq,neg⟩ := h
      refine ⟨b,hb,?_⟩
      intro c hc t ht same bt
      by_cases e : t = n
      · exact False.elim (neg (e ▸ bt))
      have tl : t < n := by omega
      exact good c hc t tl (fun r hr => (eq r (by omega)).trans (same r hr)) ((eq t tl).mpr bt)
    · refine ⟨a,ha,?_⟩
      intro b hb t ht eq at'
      by_cases e : t = n
      · subst t
        exact Classical.byContradiction fun no => h ⟨b,hb,eq,no⟩
      exact good b hb t (by omega) eq at'

def sw {n : Nat} (i j x : Fin n) : Fin n := if x = i then j else if x = j then i else x

theorem si {n : Nat} (i j : Fin n) : sw i j i = j := by simp [sw]
theorem sj {n : Nat} (i j : Fin n) (ne : i ≠ j) : sw i j j = i := by simp [sw, Ne.symm ne]
theorem sn {n : Nat} (i j x : Fin n) (xi : x ≠ i) (xj : x ≠ j) : sw i j x = x := by
  simp [sw,xi,xj]

theorem swapped {n m : Nat} {V : Type} {F : Net V} {f : Fin n → V} (h : Labels F n m f)
    (i j : Fin n) (succ : j.val = i.val + 1) (skip : i.val+1 ≠ m)
    (free : ¬ Anc F (f j) (f i)) :
    Labels F n m (fun z => f (sw i j z)) := by
  have ne : i ≠ j := by omega
  have inv (x : Fin n) : sw i j (sw i j x) = x := by
    by_cases u : x = i
    · subst x; rw [si,sj i j ne]
    by_cases v : x = j
    · subst x; rw [sj i j ne,si]
    rw [sn i j x u v, sn i j x u v]
  constructor
  · intro v
    obtain ⟨x,rfl⟩ := h.onto v
    exact ⟨sw i j x,by rw [inv]⟩
  · intro x y e
    have eq := congrArg (sw i j) (h.inj _ _ e)
    rwa [inv,inv] at eq
  · intro x
    rw [h.send]
    unfold sw
    split <;> (try split) <;> omega
  · intro x y e
    have lt := h.dec _ _ e
    have no : ¬ (x = i ∧ y = j) := by
      rintro ⟨rfl,rfl⟩
      rw [si,sj _ _ ne] at e
      exact free e
    unfold sw at lt
    split at lt <;> split at lt <;> (try split at lt) <;> (try split at lt) <;> omega

def grid {n : Nat} (G : Rel n) (t : Nat) := ∃ x y : Fin n, x ≠ y ∧ x.val*12+y.val=t ∧ G x y

theorem grid_eq {n : Nat} (hn : n ≤ 12) (G : Rel n) (x y : Fin n) (h : x ≠ y) :
    grid G (x.val*12+y.val) ↔ G x y := by
  constructor
  · rintro ⟨a,b,_,e,g⟩
    have ex : a = x := by omega
    have ey : b = y := by omega
    rwa [ex,ey] at g
  · exact fun g => ⟨x,y,h,rfl,g⟩

theorem earlier {n : Nat} (G : Rel n) (sym : ∀ x y, G x y ↔ G y x) (i j k : Fin n)
    (succ : j.val = i.val + 1)
    (eq : ∀ z : Fin n, z ≠ i → z ≠ j → z.val < k.val → (G i z ↔ G j z))
    (t : Nat) (lt : t < min (i.val*12+k.val) (k.val*12+i.val)) :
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
      exact eq y (Ne.symm xy) yj (by omega)
    by_cases xj : x = j
    · subst x
      rw [sj i j ne]
      by_cases yi : y = i
      · subst y; rw [si]; exact sym _ _
      rw [sn i j y yi (Ne.symm xy)]
      exact (eq y yi (Ne.symm xy) (by omega)).symm
    rw [sn i j x xi xj]
    by_cases yi : y = i
    · subst y
      rw [si]
      exact (sym _ _).trans ((eq x xi xj (by omega)).trans (sym _ _))
    by_cases yj : y = j
    · subst y
      rw [sj i j ne]
      exact (sym _ _).trans ((eq x xi xj (by omega)).symm.trans (sym _ _))
    rw [sn i j y yi yj]
  constructor
  · rintro ⟨x,y,xy,c,g⟩
    exact ⟨x,y,xy,c,(same x y xy c).mp g⟩
  · rintro ⟨x,y,xy,c,g⟩
    exact ⟨x,y,xy,c,(same x y xy c).mpr g⟩

theorem spot {n : Nat} (hn : n ≤ 12) (G : Rel n) (sym : ∀ x y, G x y ↔ G y x)
    (i k : Fin n) (ki : k ≠ i) :
    grid G (min (i.val*12+k.val) (k.val*12+i.val)) ↔ G i k := by
  rcases Nat.le_total (i.val*12+k.val) (k.val*12+i.val) with e|e
  · rw [Nat.min_eq_left e,grid_eq hn _ _ _ (Ne.symm ki)]
  · rw [Nat.min_eq_right e]
    exact (grid_eq hn _ _ _ ki).trans (sym _ _)

theorem firstDiff {n : Nat} (i j : Fin n) (G : Rel n)
    (base : ∀ k : Fin n, k ≠ i → k ≠ j →
      (∀ z : Fin n, z ≠ i → z ≠ j → z.val < k.val → (G i z ↔ G j z)) → G i k → G j k)
    (k : Fin n) (ki : k ≠ i) (kj : k ≠ j)
    (prev : ∀ z : Fin n, z ≠ i → z ≠ j → z.val < k.val → G j z → G i z) :
    G i k → G j k := by
  suffices ∀ bound, ∀ v : Fin n, v.val ≤ bound → v.val ≤ k.val → v ≠ i → v ≠ j → G i v → G j v from
    this k.val k (Nat.le_refl _) (Nat.le_refl _) ki kj
  intro bound
  induction bound with
  | zero =>
    intro v vn _ vi vj
    exact base v vi vj fun z _ _ zlt => False.elim (by omega)
  | succ b ih =>
    intro v vn vk vi vj
    apply base v vi vj
    intro z zi zj zv
    exact ⟨ih z (by omega) (by omega) zi zj, prev z zi zj (by omega)⟩

end FamilyProof

open FamilyProof

theorem familyMin {n m : Nat} (hn : n ≤ 12) {V : Type} {F : Net V} (e : Fin n → V) (h : Labels F n m e) :
    ∃ f : Fin n → V, Labels F n m f ∧
      FamilyLex m (fun i j => Anc F (f i) (f j)) (fun i j => Adj F (f i) (f j)) := by
  let graph (f : Fin n → V) := fun i j => Adj F (f i) (f j)
  have sym (f : Fin n → V) (i j : Fin n) : graph f i j ↔ graph f j i := ⟨Adj.symm,Adj.symm⟩
  obtain ⟨f,lab,minimal⟩ := best (Labels F n m) (fun f => grid (graph f)) ⟨e,h⟩ 144
  refine ⟨f,lab,?_⟩
  intro i j k succ skip free ki kj prev
  refine firstDiff i j (graph f) ?_ k ki kj prev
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
