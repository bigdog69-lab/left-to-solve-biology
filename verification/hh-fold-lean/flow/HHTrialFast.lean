import HHTrial
namespace HHTrial
open HHQ
def mem (f : Series) (k : ℕ) : B := ((List.range 40).map f)[k]?.getD B.zero

def prodF (p : ℕ) (f g : Series) : Series := mem (prod p f g)

def powersF (p : ℕ) (u : Series) : ℕ → Series
  | 0 => mem (delta u)
  | n+1 => mem fun k => if k<n+2 then B.zero else prod p (mem (delta u)) (powersF p u n) k

def rateF (p : ℕ) (r u : Series) : Series := mem fun k =>
  if k = 0 then r 0 else B.dot p k (fun j => r (j+1)) (fun j => powersF p u j k)

def nextUF (p hn den : ℕ) (j : B) (u m n h : Series) (k : ℕ) : B :=
  let m2 := prodF p m m
  let g := prodF p (prodF p m2 m) h
  let n2 := prodF p n n
  let a := prod p g (shift (-115) p u) k
  let b := prod p (prodF p n2 n2) (shift 12 p u) k
  let c := ((times a (-1200)).add (times b (-360))).add (times (u k) (-3))
  let d := if k = 0 then (c.add (times j 10)).add (rat p 31839 1000) else c
  d.scale hn (10*(k+1)*den)

def nextGateF (p hn den : ℕ) (u v a b : Series) (k : ℕ) : B :=
  ((rateF p a u k).sub (prod p (rateF p b u) v k)).scale hn ((k+1)*den)

def passesF (p hn den : ℕ) (j : B) (u m n h : Series) (rs : Fin 6 → Series)
    (k : ℕ) : Bool :=
  decide (nextUF p hn den j u m n h k = u (k+1) ∧
    nextGateF p hn den u m (rs 2) (rs 3) k = m (k+1) ∧
    nextGateF p hn den u n (rs 0) (rs 1) k = n (k+1) ∧
    nextGateF p hn den u h (rs 4) (rs 5) k = h (k+1))


end HHTrial

namespace HHTrial
open HHQ

private theorem mem_eq (f : Series) {k : ℕ} (hk : k < 40) : mem f k = f k := by
  simp [mem,hk]

private theorem accum_eq {f g : Series} {k : ℕ} (e : ∀ i < k, f i = g i) :
    B.accum f k = B.accum g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [B.accum, ih (fun i h => e i (by omega)), e k k.lt_succ_self]

private theorem prod_eq {p k : ℕ} {f g r s : Series}
    (e : ∀ i ≤ k, f i = r i) (h : ∀ i ≤ k, g i = s i) :
    prod p f g k = prod p r s k := by
  unfold prod B.conv B.dot
  congr 1
  apply accum_eq
  intro i hi
  simp only [e i (by omega),h (k-i) (Nat.sub_le _ _)]

private theorem powers_eq (p : ℕ) (u : Series) (i : ℕ) {k : ℕ} (hk : k < 40) :
    powersF p u i k = powers p u i k := by
  induction i generalizing k with
  | zero => exact mem_eq _ hk
  | succ i ih =>
    simp only [powersF,powers,mem_eq _ hk]
    split
    · rfl
    · exact prod_eq (fun j hj => mem_eq _ (by omega)) (fun j hj => ih (by omega))

theorem rate_eq (p : ℕ) (r u : Series) {k : ℕ} (hk : k < 40) :
    rateF p r u k = rate p r u k := by
  unfold rateF rate
  rw [mem_eq _ hk]
  simp only [powers_eq _ _ _ hk]

private theorem nextU_eq (p hn den : ℕ) (j : B) (u m n h : Series) {k : ℕ} (hk : k < 40) :
    nextUF p hn den j u m n h k = nextU p hn den j u m n h k := by
  have m2 (i : ℕ) (hi : i ≤ k) : prodF p m m i = prod p m m i := mem_eq _ (by omega)
  have n2 (i : ℕ) (hi : i ≤ k) : prodF p n n i = prod p n n i := mem_eq _ (by omega)
  have m3 (i : ℕ) (hi : i ≤ k) :
      prodF p (prodF p m m) m i = prod p (prod p m m) m i :=
    (mem_eq _ (k:=i) (by omega)).trans (prod_eq (fun l hl => m2 l (hl.trans hi)) (by intros; rfl))
  have mg (i : ℕ) (hi : i ≤ k) :
      prodF p (prodF p (prodF p m m) m) h i = prod p (prod p (prod p m m) m) h i :=
    (mem_eq _ (k:=i) (by omega)).trans (prod_eq (fun l hl => m3 l (hl.trans hi)) (by intros; rfl))
  have n4 (i : ℕ) (hi : i ≤ k) :
      prodF p (prodF p n n) (prodF p n n) i = prod p (prod p n n) (prod p n n) i :=
    (mem_eq _ (k:=i) (by omega)).trans (prod_eq (fun l hl => n2 l (hl.trans hi))
      (fun l hl => n2 l (hl.trans hi)))
  dsimp only [nextUF,nextU]
  rw [prod_eq (p:=p) (g:=shift (-115) p u) (s:=shift (-115) p u) mg (by intros; rfl),
    prod_eq (p:=p) (g:=shift 12 p u) (s:=shift 12 p u) n4 (by intros; rfl)]

private theorem nextGate_eq (p hn den : ℕ) (u v a b : Series) {k : ℕ} (hk : k < 40) :
    nextGateF p hn den u v a b k = nextGate p hn den u v a b k := by
  unfold nextGateF nextGate
  rw [rate_eq _ _ _ hk,prod_eq (p:=p) (g:=v) (s:=v)
    (fun i hi => rate_eq p b u (hi.trans_lt hk)) (by intros; rfl)]

theorem passes_eq (p hn den : ℕ) (j : B) (u m n h : Series) (rs : Fin 6 → Series)
    {k : ℕ} (hk : k < 40) :
    passesF p hn den j u m n h rs k = passes p hn den j u m n h rs k := by
  simp only [passesF,passes,nextU_eq _ _ _ _ _ _ _ _ hk,nextGate_eq _ _ _ _ _ _ _ hk]

#print axioms passes_eq
end HHTrial
