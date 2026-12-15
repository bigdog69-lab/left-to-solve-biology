import HHMixedEval

/-!
## Packed tables with a chosen truncation length

Use a common pack length for all scalar and variational products.
The no-carry proof requires only an upper bound of 1024 coefficients.
A length of 36 covers the degree-35 center expansion and its remainder.
-/
namespace HHTrial.Sized
open HHQ
variable (L : ℕ)
def mul (p : ℕ) (f g : Series) (k : ℕ) : B :=
  if Pack.check f L && Pack.check g L then
    Pack.conv p k (Pack.of f L) (Pack.of g L)
  else prod p f g k

def mem (f : Series) (k : ℕ) : B := ((List.range L).map f)[k]?.getD B.zero

def prodF (p : ℕ) (f g : Series) : Series := mem L (mul L p f g)

def powersF (p : ℕ) (u : Series) : ℕ → Series
  | 0 => mem L (delta u)
  | n+1 => mem L fun k => if k<n+2 then B.zero else mul L p (mem L (delta u)) (powersF p u n) k

def rateF (p : ℕ) (r u : Series) : Series := mem L fun k =>
  if k = 0 then r 0 else B.dot p k (fun j => r (j+1)) (fun j => powersF L p u j k)

variable [Fact (L ≤ 1024)]


theorem mul_eq (p : ℕ) (f g : Series) {k : ℕ} (hk : k < L) : mul L p f g k = prod p f g k := by
  unfold mul
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    have hlim := Fact.out (p:= L ≤ 1024)
    exact Pack.conv_eq (Pack.is_of h.1) (Pack.is_of h.2) hk (by omega)
  · rfl

omit [Fact (L ≤ 1024)] in
private theorem mem_eq (f : Series) {k : ℕ} (hk : k < L) : mem L f k = f k := by
  simp [mem,hk]

private theorem powers_eq (p : ℕ) (u : Series) (i : ℕ) {k : ℕ} (hk : k < L) :
    powersF L p u i k = powers p u i k := by
  induction i generalizing k with
  | zero => exact mem_eq L _ hk
  | succ i ih =>
    simp only [powersF,powers,mem_eq L _ hk,mul_eq L _ _ _ hk]
    split
    · rfl
    · exact HHMixed.prod_eq (fun j hj => mem_eq L _ (by omega)) (fun j hj => ih (by omega))

theorem rate_eq (p : ℕ) (r u : Series) {k : ℕ} (hk : k < L) :
    rateF L p r u k = rate p r u k := by
  unfold rateF rate
  rw [mem_eq L _ hk]
  simp only [powers_eq L _ _ _ hk]

theorem prodF_eq (p : ℕ) (f g : Series) {k : ℕ} (hk : k < L) : prodF L p f g k = prod p f g k := by
  rw [prodF,mem_eq L _ hk,mul_eq L _ _ _ hk]


end HHTrial.Sized

namespace HHMixed.Sized
open HHQ HHTrial
variable (L : ℕ)
def mul (p : ℕ) (f g : ℕ → D) (k : ℕ) : D :=
  if Pack.check4 f L && Pack.check4 g L then
    Pack.conv4 p k (Pack.of4 f L) (Pack.of4 g L)
  else D.conv p f g k

def memo (f : ℕ → D) (k : ℕ) : D := ((List.range L).map f)[k]?.getD D.zero

def prodF (p : ℕ) (f g : ℕ → D) : ℕ → D := memo L (mul L p f g)

def factored (p : ℕ) (r : Series) (u : ℕ → D) : ℕ → D := memo L fun k =>
  let d := D.delta u
  let z := fun j => (u j).1.1
  let e := HHTrial.Sized.mem L fun j => (d j).1.2
  let n := HHTrial.Sized.mem L fun j => (d j).2.1
  let w := HHTrial.Sized.mem L fun j => (d j).2.2
  let f := HHTrial.Sized.rateF L p r z
  let g := HHTrial.Sized.rateF L p (D.dr r) z
  let h := HHTrial.Sized.rateF L p (D.dr (D.dr r)) z
  ((f k, HHTrial.Sized.mul L p g e k), (HHTrial.Sized.mul L p g n k,
    (HHTrial.Sized.mul L p g w k).add (HHTrial.Sized.mul L p (HHTrial.Sized.prodF L p h n) e k)))

def nextU (p hn den : ℕ) (j : D) (u m n h : ℕ → D) (k : ℕ) : D :=
  let m2 := prodF L p m m
  let g := prodF L p (prodF L p m2 m) h
  let n2 := prodF L p n n
  let a := mul L p g (D.shift (-115) p u) k
  let b := mul L p (prodF L p n2 n2) (D.shift 12 p u) k
  let c := D.add (D.add (D.times a (-1200)) (D.times b (-360))) (D.times (u k) (-3))
  let d := if k = 0 then D.add (D.add c (D.times j 10)) (D.scalar (rat p 31839 1000)) else c
  D.scale d hn (10*(k+1)*den)

def nextGate (p hn den : ℕ) (v a b : ℕ → D) (k : ℕ) : D :=
  D.scale (D.sub (a k) (mul L p b v k)) hn ((k+1)*den)

def passesF (A : Table) (p hn den : ℕ) (j : D) (rs : HHMixed.Rates) (k : ℕ) : Bool :=
  let v := fun i => factored L p (rs i) A.u
  decide (nextU L p hn den j A.u A.m A.n A.h k = A.u (k+1) ∧
    nextGate L p hn den A.m (v 2) (v 3) k = A.m (k+1) ∧
    nextGate L p hn den A.n (v 0) (v 1) k = A.n (k+1) ∧
    nextGate L p hn den A.h (v 4) (v 5) k = A.h (k+1))

variable [Fact (L ≤ 1024)]

theorem mul_eq (p : ℕ) (f g : ℕ → D) {k : ℕ} (hk : k < L) :
    mul L p f g k = D.conv p f g k := by
  unfold mul
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    have hlim := Fact.out (p:= L ≤ 1024)
    exact Pack.conv4_eq (Pack.is_of4 h.1) (Pack.is_of4 h.2) hk (by omega)
  · rfl

omit [Fact (L ≤ 1024)] in
private theorem memo_eq (f : ℕ → D) {k : ℕ} (hk : k < L) : memo L f k = f k := by
  simp [memo,hk]

omit [Fact (L ≤ 1024)] in
private theorem mem_eq (f : Series) {k : ℕ} (hk : k < L) : HHTrial.Sized.mem L f k = f k := by
  simp [HHTrial.Sized.mem,hk]

theorem factored_eq (p : ℕ) (r : Series) (u : ℕ → D) {k : ℕ} (hk : k < L) :
    factored L p r u k = D.factored p r u k := by
  simp only [factored,memo_eq L _ hk,D.factored,HHTrial.Sized.mul_eq L _ _ _ hk,
    HHTrial.Sized.rate_eq L _ _ _ hk,Prod.mk.injEq]
  refine ⟨⟨trivial,?_⟩,?_,congrArg₂ B.add ?_ ?_⟩
  all_goals
    apply prod_eq
    · intro i hi
      simp only [HHTrial.Sized.rate_eq L _ _ _ (hi.trans_lt hk),HHTrial.Sized.prodF_eq L _ _ _ (hi.trans_lt hk)]
      all_goals
        apply prod_eq
        · exact fun j hj => HHTrial.Sized.rate_eq L _ _ _ ((hj.trans hi).trans_lt hk)
        · exact fun j hj => mem_eq L _ ((hj.trans hi).trans_lt hk)
    · exact fun i hi => mem_eq L _ (hi.trans_lt hk)

theorem nextU_eq (p hn den : ℕ) (j : D) (u m n h : ℕ → D) {k : ℕ} (hk : k < L) :
    nextU L p hn den j u m n h k = D.nextU p hn den j u m n h k := by
  have f {a b c d : ℕ → D} (h₁ : ∀ i ≤ k, a i = c i) (h₂ : ∀ i ≤ k, b i = d i) :
      ∀ i ≤ k, prodF L p a b i = D.conv p c d i := by
    intro i hi
    rw [prodF,memo_eq L _ (hi.trans_lt hk),mul_eq L _ _ _ (hi.trans_lt hk)]
    exact conv_eq (fun j hj => h₁ j (hj.trans hi)) (fun j hj => h₂ j (hj.trans hi))
  have m2 := f (a:=m) (c:=m) (b:=m) (d:=m) (by intros; rfl) (by intros; rfl)
  have n2 := f (a:=n) (c:=n) (b:=n) (d:=n) (by intros; rfl) (by intros; rfl)
  have g := f (f m2 (b:=m) (d:=m) (by intros; rfl)) (b:=h) (d:=h) (by intros; rfl)
  simp only [nextU,D.nextU,mul_eq L _ _ _ hk]
  rw [conv_eq (p:=p) (g:=D.shift (-115) p u) (s:=D.shift (-115) p u) g (by intros; rfl),
    conv_eq (p:=p) (g:=D.shift 12 p u) (s:=D.shift 12 p u) (f n2 n2) (by intros; rfl)]

theorem nextGate_eq (p hn den : ℕ) (u v : ℕ → D) (a b : Series) {k : ℕ} (hk : k < L) :
    nextGate L p hn den v (factored L p a u) (factored L p b u) k =
    D.nextGate p hn den v (D.factored p a u) (D.factored p b u) k := by
  rw [nextGate,D.nextGate,factored_eq L _ _ _ hk,mul_eq L _ _ _ hk,
    conv_eq (p:=p) (g:=v) (s:=v)
      (fun i hi => factored_eq L p b u (hi.trans_lt hk)) (by intros; rfl)]

theorem passes_eq (A : Table) (p hn den : ℕ) (j : D) (rs : Rates) {k : ℕ} (hk : k < L) :
    passesF L A p hn den j rs k = A.passes D.factored p hn den j rs k := by
  simp only [passesF,Table.passes,nextU_eq L _ _ _ _ _ _ _ _ hk,nextGate_eq L _ _ _ _ _ _ _ hk]


theorem tracks_of_fast {A : Table} {p hn den N : ℕ} {j : D} {rs : Rates} {J a : ℝ}
    (hd : 0 < den) (hN : N ≤ L) (hj : Covers j p ((J,a),(0,0))) (hr : A.Rates p N rs)
    (checked : ∀ k < N, passesF L A p hn den j rs k = true) :
    A.Tracks p N ((hn:ℝ)/den) J a := by
  apply tracks_of_passes factored_sound hd hj hr
  intro k hk
  rw [← passes_eq _ _ _ _ _ _ _ (hk.trans_le hN)]
  exact checked _ hk

end HHMixed.Sized

namespace HHMixed.Long
open HHQ

abbrev passesF := Sized.passesF 36

theorem tracks_of_fast {A : Table} {p hn den N : ℕ} {j : D} {rs : Rates} {J a : ℝ}
    (hd : 0 < den) (hN : N ≤ 36) (hj : Covers j p ((J,a),(0,0))) (hr : A.Rates p N rs)
    (checked : ∀ k < N, passesF A p hn den j rs k = true) :
    A.Tracks p N ((hn:ℝ)/den) J a := by
  let : Fact (36 ≤ 1024) := ⟨by decide⟩
  exact Sized.tracks_of_fast 36 hd hN hj hr checked

#print axioms tracks_of_fast
end HHMixed.Long
