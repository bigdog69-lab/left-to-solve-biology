import HHEncloseConv4
import HHEncloseLanes
import HHWeights

/-! Carry bounds for packed products of all four mixed columns. -/
namespace HHQ.Pack
open HHAlg

def raw4 (x y : Four Pack) : Four Pack :=
  ((raw x.1.1 y.1.1, (raw x.1.1 y.1.2).plus (raw x.1.2 y.1.1)),
   ((raw x.1.1 y.2.1).plus (raw x.2.1 y.1.1),
    (((raw x.1.1 y.2.2).plus (raw x.1.2 y.2.1)).plus
      (raw x.2.1 y.1.2)).plus (raw x.2.2 y.1.1)))

def sized (x : Pack) (k : ℕ) : Prop :=
  digit x.pos k < 2^477 ∧ digit x.neg k < 2^477 ∧ digit x.rad k < 2^477

private def Safe (x : Pack) (k L : ℕ) : Prop :=
  ∀ i ≤ k, digit x.pos i < L ∧ digit x.neg i < L ∧ digit x.rad i < L

private theorem combine {x y : Pack} {k L M : ℕ} (h : Safe x k L) (g : Safe y k M)
    (hle : L+M ≤ base) :
    Safe (x.plus y) k (L+M) ∧ (x.plus y).atB k = (x.atB k).add (y.atB k) := by
  have a (i : ℕ) (hi : i ≤ k) := Nat.add_lt_add (h i hi).1 (g i hi).1
  have b (i : ℕ) (hi : i ≤ k) := Nat.add_lt_add (h i hi).2.1 (g i hi).2.1
  have c (i : ℕ) (hi : i ≤ k) := Nat.add_lt_add (h i hi).2.2 (g i hi).2.2
  have e {i : ℕ} (hi : i ≤ k) := digit_add
    (fun j hj => (a j (hj.trans hi)).trans_le hle)
  have f {i : ℕ} (hi : i ≤ k) := digit_add
    (fun j hj => (b j (hj.trans hi)).trans_le hle)
  have r {i : ℕ} (hi : i ≤ k) := digit_add
    (fun j hj => (c j (hj.trans hi)).trans_le hle)
  constructor
  · intro i hi
    simp only [plus,e hi,f hi,r hi]
    exact ⟨a i hi,b i hi,c i hi⟩
  · simp only [plus,atB,e (le_refl k),f (le_refl k),r (le_refl k),B.add,
      Nat.cast_add,B.mk.injEq,and_true]
    ring

private theorem fit {x : Pack} {k L : ℕ} (h : Safe x k L) (hle : L ≤ 2^477) :
    sized x k :=
  ⟨(h k le_rfl).1.trans_le hle,(h k le_rfl).2.1.trans_le hle,(h k le_rfl).2.2.trans_le hle⟩

variable {x y : Four Pack} {f g : ℕ → D} {n k : ℕ}

private theorem raw4_spec (hx : Is4 x f n) (hy : Is4 y g n) (hk : k < n) (hlim : k < 1024) :
    read4 (raw4 x y) k = D.accum (fun i => D.raw (f i) (g (k-i))) (k+1) ∧
    sized (raw4 x y).1.1 k ∧ sized (raw4 x y).1.2 k ∧
    sized (raw4 x y).2.1 k ∧ sized (raw4 x y).2.2 k := by
  have s {a b : Pack} {u v : ℕ → B} (h : a.Is u n) (j : b.Is v n) :
      Safe (raw a b) k (2^475) :=
    fun i hi => raw_small h j (hi.trans_lt hk) (hi.trans_lt hlim)
  have m := combine (s hx.1 hy.2.1) (s hx.2.1 hy.1) (by unfold base; decide +kernel)
  have t := combine (s hx.1 hy.2.2.1) (s hx.2.2.1 hy.1) (by unfold base; decide +kernel)
  have a := combine (s hx.1 hy.2.2.2) (s hx.2.1 hy.2.2.1) (by unfold base; decide +kernel)
  have b := combine a.1 (s hx.2.2.1 hy.2.1) (by unfold base; decide +kernel)
  have c := combine b.1 (s hx.2.2.2 hy.1) (by unfold base; decide +kernel)
  refine ⟨?_,fit (s hx.1 hy.1) (by decide +kernel),fit m.1 (by decide +kernel),
    fit t.1 (by decide +kernel),fit c.1 (by decide +kernel)⟩
  simp only [read4,raw4,m.2,t.2,c.2,b.2,a.2,accum_four,D.raw,accum_add,
    raw_eq hx.1 hy.1 hk hlim,raw_eq hx.1 hy.2.1 hk hlim,raw_eq hx.2.1 hy.1 hk hlim,
    raw_eq hx.1 hy.2.2.1 hk hlim,raw_eq hx.2.2.1 hy.1 hk hlim,
    raw_eq hx.1 hy.2.2.2 hk hlim,raw_eq hx.2.1 hy.2.2.1 hk hlim,
    raw_eq hx.2.2.1 hy.2.1 hk hlim,raw_eq hx.2.2.2 hy.1 hk hlim]

theorem raw4_eq (hx : Is4 x f n) (hy : Is4 y g n) (hk : k < n) (hlim : k < 1024) :
    read4 (raw4 x y) k = D.accum (fun i => D.raw (f i) (g (k-i))) (k+1) :=
  (raw4_spec hx hy hk hlim).1

theorem raw4_small (hx : Is4 x f n) (hy : Is4 y g n) (hk : k < n) (hlim : k < 1024) :
    sized (raw4 x y).1.1 k ∧ sized (raw4 x y).1.2 k ∧
    sized (raw4 x y).2.1 k ∧ sized (raw4 x y).2.2 k :=
  (raw4_spec hx hy hk hlim).2

#print axioms raw4_eq
end HHQ.Pack
