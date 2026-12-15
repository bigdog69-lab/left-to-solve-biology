import SixCases

namespace Eleven
open AndNetSaturation

variable {n m : Nat} {A G D : Rel n}

/-- The rows need opposite values of a shared side variable. -/
def Clash (A G D : Rel n) (x y z w : Fin n) : Prop :=
  ∃ t, t ≠ z ∧ t ≠ w ∧ A t x ∧ B G D t y

/-- If an edge from h to i is positive and the next three are negative,
two of the four rows must clash away from their cycle inputs. -/
theorem fourTest (s : Screen n m A G D) (i j k h : Fin n)
    (ai : A h i) (bj : B G D i j) (bk : B G D j k) (bh : B G D k h)
    (ij : ¬ Clash A G D i j h i) (ik : ¬ Clash A G D i k h j)
    (ih : ¬ Clash A G D i h h k) (ji : ¬ Clash A G D j i i h)
    (jk : ¬ Clash A G D j k i j) (jh : ¬ Clash A G D j h i k)
    (ki : ¬ Clash A G D k i j h) (kj : ¬ Clash A G D k j j i)
    (kh : ¬ Clash A G D k h j k) (hi : ¬ Clash A G D h i k h)
    (hj : ¬ Clash A G D h j k i) (hk : ¬ Clash A G D h k k j) : False := by
  classical
  let mark (t : Fin n) := (A t i ∧ t ≠ h) ∨ (A t j ∧ t ≠ i) ∨ (A t k ∧ t ≠ j) ∨ (A t h ∧ t ≠ k)
  let v (t : Fin n) := decide (mark t)
  have self (x z : Fin n) : ¬ Clash A G D x x z z := by
    rintro ⟨t,_,_,a,b⟩
    exact s.gap t x a b.1
  have onCycle {x z : Fin n} {b : Bool} (lit : rows A (B G D) z x b)
      (yes : ∀ t, A t x → t ≠ z → mark t)
      (one : ¬ Clash A G D i x h z) (two : ¬ Clash A G D j x i z)
      (three : ¬ Clash A G D k x j z) (four : ¬ Clash A G D h x k z) :
      Active (rows A (B G D)) v z x b := by
    refine ⟨lit,?_⟩
    intro t c q ne
    cases c with
    | true => exact decide_eq_true (yes t q ne)
    | false =>
      apply decide_eq_false
      rintro (⟨a,u⟩|⟨a,u⟩|⟨a,u⟩|⟨a,u⟩)
      · exact one ⟨t,u,ne,a,q⟩
      · exact two ⟨t,u,ne,a,q⟩
      · exact three ⟨t,u,ne,a,q⟩
      · exact four ⟨t,u,ne,a,q⟩
  have i' := onCycle (x:=i) (z:=h) (b:=true) ai
    (fun _ a b => .inl ⟨a,b⟩) (self i h) ji ki hi
  have j' := onCycle (x:=j) (z:=i) (b:=false) bj
    (fun _ a b => .inr (.inl ⟨a,b⟩)) ij (self j i) kj hj
  have k' := onCycle (x:=k) (z:=j) (b:=false) bk
    (fun _ a b => .inr (.inr (.inl ⟨a,b⟩))) ik jk (self k j) hk
  have h' := onCycle (x:=h) (z:=k) (b:=false) bh
    (fun _ a b => .inr (.inr (.inr ⟨a,b⟩))) ih jh kh (self h k)
  exact s.cycles v h (((i'.single.snoc j').snoc k').snoc h')

end Eleven
#print axioms Eleven.fourTest
