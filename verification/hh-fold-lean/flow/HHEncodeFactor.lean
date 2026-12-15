import HHEncodeOps
import HHEncodeAdd
import HHEncloseRate
import HHDyadicSplitDefs

/-! Parallel convolution of the three derivative columns of each gate.
The product of the second derivative series with the transported
variation is rounded before multiplying by the coordinate direction. -/
namespace HHQ.Pack.Vec4
open HHTrial

def join (a b c d : Vec) : Vec4 :=
  ⟨((a.val,b.val),(c.val,d.val)), ((a.ok && b.ok) && (c.ok && d.ok))⟩

theorem join_is {n : ℕ} {a b c d : Vec} {f g h t : Series}
    (ha : a.Is f n) (hb : b.Is g n) (hc : c.Is h n) (hd : d.Is t n) :
    (join a b c d).Is (fun i => ((f i,g i),(h i,t i))) n := by
  intro e
  simp only [join,Bool.and_eq_true] at e
  exact ⟨ha e.1.1,hb e.1.2,hc e.2.1,hd e.2.2⟩

def factored (n p : ℕ) (r : Series) (u : ℕ → D) : Vec4 :=
  let d := D.delta u
  let z := fun j => (u j).1.1
  let e := Vec.input n fun j => (d j).1.2
  let b := Vec.input n fun j => (d j).2.1
  let w := Vec.input n fun j => (d j).2.2
  let f := Vec.rate n p r z
  let g := Vec.rate n p (D.dr r) z
  let h := Vec.rate n p (D.dr (D.dr r)) z
  join f (Vec.mul n p g e) (Vec.mul n p g b)
    (Vec.add n (Vec.mul n p g w) (Vec.mul n p (Vec.mul n p h b) e))

theorem factored_is {n p : ℕ} (hp : p ≤ 192) (hn : n < 1024)
    (r : Series) (u : ℕ → D) :
    (factored n p r u).Is (D.factored p r u) n := by
  let d := D.delta u
  let z := fun j => (u j).1.1
  have e := Vec.input_is n (fun j => (d j).1.2)
  have b := Vec.input_is n (fun j => (d j).2.1)
  have w := Vec.input_is n (fun j => (d j).2.2)
  have f := Vec.rate_is hp hn r z
  have g := Vec.rate_is hp hn (D.dr r) z
  have h := Vec.rate_is hp hn (D.dr (D.dr r)) z
  exact join_is f (Vec.mul_is hp hn.le g e) (Vec.mul_is hp hn.le g b)
    (Vec.add_is (Vec.mul_is hp hn.le g w) (Vec.mul_is hp hn.le (Vec.mul_is hp hn.le h b) e))

#print axioms factored_is
end HHQ.Pack.Vec4
