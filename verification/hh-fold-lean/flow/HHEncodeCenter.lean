import HHBatchPacked

/-! For the center orbit, only a single variational column is needed.
The unused derivative columns vanish under composition and convolution. -/
namespace HHQ.Pack
open HHTrial

def Vec.blank : Vec := ⟨⟨0,0,0⟩,true⟩

theorem Vec.blank_is (n : ℕ) : Vec.blank.Is (fun _ => B.zero) n := by
  intro _ i _
  simp [Vec.blank,digit,B.zero]

private theorem empty_prod {f g : Series} (p : ℕ)
    (h' : (∀ i, f i = B.zero) ∨ (∀ i, g i = B.zero)) (k : ℕ) :
    prod p f g k = B.zero := by
  have e (j : ℕ) : (f j).raw (g (k-j)) = B.zero := by
    rcases h' with h|h <;> simp [h,B.raw,B.zero,B.mag]
  have d (i : ℕ) : B.accum (fun j => (f j).raw (g (k-j))) i = B.zero := by
    induction i with
    | zero => rfl
    | succ i ih => rw [B.accum,ih,e]; rfl
  rw [prod,B.conv,B.dot,d]
  simp [B.rnd,B.reduce,B.zero]

def Vec4.center (n p : ℕ) (r : Series) (u : ℕ → D) : Vec4 :=
  let z := fun j => (u j).1.1
  let e := Vec.input n fun j => (D.delta u j).1.2
  let f := Vec.rate n p r z
  let g := Vec.rate n p (D.dr r) z
  Vec4.join f (Vec.mul n p g e) Vec.blank Vec.blank

theorem Vec4.center_is {n p : ℕ} (hp : p ≤ 192) (hn : n < 1024)
    (r : Series) (u : ℕ → D) (empty : ∀ j, (u j).2 = (B.zero,B.zero)) :
    (Vec4.center n p r u).Is (D.factored p r u) n := by
  let z := fun j => (u j).1.1
  let e := fun j => (D.delta u j).1.2
  let b := fun j => (D.delta u j).2.1
  let w := fun j => (D.delta u j).2.2
  have hb (j : ℕ) : b j = B.zero := by
    simp [b,D.delta,D.scale,empty]; split <;> rfl
  have hw (j : ℕ) : w j = B.zero := by
    simp [w,D.delta,D.scale,empty]; split <;> rfl
  have h : D.factored p r u =
      fun k => ((rate p r z k,prod p (rate p (D.dr r) z) e k),(B.zero,B.zero)) := by
    funext k
    change ((_,_), (prod p _ b k,(prod p _ w k).add (prod p (prod p _ b) e k))) = _
    rw [empty_prod p (.inr hb),empty_prod p (.inr hw),
        empty_prod p (g:=e) (.inl (empty_prod p (.inr hb)))]
    rfl
  rw [h]
  exact Vec4.join_is (Vec.rate_is hp hn r z)
    (Vec.mul_is hp hn.le (Vec.rate_is hp hn (D.dr r) z) (Vec.input_is n e))
    (Vec.blank_is n) (Vec.blank_is n)

#print axioms Vec4.center_is
end HHQ.Pack
