import HHEncloseConv

/-! Packed convolution of the four mixed variational columns.
Each output column is rounded just once, after summing all products.
-/
namespace HHQ.Pack
open HHAlg

theorem accum_add (f g : ℕ → B) (n : ℕ) :
    B.accum (fun i => (f i).add (g i)) n = (B.accum f n).add (B.accum g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [B.accum,ih]
    simp only [B.accum,B.add,B.mk.injEq]
    constructor <;> ring

theorem accum_four (f : ℕ → D) (n : ℕ) :
    D.accum f n = ((B.accum (fun i => (f i).1.1) n,B.accum (fun i => (f i).1.2) n),
      (B.accum (fun i => (f i).2.1) n,B.accum (fun i => (f i).2.2) n)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [D.accum,ih]; rfl

theorem conv4_eq {x y : Four Pack} {f g : ℕ → D} {n k p : ℕ}
    (hx : Is4 x f n) (hy : Is4 y g n) (hk : k < n) (hlim : k < 1024) :
    conv4 p k x y = D.conv p f g k := by
  simp only [conv4,D.conv,accum_four,D.raw,accum_add,
    raw_eq hx.1 hy.1 hk hlim,raw_eq hx.1 hy.2.1 hk hlim,raw_eq hx.2.1 hy.1 hk hlim,
    raw_eq hx.1 hy.2.2.1 hk hlim,raw_eq hx.2.2.1 hy.1 hk hlim,
    raw_eq hx.1 hy.2.2.2 hk hlim,raw_eq hx.2.1 hy.2.2.1 hk hlim,
    raw_eq hx.2.2.1 hy.2.1 hk hlim,raw_eq hx.2.2.2 hy.1 hk hlim]

#print axioms conv4_eq
end HHQ.Pack
