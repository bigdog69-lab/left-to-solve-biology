import HHEncodeRadius
import HHEncloseSize
import HHEncloseTrim

/-!
# Packed dyadic rounding

The sign bit of each biased difference selects its nonnegative part.
Reversing the two inputs and using a complementary bias extracts the
negative part of Euclidean division. Whole packets share the same shifts
and masks. The proof below works coefficient by coefficient.
-/
namespace HHQ.Pack

def clip (n p a x y : ℕ) : ℕ :=
  let z := subN n (x + rep n (2^478+a)) y
  let select := right n z 478 * (2^478-1)
  right n (z &&& select) p

def round (n p : ℕ) (x : Pack) : Pack :=
  let half := 2^p/2
  ⟨clip n p half x.pos x.neg,clip n p (2^p-1-half) x.neg x.pos,radii n p x⟩

end HHQ.Pack
