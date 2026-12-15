import HHFactor
import HHDyadicPower
import HHDyadicTrial

/-! Arithmetic for the factored gate-rate substitution. -/
namespace HHQ.D
open HHTrial

def dr (r : Series) (i : ℕ) := times (r (i+1)) (i+1)

def factored (p : ℕ) (r : Series) (u : ℕ → D) (k : ℕ) : D :=
  let d := delta u
  let z := fun j => (u j).1.1
  let e := fun j => (d j).1.2
  let n := fun j => (d j).2.1
  let w := fun j => (d j).2.2
  let f := rate p r z
  let g := rate p (dr r) z
  let h := rate p (dr (dr r)) z
  ((f k, prod p g e k), (prod p g n k, (prod p g w k).add (prod p (prod p h n) e k)))

end HHQ.D
