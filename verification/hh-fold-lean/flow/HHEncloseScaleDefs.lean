import HHEncloseTrim
import HHEncodeBits
import HHEncode
import HHEncodeFlag

/-!
# Per-degree multiplication and comparisons on packed nonnegative series

The lower bits of the integer degree select masks, one per bit. All
coordinates can be multiplied by k+1 without extracting the k-th terms.
-/
namespace HHQ.Pack
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

def parityMask (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  encode (fun i => if f i % 2 = 0 then 0 else base-1) 0 n

def varying (n x : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => (x &&& parityMask n f) + varying n x (fun i => f i / 2) m * 2

def mulDegree (n x : ℕ) := varying n x (fun i => i+1) 6

def leN (n x y : ℕ) : Bool :=
  right n (subN n (y + rep n (2^478)) x) 478 == rep n 1


def Light (x : Pack) (n : ℕ) := ∀ i < n, digit x.pos i < 2^300 ∧
  digit x.neg i < 2^300 ∧ digit x.rad i < 2^300

def scaleCheck (n step den : ℕ) (x y : Pack) : Bool :=
  let d := mulDegree n (rep n den)
  let a := x.pos*step + mulDegree n y.neg*den
  let b := x.neg*step + mulDegree n y.pos*den
  let c := x.rad*step + mulDegree n (flag n x.pos x.neg x.rad)*(2*den)
  let r := mulDegree n y.rad*den
  leN n b a && leN n (a+rep n 1) (b+d) && leN n r c && leN n (c+rep n 1) (r+d)

end HHQ.Pack
