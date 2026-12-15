import HHDyadic

/-! Dense storage for a finite table of dyadic balls. Each center is
biased by half the field radix. All decoded values are checked later. -/
namespace HHRate
open HHQ

def unpackSeries (p code k : ℕ) : B :=
  let bits := p+64
  let x := code >>> (k * (2 * bits))
  ⟨↑(x % 2^bits) - 2^(p+63), ↑((x >>> bits) % 2^bits)⟩

end HHRate
