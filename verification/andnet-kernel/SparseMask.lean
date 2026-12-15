import Lean.Elab.Term

/-! A numeral abbreviation for long masks with few bits set.
Each nonzero 16-bit digit stores the index of a set bit plus one.
This elaborator emits only an ordinary Nat literal. The checker
verifies all its uses independently of how it was encoded. -/
open Lean Elab Term
elab "sparseMask " n:num : term => do
  let mut packed := n.getNat
  let mut mask := 0
  while packed != 0 do
    let a := packed &&& 65535
    if a = 0 then throwError "unexpected zero digit"
    mask := mask ||| (1 <<< (a - 1))
    packed := packed >>> 16
  return mkRawNatLit mask
