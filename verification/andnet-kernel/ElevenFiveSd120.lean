import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed21600 (r : Model) : Yes (asgn r) (seeds 21600) :=
  moveClause r 21600 (sparseMask 0x2f2b2f2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6324 r) rfl
  let h1 := neg h (eq6323 r) rfl
  h0.1 h1

theorem seed21601 (r : Model) : Yes (asgn r) (seeds 21601) :=
  moveClause r 21601 (sparseMask 0x2f292f2c2f2e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6324 r) rfl
  let h1 := pos h (eq6323 r) rfl
  let h2 := neg h (eq6322 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21603 (r : Model) : Yes (asgn r) (seeds 21603) :=
  moveClause r 21603 (sparseMask 0xaf2f2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6325 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed21604 (r : Model) : Yes (asgn r) (seeds 21604) :=
  moveClause r 21604 (sparseMask 0x762f2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6325 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2

theorem seed21605 (r : Model) : Yes (asgn r) (seeds 21605) :=
  moveClause r 21605 (sparseMask 0x2f2d2f302f32) (by decide +kernel) fun h =>
  let h0 := pos h (eq6326 r) rfl
  let h1 := pos h (eq6325 r) rfl
  let h2 := neg h (eq6324 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21607 (r : Model) : Yes (asgn r) (seeds 21607) :=
  moveClause r 21607 (sparseMask 0xb32f33) (by decide +kernel) fun h =>
  let h0 := neg h (eq6327 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed21608 (r : Model) : Yes (asgn r) (seeds 21608) :=
  moveClause r 21608 (sparseMask 0x7a2f33) (by decide +kernel) fun h =>
  let h0 := neg h (eq6327 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2

theorem seed21609 (r : Model) : Yes (asgn r) (seeds 21609) :=
  moveClause r 21609 (sparseMask 0x2f312f342f36) (by decide +kernel) fun h =>
  let h0 := pos h (eq6328 r) rfl
  let h1 := pos h (eq6327 r) rfl
  let h2 := neg h (eq6326 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21611 (r : Model) : Yes (asgn r) (seeds 21611) :=
  moveClause r 21611 (sparseMask 0xb72f37) (by decide +kernel) fun h =>
  let h0 := neg h (eq6329 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed21612 (r : Model) : Yes (asgn r) (seeds 21612) :=
  moveClause r 21612 (sparseMask 0x7e2f37) (by decide +kernel) fun h =>
  let h0 := neg h (eq6329 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2

theorem seed21613 (r : Model) : Yes (asgn r) (seeds 21613) :=
  moveClause r 21613 (sparseMask 0x2f352f382f3a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6330 r) rfl
  let h1 := pos h (eq6329 r) rfl
  let h2 := neg h (eq6328 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21615 (r : Model) : Yes (asgn r) (seeds 21615) :=
  moveClause r 21615 (sparseMask 0xbb2f3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6331 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed21616 (r : Model) : Yes (asgn r) (seeds 21616) :=
  moveClause r 21616 (sparseMask 0x822f3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6331 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2

theorem seed21617 (r : Model) : Yes (asgn r) (seeds 21617) :=
  moveClause r 21617 (sparseMask 0x2f392f3c2f3e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6332 r) rfl
  let h1 := pos h (eq6331 r) rfl
  let h2 := neg h (eq6330 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21620 (r : Model) : Yes (asgn r) (seeds 21620) :=
  moveClause r 21620 (sparseMask 0xe12f3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6335 r) rfl
  let h1 := neg h (eq114 r) rfl
  h0.1 h1

theorem seed21621 (r : Model) : Yes (asgn r) (seeds 21621) :=
  moveClause r 21621 (sparseMask 0xa82f3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6335 r) rfl
  let h1 := pos h (eq85 r) rfl
  h1 h0.2

theorem seed21622 (r : Model) : Yes (asgn r) (seeds 21622) :=
  moveClause r 21622 (sparseMask 0xa700e22f40) (by decide +kernel) fun h =>
  let h0 := pos h (eq6335 r) rfl
  let h1 := pos h (eq114 r) rfl
  let h2 := neg h (eq85 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21624 (r : Model) : Yes (asgn r) (seeds 21624) :=
  moveClause r 21624 (sparseMask 0x2492f41) (by decide +kernel) fun h =>
  let h0 := neg h (eq6336 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed21625 (r : Model) : Yes (asgn r) (seeds 21625) :=
  moveClause r 21625 (sparseMask 0x2282f41) (by decide +kernel) fun h =>
  let h0 := neg h (eq6336 r) rfl
  let h1 := pos h (eq277 r) rfl
  h1 h0.2

theorem seed21626 (r : Model) : Yes (asgn r) (seeds 21626) :=
  moveClause r 21626 (sparseMask 0x227024a2f42) (by decide +kernel) fun h =>
  let h0 := pos h (eq6336 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := neg h (eq277 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21627 (r : Model) : Yes (asgn r) (seeds 21627) :=
  moveClause r 21627 (sparseMask 0x2f412f43) (by decide +kernel) fun h =>
  let h0 := neg h (eq6337 r) rfl
  let h1 := neg h (eq6336 r) rfl
  h0.1 h1

theorem seed21628 (r : Model) : Yes (asgn r) (seeds 21628) :=
  moveClause r 21628 (sparseMask 0x2f3f2f43) (by decide +kernel) fun h =>
  let h0 := neg h (eq6337 r) rfl
  let h1 := neg h (eq6335 r) rfl
  h0.2 h1

theorem seed21629 (r : Model) : Yes (asgn r) (seeds 21629) :=
  moveClause r 21629 (sparseMask 0x2f402f422f44) (by decide +kernel) fun h =>
  let h0 := pos h (eq6337 r) rfl
  let h1 := pos h (eq6336 r) rfl
  let h2 := pos h (eq6335 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21631 (r : Model) : Yes (asgn r) (seeds 21631) :=
  moveClause r 21631 (sparseMask 0x3572f45) (by decide +kernel) fun h =>
  let h0 := neg h (eq6338 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed21632 (r : Model) : Yes (asgn r) (seeds 21632) :=
  moveClause r 21632 (sparseMask 0x3362f45) (by decide +kernel) fun h =>
  let h0 := neg h (eq6338 r) rfl
  let h1 := pos h (eq412 r) rfl
  h1 h0.2

theorem seed21633 (r : Model) : Yes (asgn r) (seeds 21633) :=
  moveClause r 21633 (sparseMask 0x33503582f46) (by decide +kernel) fun h =>
  let h0 := pos h (eq6338 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := neg h (eq412 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21634 (r : Model) : Yes (asgn r) (seeds 21634) :=
  moveClause r 21634 (sparseMask 0x2f452f47) (by decide +kernel) fun h =>
  let h0 := neg h (eq6339 r) rfl
  let h1 := neg h (eq6338 r) rfl
  h0.1 h1

theorem seed21635 (r : Model) : Yes (asgn r) (seeds 21635) :=
  moveClause r 21635 (sparseMask 0x2f442f47) (by decide +kernel) fun h =>
  let h0 := neg h (eq6339 r) rfl
  let h1 := pos h (eq6337 r) rfl
  h1 h0.2

theorem seed21636 (r : Model) : Yes (asgn r) (seeds 21636) :=
  moveClause r 21636 (sparseMask 0x2f432f462f48) (by decide +kernel) fun h =>
  let h0 := pos h (eq6339 r) rfl
  let h1 := pos h (eq6338 r) rfl
  let h2 := neg h (eq6337 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21638 (r : Model) : Yes (asgn r) (seeds 21638) :=
  moveClause r 21638 (sparseMask 0xc52f49) (by decide +kernel) fun h =>
  let h0 := neg h (eq6340 r) rfl
  let h1 := neg h (eq100 r) rfl
  h0.1 h1

theorem seed21639 (r : Model) : Yes (asgn r) (seeds 21639) :=
  moveClause r 21639 (sparseMask 0x1002f49) (by decide +kernel) fun h =>
  let h0 := neg h (eq6340 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2

theorem seed21640 (r : Model) : Yes (asgn r) (seeds 21640) :=
  moveClause r 21640 (sparseMask 0xc600ff2f4a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6340 r) rfl
  let h1 := pos h (eq100 r) rfl
  let h2 := neg h (eq129 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21641 (r : Model) : Yes (asgn r) (seeds 21641) :=
  moveClause r 21641 (sparseMask 0x2f492f4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6341 r) rfl
  let h1 := neg h (eq6340 r) rfl
  h0.1 h1

theorem seed21642 (r : Model) : Yes (asgn r) (seeds 21642) :=
  moveClause r 21642 (sparseMask 0x2f482f4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6341 r) rfl
  let h1 := pos h (eq6339 r) rfl
  h1 h0.2

theorem seed21643 (r : Model) : Yes (asgn r) (seeds 21643) :=
  moveClause r 21643 (sparseMask 0x2f472f4a2f4c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6341 r) rfl
  let h1 := pos h (eq6340 r) rfl
  let h2 := neg h (eq6339 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21645 (r : Model) : Yes (asgn r) (seeds 21645) :=
  moveClause r 21645 (sparseMask 0xc92f4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6342 r) rfl
  let h1 := neg h (eq102 r) rfl
  h0.1 h1

theorem seed21646 (r : Model) : Yes (asgn r) (seeds 21646) :=
  moveClause r 21646 (sparseMask 0x1042f4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6342 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2

theorem seed21647 (r : Model) : Yes (asgn r) (seeds 21647) :=
  moveClause r 21647 (sparseMask 0xca01032f4e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6342 r) rfl
  let h1 := pos h (eq102 r) rfl
  let h2 := neg h (eq131 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21648 (r : Model) : Yes (asgn r) (seeds 21648) :=
  moveClause r 21648 (sparseMask 0x2f4d2f4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6343 r) rfl
  let h1 := neg h (eq6342 r) rfl
  h0.1 h1

theorem seed21649 (r : Model) : Yes (asgn r) (seeds 21649) :=
  moveClause r 21649 (sparseMask 0x2f4c2f4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6343 r) rfl
  let h1 := pos h (eq6341 r) rfl
  h1 h0.2

theorem seed21650 (r : Model) : Yes (asgn r) (seeds 21650) :=
  moveClause r 21650 (sparseMask 0x2f4b2f4e2f50) (by decide +kernel) fun h =>
  let h0 := pos h (eq6343 r) rfl
  let h1 := pos h (eq6342 r) rfl
  let h2 := neg h (eq6341 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21652 (r : Model) : Yes (asgn r) (seeds 21652) :=
  moveClause r 21652 (sparseMask 0xcd2f51) (by decide +kernel) fun h =>
  let h0 := neg h (eq6344 r) rfl
  let h1 := neg h (eq104 r) rfl
  h0.1 h1

theorem seed21653 (r : Model) : Yes (asgn r) (seeds 21653) :=
  moveClause r 21653 (sparseMask 0x1082f51) (by decide +kernel) fun h =>
  let h0 := neg h (eq6344 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2

theorem seed21654 (r : Model) : Yes (asgn r) (seeds 21654) :=
  moveClause r 21654 (sparseMask 0xce01072f52) (by decide +kernel) fun h =>
  let h0 := pos h (eq6344 r) rfl
  let h1 := pos h (eq104 r) rfl
  let h2 := neg h (eq133 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21655 (r : Model) : Yes (asgn r) (seeds 21655) :=
  moveClause r 21655 (sparseMask 0x2f502f53) (by decide +kernel) fun h =>
  let h0 := neg h (eq6345 r) rfl
  let h1 := pos h (eq6343 r) rfl
  h1 h0.2

theorem seed21656 (r : Model) : Yes (asgn r) (seeds 21656) :=
  moveClause r 21656 (sparseMask 0x2f4f2f522f54) (by decide +kernel) fun h =>
  let h0 := pos h (eq6345 r) rfl
  let h1 := pos h (eq6344 r) rfl
  let h2 := neg h (eq6343 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21658 (r : Model) : Yes (asgn r) (seeds 21658) :=
  moveClause r 21658 (sparseMask 0xd12f55) (by decide +kernel) fun h =>
  let h0 := neg h (eq6346 r) rfl
  let h1 := neg h (eq106 r) rfl
  h0.1 h1

theorem seed21659 (r : Model) : Yes (asgn r) (seeds 21659) :=
  moveClause r 21659 (sparseMask 0x10c2f55) (by decide +kernel) fun h =>
  let h0 := neg h (eq6346 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2

theorem seed21660 (r : Model) : Yes (asgn r) (seeds 21660) :=
  moveClause r 21660 (sparseMask 0x2f542f57) (by decide +kernel) fun h =>
  let h0 := neg h (eq6347 r) rfl
  let h1 := pos h (eq6345 r) rfl
  h1 h0.2

theorem seed21661 (r : Model) : Yes (asgn r) (seeds 21661) :=
  moveClause r 21661 (sparseMask 0x2f532f562f58) (by decide +kernel) fun h =>
  let h0 := pos h (eq6347 r) rfl
  let h1 := pos h (eq6346 r) rfl
  let h2 := neg h (eq6345 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21663 (r : Model) : Yes (asgn r) (seeds 21663) :=
  moveClause r 21663 (sparseMask 0xd52f59) (by decide +kernel) fun h =>
  let h0 := neg h (eq6348 r) rfl
  let h1 := neg h (eq108 r) rfl
  h0.1 h1

theorem seed21664 (r : Model) : Yes (asgn r) (seeds 21664) :=
  moveClause r 21664 (sparseMask 0x1102f59) (by decide +kernel) fun h =>
  let h0 := neg h (eq6348 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2

theorem seed21665 (r : Model) : Yes (asgn r) (seeds 21665) :=
  moveClause r 21665 (sparseMask 0x2f592f5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6349 r) rfl
  let h1 := neg h (eq6348 r) rfl
  h0.1 h1

theorem seed21666 (r : Model) : Yes (asgn r) (seeds 21666) :=
  moveClause r 21666 (sparseMask 0x2f582f5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6349 r) rfl
  let h1 := pos h (eq6347 r) rfl
  h1 h0.2

theorem seed21667 (r : Model) : Yes (asgn r) (seeds 21667) :=
  moveClause r 21667 (sparseMask 0x2f572f5a2f5c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6349 r) rfl
  let h1 := pos h (eq6348 r) rfl
  let h2 := neg h (eq6347 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21669 (r : Model) : Yes (asgn r) (seeds 21669) :=
  moveClause r 21669 (sparseMask 0xd92f5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6350 r) rfl
  let h1 := neg h (eq110 r) rfl
  h0.1 h1

theorem seed21670 (r : Model) : Yes (asgn r) (seeds 21670) :=
  moveClause r 21670 (sparseMask 0x1142f5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6350 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2

theorem seed21671 (r : Model) : Yes (asgn r) (seeds 21671) :=
  moveClause r 21671 (sparseMask 0x2f5c2f5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6351 r) rfl
  let h1 := pos h (eq6349 r) rfl
  h1 h0.2

theorem seed21672 (r : Model) : Yes (asgn r) (seeds 21672) :=
  moveClause r 21672 (sparseMask 0x2f5b2f5e2f60) (by decide +kernel) fun h =>
  let h0 := pos h (eq6351 r) rfl
  let h1 := pos h (eq6350 r) rfl
  let h2 := neg h (eq6349 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21674 (r : Model) : Yes (asgn r) (seeds 21674) :=
  moveClause r 21674 (sparseMask 0xe52f61) (by decide +kernel) fun h =>
  let h0 := neg h (eq6352 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.1 h1

theorem seed21675 (r : Model) : Yes (asgn r) (seeds 21675) :=
  moveClause r 21675 (sparseMask 0xac2f61) (by decide +kernel) fun h =>
  let h0 := neg h (eq6352 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2

theorem seed21676 (r : Model) : Yes (asgn r) (seeds 21676) :=
  moveClause r 21676 (sparseMask 0x2f602f63) (by decide +kernel) fun h =>
  let h0 := neg h (eq6353 r) rfl
  let h1 := pos h (eq6351 r) rfl
  h1 h0.2

theorem seed21677 (r : Model) : Yes (asgn r) (seeds 21677) :=
  moveClause r 21677 (sparseMask 0x2f5f2f622f64) (by decide +kernel) fun h =>
  let h0 := pos h (eq6353 r) rfl
  let h1 := pos h (eq6352 r) rfl
  let h2 := neg h (eq6351 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21679 (r : Model) : Yes (asgn r) (seeds 21679) :=
  moveClause r 21679 (sparseMask 0xe92f65) (by decide +kernel) fun h =>
  let h0 := neg h (eq6354 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed21680 (r : Model) : Yes (asgn r) (seeds 21680) :=
  moveClause r 21680 (sparseMask 0xb02f65) (by decide +kernel) fun h =>
  let h0 := neg h (eq6354 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2

theorem seed21681 (r : Model) : Yes (asgn r) (seeds 21681) :=
  moveClause r 21681 (sparseMask 0x2f642f67) (by decide +kernel) fun h =>
  let h0 := neg h (eq6355 r) rfl
  let h1 := pos h (eq6353 r) rfl
  h1 h0.2

theorem seed21682 (r : Model) : Yes (asgn r) (seeds 21682) :=
  moveClause r 21682 (sparseMask 0x2f632f662f68) (by decide +kernel) fun h =>
  let h0 := pos h (eq6355 r) rfl
  let h1 := pos h (eq6354 r) rfl
  let h2 := neg h (eq6353 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21684 (r : Model) : Yes (asgn r) (seeds 21684) :=
  moveClause r 21684 (sparseMask 0xed2f69) (by decide +kernel) fun h =>
  let h0 := neg h (eq6356 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed21685 (r : Model) : Yes (asgn r) (seeds 21685) :=
  moveClause r 21685 (sparseMask 0xb42f69) (by decide +kernel) fun h =>
  let h0 := neg h (eq6356 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2

theorem seed21686 (r : Model) : Yes (asgn r) (seeds 21686) :=
  moveClause r 21686 (sparseMask 0x2f682f6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6357 r) rfl
  let h1 := pos h (eq6355 r) rfl
  h1 h0.2

theorem seed21687 (r : Model) : Yes (asgn r) (seeds 21687) :=
  moveClause r 21687 (sparseMask 0x2f672f6a2f6c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6357 r) rfl
  let h1 := pos h (eq6356 r) rfl
  let h2 := neg h (eq6355 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21689 (r : Model) : Yes (asgn r) (seeds 21689) :=
  moveClause r 21689 (sparseMask 0xf12f6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6358 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed21690 (r : Model) : Yes (asgn r) (seeds 21690) :=
  moveClause r 21690 (sparseMask 0xb82f6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6358 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2

theorem seed21691 (r : Model) : Yes (asgn r) (seeds 21691) :=
  moveClause r 21691 (sparseMask 0x2f6b2f6e2f70) (by decide +kernel) fun h =>
  let h0 := pos h (eq6359 r) rfl
  let h1 := pos h (eq6358 r) rfl
  let h2 := neg h (eq6357 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21693 (r : Model) : Yes (asgn r) (seeds 21693) :=
  moveClause r 21693 (sparseMask 0xf52f71) (by decide +kernel) fun h =>
  let h0 := neg h (eq6360 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed21694 (r : Model) : Yes (asgn r) (seeds 21694) :=
  moveClause r 21694 (sparseMask 0xbc2f71) (by decide +kernel) fun h =>
  let h0 := neg h (eq6360 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2

theorem seed21695 (r : Model) : Yes (asgn r) (seeds 21695) :=
  moveClause r 21695 (sparseMask 0x2f702f73) (by decide +kernel) fun h =>
  let h0 := neg h (eq6361 r) rfl
  let h1 := pos h (eq6359 r) rfl
  h1 h0.2

theorem seed21696 (r : Model) : Yes (asgn r) (seeds 21696) :=
  moveClause r 21696 (sparseMask 0x2f6f2f722f74) (by decide +kernel) fun h =>
  let h0 := pos h (eq6361 r) rfl
  let h1 := pos h (eq6360 r) rfl
  let h2 := neg h (eq6359 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21699 (r : Model) : Yes (asgn r) (seeds 21699) :=
  moveClause r 21699 (sparseMask 0x72f75) (by decide +kernel) fun h =>
  let h0 := neg h (eq6364 r) rfl
  let h1 := neg h (eq5 r) rfl
  h0.1 h1

theorem seed21700 (r : Model) : Yes (asgn r) (seeds 21700) :=
  moveClause r 21700 (sparseMask 0xe2f75) (by decide +kernel) fun h =>
  let h0 := neg h (eq6364 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2

theorem seed21702 (r : Model) : Yes (asgn r) (seeds 21702) :=
  moveClause r 21702 (sparseMask 0x2d2f77) (by decide +kernel) fun h =>
  let h0 := neg h (eq6365 r) rfl
  let h1 := neg h (eq24 r) rfl
  h0.1 h1

theorem seed21703 (r : Model) : Yes (asgn r) (seeds 21703) :=
  moveClause r 21703 (sparseMask 0x382f77) (by decide +kernel) fun h =>
  let h0 := neg h (eq6365 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2

theorem seed21704 (r : Model) : Yes (asgn r) (seeds 21704) :=
  moveClause r 21704 (sparseMask 0x2e00372f78) (by decide +kernel) fun h =>
  let h0 := pos h (eq6365 r) rfl
  let h1 := pos h (eq24 r) rfl
  let h2 := neg h (eq29 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21705 (r : Model) : Yes (asgn r) (seeds 21705) :=
  moveClause r 21705 (sparseMask 0x2f772f79) (by decide +kernel) fun h =>
  let h0 := neg h (eq6366 r) rfl
  let h1 := neg h (eq6365 r) rfl
  h0.1 h1

theorem seed21706 (r : Model) : Yes (asgn r) (seeds 21706) :=
  moveClause r 21706 (sparseMask 0x2f762f782f7a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6366 r) rfl
  let h1 := pos h (eq6365 r) rfl
  let h2 := pos h (eq6364 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21708 (r : Model) : Yes (asgn r) (seeds 21708) :=
  moveClause r 21708 (sparseMask 0x8b2f7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6367 r) rfl
  let h1 := neg h (eq71 r) rfl
  h0.1 h1

theorem seed21709 (r : Model) : Yes (asgn r) (seeds 21709) :=
  moveClause r 21709 (sparseMask 0x902f7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6367 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2

theorem seed21710 (r : Model) : Yes (asgn r) (seeds 21710) :=
  moveClause r 21710 (sparseMask 0x8c008f2f7c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6367 r) rfl
  let h1 := pos h (eq71 r) rfl
  let h2 := neg h (eq73 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21711 (r : Model) : Yes (asgn r) (seeds 21711) :=
  moveClause r 21711 (sparseMask 0x2f7b2f7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6368 r) rfl
  let h1 := neg h (eq6367 r) rfl
  h0.1 h1

theorem seed21712 (r : Model) : Yes (asgn r) (seeds 21712) :=
  moveClause r 21712 (sparseMask 0x2f7a2f7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6368 r) rfl
  let h1 := pos h (eq6366 r) rfl
  h1 h0.2

theorem seed21713 (r : Model) : Yes (asgn r) (seeds 21713) :=
  moveClause r 21713 (sparseMask 0x2f792f7c2f7e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6368 r) rfl
  let h1 := pos h (eq6367 r) rfl
  let h2 := neg h (eq6366 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21715 (r : Model) : Yes (asgn r) (seeds 21715) :=
  moveClause r 21715 (sparseMask 0xc52f7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6369 r) rfl
  let h1 := neg h (eq100 r) rfl
  h0.1 h1

theorem seed21716 (r : Model) : Yes (asgn r) (seeds 21716) :=
  moveClause r 21716 (sparseMask 0xca2f7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6369 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2

theorem seed21717 (r : Model) : Yes (asgn r) (seeds 21717) :=
  moveClause r 21717 (sparseMask 0xc600c92f80) (by decide +kernel) fun h =>
  let h0 := pos h (eq6369 r) rfl
  let h1 := pos h (eq100 r) rfl
  let h2 := neg h (eq102 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21718 (r : Model) : Yes (asgn r) (seeds 21718) :=
  moveClause r 21718 (sparseMask 0x2f7f2f81) (by decide +kernel) fun h =>
  let h0 := neg h (eq6370 r) rfl
  let h1 := neg h (eq6369 r) rfl
  h0.1 h1

theorem seed21719 (r : Model) : Yes (asgn r) (seeds 21719) :=
  moveClause r 21719 (sparseMask 0x2f7e2f81) (by decide +kernel) fun h =>
  let h0 := neg h (eq6370 r) rfl
  let h1 := pos h (eq6368 r) rfl
  h1 h0.2

theorem seed21720 (r : Model) : Yes (asgn r) (seeds 21720) :=
  moveClause r 21720 (sparseMask 0x2f7d2f802f82) (by decide +kernel) fun h =>
  let h0 := pos h (eq6370 r) rfl
  let h1 := pos h (eq6369 r) rfl
  let h2 := neg h (eq6368 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21722 (r : Model) : Yes (asgn r) (seeds 21722) :=
  moveClause r 21722 (sparseMask 0xff2f83) (by decide +kernel) fun h =>
  let h0 := neg h (eq6371 r) rfl
  let h1 := neg h (eq129 r) rfl
  h0.1 h1

theorem seed21723 (r : Model) : Yes (asgn r) (seeds 21723) :=
  moveClause r 21723 (sparseMask 0x1042f83) (by decide +kernel) fun h =>
  let h0 := neg h (eq6371 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2

theorem seed21724 (r : Model) : Yes (asgn r) (seeds 21724) :=
  moveClause r 21724 (sparseMask 0x10001032f84) (by decide +kernel) fun h =>
  let h0 := pos h (eq6371 r) rfl
  let h1 := pos h (eq129 r) rfl
  let h2 := neg h (eq131 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21725 (r : Model) : Yes (asgn r) (seeds 21725) :=
  moveClause r 21725 (sparseMask 0x2f832f85) (by decide +kernel) fun h =>
  let h0 := neg h (eq6372 r) rfl
  let h1 := neg h (eq6371 r) rfl
  h0.1 h1

theorem seed21726 (r : Model) : Yes (asgn r) (seeds 21726) :=
  moveClause r 21726 (sparseMask 0x2f822f85) (by decide +kernel) fun h =>
  let h0 := neg h (eq6372 r) rfl
  let h1 := pos h (eq6370 r) rfl
  h1 h0.2

theorem seed21727 (r : Model) : Yes (asgn r) (seeds 21727) :=
  moveClause r 21727 (sparseMask 0x2f812f842f86) (by decide +kernel) fun h =>
  let h0 := pos h (eq6372 r) rfl
  let h1 := pos h (eq6371 r) rfl
  let h2 := neg h (eq6370 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21729 (r : Model) : Yes (asgn r) (seeds 21729) :=
  moveClause r 21729 (sparseMask 0x392f87) (by decide +kernel) fun h =>
  let h0 := neg h (eq6373 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed21730 (r : Model) : Yes (asgn r) (seeds 21730) :=
  moveClause r 21730 (sparseMask 0x302f87) (by decide +kernel) fun h =>
  let h0 := neg h (eq6373 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2

theorem seed21731 (r : Model) : Yes (asgn r) (seeds 21731) :=
  moveClause r 21731 (sparseMask 0x2f003a2f88) (by decide +kernel) fun h =>
  let h0 := pos h (eq6373 r) rfl
  let h1 := pos h (eq30 r) rfl
  let h2 := neg h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21732 (r : Model) : Yes (asgn r) (seeds 21732) :=
  moveClause r 21732 (sparseMask 0x2f872f89) (by decide +kernel) fun h =>
  let h0 := neg h (eq6374 r) rfl
  let h1 := neg h (eq6373 r) rfl
  h0.1 h1

theorem seed21733 (r : Model) : Yes (asgn r) (seeds 21733) :=
  moveClause r 21733 (sparseMask 0x2f862f89) (by decide +kernel) fun h =>
  let h0 := neg h (eq6374 r) rfl
  let h1 := pos h (eq6372 r) rfl
  h1 h0.2

theorem seed21734 (r : Model) : Yes (asgn r) (seeds 21734) :=
  moveClause r 21734 (sparseMask 0x2f852f882f8a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6374 r) rfl
  let h1 := pos h (eq6373 r) rfl
  let h2 := neg h (eq6372 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21736 (r : Model) : Yes (asgn r) (seeds 21736) :=
  moveClause r 21736 (sparseMask 0xf2f8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6375 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed21737 (r : Model) : Yes (asgn r) (seeds 21737) :=
  moveClause r 21737 (sparseMask 0xa2f8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6375 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2

theorem seed21738 (r : Model) : Yes (asgn r) (seeds 21738) :=
  moveClause r 21738 (sparseMask 0x900102f8c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6375 r) rfl
  let h1 := pos h (eq9 r) rfl
  let h2 := neg h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21739 (r : Model) : Yes (asgn r) (seeds 21739) :=
  moveClause r 21739 (sparseMask 0x2f8b2f8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6376 r) rfl
  let h1 := neg h (eq6375 r) rfl
  h0.1 h1

theorem seed21740 (r : Model) : Yes (asgn r) (seeds 21740) :=
  moveClause r 21740 (sparseMask 0x2f8a2f8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6376 r) rfl
  let h1 := pos h (eq6374 r) rfl
  h1 h0.2

theorem seed21741 (r : Model) : Yes (asgn r) (seeds 21741) :=
  moveClause r 21741 (sparseMask 0x2f892f8c2f8e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6376 r) rfl
  let h1 := pos h (eq6375 r) rfl
  let h2 := neg h (eq6374 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21743 (r : Model) : Yes (asgn r) (seeds 21743) :=
  moveClause r 21743 (sparseMask 0x752f8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6377 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed21744 (r : Model) : Yes (asgn r) (seeds 21744) :=
  moveClause r 21744 (sparseMask 0x722f8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6377 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2

theorem seed21745 (r : Model) : Yes (asgn r) (seeds 21745) :=
  moveClause r 21745 (sparseMask 0x7100762f90) (by decide +kernel) fun h =>
  let h0 := pos h (eq6377 r) rfl
  let h1 := pos h (eq60 r) rfl
  let h2 := neg h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21746 (r : Model) : Yes (asgn r) (seeds 21746) :=
  moveClause r 21746 (sparseMask 0x2f8f2f91) (by decide +kernel) fun h =>
  let h0 := neg h (eq6378 r) rfl
  let h1 := neg h (eq6377 r) rfl
  h0.1 h1

theorem seed21747 (r : Model) : Yes (asgn r) (seeds 21747) :=
  moveClause r 21747 (sparseMask 0x2f8e2f91) (by decide +kernel) fun h =>
  let h0 := neg h (eq6378 r) rfl
  let h1 := pos h (eq6376 r) rfl
  h1 h0.2

theorem seed21748 (r : Model) : Yes (asgn r) (seeds 21748) :=
  moveClause r 21748 (sparseMask 0x2f8d2f902f92) (by decide +kernel) fun h =>
  let h0 := pos h (eq6378 r) rfl
  let h1 := pos h (eq6377 r) rfl
  let h2 := neg h (eq6376 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21750 (r : Model) : Yes (asgn r) (seeds 21750) :=
  moveClause r 21750 (sparseMask 0xaf2f93) (by decide +kernel) fun h =>
  let h0 := neg h (eq6379 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed21751 (r : Model) : Yes (asgn r) (seeds 21751) :=
  moveClause r 21751 (sparseMask 0xac2f93) (by decide +kernel) fun h =>
  let h0 := neg h (eq6379 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2

theorem seed21752 (r : Model) : Yes (asgn r) (seeds 21752) :=
  moveClause r 21752 (sparseMask 0xab00b02f94) (by decide +kernel) fun h =>
  let h0 := pos h (eq6379 r) rfl
  let h1 := pos h (eq89 r) rfl
  let h2 := neg h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21753 (r : Model) : Yes (asgn r) (seeds 21753) :=
  moveClause r 21753 (sparseMask 0x2f932f95) (by decide +kernel) fun h =>
  let h0 := neg h (eq6380 r) rfl
  let h1 := neg h (eq6379 r) rfl
  h0.1 h1

theorem seed21754 (r : Model) : Yes (asgn r) (seeds 21754) :=
  moveClause r 21754 (sparseMask 0x2f922f95) (by decide +kernel) fun h =>
  let h0 := neg h (eq6380 r) rfl
  let h1 := pos h (eq6378 r) rfl
  h1 h0.2

theorem seed21755 (r : Model) : Yes (asgn r) (seeds 21755) :=
  moveClause r 21755 (sparseMask 0x2f912f942f96) (by decide +kernel) fun h =>
  let h0 := pos h (eq6380 r) rfl
  let h1 := pos h (eq6379 r) rfl
  let h2 := neg h (eq6378 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21757 (r : Model) : Yes (asgn r) (seeds 21757) :=
  moveClause r 21757 (sparseMask 0xe92f97) (by decide +kernel) fun h =>
  let h0 := neg h (eq6381 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed21758 (r : Model) : Yes (asgn r) (seeds 21758) :=
  moveClause r 21758 (sparseMask 0xe62f97) (by decide +kernel) fun h =>
  let h0 := neg h (eq6381 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2

theorem seed21759 (r : Model) : Yes (asgn r) (seeds 21759) :=
  moveClause r 21759 (sparseMask 0x2f962f99) (by decide +kernel) fun h =>
  let h0 := neg h (eq6382 r) rfl
  let h1 := pos h (eq6380 r) rfl
  h1 h0.2

theorem seed21760 (r : Model) : Yes (asgn r) (seeds 21760) :=
  moveClause r 21760 (sparseMask 0x2f952f982f9a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6382 r) rfl
  let h1 := pos h (eq6381 r) rfl
  let h2 := neg h (eq6380 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21762 (r : Model) : Yes (asgn r) (seeds 21762) :=
  moveClause r 21762 (sparseMask 0x14b2f9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6383 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed21763 (r : Model) : Yes (asgn r) (seeds 21763) :=
  moveClause r 21763 (sparseMask 0x1202f9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6383 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2

theorem seed21764 (r : Model) : Yes (asgn r) (seeds 21764) :=
  moveClause r 21764 (sparseMask 0x11f014c2f9c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6383 r) rfl
  let h1 := pos h (eq167 r) rfl
  let h2 := neg h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21765 (r : Model) : Yes (asgn r) (seeds 21765) :=
  moveClause r 21765 (sparseMask 0x2f9a2f9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6384 r) rfl
  let h1 := pos h (eq6382 r) rfl
  h1 h0.2

theorem seed21766 (r : Model) : Yes (asgn r) (seeds 21766) :=
  moveClause r 21766 (sparseMask 0x2f992f9c2f9e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6384 r) rfl
  let h1 := pos h (eq6383 r) rfl
  let h2 := neg h (eq6382 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21768 (r : Model) : Yes (asgn r) (seeds 21768) :=
  moveClause r 21768 (sparseMask 0x14f2f9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6385 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed21769 (r : Model) : Yes (asgn r) (seeds 21769) :=
  moveClause r 21769 (sparseMask 0x1242f9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6385 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2

theorem seed21770 (r : Model) : Yes (asgn r) (seeds 21770) :=
  moveClause r 21770 (sparseMask 0x2f9e2fa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6386 r) rfl
  let h1 := pos h (eq6384 r) rfl
  h1 h0.2

theorem seed21771 (r : Model) : Yes (asgn r) (seeds 21771) :=
  moveClause r 21771 (sparseMask 0x2f9d2fa02fa2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6386 r) rfl
  let h1 := pos h (eq6385 r) rfl
  let h2 := neg h (eq6384 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21773 (r : Model) : Yes (asgn r) (seeds 21773) :=
  moveClause r 21773 (sparseMask 0x1532fa3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6387 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed21774 (r : Model) : Yes (asgn r) (seeds 21774) :=
  moveClause r 21774 (sparseMask 0x1282fa3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6387 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2

theorem seed21775 (r : Model) : Yes (asgn r) (seeds 21775) :=
  moveClause r 21775 (sparseMask 0x2fa12fa42fa6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6388 r) rfl
  let h1 := pos h (eq6387 r) rfl
  let h2 := neg h (eq6386 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21778 (r : Model) : Yes (asgn r) (seeds 21778) :=
  moveClause r 21778 (sparseMask 0xd2fa7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6391 r) rfl
  let h1 := neg h (eq8 r) rfl
  h0.1 h1

theorem seed21779 (r : Model) : Yes (asgn r) (seeds 21779) :=
  moveClause r 21779 (sparseMask 0x142fa7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6391 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2

end ElevenFiveSAT
