import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed11520 (r : Model) : Yes (asgn r) (seeds 11520) :=
  moveClause r 11520 (sparseMask 0x941c45) (by decide +kernel) fun h =>
  let h0 := neg h (eq3790 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed11521 (r : Model) : Yes (asgn r) (seeds 11521) :=
  moveClause r 11521 (sparseMask 0x1761c45) (by decide +kernel) fun h =>
  let h0 := neg h (eq3790 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11522 (r : Model) : Yes (asgn r) (seeds 11522) :=
  moveClause r 11522 (sparseMask 0x19a1c47) (by decide +kernel) fun h =>
  let h0 := neg h (eq3791 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11523 (r : Model) : Yes (asgn r) (seeds 11523) :=
  moveClause r 11523 (sparseMask 0x19e1c49) (by decide +kernel) fun h =>
  let h0 := neg h (eq3792 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11525 (r : Model) : Yes (asgn r) (seeds 11525) :=
  moveClause r 11525 (sparseMask 0x4b00b70228) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq93 r) rfl
  let h2 := pos h (eq277 r) rfl
  h2 ((r.q.mono 8 1 3 h0 (swap r 3 8 h1)))

theorem seed11526 (r : Model) : Yes (asgn r) (seeds 11526) :=
  moveClause r 11526 (sparseMask 0x4b022904c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq278 r) rfl
  r.q.route 8 1 3 h0 h1 h2

theorem seed11528 (r : Model) : Yes (asgn r) (seeds 11528) :=
  moveClause r 11528 (sparseMask 0x91c4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3793 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed11529 (r : Model) : Yes (asgn r) (seeds 11529) :=
  moveClause r 11529 (sparseMask 0xc61c4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3793 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed11530 (r : Model) : Yes (asgn r) (seeds 11530) :=
  moveClause r 11530 (sparseMask 0x1241c4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3793 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed11531 (r : Model) : Yes (asgn r) (seeds 11531) :=
  moveClause r 11531 (sparseMask 0xf1c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3794 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed11532 (r : Model) : Yes (asgn r) (seeds 11532) :=
  moveClause r 11532 (sparseMask 0xca1c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3794 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed11533 (r : Model) : Yes (asgn r) (seeds 11533) :=
  moveClause r 11533 (sparseMask 0x1501c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3794 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11534 (r : Model) : Yes (asgn r) (seeds 11534) :=
  moveClause r 11534 (sparseMask 0x151c4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3795 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed11535 (r : Model) : Yes (asgn r) (seeds 11535) :=
  moveClause r 11535 (sparseMask 0xce1c4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3795 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed11536 (r : Model) : Yes (asgn r) (seeds 11536) :=
  moveClause r 11536 (sparseMask 0x1761c4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3795 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11537 (r : Model) : Yes (asgn r) (seeds 11537) :=
  moveClause r 11537 (sparseMask 0xd61c51) (by decide +kernel) fun h =>
  let h0 := neg h (eq3796 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed11538 (r : Model) : Yes (asgn r) (seeds 11538) :=
  moveClause r 11538 (sparseMask 0x19a1c51) (by decide +kernel) fun h =>
  let h0 := neg h (eq3796 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11539 (r : Model) : Yes (asgn r) (seeds 11539) :=
  moveClause r 11539 (sparseMask 0x271c53) (by decide +kernel) fun h =>
  let h0 := neg h (eq3797 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed11540 (r : Model) : Yes (asgn r) (seeds 11540) :=
  moveClause r 11540 (sparseMask 0xda1c53) (by decide +kernel) fun h =>
  let h0 := neg h (eq3797 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed11541 (r : Model) : Yes (asgn r) (seeds 11541) :=
  moveClause r 11541 (sparseMask 0x19e1c53) (by decide +kernel) fun h =>
  let h0 := neg h (eq3797 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11543 (r : Model) : Yes (asgn r) (seeds 11543) :=
  moveClause r 11543 (sparseMask 0x4b00f1024a) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq122 r) rfl
  let h2 := pos h (eq294 r) rfl
  h2 ((r.q.mono 8 1 4 h0 (swap r 4 8 h1)))

theorem seed11544 (r : Model) : Yes (asgn r) (seeds 11544) :=
  moveClause r 11544 (sparseMask 0x4b024b05c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq742 r) rfl
  let h2 := neg h (eq295 r) rfl
  r.q.route 8 1 4 h0 h1 h2

theorem seed11546 (r : Model) : Yes (asgn r) (seeds 11546) :=
  moveClause r 11546 (sparseMask 0x91c55) (by decide +kernel) fun h =>
  let h0 := neg h (eq3798 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed11547 (r : Model) : Yes (asgn r) (seeds 11547) :=
  moveClause r 11547 (sparseMask 0x1001c55) (by decide +kernel) fun h =>
  let h0 := neg h (eq3798 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed11548 (r : Model) : Yes (asgn r) (seeds 11548) :=
  moveClause r 11548 (sparseMask 0x1241c55) (by decide +kernel) fun h =>
  let h0 := neg h (eq3798 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed11549 (r : Model) : Yes (asgn r) (seeds 11549) :=
  moveClause r 11549 (sparseMask 0x1041c57) (by decide +kernel) fun h =>
  let h0 := neg h (eq3799 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed11550 (r : Model) : Yes (asgn r) (seeds 11550) :=
  moveClause r 11550 (sparseMask 0x1501c57) (by decide +kernel) fun h =>
  let h0 := neg h (eq3799 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11551 (r : Model) : Yes (asgn r) (seeds 11551) :=
  moveClause r 11551 (sparseMask 0x151c59) (by decide +kernel) fun h =>
  let h0 := neg h (eq3800 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed11552 (r : Model) : Yes (asgn r) (seeds 11552) :=
  moveClause r 11552 (sparseMask 0x1081c59) (by decide +kernel) fun h =>
  let h0 := neg h (eq3800 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed11553 (r : Model) : Yes (asgn r) (seeds 11553) :=
  moveClause r 11553 (sparseMask 0x1761c59) (by decide +kernel) fun h =>
  let h0 := neg h (eq3800 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11554 (r : Model) : Yes (asgn r) (seeds 11554) :=
  moveClause r 11554 (sparseMask 0x1101c5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3801 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed11555 (r : Model) : Yes (asgn r) (seeds 11555) :=
  moveClause r 11555 (sparseMask 0x19a1c5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3801 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11556 (r : Model) : Yes (asgn r) (seeds 11556) :=
  moveClause r 11556 (sparseMask 0x271c5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3802 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed11557 (r : Model) : Yes (asgn r) (seeds 11557) :=
  moveClause r 11557 (sparseMask 0x1141c5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3802 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed11558 (r : Model) : Yes (asgn r) (seeds 11558) :=
  moveClause r 11558 (sparseMask 0x19e1c5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3802 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11560 (r : Model) : Yes (asgn r) (seeds 11560) :=
  moveClause r 11560 (sparseMask 0xa004b0123) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq147 r) rfl
  let h2 := pos h (eq6 r) rfl
  h2 ((r.q.mono 8 1 5 h0 (swap r 5 8 h1)))

theorem seed11561 (r : Model) : Yes (asgn r) (seeds 11561) :=
  moveClause r 11561 (sparseMask 0x4b026906b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq858 r) rfl
  let h2 := neg h (eq310 r) rfl
  r.q.route 8 1 5 h0 h1 h2

theorem seed11563 (r : Model) : Yes (asgn r) (seeds 11563) :=
  moveClause r 11563 (sparseMask 0xf1c5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3803 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed11564 (r : Model) : Yes (asgn r) (seeds 11564) :=
  moveClause r 11564 (sparseMask 0x1321c5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3803 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed11565 (r : Model) : Yes (asgn r) (seeds 11565) :=
  moveClause r 11565 (sparseMask 0x1501c5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3803 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11566 (r : Model) : Yes (asgn r) (seeds 11566) :=
  moveClause r 11566 (sparseMask 0x151c61) (by decide +kernel) fun h =>
  let h0 := neg h (eq3804 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed11567 (r : Model) : Yes (asgn r) (seeds 11567) :=
  moveClause r 11567 (sparseMask 0x1361c61) (by decide +kernel) fun h =>
  let h0 := neg h (eq3804 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed11568 (r : Model) : Yes (asgn r) (seeds 11568) :=
  moveClause r 11568 (sparseMask 0x1761c61) (by decide +kernel) fun h =>
  let h0 := neg h (eq3804 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11569 (r : Model) : Yes (asgn r) (seeds 11569) :=
  moveClause r 11569 (sparseMask 0x13e1c63) (by decide +kernel) fun h =>
  let h0 := neg h (eq3805 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed11570 (r : Model) : Yes (asgn r) (seeds 11570) :=
  moveClause r 11570 (sparseMask 0x19a1c63) (by decide +kernel) fun h =>
  let h0 := neg h (eq3805 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11571 (r : Model) : Yes (asgn r) (seeds 11571) :=
  moveClause r 11571 (sparseMask 0x271c65) (by decide +kernel) fun h =>
  let h0 := neg h (eq3806 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed11572 (r : Model) : Yes (asgn r) (seeds 11572) :=
  moveClause r 11572 (sparseMask 0x1421c65) (by decide +kernel) fun h =>
  let h0 := neg h (eq3806 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed11573 (r : Model) : Yes (asgn r) (seeds 11573) :=
  moveClause r 11573 (sparseMask 0x19e1c65) (by decide +kernel) fun h =>
  let h0 := neg h (eq3806 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11575 (r : Model) : Yes (asgn r) (seeds 11575) :=
  moveClause r 11575 (sparseMask 0x10004b014f) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := pos h (eq9 r) rfl
  h2 ((r.q.mono 8 1 6 h0 (swap r 6 8 h1)))

theorem seed11576 (r : Model) : Yes (asgn r) (seeds 11576) :=
  moveClause r 11576 (sparseMask 0x4b02830783) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq963 r) rfl
  let h2 := neg h (eq323 r) rfl
  r.q.route 8 1 6 h0 h1 h2

theorem seed11578 (r : Model) : Yes (asgn r) (seeds 11578) :=
  moveClause r 11578 (sparseMask 0x151c67) (by decide +kernel) fun h =>
  let h0 := neg h (eq3807 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed11579 (r : Model) : Yes (asgn r) (seeds 11579) :=
  moveClause r 11579 (sparseMask 0x15e1c67) (by decide +kernel) fun h =>
  let h0 := neg h (eq3807 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed11580 (r : Model) : Yes (asgn r) (seeds 11580) :=
  moveClause r 11580 (sparseMask 0x1761c67) (by decide +kernel) fun h =>
  let h0 := neg h (eq3807 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11581 (r : Model) : Yes (asgn r) (seeds 11581) :=
  moveClause r 11581 (sparseMask 0x1661c69) (by decide +kernel) fun h =>
  let h0 := neg h (eq3808 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed11582 (r : Model) : Yes (asgn r) (seeds 11582) :=
  moveClause r 11582 (sparseMask 0x19a1c69) (by decide +kernel) fun h =>
  let h0 := neg h (eq3808 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11583 (r : Model) : Yes (asgn r) (seeds 11583) :=
  moveClause r 11583 (sparseMask 0x271c6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3809 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed11584 (r : Model) : Yes (asgn r) (seeds 11584) :=
  moveClause r 11584 (sparseMask 0x16a1c6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3809 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed11585 (r : Model) : Yes (asgn r) (seeds 11585) :=
  moveClause r 11585 (sparseMask 0x19e1c6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3809 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11587 (r : Model) : Yes (asgn r) (seeds 11587) :=
  moveClause r 11587 (sparseMask 0x16004b0175) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq188 r) rfl
  let h2 := pos h (eq12 r) rfl
  h2 ((r.q.mono 8 1 7 h0 (swap r 7 8 h1)))

theorem seed11588 (r : Model) : Yes (asgn r) (seeds 11588) :=
  moveClause r 11588 (sparseMask 0x4b029b083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1057 r) rfl
  let h2 := neg h (eq335 r) rfl
  r.q.route 8 1 7 h0 h1 h2

theorem seed11590 (r : Model) : Yes (asgn r) (seeds 11590) :=
  moveClause r 11590 (sparseMask 0x1881c6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3810 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.1

theorem seed11591 (r : Model) : Yes (asgn r) (seeds 11591) :=
  moveClause r 11591 (sparseMask 0x19a1c6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3810 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11592 (r : Model) : Yes (asgn r) (seeds 11592) :=
  moveClause r 11592 (sparseMask 0x18c1c6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3811 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.1

theorem seed11593 (r : Model) : Yes (asgn r) (seeds 11593) :=
  moveClause r 11593 (sparseMask 0x19e1c6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3811 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11595 (r : Model) : Yes (asgn r) (seeds 11595) :=
  moveClause r 11595 (sparseMask 0x22004b0199) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq18 r) rfl
  h2 ((r.q.mono 8 1 9 h0 h1))

theorem seed11596 (r : Model) : Yes (asgn r) (seeds 11596) :=
  moveClause r 11596 (sparseMask 0x4b02c50871) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1082 r) rfl
  let h2 := neg h (eq356 r) rfl
  r.q.route 8 1 9 h0 h1 h2

theorem seed11598 (r : Model) : Yes (asgn r) (seeds 11598) :=
  moveClause r 11598 (sparseMask 0x271c71) (by decide +kernel) fun h =>
  let h0 := neg h (eq3812 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed11599 (r : Model) : Yes (asgn r) (seeds 11599) :=
  moveClause r 11599 (sparseMask 0x19e1c71) (by decide +kernel) fun h =>
  let h0 := neg h (eq3812 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.1

theorem seed11600 (r : Model) : Yes (asgn r) (seeds 11600) :=
  moveClause r 11600 (sparseMask 0x1be1c71) (by decide +kernel) fun h =>
  let h0 := neg h (eq3812 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed11602 (r : Model) : Yes (asgn r) (seeds 11602) :=
  moveClause r 11602 (sparseMask 0x28004b019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq21 r) rfl
  h2 ((r.q.mono 8 1 10 h0 h1))

theorem seed11603 (r : Model) : Yes (asgn r) (seeds 11603) :=
  moveClause r 11603 (sparseMask 0x4b02d50877) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq364 r) rfl
  r.q.route 8 1 10 h0 h1 h2

theorem seed11606 (r : Model) : Yes (asgn r) (seeds 11606) :=
  moveClause r 11606 (sparseMask 0x4d006e0097) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq40 r) rfl
  let h2 := pos h (eq56 r) rfl
  h2 (swap r 2 0 (r.q.mono 8 2 0 h0 (swap r 0 8 h1)))

theorem seed11607 (r : Model) : Yes (asgn r) (seeds 11607) :=
  moveClause r 11607 (sparseMask 0x6b00970191) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq202 r) rfl
  let h2 := neg h (eq55 r) rfl
  r.q.route 8 2 0 h0 h1 h2

theorem seed11609 (r : Model) : Yes (asgn r) (seeds 11609) :=
  moveClause r 11609 (sparseMask 0x81c73) (by decide +kernel) fun h =>
  let h0 := neg h (eq3813 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed11610 (r : Model) : Yes (asgn r) (seeds 11610) :=
  moveClause r 11610 (sparseMask 0xe1c75) (by decide +kernel) fun h =>
  let h0 := neg h (eq3814 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed11611 (r : Model) : Yes (asgn r) (seeds 11611) :=
  moveClause r 11611 (sparseMask 0x141c77) (by decide +kernel) fun h =>
  let h0 := neg h (eq3815 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed11612 (r : Model) : Yes (asgn r) (seeds 11612) :=
  moveClause r 11612 (sparseMask 0x811c79) (by decide +kernel) fun h =>
  let h0 := neg h (eq3816 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed11613 (r : Model) : Yes (asgn r) (seeds 11613) :=
  moveClause r 11613 (sparseMask 0x201c79) (by decide +kernel) fun h =>
  let h0 := neg h (eq3816 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed11614 (r : Model) : Yes (asgn r) (seeds 11614) :=
  moveClause r 11614 (sparseMask 0x19a1c79) (by decide +kernel) fun h =>
  let h0 := neg h (eq3816 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11615 (r : Model) : Yes (asgn r) (seeds 11615) :=
  moveClause r 11615 (sparseMask 0x851c7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3817 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed11616 (r : Model) : Yes (asgn r) (seeds 11616) :=
  moveClause r 11616 (sparseMask 0x261c7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3817 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed11617 (r : Model) : Yes (asgn r) (seeds 11617) :=
  moveClause r 11617 (sparseMask 0x19e1c7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3817 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11619 (r : Model) : Yes (asgn r) (seeds 11619) :=
  moveClause r 11619 (sparseMask 0x1b00970206) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq15 r) rfl
  let h2 := pos h (eq260 r) rfl
  h2 (swap r 2 1 (r.q.mono 8 2 1 h0 (swap r 1 8 h1)))

theorem seed11620 (r : Model) : Yes (asgn r) (seeds 11620) :=
  moveClause r 11620 (sparseMask 0x97020302b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq346 r) rfl
  let h2 := neg h (eq259 r) rfl
  r.q.route 8 2 1 h0 h1 h2

theorem seed11622 (r : Model) : Yes (asgn r) (seeds 11622) :=
  moveClause r 11622 (sparseMask 0x2e1c7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3818 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed11623 (r : Model) : Yes (asgn r) (seeds 11623) :=
  moveClause r 11623 (sparseMask 0x381c7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3819 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed11624 (r : Model) : Yes (asgn r) (seeds 11624) :=
  moveClause r 11624 (sparseMask 0x421c81) (by decide +kernel) fun h =>
  let h0 := neg h (eq3820 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed11625 (r : Model) : Yes (asgn r) (seeds 11625) :=
  moveClause r 11625 (sparseMask 0x19a1c83) (by decide +kernel) fun h =>
  let h0 := neg h (eq3821 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11626 (r : Model) : Yes (asgn r) (seeds 11626) :=
  moveClause r 11626 (sparseMask 0x19e1c85) (by decide +kernel) fun h =>
  let h0 := neg h (eq3822 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11628 (r : Model) : Yes (asgn r) (seeds 11628) :=
  moveClause r 11628 (sparseMask 0x9700b70336) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq93 r) rfl
  let h2 := pos h (eq412 r) rfl
  h2 ((r.q.mono 8 2 3 h0 (swap r 3 8 h1)))

theorem seed11629 (r : Model) : Yes (asgn r) (seeds 11629) :=
  moveClause r 11629 (sparseMask 0x97033704c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq413 r) rfl
  r.q.route 8 2 3 h0 h1 h2

theorem seed11631 (r : Model) : Yes (asgn r) (seeds 11631) :=
  moveClause r 11631 (sparseMask 0x711c87) (by decide +kernel) fun h =>
  let h0 := neg h (eq3823 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed11632 (r : Model) : Yes (asgn r) (seeds 11632) :=
  moveClause r 11632 (sparseMask 0xc61c87) (by decide +kernel) fun h =>
  let h0 := neg h (eq3823 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed11633 (r : Model) : Yes (asgn r) (seeds 11633) :=
  moveClause r 11633 (sparseMask 0x1241c87) (by decide +kernel) fun h =>
  let h0 := neg h (eq3823 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed11634 (r : Model) : Yes (asgn r) (seeds 11634) :=
  moveClause r 11634 (sparseMask 0x751c89) (by decide +kernel) fun h =>
  let h0 := neg h (eq3824 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed11635 (r : Model) : Yes (asgn r) (seeds 11635) :=
  moveClause r 11635 (sparseMask 0xca1c89) (by decide +kernel) fun h =>
  let h0 := neg h (eq3824 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed11636 (r : Model) : Yes (asgn r) (seeds 11636) :=
  moveClause r 11636 (sparseMask 0x1501c89) (by decide +kernel) fun h =>
  let h0 := neg h (eq3824 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11637 (r : Model) : Yes (asgn r) (seeds 11637) :=
  moveClause r 11637 (sparseMask 0x791c8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3825 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed11638 (r : Model) : Yes (asgn r) (seeds 11638) :=
  moveClause r 11638 (sparseMask 0xce1c8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3825 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed11639 (r : Model) : Yes (asgn r) (seeds 11639) :=
  moveClause r 11639 (sparseMask 0x1761c8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3825 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11640 (r : Model) : Yes (asgn r) (seeds 11640) :=
  moveClause r 11640 (sparseMask 0x811c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3826 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed11641 (r : Model) : Yes (asgn r) (seeds 11641) :=
  moveClause r 11641 (sparseMask 0xd61c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3826 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed11642 (r : Model) : Yes (asgn r) (seeds 11642) :=
  moveClause r 11642 (sparseMask 0x19a1c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3826 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11643 (r : Model) : Yes (asgn r) (seeds 11643) :=
  moveClause r 11643 (sparseMask 0x851c8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3827 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed11644 (r : Model) : Yes (asgn r) (seeds 11644) :=
  moveClause r 11644 (sparseMask 0xda1c8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3827 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed11645 (r : Model) : Yes (asgn r) (seeds 11645) :=
  moveClause r 11645 (sparseMask 0x19e1c8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3827 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11647 (r : Model) : Yes (asgn r) (seeds 11647) :=
  moveClause r 11647 (sparseMask 0x9700f10358) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq122 r) rfl
  let h2 := pos h (eq429 r) rfl
  h2 ((r.q.mono 8 2 4 h0 (swap r 4 8 h1)))

theorem seed11648 (r : Model) : Yes (asgn r) (seeds 11648) :=
  moveClause r 11648 (sparseMask 0x97035905c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq742 r) rfl
  let h2 := neg h (eq430 r) rfl
  r.q.route 8 2 4 h0 h1 h2

theorem seed11650 (r : Model) : Yes (asgn r) (seeds 11650) :=
  moveClause r 11650 (sparseMask 0x711c91) (by decide +kernel) fun h =>
  let h0 := neg h (eq3828 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed11651 (r : Model) : Yes (asgn r) (seeds 11651) :=
  moveClause r 11651 (sparseMask 0x1001c91) (by decide +kernel) fun h =>
  let h0 := neg h (eq3828 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed11652 (r : Model) : Yes (asgn r) (seeds 11652) :=
  moveClause r 11652 (sparseMask 0x1241c91) (by decide +kernel) fun h =>
  let h0 := neg h (eq3828 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed11653 (r : Model) : Yes (asgn r) (seeds 11653) :=
  moveClause r 11653 (sparseMask 0x1041c93) (by decide +kernel) fun h =>
  let h0 := neg h (eq3829 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed11654 (r : Model) : Yes (asgn r) (seeds 11654) :=
  moveClause r 11654 (sparseMask 0x1501c93) (by decide +kernel) fun h =>
  let h0 := neg h (eq3829 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11655 (r : Model) : Yes (asgn r) (seeds 11655) :=
  moveClause r 11655 (sparseMask 0x1081c95) (by decide +kernel) fun h =>
  let h0 := neg h (eq3830 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed11656 (r : Model) : Yes (asgn r) (seeds 11656) :=
  moveClause r 11656 (sparseMask 0x1761c95) (by decide +kernel) fun h =>
  let h0 := neg h (eq3830 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11657 (r : Model) : Yes (asgn r) (seeds 11657) :=
  moveClause r 11657 (sparseMask 0x1101c97) (by decide +kernel) fun h =>
  let h0 := neg h (eq3831 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed11658 (r : Model) : Yes (asgn r) (seeds 11658) :=
  moveClause r 11658 (sparseMask 0x19a1c97) (by decide +kernel) fun h =>
  let h0 := neg h (eq3831 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11659 (r : Model) : Yes (asgn r) (seeds 11659) :=
  moveClause r 11659 (sparseMask 0x851c99) (by decide +kernel) fun h =>
  let h0 := neg h (eq3832 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed11660 (r : Model) : Yes (asgn r) (seeds 11660) :=
  moveClause r 11660 (sparseMask 0x1141c99) (by decide +kernel) fun h =>
  let h0 := neg h (eq3832 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed11661 (r : Model) : Yes (asgn r) (seeds 11661) :=
  moveClause r 11661 (sparseMask 0x19e1c99) (by decide +kernel) fun h =>
  let h0 := neg h (eq3832 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11663 (r : Model) : Yes (asgn r) (seeds 11663) :=
  moveClause r 11663 (sparseMask 0x7200970123) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq147 r) rfl
  let h2 := pos h (eq58 r) rfl
  h2 ((r.q.mono 8 2 5 h0 (swap r 5 8 h1)))

theorem seed11664 (r : Model) : Yes (asgn r) (seeds 11664) :=
  moveClause r 11664 (sparseMask 0x97037706b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq858 r) rfl
  let h2 := neg h (eq445 r) rfl
  r.q.route 8 2 5 h0 h1 h2

theorem seed11666 (r : Model) : Yes (asgn r) (seeds 11666) :=
  moveClause r 11666 (sparseMask 0x751c9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3833 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed11667 (r : Model) : Yes (asgn r) (seeds 11667) :=
  moveClause r 11667 (sparseMask 0x1321c9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3833 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed11668 (r : Model) : Yes (asgn r) (seeds 11668) :=
  moveClause r 11668 (sparseMask 0x1501c9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3833 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11669 (r : Model) : Yes (asgn r) (seeds 11669) :=
  moveClause r 11669 (sparseMask 0x1361c9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3834 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed11670 (r : Model) : Yes (asgn r) (seeds 11670) :=
  moveClause r 11670 (sparseMask 0x1761c9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3834 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11671 (r : Model) : Yes (asgn r) (seeds 11671) :=
  moveClause r 11671 (sparseMask 0x811c9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3835 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed11672 (r : Model) : Yes (asgn r) (seeds 11672) :=
  moveClause r 11672 (sparseMask 0x13e1c9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3835 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed11673 (r : Model) : Yes (asgn r) (seeds 11673) :=
  moveClause r 11673 (sparseMask 0x19a1c9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3835 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11674 (r : Model) : Yes (asgn r) (seeds 11674) :=
  moveClause r 11674 (sparseMask 0x851ca1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3836 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed11675 (r : Model) : Yes (asgn r) (seeds 11675) :=
  moveClause r 11675 (sparseMask 0x1421ca1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3836 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed11676 (r : Model) : Yes (asgn r) (seeds 11676) :=
  moveClause r 11676 (sparseMask 0x19e1ca1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3836 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11678 (r : Model) : Yes (asgn r) (seeds 11678) :=
  moveClause r 11678 (sparseMask 0x760097014f) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := pos h (eq60 r) rfl
  h2 ((r.q.mono 8 2 6 h0 (swap r 6 8 h1)))

theorem seed11679 (r : Model) : Yes (asgn r) (seeds 11679) :=
  moveClause r 11679 (sparseMask 0x9703910783) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq963 r) rfl
  let h2 := neg h (eq458 r) rfl
  r.q.route 8 2 6 h0 h1 h2

theorem seed11681 (r : Model) : Yes (asgn r) (seeds 11681) :=
  moveClause r 11681 (sparseMask 0x791ca3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3837 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed11682 (r : Model) : Yes (asgn r) (seeds 11682) :=
  moveClause r 11682 (sparseMask 0x15e1ca3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3837 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed11683 (r : Model) : Yes (asgn r) (seeds 11683) :=
  moveClause r 11683 (sparseMask 0x1761ca3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3837 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11684 (r : Model) : Yes (asgn r) (seeds 11684) :=
  moveClause r 11684 (sparseMask 0x19a1ca5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3838 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11685 (r : Model) : Yes (asgn r) (seeds 11685) :=
  moveClause r 11685 (sparseMask 0x19e1ca7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3839 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11687 (r : Model) : Yes (asgn r) (seeds 11687) :=
  moveClause r 11687 (sparseMask 0x7a00970175) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq188 r) rfl
  let h2 := pos h (eq62 r) rfl
  h2 ((r.q.mono 8 2 7 h0 (swap r 7 8 h1)))

theorem seed11688 (r : Model) : Yes (asgn r) (seeds 11688) :=
  moveClause r 11688 (sparseMask 0x9703a9083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1057 r) rfl
  let h2 := neg h (eq470 r) rfl
  r.q.route 8 2 7 h0 h1 h2

theorem seed11690 (r : Model) : Yes (asgn r) (seeds 11690) :=
  moveClause r 11690 (sparseMask 0x19a1ca9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3840 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11691 (r : Model) : Yes (asgn r) (seeds 11691) :=
  moveClause r 11691 (sparseMask 0x19e1cab) (by decide +kernel) fun h =>
  let h0 := neg h (eq3841 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11693 (r : Model) : Yes (asgn r) (seeds 11693) :=
  moveClause r 11693 (sparseMask 0x8200970199) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq66 r) rfl
  h2 ((r.q.mono 8 2 9 h0 h1))

theorem seed11694 (r : Model) : Yes (asgn r) (seeds 11694) :=
  moveClause r 11694 (sparseMask 0x9703d30871) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1082 r) rfl
  let h2 := neg h (eq491 r) rfl
  r.q.route 8 2 9 h0 h1 h2

theorem seed11696 (r : Model) : Yes (asgn r) (seeds 11696) :=
  moveClause r 11696 (sparseMask 0x851cad) (by decide +kernel) fun h =>
  let h0 := neg h (eq3842 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed11697 (r : Model) : Yes (asgn r) (seeds 11697) :=
  moveClause r 11697 (sparseMask 0x19e1cad) (by decide +kernel) fun h =>
  let h0 := neg h (eq3842 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.1

theorem seed11698 (r : Model) : Yes (asgn r) (seeds 11698) :=
  moveClause r 11698 (sparseMask 0x1be1cad) (by decide +kernel) fun h =>
  let h0 := neg h (eq3842 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
