import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed5580 (r : Model) : Yes (asgn r) (seeds 5580) :=
  moveClause r 5580 (sparseMask 0x260d8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1736 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed5581 (r : Model) : Yes (asgn r) (seeds 5581) :=
  moveClause r 5581 (sparseMask 0x280d8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1736 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.2

theorem seed5584 (r : Model) : Yes (asgn r) (seeds 5584) :=
  moveClause r 5584 (sparseMask 0xab0d8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1737 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.1 h1

theorem seed5585 (r : Model) : Yes (asgn r) (seeds 5585) :=
  moveClause r 5585 (sparseMask 0xa0d8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1737 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed5586 (r : Model) : Yes (asgn r) (seeds 5586) :=
  moveClause r 5586 (sparseMask 0x8c0d8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1737 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed5587 (r : Model) : Yes (asgn r) (seeds 5587) :=
  moveClause r 5587 (sparseMask 0x100d91) (by decide +kernel) fun h =>
  let h0 := neg h (eq1738 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed5588 (r : Model) : Yes (asgn r) (seeds 5588) :=
  moveClause r 5588 (sparseMask 0x900d91) (by decide +kernel) fun h =>
  let h0 := neg h (eq1738 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed5589 (r : Model) : Yes (asgn r) (seeds 5589) :=
  moveClause r 5589 (sparseMask 0xb30d93) (by decide +kernel) fun h =>
  let h0 := neg h (eq1739 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed5590 (r : Model) : Yes (asgn r) (seeds 5590) :=
  moveClause r 5590 (sparseMask 0x160d93) (by decide +kernel) fun h =>
  let h0 := neg h (eq1739 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5591 (r : Model) : Yes (asgn r) (seeds 5591) :=
  moveClause r 5591 (sparseMask 0x940d93) (by decide +kernel) fun h =>
  let h0 := neg h (eq1739 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed5592 (r : Model) : Yes (asgn r) (seeds 5592) :=
  moveClause r 5592 (sparseMask 0xb70d95) (by decide +kernel) fun h =>
  let h0 := neg h (eq1740 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed5593 (r : Model) : Yes (asgn r) (seeds 5593) :=
  moveClause r 5593 (sparseMask 0x1c0d95) (by decide +kernel) fun h =>
  let h0 := neg h (eq1740 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5594 (r : Model) : Yes (asgn r) (seeds 5594) :=
  moveClause r 5594 (sparseMask 0x980d95) (by decide +kernel) fun h =>
  let h0 := neg h (eq1740 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.2

theorem seed5595 (r : Model) : Yes (asgn r) (seeds 5595) :=
  moveClause r 5595 (sparseMask 0xbb0d97) (by decide +kernel) fun h =>
  let h0 := neg h (eq1741 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed5596 (r : Model) : Yes (asgn r) (seeds 5596) :=
  moveClause r 5596 (sparseMask 0x220d97) (by decide +kernel) fun h =>
  let h0 := neg h (eq1741 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5597 (r : Model) : Yes (asgn r) (seeds 5597) :=
  moveClause r 5597 (sparseMask 0x9c0d97) (by decide +kernel) fun h =>
  let h0 := neg h (eq1741 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.2

theorem seed5598 (r : Model) : Yes (asgn r) (seeds 5598) :=
  moveClause r 5598 (sparseMask 0xbf0d99) (by decide +kernel) fun h =>
  let h0 := neg h (eq1742 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed5599 (r : Model) : Yes (asgn r) (seeds 5599) :=
  moveClause r 5599 (sparseMask 0x280d99) (by decide +kernel) fun h =>
  let h0 := neg h (eq1742 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5600 (r : Model) : Yes (asgn r) (seeds 5600) :=
  moveClause r 5600 (sparseMask 0xa00d99) (by decide +kernel) fun h =>
  let h0 := neg h (eq1742 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.2

theorem seed5603 (r : Model) : Yes (asgn r) (seeds 5603) :=
  moveClause r 5603 (sparseMask 0x225024b045d) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq560 r) rfl
  let h2 := neg h (eq295 r) rfl
  r.q.triangle 1 3 4 h0 h1 h2

theorem seed5605 (r : Model) : Yes (asgn r) (seeds 5605) :=
  moveClause r 5605 (sparseMask 0xab0d9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1743 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.1 h1

theorem seed5606 (r : Model) : Yes (asgn r) (seeds 5606) :=
  moveClause r 5606 (sparseMask 0xa0d9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1743 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed5607 (r : Model) : Yes (asgn r) (seeds 5607) :=
  moveClause r 5607 (sparseMask 0xaf0d9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1744 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed5608 (r : Model) : Yes (asgn r) (seeds 5608) :=
  moveClause r 5608 (sparseMask 0x100d9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1744 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed5609 (r : Model) : Yes (asgn r) (seeds 5609) :=
  moveClause r 5609 (sparseMask 0x1040d9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1744 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed5610 (r : Model) : Yes (asgn r) (seeds 5610) :=
  moveClause r 5610 (sparseMask 0xb30d9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1745 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed5611 (r : Model) : Yes (asgn r) (seeds 5611) :=
  moveClause r 5611 (sparseMask 0x160d9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1745 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5612 (r : Model) : Yes (asgn r) (seeds 5612) :=
  moveClause r 5612 (sparseMask 0x1080d9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1745 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed5613 (r : Model) : Yes (asgn r) (seeds 5613) :=
  moveClause r 5613 (sparseMask 0xb70da1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1746 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed5614 (r : Model) : Yes (asgn r) (seeds 5614) :=
  moveClause r 5614 (sparseMask 0x1c0da1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1746 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5615 (r : Model) : Yes (asgn r) (seeds 5615) :=
  moveClause r 5615 (sparseMask 0x10c0da1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1746 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed5616 (r : Model) : Yes (asgn r) (seeds 5616) :=
  moveClause r 5616 (sparseMask 0xbb0da3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1747 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed5617 (r : Model) : Yes (asgn r) (seeds 5617) :=
  moveClause r 5617 (sparseMask 0x220da3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1747 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5618 (r : Model) : Yes (asgn r) (seeds 5618) :=
  moveClause r 5618 (sparseMask 0x1100da3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1747 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed5619 (r : Model) : Yes (asgn r) (seeds 5619) :=
  moveClause r 5619 (sparseMask 0xbf0da5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1748 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed5620 (r : Model) : Yes (asgn r) (seeds 5620) :=
  moveClause r 5620 (sparseMask 0x280da5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1748 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5621 (r : Model) : Yes (asgn r) (seeds 5621) :=
  moveClause r 5621 (sparseMask 0x1140da5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1748 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed5624 (r : Model) : Yes (asgn r) (seeds 5624) :=
  moveClause r 5624 (sparseMask 0x225026903ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq513 r) rfl
  let h2 := neg h (eq310 r) rfl
  r.q.triangle 1 3 5 h0 h1 h2

theorem seed5626 (r : Model) : Yes (asgn r) (seeds 5626) :=
  moveClause r 5626 (sparseMask 0xaf0da7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1749 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed5627 (r : Model) : Yes (asgn r) (seeds 5627) :=
  moveClause r 5627 (sparseMask 0x100da7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1749 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed5628 (r : Model) : Yes (asgn r) (seeds 5628) :=
  moveClause r 5628 (sparseMask 0x1320da7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1749 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed5629 (r : Model) : Yes (asgn r) (seeds 5629) :=
  moveClause r 5629 (sparseMask 0xb30da9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1750 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed5630 (r : Model) : Yes (asgn r) (seeds 5630) :=
  moveClause r 5630 (sparseMask 0x160da9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1750 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5631 (r : Model) : Yes (asgn r) (seeds 5631) :=
  moveClause r 5631 (sparseMask 0x1360da9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1750 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed5632 (r : Model) : Yes (asgn r) (seeds 5632) :=
  moveClause r 5632 (sparseMask 0xb70dab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1751 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed5633 (r : Model) : Yes (asgn r) (seeds 5633) :=
  moveClause r 5633 (sparseMask 0x1c0dab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1751 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5634 (r : Model) : Yes (asgn r) (seeds 5634) :=
  moveClause r 5634 (sparseMask 0x13a0dab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1751 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed5635 (r : Model) : Yes (asgn r) (seeds 5635) :=
  moveClause r 5635 (sparseMask 0xbb0dad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1752 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed5636 (r : Model) : Yes (asgn r) (seeds 5636) :=
  moveClause r 5636 (sparseMask 0x220dad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1752 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5637 (r : Model) : Yes (asgn r) (seeds 5637) :=
  moveClause r 5637 (sparseMask 0x13e0dad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1752 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed5638 (r : Model) : Yes (asgn r) (seeds 5638) :=
  moveClause r 5638 (sparseMask 0xbf0daf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1753 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed5639 (r : Model) : Yes (asgn r) (seeds 5639) :=
  moveClause r 5639 (sparseMask 0x280daf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1753 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5640 (r : Model) : Yes (asgn r) (seeds 5640) :=
  moveClause r 5640 (sparseMask 0x1420daf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1753 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed5643 (r : Model) : Yes (asgn r) (seeds 5643) :=
  moveClause r 5643 (sparseMask 0x22502830405) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq516 r) rfl
  let h2 := neg h (eq323 r) rfl
  r.q.triangle 1 3 6 h0 h1 h2

theorem seed5645 (r : Model) : Yes (asgn r) (seeds 5645) :=
  moveClause r 5645 (sparseMask 0xb30db1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1754 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed5646 (r : Model) : Yes (asgn r) (seeds 5646) :=
  moveClause r 5646 (sparseMask 0x160db1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1754 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5647 (r : Model) : Yes (asgn r) (seeds 5647) :=
  moveClause r 5647 (sparseMask 0x15e0db1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1754 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed5648 (r : Model) : Yes (asgn r) (seeds 5648) :=
  moveClause r 5648 (sparseMask 0xb70db3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1755 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed5649 (r : Model) : Yes (asgn r) (seeds 5649) :=
  moveClause r 5649 (sparseMask 0x1c0db3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1755 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5650 (r : Model) : Yes (asgn r) (seeds 5650) :=
  moveClause r 5650 (sparseMask 0x1620db3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1755 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed5651 (r : Model) : Yes (asgn r) (seeds 5651) :=
  moveClause r 5651 (sparseMask 0xbb0db5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1756 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed5652 (r : Model) : Yes (asgn r) (seeds 5652) :=
  moveClause r 5652 (sparseMask 0x220db5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1756 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5653 (r : Model) : Yes (asgn r) (seeds 5653) :=
  moveClause r 5653 (sparseMask 0x1660db5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1756 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed5654 (r : Model) : Yes (asgn r) (seeds 5654) :=
  moveClause r 5654 (sparseMask 0xbf0db7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1757 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed5655 (r : Model) : Yes (asgn r) (seeds 5655) :=
  moveClause r 5655 (sparseMask 0x280db7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1757 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5656 (r : Model) : Yes (asgn r) (seeds 5656) :=
  moveClause r 5656 (sparseMask 0x16a0db7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1757 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed5659 (r : Model) : Yes (asgn r) (seeds 5659) :=
  moveClause r 5659 (sparseMask 0x225029b040b) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq519 r) rfl
  let h2 := neg h (eq335 r) rfl
  r.q.triangle 1 3 7 h0 h1 h2

theorem seed5661 (r : Model) : Yes (asgn r) (seeds 5661) :=
  moveClause r 5661 (sparseMask 0xb70db9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1758 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed5662 (r : Model) : Yes (asgn r) (seeds 5662) :=
  moveClause r 5662 (sparseMask 0x1c0db9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1758 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5663 (r : Model) : Yes (asgn r) (seeds 5663) :=
  moveClause r 5663 (sparseMask 0x1840db9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1758 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed5664 (r : Model) : Yes (asgn r) (seeds 5664) :=
  moveClause r 5664 (sparseMask 0x220dbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1759 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5665 (r : Model) : Yes (asgn r) (seeds 5665) :=
  moveClause r 5665 (sparseMask 0x1880dbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1759 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed5666 (r : Model) : Yes (asgn r) (seeds 5666) :=
  moveClause r 5666 (sparseMask 0xbf0dbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1760 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed5667 (r : Model) : Yes (asgn r) (seeds 5667) :=
  moveClause r 5667 (sparseMask 0x280dbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1760 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5668 (r : Model) : Yes (asgn r) (seeds 5668) :=
  moveClause r 5668 (sparseMask 0x18c0dbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1760 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed5671 (r : Model) : Yes (asgn r) (seeds 5671) :=
  moveClause r 5671 (sparseMask 0x22502b10411) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq522 r) rfl
  let h2 := neg h (eq346 r) rfl
  r.q.triangle 1 3 8 h0 h1 h2

theorem seed5673 (r : Model) : Yes (asgn r) (seeds 5673) :=
  moveClause r 5673 (sparseMask 0xbb0dbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1761 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed5674 (r : Model) : Yes (asgn r) (seeds 5674) :=
  moveClause r 5674 (sparseMask 0x220dbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1761 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5675 (r : Model) : Yes (asgn r) (seeds 5675) :=
  moveClause r 5675 (sparseMask 0x1a40dbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1761 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed5676 (r : Model) : Yes (asgn r) (seeds 5676) :=
  moveClause r 5676 (sparseMask 0xbf0dc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1762 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed5677 (r : Model) : Yes (asgn r) (seeds 5677) :=
  moveClause r 5677 (sparseMask 0x280dc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1762 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5678 (r : Model) : Yes (asgn r) (seeds 5678) :=
  moveClause r 5678 (sparseMask 0x1a80dc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1762 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed5681 (r : Model) : Yes (asgn r) (seeds 5681) :=
  moveClause r 5681 (sparseMask 0x22502c50417) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq525 r) rfl
  let h2 := neg h (eq356 r) rfl
  r.q.triangle 1 3 9 h0 h1 h2

theorem seed5683 (r : Model) : Yes (asgn r) (seeds 5683) :=
  moveClause r 5683 (sparseMask 0xbf0dc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1763 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed5684 (r : Model) : Yes (asgn r) (seeds 5684) :=
  moveClause r 5684 (sparseMask 0x280dc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1763 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5685 (r : Model) : Yes (asgn r) (seeds 5685) :=
  moveClause r 5685 (sparseMask 0x1be0dc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1763 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed5688 (r : Model) : Yes (asgn r) (seeds 5688) :=
  moveClause r 5688 (sparseMask 0x22502d5041d) (by decide +kernel) fun h =>
  let h0 := neg h (eq276 r) rfl
  let h1 := neg h (eq528 r) rfl
  let h2 := neg h (eq364 r) rfl
  r.q.triangle 1 3 10 h0 h1 h2

theorem seed5693 (r : Model) : Yes (asgn r) (seeds 5693) :=
  moveClause r 5693 (sparseMask 0x80dc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1764 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed5694 (r : Model) : Yes (asgn r) (seeds 5694) :=
  moveClause r 5694 (sparseMask 0xe0dc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1765 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed5695 (r : Model) : Yes (asgn r) (seeds 5695) :=
  moveClause r 5695 (sparseMask 0x140dc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1766 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed5696 (r : Model) : Yes (asgn r) (seeds 5696) :=
  moveClause r 5696 (sparseMask 0x160dc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1766 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.2

theorem seed5697 (r : Model) : Yes (asgn r) (seeds 5697) :=
  moveClause r 5697 (sparseMask 0x1a0dcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1767 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed5698 (r : Model) : Yes (asgn r) (seeds 5698) :=
  moveClause r 5698 (sparseMask 0x1c0dcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1767 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.2

theorem seed5699 (r : Model) : Yes (asgn r) (seeds 5699) :=
  moveClause r 5699 (sparseMask 0x200dcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1768 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed5700 (r : Model) : Yes (asgn r) (seeds 5700) :=
  moveClause r 5700 (sparseMask 0x220dcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1768 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.2

theorem seed5701 (r : Model) : Yes (asgn r) (seeds 5701) :=
  moveClause r 5701 (sparseMask 0xf90dcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1769 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed5702 (r : Model) : Yes (asgn r) (seeds 5702) :=
  moveClause r 5702 (sparseMask 0x260dcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1769 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed5703 (r : Model) : Yes (asgn r) (seeds 5703) :=
  moveClause r 5703 (sparseMask 0x280dcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1769 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.2

theorem seed5705 (r : Model) : Yes (asgn r) (seeds 5705) :=
  moveClause r 5705 (sparseMask 0x20702470359) (by decide +kernel) fun h =>
  let h0 := neg h (eq293 r) rfl
  let h1 := neg h (eq430 r) rfl
  let h2 := neg h (eq261 r) rfl
  r.q.triangle 1 4 2 h0 h1 h2

theorem seed5707 (r : Model) : Yes (asgn r) (seeds 5707) :=
  moveClause r 5707 (sparseMask 0xe50dd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1770 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.1 h1

theorem seed5708 (r : Model) : Yes (asgn r) (seeds 5708) :=
  moveClause r 5708 (sparseMask 0xa0dd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1770 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed5709 (r : Model) : Yes (asgn r) (seeds 5709) :=
  moveClause r 5709 (sparseMask 0x8c0dd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1770 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed5710 (r : Model) : Yes (asgn r) (seeds 5710) :=
  moveClause r 5710 (sparseMask 0xe90dd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1771 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed5711 (r : Model) : Yes (asgn r) (seeds 5711) :=
  moveClause r 5711 (sparseMask 0x100dd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1771 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed5712 (r : Model) : Yes (asgn r) (seeds 5712) :=
  moveClause r 5712 (sparseMask 0x900dd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1771 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed5713 (r : Model) : Yes (asgn r) (seeds 5713) :=
  moveClause r 5713 (sparseMask 0xed0dd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1772 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed5714 (r : Model) : Yes (asgn r) (seeds 5714) :=
  moveClause r 5714 (sparseMask 0x160dd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1772 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5715 (r : Model) : Yes (asgn r) (seeds 5715) :=
  moveClause r 5715 (sparseMask 0x940dd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1772 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed5716 (r : Model) : Yes (asgn r) (seeds 5716) :=
  moveClause r 5716 (sparseMask 0xf10dd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1773 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed5717 (r : Model) : Yes (asgn r) (seeds 5717) :=
  moveClause r 5717 (sparseMask 0x1c0dd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1773 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5718 (r : Model) : Yes (asgn r) (seeds 5718) :=
  moveClause r 5718 (sparseMask 0x980dd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1773 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.2

theorem seed5719 (r : Model) : Yes (asgn r) (seeds 5719) :=
  moveClause r 5719 (sparseMask 0xf50dd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1774 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed5720 (r : Model) : Yes (asgn r) (seeds 5720) :=
  moveClause r 5720 (sparseMask 0x220dd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1774 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5721 (r : Model) : Yes (asgn r) (seeds 5721) :=
  moveClause r 5721 (sparseMask 0x9c0dd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1774 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.2

theorem seed5722 (r : Model) : Yes (asgn r) (seeds 5722) :=
  moveClause r 5722 (sparseMask 0xf90ddb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1775 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed5723 (r : Model) : Yes (asgn r) (seeds 5723) :=
  moveClause r 5723 (sparseMask 0x280ddb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1775 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5724 (r : Model) : Yes (asgn r) (seeds 5724) :=
  moveClause r 5724 (sparseMask 0xa00ddb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1775 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.2

theorem seed5727 (r : Model) : Yes (asgn r) (seeds 5727) :=
  moveClause r 5727 (sparseMask 0x22902470461) (by decide +kernel) fun h =>
  let h0 := neg h (eq293 r) rfl
  let h1 := neg h (eq562 r) rfl
  let h2 := neg h (eq278 r) rfl
  r.q.triangle 1 4 3 h0 h1 h2

theorem seed5729 (r : Model) : Yes (asgn r) (seeds 5729) :=
  moveClause r 5729 (sparseMask 0xa0ddd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1776 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed5730 (r : Model) : Yes (asgn r) (seeds 5730) :=
  moveClause r 5730 (sparseMask 0xc60ddd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1776 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed5731 (r : Model) : Yes (asgn r) (seeds 5731) :=
  moveClause r 5731 (sparseMask 0xe90ddf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1777 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed5732 (r : Model) : Yes (asgn r) (seeds 5732) :=
  moveClause r 5732 (sparseMask 0x100ddf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1777 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed5733 (r : Model) : Yes (asgn r) (seeds 5733) :=
  moveClause r 5733 (sparseMask 0xca0ddf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1777 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed5734 (r : Model) : Yes (asgn r) (seeds 5734) :=
  moveClause r 5734 (sparseMask 0xed0de1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1778 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed5735 (r : Model) : Yes (asgn r) (seeds 5735) :=
  moveClause r 5735 (sparseMask 0x160de1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1778 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5736 (r : Model) : Yes (asgn r) (seeds 5736) :=
  moveClause r 5736 (sparseMask 0xce0de1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1778 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed5737 (r : Model) : Yes (asgn r) (seeds 5737) :=
  moveClause r 5737 (sparseMask 0xf10de3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1779 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed5738 (r : Model) : Yes (asgn r) (seeds 5738) :=
  moveClause r 5738 (sparseMask 0x1c0de3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1779 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5739 (r : Model) : Yes (asgn r) (seeds 5739) :=
  moveClause r 5739 (sparseMask 0xd20de3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1779 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed5740 (r : Model) : Yes (asgn r) (seeds 5740) :=
  moveClause r 5740 (sparseMask 0xf50de5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1780 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed5741 (r : Model) : Yes (asgn r) (seeds 5741) :=
  moveClause r 5741 (sparseMask 0x220de5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1780 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5742 (r : Model) : Yes (asgn r) (seeds 5742) :=
  moveClause r 5742 (sparseMask 0xd60de5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1780 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed5743 (r : Model) : Yes (asgn r) (seeds 5743) :=
  moveClause r 5743 (sparseMask 0xf90de7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1781 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed5744 (r : Model) : Yes (asgn r) (seeds 5744) :=
  moveClause r 5744 (sparseMask 0x280de7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1781 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5745 (r : Model) : Yes (asgn r) (seeds 5745) :=
  moveClause r 5745 (sparseMask 0xda0de7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1781 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed5748 (r : Model) : Yes (asgn r) (seeds 5748) :=
  moveClause r 5748 (sparseMask 0x24702690507) (by decide +kernel) fun h =>
  let h0 := neg h (eq293 r) rfl
  let h1 := neg h (eq645 r) rfl
  let h2 := neg h (eq310 r) rfl
  r.q.triangle 1 4 5 h0 h1 h2

theorem seed5750 (r : Model) : Yes (asgn r) (seeds 5750) :=
  moveClause r 5750 (sparseMask 0xe90de9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1782 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed5751 (r : Model) : Yes (asgn r) (seeds 5751) :=
  moveClause r 5751 (sparseMask 0x100de9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1782 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed5752 (r : Model) : Yes (asgn r) (seeds 5752) :=
  moveClause r 5752 (sparseMask 0x1320de9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1782 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed5753 (r : Model) : Yes (asgn r) (seeds 5753) :=
  moveClause r 5753 (sparseMask 0x160deb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1783 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5754 (r : Model) : Yes (asgn r) (seeds 5754) :=
  moveClause r 5754 (sparseMask 0x1c0ded) (by decide +kernel) fun h =>
  let h0 := neg h (eq1784 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5755 (r : Model) : Yes (asgn r) (seeds 5755) :=
  moveClause r 5755 (sparseMask 0xf50def) (by decide +kernel) fun h =>
  let h0 := neg h (eq1785 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed5756 (r : Model) : Yes (asgn r) (seeds 5756) :=
  moveClause r 5756 (sparseMask 0x220def) (by decide +kernel) fun h =>
  let h0 := neg h (eq1785 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5757 (r : Model) : Yes (asgn r) (seeds 5757) :=
  moveClause r 5757 (sparseMask 0xf90df1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1786 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed5758 (r : Model) : Yes (asgn r) (seeds 5758) :=
  moveClause r 5758 (sparseMask 0x280df1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1786 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5759 (r : Model) : Yes (asgn r) (seeds 5759) :=
  moveClause r 5759 (sparseMask 0x1420df1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1786 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
