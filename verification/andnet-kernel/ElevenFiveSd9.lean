import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed1620 (r : Model) : Yes (asgn r) (seeds 1620) :=
  moveClause r 1620 (sparseMask 0xd5017904ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq606 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1621 (r : Model) : Yes (asgn r) (seeds 1621) :=
  moveClause r 1621 (sparseMask 0xda04bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq607 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.1

theorem seed1622 (r : Model) : Yes (asgn r) (seeds 1622) :=
  moveClause r 1622 (sparseMask 0x17e04bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq607 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed1623 (r : Model) : Yes (asgn r) (seeds 1623) :=
  moveClause r 1623 (sparseMask 0xd9017d04bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq607 r) rfl
  let h1 := neg h (eq110 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1624 (r : Model) : Yes (asgn r) (seeds 1624) :=
  moveClause r 1624 (sparseMask 0x4bb04bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq608 r) rfl
  let h1 := neg h (eq607 r) rfl
  h0.1 h1

theorem seed1625 (r : Model) : Yes (asgn r) (seeds 1625) :=
  moveClause r 1625 (sparseMask 0x4b904bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq608 r) rfl
  let h1 := neg h (eq606 r) rfl
  h0.2.1 h1

theorem seed1626 (r : Model) : Yes (asgn r) (seeds 1626) :=
  moveClause r 1626 (sparseMask 0x4b704bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq608 r) rfl
  let h1 := neg h (eq605 r) rfl
  h0.2.2.1 h1

theorem seed1627 (r : Model) : Yes (asgn r) (seeds 1627) :=
  moveClause r 1627 (sparseMask 0x4b504bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq608 r) rfl
  let h1 := neg h (eq604 r) rfl
  h0.2.2.2.1 h1

theorem seed1628 (r : Model) : Yes (asgn r) (seeds 1628) :=
  moveClause r 1628 (sparseMask 0x4b304bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq608 r) rfl
  let h1 := neg h (eq603 r) rfl
  h0.2.2.2.2 h1

theorem seed1629 (r : Model) : Yes (asgn r) (seeds 1629) :=
  moveClause r 1629 (sparseMask 0x4b404b604b804ba04bc04be) (by decide +kernel) fun h =>
  let h0 := pos h (eq608 r) rfl
  let h1 := pos h (eq607 r) rfl
  let h2 := pos h (eq606 r) rfl
  let h3 := pos h (eq605 r) rfl
  let h4 := pos h (eq604 r) rfl
  let h5 := pos h (eq603 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed1630 (r : Model) : Yes (asgn r) (seeds 1630) :=
  moveClause r 1630 (sparseMask 0x40b04be) (by decide +kernel) fun h =>
  let h0 := neg h (eq519 r) rfl
  let h1 := pos h (eq608 r) rfl
  h1 ⟨(fun x : q607 r => r.q.forward 3 7 10 h0 x.1 (swap r 7 10 x.2)),(fun x : q606 r => r.q.forward 3 7 9 h0 x.1 (swap r 7 9 x.2)),(fun x : q605 r => r.q.forward 3 7 8 h0 x.1 (swap r 7 8 x.2)),(fun x : q604 r => r.q.forward 3 7 6 h0 x.1 x.2),(fun x : q603 r => r.q.forward 3 7 5 h0 x.1 x.2)⟩

theorem seed1631 (r : Model) : Yes (asgn r) (seeds 1631) :=
  moveClause r 1631 (sparseMask 0x18404bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq609 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.1

theorem seed1632 (r : Model) : Yes (asgn r) (seeds 1632) :=
  moveClause r 1632 (sparseMask 0x41404bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq609 r) rfl
  let h1 := pos h (eq523 r) rfl
  h1 h0.2

theorem seed1633 (r : Model) : Yes (asgn r) (seeds 1633) :=
  moveClause r 1633 (sparseMask 0x183041304c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq609 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq523 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1634 (r : Model) : Yes (asgn r) (seeds 1634) :=
  moveClause r 1634 (sparseMask 0x18804c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq610 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.1

theorem seed1635 (r : Model) : Yes (asgn r) (seeds 1635) :=
  moveClause r 1635 (sparseMask 0x41a04c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq610 r) rfl
  let h1 := pos h (eq526 r) rfl
  h1 h0.2

theorem seed1636 (r : Model) : Yes (asgn r) (seeds 1636) :=
  moveClause r 1636 (sparseMask 0x187041904c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq610 r) rfl
  let h1 := neg h (eq197 r) rfl
  let h2 := neg h (eq526 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1637 (r : Model) : Yes (asgn r) (seeds 1637) :=
  moveClause r 1637 (sparseMask 0x18c04c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq611 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.1

theorem seed1638 (r : Model) : Yes (asgn r) (seeds 1638) :=
  moveClause r 1638 (sparseMask 0x42004c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq611 r) rfl
  let h1 := pos h (eq529 r) rfl
  h1 h0.2

theorem seed1639 (r : Model) : Yes (asgn r) (seeds 1639) :=
  moveClause r 1639 (sparseMask 0x18b041f04c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq611 r) rfl
  let h1 := neg h (eq199 r) rfl
  let h2 := neg h (eq529 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1640 (r : Model) : Yes (asgn r) (seeds 1640) :=
  moveClause r 1640 (sparseMask 0x4c304c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq612 r) rfl
  let h1 := neg h (eq611 r) rfl
  h0.1 h1

theorem seed1641 (r : Model) : Yes (asgn r) (seeds 1641) :=
  moveClause r 1641 (sparseMask 0x4c104c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq612 r) rfl
  let h1 := neg h (eq610 r) rfl
  h0.2.1 h1

theorem seed1642 (r : Model) : Yes (asgn r) (seeds 1642) :=
  moveClause r 1642 (sparseMask 0x4bf04c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq612 r) rfl
  let h1 := neg h (eq609 r) rfl
  h0.2.2 h1

theorem seed1643 (r : Model) : Yes (asgn r) (seeds 1643) :=
  moveClause r 1643 (sparseMask 0x4c004c204c404c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq612 r) rfl
  let h1 := pos h (eq611 r) rfl
  let h2 := pos h (eq610 r) rfl
  let h3 := pos h (eq609 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed1644 (r : Model) : Yes (asgn r) (seeds 1644) :=
  moveClause r 1644 (sparseMask 0x40b04c6) (by decide +kernel) fun h =>
  let h0 := neg h (eq519 r) rfl
  let h1 := pos h (eq612 r) rfl
  h1 ⟨(fun x : q611 r => r.q.back 3 7 10 h0 x.1 ⟨(swap r 3 10 x.2.2),x.2.1⟩),(fun x : q610 r => r.q.back 3 7 9 h0 x.1 ⟨(swap r 3 9 x.2.2),x.2.1⟩),(fun x : q609 r => r.q.back 3 7 8 h0 x.1 ⟨(swap r 3 8 x.2.2),x.2.1⟩)⟩

theorem seed1645 (r : Model) : Yes (asgn r) (seeds 1645) :=
  moveClause r 1645 (sparseMask 0xb80411) (by decide +kernel) fun h =>
  let h0 := neg h (eq522 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 ((r.q.sub 3 8 h0))

theorem seed1646 (r : Model) : Yes (asgn r) (seeds 1646) :=
  moveClause r 1646 (sparseMask 0x41104c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq522 r) rfl
  let h1 := neg h (eq613 r) rfl
  r.q.asymm 3 8 h0 h1

theorem seed1647 (r : Model) : Yes (asgn r) (seeds 1647) :=
  moveClause r 1647 (sparseMask 0xc604c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq614 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.1

theorem seed1648 (r : Model) : Yes (asgn r) (seeds 1648) :=
  moveClause r 1648 (sparseMask 0x12404c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq614 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2

theorem seed1649 (r : Model) : Yes (asgn r) (seeds 1649) :=
  moveClause r 1649 (sparseMask 0xc5012304ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq614 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1650 (r : Model) : Yes (asgn r) (seeds 1650) :=
  moveClause r 1650 (sparseMask 0xca04cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq615 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.1

theorem seed1651 (r : Model) : Yes (asgn r) (seeds 1651) :=
  moveClause r 1651 (sparseMask 0x15004cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq615 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed1652 (r : Model) : Yes (asgn r) (seeds 1652) :=
  moveClause r 1652 (sparseMask 0xc9014f04cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq615 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1653 (r : Model) : Yes (asgn r) (seeds 1653) :=
  moveClause r 1653 (sparseMask 0xce04cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq616 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.1

theorem seed1654 (r : Model) : Yes (asgn r) (seeds 1654) :=
  moveClause r 1654 (sparseMask 0x17604cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq616 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed1655 (r : Model) : Yes (asgn r) (seeds 1655) :=
  moveClause r 1655 (sparseMask 0xcd017504ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq616 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1656 (r : Model) : Yes (asgn r) (seeds 1656) :=
  moveClause r 1656 (sparseMask 0xd604cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq617 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.1

theorem seed1657 (r : Model) : Yes (asgn r) (seeds 1657) :=
  moveClause r 1657 (sparseMask 0x19a04cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq617 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed1658 (r : Model) : Yes (asgn r) (seeds 1658) :=
  moveClause r 1658 (sparseMask 0xd5019904d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq617 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1659 (r : Model) : Yes (asgn r) (seeds 1659) :=
  moveClause r 1659 (sparseMask 0xda04d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq618 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.1

theorem seed1660 (r : Model) : Yes (asgn r) (seeds 1660) :=
  moveClause r 1660 (sparseMask 0x19e04d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq618 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed1661 (r : Model) : Yes (asgn r) (seeds 1661) :=
  moveClause r 1661 (sparseMask 0xd9019d04d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq618 r) rfl
  let h1 := neg h (eq110 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1662 (r : Model) : Yes (asgn r) (seeds 1662) :=
  moveClause r 1662 (sparseMask 0x4d104d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq619 r) rfl
  let h1 := neg h (eq618 r) rfl
  h0.1 h1

theorem seed1663 (r : Model) : Yes (asgn r) (seeds 1663) :=
  moveClause r 1663 (sparseMask 0x4cf04d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq619 r) rfl
  let h1 := neg h (eq617 r) rfl
  h0.2.1 h1

theorem seed1664 (r : Model) : Yes (asgn r) (seeds 1664) :=
  moveClause r 1664 (sparseMask 0x4cd04d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq619 r) rfl
  let h1 := neg h (eq616 r) rfl
  h0.2.2.1 h1

theorem seed1665 (r : Model) : Yes (asgn r) (seeds 1665) :=
  moveClause r 1665 (sparseMask 0x4cb04d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq619 r) rfl
  let h1 := neg h (eq615 r) rfl
  h0.2.2.2.1 h1

theorem seed1666 (r : Model) : Yes (asgn r) (seeds 1666) :=
  moveClause r 1666 (sparseMask 0x4c904d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq619 r) rfl
  let h1 := neg h (eq614 r) rfl
  h0.2.2.2.2 h1

theorem seed1667 (r : Model) : Yes (asgn r) (seeds 1667) :=
  moveClause r 1667 (sparseMask 0x4ca04cc04ce04d004d204d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq619 r) rfl
  let h1 := pos h (eq618 r) rfl
  let h2 := pos h (eq617 r) rfl
  let h3 := pos h (eq616 r) rfl
  let h4 := pos h (eq615 r) rfl
  let h5 := pos h (eq614 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed1668 (r : Model) : Yes (asgn r) (seeds 1668) :=
  moveClause r 1668 (sparseMask 0x41104d4) (by decide +kernel) fun h =>
  let h0 := neg h (eq522 r) rfl
  let h1 := pos h (eq619 r) rfl
  h1 ⟨(fun x : q618 r => r.q.forward 3 8 10 h0 x.1 (swap r 8 10 x.2)),(fun x : q617 r => r.q.forward 3 8 9 h0 x.1 (swap r 8 9 x.2)),(fun x : q616 r => r.q.forward 3 8 7 h0 x.1 x.2),(fun x : q615 r => r.q.forward 3 8 6 h0 x.1 x.2),(fun x : q614 r => r.q.forward 3 8 5 h0 x.1 x.2)⟩

theorem seed1669 (r : Model) : Yes (asgn r) (seeds 1669) :=
  moveClause r 1669 (sparseMask 0x1a404d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq620 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.1

theorem seed1670 (r : Model) : Yes (asgn r) (seeds 1670) :=
  moveClause r 1670 (sparseMask 0x41a04d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq620 r) rfl
  let h1 := pos h (eq526 r) rfl
  h1 h0.2

theorem seed1671 (r : Model) : Yes (asgn r) (seeds 1671) :=
  moveClause r 1671 (sparseMask 0x1a3041904d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq620 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq526 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1672 (r : Model) : Yes (asgn r) (seeds 1672) :=
  moveClause r 1672 (sparseMask 0x1a804d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq621 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.1

theorem seed1673 (r : Model) : Yes (asgn r) (seeds 1673) :=
  moveClause r 1673 (sparseMask 0x42004d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq621 r) rfl
  let h1 := pos h (eq529 r) rfl
  h1 h0.2

theorem seed1674 (r : Model) : Yes (asgn r) (seeds 1674) :=
  moveClause r 1674 (sparseMask 0x1a7041f04d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq621 r) rfl
  let h1 := neg h (eq213 r) rfl
  let h2 := neg h (eq529 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1675 (r : Model) : Yes (asgn r) (seeds 1675) :=
  moveClause r 1675 (sparseMask 0x4d704d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq622 r) rfl
  let h1 := neg h (eq621 r) rfl
  h0.1 h1

theorem seed1676 (r : Model) : Yes (asgn r) (seeds 1676) :=
  moveClause r 1676 (sparseMask 0x4d504d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq622 r) rfl
  let h1 := neg h (eq620 r) rfl
  h0.2 h1

theorem seed1677 (r : Model) : Yes (asgn r) (seeds 1677) :=
  moveClause r 1677 (sparseMask 0x4d604d804da) (by decide +kernel) fun h =>
  let h0 := pos h (eq622 r) rfl
  let h1 := pos h (eq621 r) rfl
  let h2 := pos h (eq620 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1678 (r : Model) : Yes (asgn r) (seeds 1678) :=
  moveClause r 1678 (sparseMask 0x41104da) (by decide +kernel) fun h =>
  let h0 := neg h (eq522 r) rfl
  let h1 := pos h (eq622 r) rfl
  h1 ⟨(fun x : q621 r => r.q.back 3 8 10 h0 x.1 ⟨(swap r 3 10 x.2.2),x.2.1⟩),(fun x : q620 r => r.q.back 3 8 9 h0 x.1 ⟨(swap r 3 9 x.2.2),x.2.1⟩)⟩

theorem seed1679 (r : Model) : Yes (asgn r) (seeds 1679) :=
  moveClause r 1679 (sparseMask 0xbc0417) (by decide +kernel) fun h =>
  let h0 := neg h (eq525 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 ((r.q.sub 3 9 h0))

theorem seed1680 (r : Model) : Yes (asgn r) (seeds 1680) :=
  moveClause r 1680 (sparseMask 0x41704db) (by decide +kernel) fun h =>
  let h0 := neg h (eq525 r) rfl
  let h1 := neg h (eq623 r) rfl
  r.q.asymm 3 9 h0 h1

theorem seed1681 (r : Model) : Yes (asgn r) (seeds 1681) :=
  moveClause r 1681 (sparseMask 0xc604dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq624 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.1

theorem seed1682 (r : Model) : Yes (asgn r) (seeds 1682) :=
  moveClause r 1682 (sparseMask 0x12804dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq624 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2

theorem seed1683 (r : Model) : Yes (asgn r) (seeds 1683) :=
  moveClause r 1683 (sparseMask 0xc5012704de) (by decide +kernel) fun h =>
  let h0 := pos h (eq624 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1684 (r : Model) : Yes (asgn r) (seeds 1684) :=
  moveClause r 1684 (sparseMask 0xca04df) (by decide +kernel) fun h =>
  let h0 := neg h (eq625 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.1

theorem seed1685 (r : Model) : Yes (asgn r) (seeds 1685) :=
  moveClause r 1685 (sparseMask 0x15404df) (by decide +kernel) fun h =>
  let h0 := neg h (eq625 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed1686 (r : Model) : Yes (asgn r) (seeds 1686) :=
  moveClause r 1686 (sparseMask 0xc9015304e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq625 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1687 (r : Model) : Yes (asgn r) (seeds 1687) :=
  moveClause r 1687 (sparseMask 0xce04e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq626 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.1

theorem seed1688 (r : Model) : Yes (asgn r) (seeds 1688) :=
  moveClause r 1688 (sparseMask 0x17a04e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq626 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed1689 (r : Model) : Yes (asgn r) (seeds 1689) :=
  moveClause r 1689 (sparseMask 0xcd017904e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq626 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1690 (r : Model) : Yes (asgn r) (seeds 1690) :=
  moveClause r 1690 (sparseMask 0xd204e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq627 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.1

theorem seed1691 (r : Model) : Yes (asgn r) (seeds 1691) :=
  moveClause r 1691 (sparseMask 0x19a04e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq627 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed1692 (r : Model) : Yes (asgn r) (seeds 1692) :=
  moveClause r 1692 (sparseMask 0xd1019904e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq627 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1693 (r : Model) : Yes (asgn r) (seeds 1693) :=
  moveClause r 1693 (sparseMask 0xda04e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq628 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.1

theorem seed1694 (r : Model) : Yes (asgn r) (seeds 1694) :=
  moveClause r 1694 (sparseMask 0x1b804e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq628 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed1695 (r : Model) : Yes (asgn r) (seeds 1695) :=
  moveClause r 1695 (sparseMask 0xd901b704e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq628 r) rfl
  let h1 := neg h (eq110 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1696 (r : Model) : Yes (asgn r) (seeds 1696) :=
  moveClause r 1696 (sparseMask 0x4e504e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq629 r) rfl
  let h1 := neg h (eq628 r) rfl
  h0.1 h1

theorem seed1697 (r : Model) : Yes (asgn r) (seeds 1697) :=
  moveClause r 1697 (sparseMask 0x4e304e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq629 r) rfl
  let h1 := neg h (eq627 r) rfl
  h0.2.1 h1

theorem seed1698 (r : Model) : Yes (asgn r) (seeds 1698) :=
  moveClause r 1698 (sparseMask 0x4e104e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq629 r) rfl
  let h1 := neg h (eq626 r) rfl
  h0.2.2.1 h1

theorem seed1699 (r : Model) : Yes (asgn r) (seeds 1699) :=
  moveClause r 1699 (sparseMask 0x4df04e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq629 r) rfl
  let h1 := neg h (eq625 r) rfl
  h0.2.2.2.1 h1

theorem seed1700 (r : Model) : Yes (asgn r) (seeds 1700) :=
  moveClause r 1700 (sparseMask 0x4dd04e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq629 r) rfl
  let h1 := neg h (eq624 r) rfl
  h0.2.2.2.2 h1

theorem seed1701 (r : Model) : Yes (asgn r) (seeds 1701) :=
  moveClause r 1701 (sparseMask 0x4de04e004e204e404e604e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq629 r) rfl
  let h1 := pos h (eq628 r) rfl
  let h2 := pos h (eq627 r) rfl
  let h3 := pos h (eq626 r) rfl
  let h4 := pos h (eq625 r) rfl
  let h5 := pos h (eq624 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed1702 (r : Model) : Yes (asgn r) (seeds 1702) :=
  moveClause r 1702 (sparseMask 0x41704e8) (by decide +kernel) fun h =>
  let h0 := neg h (eq525 r) rfl
  let h1 := pos h (eq629 r) rfl
  h1 ⟨(fun x : q628 r => r.q.forward 3 9 10 h0 x.1 (swap r 9 10 x.2)),(fun x : q627 r => r.q.forward 3 9 8 h0 x.1 x.2),(fun x : q626 r => r.q.forward 3 9 7 h0 x.1 x.2),(fun x : q625 r => r.q.forward 3 9 6 h0 x.1 x.2),(fun x : q624 r => r.q.forward 3 9 5 h0 x.1 x.2)⟩

theorem seed1703 (r : Model) : Yes (asgn r) (seeds 1703) :=
  moveClause r 1703 (sparseMask 0x1be04e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq630 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.1

theorem seed1704 (r : Model) : Yes (asgn r) (seeds 1704) :=
  moveClause r 1704 (sparseMask 0x42004e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq630 r) rfl
  let h1 := pos h (eq529 r) rfl
  h1 h0.2

theorem seed1705 (r : Model) : Yes (asgn r) (seeds 1705) :=
  moveClause r 1705 (sparseMask 0x1bd041f04ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq630 r) rfl
  let h1 := neg h (eq224 r) rfl
  let h2 := neg h (eq529 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1706 (r : Model) : Yes (asgn r) (seeds 1706) :=
  moveClause r 1706 (sparseMask 0x41704e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq525 r) rfl
  let h1 := neg h (eq630 r) rfl
  (fun x : q630 r => r.q.back 3 9 10 h0 x.1 ⟨(swap r 3 10 x.2.2),x.2.1⟩) h1

theorem seed1707 (r : Model) : Yes (asgn r) (seeds 1707) :=
  moveClause r 1707 (sparseMask 0xc0041d) (by decide +kernel) fun h =>
  let h0 := neg h (eq528 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 ((r.q.sub 3 10 h0))

theorem seed1708 (r : Model) : Yes (asgn r) (seeds 1708) :=
  moveClause r 1708 (sparseMask 0x41d04eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq528 r) rfl
  let h1 := neg h (eq631 r) rfl
  r.q.asymm 3 10 h0 h1

theorem seed1709 (r : Model) : Yes (asgn r) (seeds 1709) :=
  moveClause r 1709 (sparseMask 0xc604ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq632 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.1

theorem seed1710 (r : Model) : Yes (asgn r) (seeds 1710) :=
  moveClause r 1710 (sparseMask 0x12c04ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq632 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2

theorem seed1711 (r : Model) : Yes (asgn r) (seeds 1711) :=
  moveClause r 1711 (sparseMask 0xc5012b04ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq632 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq151 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1712 (r : Model) : Yes (asgn r) (seeds 1712) :=
  moveClause r 1712 (sparseMask 0xca04ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq633 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.1

theorem seed1713 (r : Model) : Yes (asgn r) (seeds 1713) :=
  moveClause r 1713 (sparseMask 0x15804ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq633 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2

theorem seed1714 (r : Model) : Yes (asgn r) (seeds 1714) :=
  moveClause r 1714 (sparseMask 0xc9015704f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq633 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1715 (r : Model) : Yes (asgn r) (seeds 1715) :=
  moveClause r 1715 (sparseMask 0xce04f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq634 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.1

theorem seed1716 (r : Model) : Yes (asgn r) (seeds 1716) :=
  moveClause r 1716 (sparseMask 0x17e04f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq634 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed1717 (r : Model) : Yes (asgn r) (seeds 1717) :=
  moveClause r 1717 (sparseMask 0xcd017d04f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq634 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1718 (r : Model) : Yes (asgn r) (seeds 1718) :=
  moveClause r 1718 (sparseMask 0xd204f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq635 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.1

theorem seed1719 (r : Model) : Yes (asgn r) (seeds 1719) :=
  moveClause r 1719 (sparseMask 0x19e04f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq635 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed1720 (r : Model) : Yes (asgn r) (seeds 1720) :=
  moveClause r 1720 (sparseMask 0xd1019d04f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq635 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1721 (r : Model) : Yes (asgn r) (seeds 1721) :=
  moveClause r 1721 (sparseMask 0xd604f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq636 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.1

theorem seed1722 (r : Model) : Yes (asgn r) (seeds 1722) :=
  moveClause r 1722 (sparseMask 0x1b804f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq636 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed1723 (r : Model) : Yes (asgn r) (seeds 1723) :=
  moveClause r 1723 (sparseMask 0xd501b704f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq636 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1724 (r : Model) : Yes (asgn r) (seeds 1724) :=
  moveClause r 1724 (sparseMask 0x4f504f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq637 r) rfl
  let h1 := neg h (eq636 r) rfl
  h0.1 h1

theorem seed1725 (r : Model) : Yes (asgn r) (seeds 1725) :=
  moveClause r 1725 (sparseMask 0x4f304f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq637 r) rfl
  let h1 := neg h (eq635 r) rfl
  h0.2.1 h1

theorem seed1726 (r : Model) : Yes (asgn r) (seeds 1726) :=
  moveClause r 1726 (sparseMask 0x4f104f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq637 r) rfl
  let h1 := neg h (eq634 r) rfl
  h0.2.2.1 h1

theorem seed1727 (r : Model) : Yes (asgn r) (seeds 1727) :=
  moveClause r 1727 (sparseMask 0x4ef04f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq637 r) rfl
  let h1 := neg h (eq633 r) rfl
  h0.2.2.2.1 h1

theorem seed1728 (r : Model) : Yes (asgn r) (seeds 1728) :=
  moveClause r 1728 (sparseMask 0x4ed04f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq637 r) rfl
  let h1 := neg h (eq632 r) rfl
  h0.2.2.2.2 h1

theorem seed1729 (r : Model) : Yes (asgn r) (seeds 1729) :=
  moveClause r 1729 (sparseMask 0x4ee04f004f204f404f604f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq637 r) rfl
  let h1 := pos h (eq636 r) rfl
  let h2 := pos h (eq635 r) rfl
  let h3 := pos h (eq634 r) rfl
  let h4 := pos h (eq633 r) rfl
  let h5 := pos h (eq632 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed1730 (r : Model) : Yes (asgn r) (seeds 1730) :=
  moveClause r 1730 (sparseMask 0x41d04f8) (by decide +kernel) fun h =>
  let h0 := neg h (eq528 r) rfl
  let h1 := pos h (eq637 r) rfl
  h1 ⟨(fun x : q636 r => r.q.forward 3 10 9 h0 x.1 x.2),(fun x : q635 r => r.q.forward 3 10 8 h0 x.1 x.2),(fun x : q634 r => r.q.forward 3 10 7 h0 x.1 x.2),(fun x : q633 r => r.q.forward 3 10 6 h0 x.1 x.2),(fun x : q632 r => r.q.forward 3 10 5 h0 x.1 x.2)⟩

theorem seed1731 (r : Model) : Yes (asgn r) (seeds 1731) :=
  moveClause r 1731 (sparseMask 0xe200e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq115 r) rfl
  let h1 := pos h (eq114 r) rfl
  h1 (swap r 4 0 (r.q.sub 4 0 h0))

theorem seed1732 (r : Model) : Yes (asgn r) (seeds 1732) :=
  moveClause r 1732 (sparseMask 0xdf00e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq115 r) rfl
  let h1 := neg h (eq113 r) rfl
  r.q.asymm 4 0 h0 h1

theorem seed1733 (r : Model) : Yes (asgn r) (seeds 1733) :=
  moveClause r 1733 (sparseMask 0x3004f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq638 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.1

theorem seed1734 (r : Model) : Yes (asgn r) (seeds 1734) :=
  moveClause r 1734 (sparseMask 0x10004f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq638 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2

theorem seed1735 (r : Model) : Yes (asgn r) (seeds 1735) :=
  moveClause r 1735 (sparseMask 0x2f00ff04fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq638 r) rfl
  let h1 := neg h (eq25 r) rfl
  let h2 := neg h (eq129 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1736 (r : Model) : Yes (asgn r) (seeds 1736) :=
  moveClause r 1736 (sparseMask 0x3a04fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq639 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.1

theorem seed1737 (r : Model) : Yes (asgn r) (seeds 1737) :=
  moveClause r 1737 (sparseMask 0x10404fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq639 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2

theorem seed1738 (r : Model) : Yes (asgn r) (seeds 1738) :=
  moveClause r 1738 (sparseMask 0x39010304fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq639 r) rfl
  let h1 := neg h (eq30 r) rfl
  let h2 := neg h (eq131 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1739 (r : Model) : Yes (asgn r) (seeds 1739) :=
  moveClause r 1739 (sparseMask 0x4404fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq640 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.1

theorem seed1740 (r : Model) : Yes (asgn r) (seeds 1740) :=
  moveClause r 1740 (sparseMask 0x10804fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq640 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2

theorem seed1741 (r : Model) : Yes (asgn r) (seeds 1741) :=
  moveClause r 1741 (sparseMask 0x43010704fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq640 r) rfl
  let h1 := neg h (eq35 r) rfl
  let h2 := neg h (eq133 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1742 (r : Model) : Yes (asgn r) (seeds 1742) :=
  moveClause r 1742 (sparseMask 0x4e04ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq641 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.1

theorem seed1743 (r : Model) : Yes (asgn r) (seeds 1743) :=
  moveClause r 1743 (sparseMask 0x10c04ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq641 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2

theorem seed1744 (r : Model) : Yes (asgn r) (seeds 1744) :=
  moveClause r 1744 (sparseMask 0x4d010b0500) (by decide +kernel) fun h =>
  let h0 := pos h (eq641 r) rfl
  let h1 := neg h (eq40 r) rfl
  let h2 := neg h (eq135 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1745 (r : Model) : Yes (asgn r) (seeds 1745) :=
  moveClause r 1745 (sparseMask 0x580501) (by decide +kernel) fun h =>
  let h0 := neg h (eq642 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.1

theorem seed1746 (r : Model) : Yes (asgn r) (seeds 1746) :=
  moveClause r 1746 (sparseMask 0x1100501) (by decide +kernel) fun h =>
  let h0 := neg h (eq642 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2

theorem seed1747 (r : Model) : Yes (asgn r) (seeds 1747) :=
  moveClause r 1747 (sparseMask 0x57010f0502) (by decide +kernel) fun h =>
  let h0 := pos h (eq642 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := neg h (eq137 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1748 (r : Model) : Yes (asgn r) (seeds 1748) :=
  moveClause r 1748 (sparseMask 0x620503) (by decide +kernel) fun h =>
  let h0 := neg h (eq643 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.1

theorem seed1749 (r : Model) : Yes (asgn r) (seeds 1749) :=
  moveClause r 1749 (sparseMask 0x1140503) (by decide +kernel) fun h =>
  let h0 := neg h (eq643 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2

theorem seed1750 (r : Model) : Yes (asgn r) (seeds 1750) :=
  moveClause r 1750 (sparseMask 0x6101130504) (by decide +kernel) fun h =>
  let h0 := pos h (eq643 r) rfl
  let h1 := neg h (eq50 r) rfl
  let h2 := neg h (eq139 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1751 (r : Model) : Yes (asgn r) (seeds 1751) :=
  moveClause r 1751 (sparseMask 0x5030505) (by decide +kernel) fun h =>
  let h0 := neg h (eq644 r) rfl
  let h1 := neg h (eq643 r) rfl
  h0.1 h1

theorem seed1752 (r : Model) : Yes (asgn r) (seeds 1752) :=
  moveClause r 1752 (sparseMask 0x5010505) (by decide +kernel) fun h =>
  let h0 := neg h (eq644 r) rfl
  let h1 := neg h (eq642 r) rfl
  h0.2.1 h1

theorem seed1753 (r : Model) : Yes (asgn r) (seeds 1753) :=
  moveClause r 1753 (sparseMask 0x4ff0505) (by decide +kernel) fun h =>
  let h0 := neg h (eq644 r) rfl
  let h1 := neg h (eq641 r) rfl
  h0.2.2.1 h1

theorem seed1754 (r : Model) : Yes (asgn r) (seeds 1754) :=
  moveClause r 1754 (sparseMask 0x4fd0505) (by decide +kernel) fun h =>
  let h0 := neg h (eq644 r) rfl
  let h1 := neg h (eq640 r) rfl
  h0.2.2.2.1 h1

theorem seed1755 (r : Model) : Yes (asgn r) (seeds 1755) :=
  moveClause r 1755 (sparseMask 0x4fb0505) (by decide +kernel) fun h =>
  let h0 := neg h (eq644 r) rfl
  let h1 := neg h (eq639 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1756 (r : Model) : Yes (asgn r) (seeds 1756) :=
  moveClause r 1756 (sparseMask 0x4f90505) (by decide +kernel) fun h =>
  let h0 := neg h (eq644 r) rfl
  let h1 := neg h (eq638 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1757 (r : Model) : Yes (asgn r) (seeds 1757) :=
  moveClause r 1757 (sparseMask 0x4fa04fc04fe0500050205040506) (by decide +kernel) fun h =>
  let h0 := pos h (eq644 r) rfl
  let h1 := pos h (eq643 r) rfl
  let h2 := pos h (eq642 r) rfl
  let h3 := pos h (eq641 r) rfl
  let h4 := pos h (eq640 r) rfl
  let h5 := pos h (eq639 r) rfl
  let h6 := pos h (eq638 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1758 (r : Model) : Yes (asgn r) (seeds 1758) :=
  moveClause r 1758 (sparseMask 0xe30506) (by decide +kernel) fun h =>
  let h0 := neg h (eq115 r) rfl
  let h1 := pos h (eq644 r) rfl
  h1 ⟨(fun x : q643 r => r.q.forward 4 0 10 h0 x.2 (swap r 0 10 x.1)),(fun x : q642 r => r.q.forward 4 0 9 h0 x.2 (swap r 0 9 x.1)),(fun x : q641 r => r.q.forward 4 0 8 h0 x.2 (swap r 0 8 x.1)),(fun x : q640 r => r.q.forward 4 0 7 h0 x.2 (swap r 0 7 x.1)),(fun x : q639 r => r.q.forward 4 0 6 h0 x.2 (swap r 0 6 x.1)),(fun x : q638 r => r.q.forward 4 0 5 h0 x.2 (swap r 0 5 x.1))⟩

theorem seed1759 (r : Model) : Yes (asgn r) (seeds 1759) :=
  moveClause r 1759 (sparseMask 0x5070509) (by decide +kernel) fun h =>
  let h0 := neg h (eq646 r) rfl
  let h1 := neg h (eq645 r) rfl
  h0.1 h1

theorem seed1760 (r : Model) : Yes (asgn r) (seeds 1760) :=
  moveClause r 1760 (sparseMask 0xe60509) (by decide +kernel) fun h =>
  let h0 := neg h (eq646 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2

theorem seed1761 (r : Model) : Yes (asgn r) (seeds 1761) :=
  moveClause r 1761 (sparseMask 0xe50508050a) (by decide +kernel) fun h =>
  let h0 := pos h (eq646 r) rfl
  let h1 := pos h (eq645 r) rfl
  let h2 := neg h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1762 (r : Model) : Yes (asgn r) (seeds 1762) :=
  moveClause r 1762 (sparseMask 0x8050b) (by decide +kernel) fun h =>
  let h0 := neg h (eq647 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed1763 (r : Model) : Yes (asgn r) (seeds 1763) :=
  moveClause r 1763 (sparseMask 0x50a050b) (by decide +kernel) fun h =>
  let h0 := neg h (eq647 r) rfl
  let h1 := pos h (eq646 r) rfl
  h1 h0.2

theorem seed1764 (r : Model) : Yes (asgn r) (seeds 1764) :=
  moveClause r 1764 (sparseMask 0x70509050c) (by decide +kernel) fun h =>
  let h0 := pos h (eq647 r) rfl
  let h1 := neg h (eq5 r) rfl
  let h2 := neg h (eq646 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1765 (r : Model) : Yes (asgn r) (seeds 1765) :=
  moveClause r 1765 (sparseMask 0x50d050f) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq648 r) rfl
  h0.1 h1

theorem seed1766 (r : Model) : Yes (asgn r) (seeds 1766) :=
  moveClause r 1766 (sparseMask 0xea050f) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2

theorem seed1767 (r : Model) : Yes (asgn r) (seeds 1767) :=
  moveClause r 1767 (sparseMask 0xe9050e0510) (by decide +kernel) fun h =>
  let h0 := pos h (eq649 r) rfl
  let h1 := pos h (eq648 r) rfl
  let h2 := neg h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1768 (r : Model) : Yes (asgn r) (seeds 1768) :=
  moveClause r 1768 (sparseMask 0xe0511) (by decide +kernel) fun h =>
  let h0 := neg h (eq650 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed1769 (r : Model) : Yes (asgn r) (seeds 1769) :=
  moveClause r 1769 (sparseMask 0x5100511) (by decide +kernel) fun h =>
  let h0 := neg h (eq650 r) rfl
  let h1 := pos h (eq649 r) rfl
  h1 h0.2

theorem seed1770 (r : Model) : Yes (asgn r) (seeds 1770) :=
  moveClause r 1770 (sparseMask 0xd050f0512) (by decide +kernel) fun h =>
  let h0 := pos h (eq650 r) rfl
  let h1 := neg h (eq8 r) rfl
  let h2 := neg h (eq649 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1771 (r : Model) : Yes (asgn r) (seeds 1771) :=
  moveClause r 1771 (sparseMask 0x5130515) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq651 r) rfl
  h0.1 h1

theorem seed1772 (r : Model) : Yes (asgn r) (seeds 1772) :=
  moveClause r 1772 (sparseMask 0xee0515) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2

theorem seed1773 (r : Model) : Yes (asgn r) (seeds 1773) :=
  moveClause r 1773 (sparseMask 0xed05140516) (by decide +kernel) fun h =>
  let h0 := pos h (eq652 r) rfl
  let h1 := pos h (eq651 r) rfl
  let h2 := neg h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1774 (r : Model) : Yes (asgn r) (seeds 1774) :=
  moveClause r 1774 (sparseMask 0x140517) (by decide +kernel) fun h =>
  let h0 := neg h (eq653 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed1775 (r : Model) : Yes (asgn r) (seeds 1775) :=
  moveClause r 1775 (sparseMask 0x5160517) (by decide +kernel) fun h =>
  let h0 := neg h (eq653 r) rfl
  let h1 := pos h (eq652 r) rfl
  h1 h0.2

theorem seed1776 (r : Model) : Yes (asgn r) (seeds 1776) :=
  moveClause r 1776 (sparseMask 0x1305150518) (by decide +kernel) fun h =>
  let h0 := pos h (eq653 r) rfl
  let h1 := neg h (eq11 r) rfl
  let h2 := neg h (eq652 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1777 (r : Model) : Yes (asgn r) (seeds 1777) :=
  moveClause r 1777 (sparseMask 0x519051b) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq654 r) rfl
  h0.1 h1

theorem seed1778 (r : Model) : Yes (asgn r) (seeds 1778) :=
  moveClause r 1778 (sparseMask 0xf2051b) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2

theorem seed1779 (r : Model) : Yes (asgn r) (seeds 1779) :=
  moveClause r 1779 (sparseMask 0xf1051a051c) (by decide +kernel) fun h =>
  let h0 := pos h (eq655 r) rfl
  let h1 := pos h (eq654 r) rfl
  let h2 := neg h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1780 (r : Model) : Yes (asgn r) (seeds 1780) :=
  moveClause r 1780 (sparseMask 0x1a051d) (by decide +kernel) fun h =>
  let h0 := neg h (eq656 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed1781 (r : Model) : Yes (asgn r) (seeds 1781) :=
  moveClause r 1781 (sparseMask 0x51c051d) (by decide +kernel) fun h =>
  let h0 := neg h (eq656 r) rfl
  let h1 := pos h (eq655 r) rfl
  h1 h0.2

theorem seed1782 (r : Model) : Yes (asgn r) (seeds 1782) :=
  moveClause r 1782 (sparseMask 0x19051b051e) (by decide +kernel) fun h =>
  let h0 := pos h (eq656 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq655 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1783 (r : Model) : Yes (asgn r) (seeds 1783) :=
  moveClause r 1783 (sparseMask 0x51f0521) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq657 r) rfl
  h0.1 h1

theorem seed1784 (r : Model) : Yes (asgn r) (seeds 1784) :=
  moveClause r 1784 (sparseMask 0xf60521) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2

theorem seed1785 (r : Model) : Yes (asgn r) (seeds 1785) :=
  moveClause r 1785 (sparseMask 0xf505200522) (by decide +kernel) fun h =>
  let h0 := pos h (eq658 r) rfl
  let h1 := pos h (eq657 r) rfl
  let h2 := neg h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1786 (r : Model) : Yes (asgn r) (seeds 1786) :=
  moveClause r 1786 (sparseMask 0x200523) (by decide +kernel) fun h =>
  let h0 := neg h (eq659 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed1787 (r : Model) : Yes (asgn r) (seeds 1787) :=
  moveClause r 1787 (sparseMask 0x5220523) (by decide +kernel) fun h =>
  let h0 := neg h (eq659 r) rfl
  let h1 := pos h (eq658 r) rfl
  h1 h0.2

theorem seed1788 (r : Model) : Yes (asgn r) (seeds 1788) :=
  moveClause r 1788 (sparseMask 0x1f05210524) (by decide +kernel) fun h =>
  let h0 := pos h (eq659 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq658 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1789 (r : Model) : Yes (asgn r) (seeds 1789) :=
  moveClause r 1789 (sparseMask 0x5250527) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq660 r) rfl
  h0.1 h1

theorem seed1790 (r : Model) : Yes (asgn r) (seeds 1790) :=
  moveClause r 1790 (sparseMask 0xfa0527) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2

theorem seed1791 (r : Model) : Yes (asgn r) (seeds 1791) :=
  moveClause r 1791 (sparseMask 0xf905260528) (by decide +kernel) fun h =>
  let h0 := pos h (eq661 r) rfl
  let h1 := pos h (eq660 r) rfl
  let h2 := neg h (eq126 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1792 (r : Model) : Yes (asgn r) (seeds 1792) :=
  moveClause r 1792 (sparseMask 0x260529) (by decide +kernel) fun h =>
  let h0 := neg h (eq662 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed1793 (r : Model) : Yes (asgn r) (seeds 1793) :=
  moveClause r 1793 (sparseMask 0x5280529) (by decide +kernel) fun h =>
  let h0 := neg h (eq662 r) rfl
  let h1 := pos h (eq661 r) rfl
  h1 h0.2

theorem seed1794 (r : Model) : Yes (asgn r) (seeds 1794) :=
  moveClause r 1794 (sparseMask 0x250527052a) (by decide +kernel) fun h =>
  let h0 := pos h (eq662 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq661 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1795 (r : Model) : Yes (asgn r) (seeds 1795) :=
  moveClause r 1795 (sparseMask 0x529052b) (by decide +kernel) fun h =>
  let h0 := neg h (eq663 r) rfl
  let h1 := neg h (eq662 r) rfl
  h0.1 h1

theorem seed1796 (r : Model) : Yes (asgn r) (seeds 1796) :=
  moveClause r 1796 (sparseMask 0x523052b) (by decide +kernel) fun h =>
  let h0 := neg h (eq663 r) rfl
  let h1 := neg h (eq659 r) rfl
  h0.2.1 h1

theorem seed1797 (r : Model) : Yes (asgn r) (seeds 1797) :=
  moveClause r 1797 (sparseMask 0x51d052b) (by decide +kernel) fun h =>
  let h0 := neg h (eq663 r) rfl
  let h1 := neg h (eq656 r) rfl
  h0.2.2.1 h1

theorem seed1798 (r : Model) : Yes (asgn r) (seeds 1798) :=
  moveClause r 1798 (sparseMask 0x517052b) (by decide +kernel) fun h =>
  let h0 := neg h (eq663 r) rfl
  let h1 := neg h (eq653 r) rfl
  h0.2.2.2.1 h1

theorem seed1799 (r : Model) : Yes (asgn r) (seeds 1799) :=
  moveClause r 1799 (sparseMask 0x511052b) (by decide +kernel) fun h =>
  let h0 := neg h (eq663 r) rfl
  let h1 := neg h (eq650 r) rfl
  h0.2.2.2.2.1 h1

end ElevenFiveSAT
