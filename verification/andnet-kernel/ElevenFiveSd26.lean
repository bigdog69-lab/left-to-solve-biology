import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed4680 (r : Model) : Yes (asgn r) (seeds 4680) :=
  moveClause r 4680 (sparseMask 0xf60b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq1466 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2

theorem seed4681 (r : Model) : Yes (asgn r) (seeds 4681) :=
  moveClause r 4681 (sparseMask 0xf505de0b72) (by decide +kernel) fun h =>
  let h0 := pos h (eq1466 r) rfl
  let h1 := pos h (eq752 r) rfl
  let h2 := neg h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4682 (r : Model) : Yes (asgn r) (seeds 4682) :=
  moveClause r 4682 (sparseMask 0x5eb0b73) (by decide +kernel) fun h =>
  let h0 := neg h (eq1467 r) rfl
  let h1 := neg h (eq759 r) rfl
  h0.1 h1

theorem seed4683 (r : Model) : Yes (asgn r) (seeds 4683) :=
  moveClause r 4683 (sparseMask 0x94c0b73) (by decide +kernel) fun h =>
  let h0 := neg h (eq1467 r) rfl
  let h1 := pos h (eq1191 r) rfl
  h1 h0.2

theorem seed4684 (r : Model) : Yes (asgn r) (seeds 4684) :=
  moveClause r 4684 (sparseMask 0x5ec094b0b74) (by decide +kernel) fun h =>
  let h0 := pos h (eq1467 r) rfl
  let h1 := pos h (eq759 r) rfl
  let h2 := neg h (eq1191 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4686 (r : Model) : Yes (asgn r) (seeds 4686) :=
  moveClause r 4686 (sparseMask 0xdf01c10525) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := neg h (eq660 r) rfl
  let h2 := neg h (eq226 r) rfl
  r.q.triangle 0 4 10 h0 h1 h2

theorem seed4689 (r : Model) : Yes (asgn r) (seeds 4689) :=
  moveClause r 4689 (sparseMask 0x5ed0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq1468 r) rfl
  let h1 := neg h (eq760 r) rfl
  h0.1 h1

theorem seed4690 (r : Model) : Yes (asgn r) (seeds 4690) :=
  moveClause r 4690 (sparseMask 0xfa0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq1468 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2

theorem seed4691 (r : Model) : Yes (asgn r) (seeds 4691) :=
  moveClause r 4691 (sparseMask 0xf905ee0b76) (by decide +kernel) fun h =>
  let h0 := pos h (eq1468 r) rfl
  let h1 := pos h (eq760 r) rfl
  let h2 := neg h (eq126 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4693 (r : Model) : Yes (asgn r) (seeds 4693) :=
  moveClause r 4693 (sparseMask 0x500310269) (by decide +kernel) fun h =>
  let h0 := neg h (eq26 r) rfl
  let h1 := neg h (eq310 r) rfl
  let h2 := neg h (eq4 r) rfl
  r.q.triangle 0 5 1 h0 h1 h2

theorem seed4695 (r : Model) : Yes (asgn r) (seeds 4695) :=
  moveClause r 4695 (sparseMask 0x380b77) (by decide +kernel) fun h =>
  let h0 := neg h (eq1469 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed4696 (r : Model) : Yes (asgn r) (seeds 4696) :=
  moveClause r 4696 (sparseMask 0x3a0b77) (by decide +kernel) fun h =>
  let h0 := neg h (eq1469 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.2

theorem seed4697 (r : Model) : Yes (asgn r) (seeds 4697) :=
  moveClause r 4697 (sparseMask 0x420b79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1470 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed4698 (r : Model) : Yes (asgn r) (seeds 4698) :=
  moveClause r 4698 (sparseMask 0x440b79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1470 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.2

theorem seed4699 (r : Model) : Yes (asgn r) (seeds 4699) :=
  moveClause r 4699 (sparseMask 0x1230b7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1471 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed4700 (r : Model) : Yes (asgn r) (seeds 4700) :=
  moveClause r 4700 (sparseMask 0x4c0b7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1471 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed4701 (r : Model) : Yes (asgn r) (seeds 4701) :=
  moveClause r 4701 (sparseMask 0x4e0b7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1471 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.2

theorem seed4702 (r : Model) : Yes (asgn r) (seeds 4702) :=
  moveClause r 4702 (sparseMask 0x1270b7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1472 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed4703 (r : Model) : Yes (asgn r) (seeds 4703) :=
  moveClause r 4703 (sparseMask 0x560b7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1472 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed4704 (r : Model) : Yes (asgn r) (seeds 4704) :=
  moveClause r 4704 (sparseMask 0x580b7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1472 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.2

theorem seed4705 (r : Model) : Yes (asgn r) (seeds 4705) :=
  moveClause r 4705 (sparseMask 0x12b0b7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1473 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed4706 (r : Model) : Yes (asgn r) (seeds 4706) :=
  moveClause r 4706 (sparseMask 0x600b7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1473 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed4707 (r : Model) : Yes (asgn r) (seeds 4707) :=
  moveClause r 4707 (sparseMask 0x620b7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1473 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.2

theorem seed4709 (r : Model) : Yes (asgn r) (seeds 4709) :=
  moveClause r 4709 (sparseMask 0x1190b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1474 r) rfl
  let h1 := neg h (eq142 r) rfl
  h0.1 h1

theorem seed4710 (r : Model) : Yes (asgn r) (seeds 4710) :=
  moveClause r 4710 (sparseMask 0x300b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1474 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2

theorem seed4711 (r : Model) : Yes (asgn r) (seeds 4711) :=
  moveClause r 4711 (sparseMask 0x2f011a0b82) (by decide +kernel) fun h =>
  let h0 := pos h (eq1474 r) rfl
  let h1 := pos h (eq142 r) rfl
  let h2 := neg h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4713 (r : Model) : Yes (asgn r) (seeds 4713) :=
  moveClause r 4713 (sparseMask 0x31006f0377) (by decide +kernel) fun h =>
  let h0 := neg h (eq26 r) rfl
  let h1 := neg h (eq445 r) rfl
  let h2 := neg h (eq57 r) rfl
  r.q.triangle 0 5 2 h0 h1 h2

theorem seed4715 (r : Model) : Yes (asgn r) (seeds 4715) :=
  moveClause r 4715 (sparseMask 0x900b83) (by decide +kernel) fun h =>
  let h0 := neg h (eq1475 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed4716 (r : Model) : Yes (asgn r) (seeds 4716) :=
  moveClause r 4716 (sparseMask 0x11f0b85) (by decide +kernel) fun h =>
  let h0 := neg h (eq1476 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed4717 (r : Model) : Yes (asgn r) (seeds 4717) :=
  moveClause r 4717 (sparseMask 0x940b85) (by decide +kernel) fun h =>
  let h0 := neg h (eq1476 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed4718 (r : Model) : Yes (asgn r) (seeds 4718) :=
  moveClause r 4718 (sparseMask 0x4e0b87) (by decide +kernel) fun h =>
  let h0 := neg h (eq1477 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4719 (r : Model) : Yes (asgn r) (seeds 4719) :=
  moveClause r 4719 (sparseMask 0x980b87) (by decide +kernel) fun h =>
  let h0 := neg h (eq1477 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.2

theorem seed4720 (r : Model) : Yes (asgn r) (seeds 4720) :=
  moveClause r 4720 (sparseMask 0x580b89) (by decide +kernel) fun h =>
  let h0 := neg h (eq1478 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4721 (r : Model) : Yes (asgn r) (seeds 4721) :=
  moveClause r 4721 (sparseMask 0x9c0b89) (by decide +kernel) fun h =>
  let h0 := neg h (eq1478 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.2

theorem seed4722 (r : Model) : Yes (asgn r) (seeds 4722) :=
  moveClause r 4722 (sparseMask 0x12b0b8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1479 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed4723 (r : Model) : Yes (asgn r) (seeds 4723) :=
  moveClause r 4723 (sparseMask 0x620b8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1479 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4724 (r : Model) : Yes (asgn r) (seeds 4724) :=
  moveClause r 4724 (sparseMask 0xa00b8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1479 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.2

theorem seed4727 (r : Model) : Yes (asgn r) (seeds 4727) :=
  moveClause r 4727 (sparseMask 0x3100a9047f) (by decide +kernel) fun h =>
  let h0 := neg h (eq26 r) rfl
  let h1 := neg h (eq577 r) rfl
  let h2 := neg h (eq86 r) rfl
  r.q.triangle 0 5 3 h0 h1 h2

theorem seed4729 (r : Model) : Yes (asgn r) (seeds 4729) :=
  moveClause r 4729 (sparseMask 0x11b0b8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1480 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed4730 (r : Model) : Yes (asgn r) (seeds 4730) :=
  moveClause r 4730 (sparseMask 0xca0b8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1480 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed4731 (r : Model) : Yes (asgn r) (seeds 4731) :=
  moveClause r 4731 (sparseMask 0x440b8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1481 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4732 (r : Model) : Yes (asgn r) (seeds 4732) :=
  moveClause r 4732 (sparseMask 0x4e0b91) (by decide +kernel) fun h =>
  let h0 := neg h (eq1482 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4733 (r : Model) : Yes (asgn r) (seeds 4733) :=
  moveClause r 4733 (sparseMask 0xd20b91) (by decide +kernel) fun h =>
  let h0 := neg h (eq1482 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed4734 (r : Model) : Yes (asgn r) (seeds 4734) :=
  moveClause r 4734 (sparseMask 0xd60b93) (by decide +kernel) fun h =>
  let h0 := neg h (eq1483 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed4735 (r : Model) : Yes (asgn r) (seeds 4735) :=
  moveClause r 4735 (sparseMask 0x12b0b95) (by decide +kernel) fun h =>
  let h0 := neg h (eq1484 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed4736 (r : Model) : Yes (asgn r) (seeds 4736) :=
  moveClause r 4736 (sparseMask 0xda0b95) (by decide +kernel) fun h =>
  let h0 := neg h (eq1484 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed4740 (r : Model) : Yes (asgn r) (seeds 4740) :=
  moveClause r 4740 (sparseMask 0x1040b97) (by decide +kernel) fun h =>
  let h0 := neg h (eq1485 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed4741 (r : Model) : Yes (asgn r) (seeds 4741) :=
  moveClause r 4741 (sparseMask 0x440b99) (by decide +kernel) fun h =>
  let h0 := neg h (eq1486 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4742 (r : Model) : Yes (asgn r) (seeds 4742) :=
  moveClause r 4742 (sparseMask 0x4e0b9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1487 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4743 (r : Model) : Yes (asgn r) (seeds 4743) :=
  moveClause r 4743 (sparseMask 0x580b9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1488 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4744 (r : Model) : Yes (asgn r) (seeds 4744) :=
  moveClause r 4744 (sparseMask 0x620b9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1489 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4747 (r : Model) : Yes (asgn r) (seeds 4747) :=
  moveClause r 4747 (sparseMask 0x3101470607) (by decide +kernel) fun h =>
  let h0 := neg h (eq26 r) rfl
  let h1 := neg h (eq773 r) rfl
  let h2 := neg h (eq165 r) rfl
  r.q.triangle 0 5 6 h0 h1 h2

theorem seed4749 (r : Model) : Yes (asgn r) (seeds 4749) :=
  moveClause r 4749 (sparseMask 0x11f0ba1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1490 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed4750 (r : Model) : Yes (asgn r) (seeds 4750) :=
  moveClause r 4750 (sparseMask 0x440ba1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1490 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4751 (r : Model) : Yes (asgn r) (seeds 4751) :=
  moveClause r 4751 (sparseMask 0x15e0ba1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1490 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed4752 (r : Model) : Yes (asgn r) (seeds 4752) :=
  moveClause r 4752 (sparseMask 0x1230ba3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1491 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed4753 (r : Model) : Yes (asgn r) (seeds 4753) :=
  moveClause r 4753 (sparseMask 0x4e0ba3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1491 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4754 (r : Model) : Yes (asgn r) (seeds 4754) :=
  moveClause r 4754 (sparseMask 0x1620ba3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1491 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed4755 (r : Model) : Yes (asgn r) (seeds 4755) :=
  moveClause r 4755 (sparseMask 0x1270ba5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1492 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed4756 (r : Model) : Yes (asgn r) (seeds 4756) :=
  moveClause r 4756 (sparseMask 0x580ba5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1492 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4757 (r : Model) : Yes (asgn r) (seeds 4757) :=
  moveClause r 4757 (sparseMask 0x1660ba5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1492 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed4758 (r : Model) : Yes (asgn r) (seeds 4758) :=
  moveClause r 4758 (sparseMask 0x12b0ba7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1493 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed4759 (r : Model) : Yes (asgn r) (seeds 4759) :=
  moveClause r 4759 (sparseMask 0x620ba7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1493 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4760 (r : Model) : Yes (asgn r) (seeds 4760) :=
  moveClause r 4760 (sparseMask 0x16a0ba7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1493 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed4762 (r : Model) : Yes (asgn r) (seeds 4762) :=
  moveClause r 4762 (sparseMask 0x69c0ba9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1494 r) rfl
  let h1 := pos h (eq847 r) rfl
  h1 h0.1

theorem seed4763 (r : Model) : Yes (asgn r) (seeds 4763) :=
  moveClause r 4763 (sparseMask 0x7700ba9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1494 r) rfl
  let h1 := pos h (eq953 r) rfl
  h1 h0.2

theorem seed4764 (r : Model) : Yes (asgn r) (seeds 4764) :=
  moveClause r 4764 (sparseMask 0x69b076f0baa) (by decide +kernel) fun h =>
  let h0 := pos h (eq1494 r) rfl
  let h1 := neg h (eq847 r) rfl
  let h2 := neg h (eq953 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4767 (r : Model) : Yes (asgn r) (seeds 4767) :=
  moveClause r 4767 (sparseMask 0x1230bab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1495 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed4768 (r : Model) : Yes (asgn r) (seeds 4768) :=
  moveClause r 4768 (sparseMask 0x4e0bab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1495 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4769 (r : Model) : Yes (asgn r) (seeds 4769) :=
  moveClause r 4769 (sparseMask 0x1840bab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1495 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed4770 (r : Model) : Yes (asgn r) (seeds 4770) :=
  moveClause r 4770 (sparseMask 0x1270bad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1496 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed4771 (r : Model) : Yes (asgn r) (seeds 4771) :=
  moveClause r 4771 (sparseMask 0x580bad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1496 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4772 (r : Model) : Yes (asgn r) (seeds 4772) :=
  moveClause r 4772 (sparseMask 0x620baf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1497 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4774 (r : Model) : Yes (asgn r) (seeds 4774) :=
  moveClause r 4774 (sparseMask 0x82e0bb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1498 r) rfl
  let h1 := pos h (eq1048 r) rfl
  h1 h0.2

theorem seed4775 (r : Model) : Yes (asgn r) (seeds 4775) :=
  moveClause r 4775 (sparseMask 0x6af082d0bb2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1498 r) rfl
  let h1 := neg h (eq857 r) rfl
  let h2 := neg h (eq1048 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4777 (r : Model) : Yes (asgn r) (seeds 4777) :=
  moveClause r 4777 (sparseMask 0x3101910613) (by decide +kernel) fun h =>
  let h0 := neg h (eq26 r) rfl
  let h1 := neg h (eq779 r) rfl
  let h2 := neg h (eq202 r) rfl
  r.q.triangle 0 5 8 h0 h1 h2

theorem seed4779 (r : Model) : Yes (asgn r) (seeds 4779) :=
  moveClause r 4779 (sparseMask 0x1270bb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1499 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed4780 (r : Model) : Yes (asgn r) (seeds 4780) :=
  moveClause r 4780 (sparseMask 0x580bb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1499 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4781 (r : Model) : Yes (asgn r) (seeds 4781) :=
  moveClause r 4781 (sparseMask 0x1a40bb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1499 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed4782 (r : Model) : Yes (asgn r) (seeds 4782) :=
  moveClause r 4782 (sparseMask 0x12b0bb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1500 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed4783 (r : Model) : Yes (asgn r) (seeds 4783) :=
  moveClause r 4783 (sparseMask 0x620bb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1500 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4784 (r : Model) : Yes (asgn r) (seeds 4784) :=
  moveClause r 4784 (sparseMask 0x1a80bb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1500 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed4786 (r : Model) : Yes (asgn r) (seeds 4786) :=
  moveClause r 4786 (sparseMask 0x6c20bb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1501 r) rfl
  let h1 := pos h (eq866 r) rfl
  h1 h0.1

theorem seed4787 (r : Model) : Yes (asgn r) (seeds 4787) :=
  moveClause r 4787 (sparseMask 0x8d60bb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1501 r) rfl
  let h1 := pos h (eq1132 r) rfl
  h1 h0.2

theorem seed4788 (r : Model) : Yes (asgn r) (seeds 4788) :=
  moveClause r 4788 (sparseMask 0x6c108d50bb8) (by decide +kernel) fun h =>
  let h0 := pos h (eq1501 r) rfl
  let h1 := neg h (eq866 r) rfl
  let h2 := neg h (eq1132 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4791 (r : Model) : Yes (asgn r) (seeds 4791) :=
  moveClause r 4791 (sparseMask 0x12b0bb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1502 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed4792 (r : Model) : Yes (asgn r) (seeds 4792) :=
  moveClause r 4792 (sparseMask 0x620bb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1502 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4793 (r : Model) : Yes (asgn r) (seeds 4793) :=
  moveClause r 4793 (sparseMask 0x1be0bb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1502 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed4795 (r : Model) : Yes (asgn r) (seeds 4795) :=
  moveClause r 4795 (sparseMask 0x9580bbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1503 r) rfl
  let h1 := pos h (eq1197 r) rfl
  h1 h0.2

theorem seed4796 (r : Model) : Yes (asgn r) (seeds 4796) :=
  moveClause r 4796 (sparseMask 0x6d009570bbc) (by decide +kernel) fun h =>
  let h0 := pos h (eq1503 r) rfl
  let h1 := pos h (eq873 r) rfl
  let h2 := neg h (eq1197 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4801 (r : Model) : Yes (asgn r) (seeds 4801) :=
  moveClause r 4801 (sparseMask 0x5003b0283) (by decide +kernel) fun h =>
  let h0 := neg h (eq31 r) rfl
  let h1 := neg h (eq323 r) rfl
  let h2 := neg h (eq4 r) rfl
  r.q.triangle 0 6 1 h0 h1 h2

theorem seed4803 (r : Model) : Yes (asgn r) (seeds 4803) :=
  moveClause r 4803 (sparseMask 0x2e0bbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1504 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed4804 (r : Model) : Yes (asgn r) (seeds 4804) :=
  moveClause r 4804 (sparseMask 0x420bbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1505 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed4805 (r : Model) : Yes (asgn r) (seeds 4805) :=
  moveClause r 4805 (sparseMask 0x4c0bc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1506 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed4806 (r : Model) : Yes (asgn r) (seeds 4806) :=
  moveClause r 4806 (sparseMask 0x4e0bc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1506 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.2

theorem seed4807 (r : Model) : Yes (asgn r) (seeds 4807) :=
  moveClause r 4807 (sparseMask 0x560bc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1507 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed4808 (r : Model) : Yes (asgn r) (seeds 4808) :=
  moveClause r 4808 (sparseMask 0x580bc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1507 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.2

theorem seed4809 (r : Model) : Yes (asgn r) (seeds 4809) :=
  moveClause r 4809 (sparseMask 0x1570bc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1508 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed4810 (r : Model) : Yes (asgn r) (seeds 4810) :=
  moveClause r 4810 (sparseMask 0x600bc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1508 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed4811 (r : Model) : Yes (asgn r) (seeds 4811) :=
  moveClause r 4811 (sparseMask 0x620bc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1508 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.2

theorem seed4813 (r : Model) : Yes (asgn r) (seeds 4813) :=
  moveClause r 4813 (sparseMask 0x1470bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1509 r) rfl
  let h1 := neg h (eq165 r) rfl
  h0.1 h1

theorem seed4814 (r : Model) : Yes (asgn r) (seeds 4814) :=
  moveClause r 4814 (sparseMask 0x3a0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1509 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2

theorem seed4815 (r : Model) : Yes (asgn r) (seeds 4815) :=
  moveClause r 4815 (sparseMask 0x3901480bc8) (by decide +kernel) fun h =>
  let h0 := pos h (eq1509 r) rfl
  let h1 := pos h (eq165 r) rfl
  let h2 := neg h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4817 (r : Model) : Yes (asgn r) (seeds 4817) :=
  moveClause r 4817 (sparseMask 0x3b006f0391) (by decide +kernel) fun h =>
  let h0 := neg h (eq31 r) rfl
  let h1 := neg h (eq458 r) rfl
  let h2 := neg h (eq57 r) rfl
  r.q.triangle 0 6 2 h0 h1 h2

theorem seed4819 (r : Model) : Yes (asgn r) (seeds 4819) :=
  moveClause r 4819 (sparseMask 0x8c0bc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1510 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed4820 (r : Model) : Yes (asgn r) (seeds 4820) :=
  moveClause r 4820 (sparseMask 0x14b0bcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1511 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed4821 (r : Model) : Yes (asgn r) (seeds 4821) :=
  moveClause r 4821 (sparseMask 0x440bcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1511 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4822 (r : Model) : Yes (asgn r) (seeds 4822) :=
  moveClause r 4822 (sparseMask 0x940bcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1511 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed4823 (r : Model) : Yes (asgn r) (seeds 4823) :=
  moveClause r 4823 (sparseMask 0x14f0bcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1512 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed4824 (r : Model) : Yes (asgn r) (seeds 4824) :=
  moveClause r 4824 (sparseMask 0x4e0bcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1512 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4825 (r : Model) : Yes (asgn r) (seeds 4825) :=
  moveClause r 4825 (sparseMask 0x980bcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1512 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.2

theorem seed4826 (r : Model) : Yes (asgn r) (seeds 4826) :=
  moveClause r 4826 (sparseMask 0x580bcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1513 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4827 (r : Model) : Yes (asgn r) (seeds 4827) :=
  moveClause r 4827 (sparseMask 0x9c0bcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1513 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.2

theorem seed4828 (r : Model) : Yes (asgn r) (seeds 4828) :=
  moveClause r 4828 (sparseMask 0x1570bd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1514 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed4829 (r : Model) : Yes (asgn r) (seeds 4829) :=
  moveClause r 4829 (sparseMask 0x620bd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1514 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4830 (r : Model) : Yes (asgn r) (seeds 4830) :=
  moveClause r 4830 (sparseMask 0xa00bd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1514 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.2

theorem seed4833 (r : Model) : Yes (asgn r) (seeds 4833) :=
  moveClause r 4833 (sparseMask 0x3b00a90499) (by decide +kernel) fun h =>
  let h0 := neg h (eq31 r) rfl
  let h1 := neg h (eq590 r) rfl
  let h2 := neg h (eq86 r) rfl
  r.q.triangle 0 6 3 h0 h1 h2

theorem seed4835 (r : Model) : Yes (asgn r) (seeds 4835) :=
  moveClause r 4835 (sparseMask 0xc60bd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1515 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed4836 (r : Model) : Yes (asgn r) (seeds 4836) :=
  moveClause r 4836 (sparseMask 0x440bd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1516 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4837 (r : Model) : Yes (asgn r) (seeds 4837) :=
  moveClause r 4837 (sparseMask 0xce0bd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1516 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed4838 (r : Model) : Yes (asgn r) (seeds 4838) :=
  moveClause r 4838 (sparseMask 0x4e0bd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1517 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4839 (r : Model) : Yes (asgn r) (seeds 4839) :=
  moveClause r 4839 (sparseMask 0xd20bd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1517 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed4840 (r : Model) : Yes (asgn r) (seeds 4840) :=
  moveClause r 4840 (sparseMask 0x580bd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1518 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4841 (r : Model) : Yes (asgn r) (seeds 4841) :=
  moveClause r 4841 (sparseMask 0xd60bd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1518 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed4842 (r : Model) : Yes (asgn r) (seeds 4842) :=
  moveClause r 4842 (sparseMask 0x1570bdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1519 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed4843 (r : Model) : Yes (asgn r) (seeds 4843) :=
  moveClause r 4843 (sparseMask 0x620bdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1519 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4846 (r : Model) : Yes (asgn r) (seeds 4846) :=
  moveClause r 4846 (sparseMask 0x3b00e3059b) (by decide +kernel) fun h =>
  let h0 := neg h (eq31 r) rfl
  let h1 := neg h (eq719 r) rfl
  let h2 := neg h (eq115 r) rfl
  r.q.triangle 0 6 4 h0 h1 h2

theorem seed4848 (r : Model) : Yes (asgn r) (seeds 4848) :=
  moveClause r 4848 (sparseMask 0x11b0bdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1520 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed4849 (r : Model) : Yes (asgn r) (seeds 4849) :=
  moveClause r 4849 (sparseMask 0x300bdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1520 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.1

theorem seed4850 (r : Model) : Yes (asgn r) (seeds 4850) :=
  moveClause r 4850 (sparseMask 0x14b0bdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1521 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed4851 (r : Model) : Yes (asgn r) (seeds 4851) :=
  moveClause r 4851 (sparseMask 0x440bdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1521 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4852 (r : Model) : Yes (asgn r) (seeds 4852) :=
  moveClause r 4852 (sparseMask 0x1080bdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1521 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed4853 (r : Model) : Yes (asgn r) (seeds 4853) :=
  moveClause r 4853 (sparseMask 0x14f0be1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1522 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed4854 (r : Model) : Yes (asgn r) (seeds 4854) :=
  moveClause r 4854 (sparseMask 0x4e0be1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1522 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4855 (r : Model) : Yes (asgn r) (seeds 4855) :=
  moveClause r 4855 (sparseMask 0x10c0be1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1522 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed4856 (r : Model) : Yes (asgn r) (seeds 4856) :=
  moveClause r 4856 (sparseMask 0x580be3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1523 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4857 (r : Model) : Yes (asgn r) (seeds 4857) :=
  moveClause r 4857 (sparseMask 0x1100be3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1523 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed4858 (r : Model) : Yes (asgn r) (seeds 4858) :=
  moveClause r 4858 (sparseMask 0x1570be5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1524 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed4859 (r : Model) : Yes (asgn r) (seeds 4859) :=
  moveClause r 4859 (sparseMask 0x620be5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1524 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

end ElevenFiveSAT
