import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed18720 (r : Model) : Yes (asgn r) (seeds 18720) :=
  moveClause r 18720 (sparseMask 0x280f2811) (by decide +kernel) fun h =>
  let h0 := neg h (eq5409 r) rfl
  let h1 := neg h (eq5408 r) rfl
  h0.1 h1

theorem seed18721 (r : Model) : Yes (asgn r) (seeds 18721) :=
  moveClause r 18721 (sparseMask 0xb232811) (by decide +kernel) fun h =>
  let h0 := neg h (eq5409 r) rfl
  let h1 := neg h (eq1427 r) rfl
  h0.2.1 h1

theorem seed18722 (r : Model) : Yes (asgn r) (seeds 18722) :=
  moveClause r 18722 (sparseMask 0x5212811) (by decide +kernel) fun h =>
  let h0 := neg h (eq5409 r) rfl
  let h1 := neg h (eq658 r) rfl
  h0.2.2 h1

theorem seed18723 (r : Model) : Yes (asgn r) (seeds 18723) :=
  moveClause r 18723 (sparseMask 0x5220b2428102812) (by decide +kernel) fun h =>
  let h0 := pos h (eq5409 r) rfl
  let h1 := pos h (eq5408 r) rfl
  let h2 := pos h (eq1427 r) rfl
  let h3 := pos h (eq658 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18724 (r : Model) : Yes (asgn r) (seeds 18724) :=
  moveClause r 18724 (sparseMask 0x1272813) (by decide +kernel) fun h =>
  let h0 := neg h (eq5410 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed18725 (r : Model) : Yes (asgn r) (seeds 18725) :=
  moveClause r 18725 (sparseMask 0x2f2813) (by decide +kernel) fun h =>
  let h0 := neg h (eq5410 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.2 h1

theorem seed18726 (r : Model) : Yes (asgn r) (seeds 18726) :=
  moveClause r 18726 (sparseMask 0x3001282814) (by decide +kernel) fun h =>
  let h0 := pos h (eq5410 r) rfl
  let h1 := pos h (eq149 r) rfl
  let h2 := pos h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18727 (r : Model) : Yes (asgn r) (seeds 18727) :=
  moveClause r 18727 (sparseMask 0x28132815) (by decide +kernel) fun h =>
  let h0 := neg h (eq5411 r) rfl
  let h1 := neg h (eq5410 r) rfl
  h0.1 h1

theorem seed18728 (r : Model) : Yes (asgn r) (seeds 18728) :=
  moveClause r 18728 (sparseMask 0xb812815) (by decide +kernel) fun h =>
  let h0 := neg h (eq5411 r) rfl
  let h1 := neg h (eq1474 r) rfl
  h0.2.1 h1

theorem seed18729 (r : Model) : Yes (asgn r) (seeds 18729) :=
  moveClause r 18729 (sparseMask 0x61b2815) (by decide +kernel) fun h =>
  let h0 := neg h (eq5411 r) rfl
  let h1 := neg h (eq783 r) rfl
  h0.2.2 h1

theorem seed18730 (r : Model) : Yes (asgn r) (seeds 18730) :=
  moveClause r 18730 (sparseMask 0x61c0b8228142816) (by decide +kernel) fun h =>
  let h0 := pos h (eq5411 r) rfl
  let h1 := pos h (eq5410 r) rfl
  let h2 := pos h (eq1474 r) rfl
  let h3 := pos h (eq783 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18731 (r : Model) : Yes (asgn r) (seeds 18731) :=
  moveClause r 18731 (sparseMask 0x1532817) (by decide +kernel) fun h =>
  let h0 := neg h (eq5412 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed18732 (r : Model) : Yes (asgn r) (seeds 18732) :=
  moveClause r 18732 (sparseMask 0x392817) (by decide +kernel) fun h =>
  let h0 := neg h (eq5412 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.2 h1

theorem seed18733 (r : Model) : Yes (asgn r) (seeds 18733) :=
  moveClause r 18733 (sparseMask 0x3a01542818) (by decide +kernel) fun h =>
  let h0 := pos h (eq5412 r) rfl
  let h1 := pos h (eq171 r) rfl
  let h2 := pos h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18734 (r : Model) : Yes (asgn r) (seeds 18734) :=
  moveClause r 18734 (sparseMask 0x28172819) (by decide +kernel) fun h =>
  let h0 := neg h (eq5413 r) rfl
  let h1 := neg h (eq5412 r) rfl
  h0.1 h1

theorem seed18735 (r : Model) : Yes (asgn r) (seeds 18735) :=
  moveClause r 18735 (sparseMask 0xbc72819) (by decide +kernel) fun h =>
  let h0 := neg h (eq5413 r) rfl
  let h1 := neg h (eq1509 r) rfl
  h0.2.1 h1

theorem seed18736 (r : Model) : Yes (asgn r) (seeds 18736) :=
  moveClause r 18736 (sparseMask 0x6f92819) (by decide +kernel) fun h =>
  let h0 := neg h (eq5413 r) rfl
  let h1 := neg h (eq894 r) rfl
  h0.2.2 h1

theorem seed18737 (r : Model) : Yes (asgn r) (seeds 18737) :=
  moveClause r 18737 (sparseMask 0x6fa0bc82818281a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5413 r) rfl
  let h1 := pos h (eq5412 r) rfl
  let h2 := pos h (eq1509 r) rfl
  let h3 := pos h (eq894 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18738 (r : Model) : Yes (asgn r) (seeds 18738) :=
  moveClause r 18738 (sparseMask 0x179281b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5414 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed18739 (r : Model) : Yes (asgn r) (seeds 18739) :=
  moveClause r 18739 (sparseMask 0x43281b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5414 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.2 h1

theorem seed18740 (r : Model) : Yes (asgn r) (seeds 18740) :=
  moveClause r 18740 (sparseMask 0x44017a281c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5414 r) rfl
  let h1 := pos h (eq190 r) rfl
  let h2 := pos h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18741 (r : Model) : Yes (asgn r) (seeds 18741) :=
  moveClause r 18741 (sparseMask 0x281b281d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5415 r) rfl
  let h1 := neg h (eq5414 r) rfl
  h0.1 h1

theorem seed18742 (r : Model) : Yes (asgn r) (seeds 18742) :=
  moveClause r 18742 (sparseMask 0xc0b281d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5415 r) rfl
  let h1 := neg h (eq1543 r) rfl
  h0.2.1 h1

theorem seed18743 (r : Model) : Yes (asgn r) (seeds 18743) :=
  moveClause r 18743 (sparseMask 0x7c1281d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5415 r) rfl
  let h1 := neg h (eq994 r) rfl
  h0.2.2 h1

theorem seed18744 (r : Model) : Yes (asgn r) (seeds 18744) :=
  moveClause r 18744 (sparseMask 0x7c20c0c281c281e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5415 r) rfl
  let h1 := pos h (eq5414 r) rfl
  let h2 := pos h (eq1543 r) rfl
  let h3 := pos h (eq994 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18745 (r : Model) : Yes (asgn r) (seeds 18745) :=
  moveClause r 18745 (sparseMask 0x199281f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5416 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed18746 (r : Model) : Yes (asgn r) (seeds 18746) :=
  moveClause r 18746 (sparseMask 0x4d281f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5416 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.2 h1

theorem seed18747 (r : Model) : Yes (asgn r) (seeds 18747) :=
  moveClause r 18747 (sparseMask 0x4e019a2820) (by decide +kernel) fun h =>
  let h0 := pos h (eq5416 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18748 (r : Model) : Yes (asgn r) (seeds 18748) :=
  moveClause r 18748 (sparseMask 0x281f2821) (by decide +kernel) fun h =>
  let h0 := neg h (eq5417 r) rfl
  let h1 := neg h (eq5416 r) rfl
  h0.1 h1

theorem seed18749 (r : Model) : Yes (asgn r) (seeds 18749) :=
  moveClause r 18749 (sparseMask 0xc4d2821) (by decide +kernel) fun h =>
  let h0 := neg h (eq5417 r) rfl
  let h1 := neg h (eq1576 r) rfl
  h0.2.1 h1

theorem seed18750 (r : Model) : Yes (asgn r) (seeds 18750) :=
  moveClause r 18750 (sparseMask 0x8732821) (by decide +kernel) fun h =>
  let h0 := neg h (eq5417 r) rfl
  let h1 := neg h (eq1083 r) rfl
  h0.2.2 h1

theorem seed18751 (r : Model) : Yes (asgn r) (seeds 18751) :=
  moveClause r 18751 (sparseMask 0x8740c4e28202822) (by decide +kernel) fun h =>
  let h0 := pos h (eq5417 r) rfl
  let h1 := pos h (eq5416 r) rfl
  let h2 := pos h (eq1576 r) rfl
  let h3 := pos h (eq1083 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18752 (r : Model) : Yes (asgn r) (seeds 18752) :=
  moveClause r 18752 (sparseMask 0x6201b82824) (by decide +kernel) fun h =>
  let h0 := pos h (eq5418 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq50 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18753 (r : Model) : Yes (asgn r) (seeds 18753) :=
  moveClause r 18753 (sparseMask 0x28232825) (by decide +kernel) fun h =>
  let h0 := neg h (eq5419 r) rfl
  let h1 := neg h (eq5418 r) rfl
  h0.1 h1

theorem seed18754 (r : Model) : Yes (asgn r) (seeds 18754) :=
  moveClause r 18754 (sparseMask 0xccb2825) (by decide +kernel) fun h =>
  let h0 := neg h (eq5419 r) rfl
  let h1 := neg h (eq1639 r) rfl
  h0.2.1 h1

theorem seed18755 (r : Model) : Yes (asgn r) (seeds 18755) :=
  moveClause r 18755 (sparseMask 0x9812825) (by decide +kernel) fun h =>
  let h0 := neg h (eq5419 r) rfl
  let h1 := neg h (eq1218 r) rfl
  h0.2.2 h1

theorem seed18757 (r : Model) : Yes (asgn r) (seeds 18757) :=
  moveClause r 18757 (sparseMask 0x9e12827) (by decide +kernel) fun h =>
  let h0 := neg h (eq5421 r) rfl
  let h1 := neg h (eq1266 r) rfl
  h0.2.1 h1

theorem seed18758 (r : Model) : Yes (asgn r) (seeds 18758) :=
  moveClause r 18758 (sparseMask 0x1fd2827) (by decide +kernel) fun h =>
  let h0 := neg h (eq5421 r) rfl
  let h1 := neg h (eq256 r) rfl
  h0.2.2 h1

theorem seed18759 (r : Model) : Yes (asgn r) (seeds 18759) :=
  moveClause r 18759 (sparseMask 0x6e0086282a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5422 r) rfl
  let h1 := pos h (eq68 r) rfl
  let h2 := pos h (eq56 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18760 (r : Model) : Yes (asgn r) (seeds 18760) :=
  moveClause r 18760 (sparseMask 0x2829282b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5423 r) rfl
  let h1 := neg h (eq5422 r) rfl
  h0.1 h1

theorem seed18761 (r : Model) : Yes (asgn r) (seeds 18761) :=
  moveClause r 18761 (sparseMask 0xa5d282b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5423 r) rfl
  let h1 := neg h (eq1328 r) rfl
  h0.2.1 h1

theorem seed18762 (r : Model) : Yes (asgn r) (seeds 18762) :=
  moveClause r 18762 (sparseMask 0x311282b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5423 r) rfl
  let h1 := neg h (eq394 r) rfl
  h0.2.2 h1

theorem seed18763 (r : Model) : Yes (asgn r) (seeds 18763) :=
  moveClause r 18763 (sparseMask 0xa800c0282e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5424 r) rfl
  let h1 := pos h (eq97 r) rfl
  let h2 := pos h (eq85 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18764 (r : Model) : Yes (asgn r) (seeds 18764) :=
  moveClause r 18764 (sparseMask 0x282d282f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5425 r) rfl
  let h1 := neg h (eq5424 r) rfl
  h0.1 h1

theorem seed18765 (r : Model) : Yes (asgn r) (seeds 18765) :=
  moveClause r 18765 (sparseMask 0xac1282f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5425 r) rfl
  let h1 := neg h (eq1378 r) rfl
  h0.2.1 h1

theorem seed18766 (r : Model) : Yes (asgn r) (seeds 18766) :=
  moveClause r 18766 (sparseMask 0x41f282f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5425 r) rfl
  let h1 := neg h (eq529 r) rfl
  h0.2.2 h1

theorem seed18767 (r : Model) : Yes (asgn r) (seeds 18767) :=
  moveClause r 18767 (sparseMask 0xe200fa2832) (by decide +kernel) fun h =>
  let h0 := pos h (eq5426 r) rfl
  let h1 := pos h (eq126 r) rfl
  let h2 := pos h (eq114 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18768 (r : Model) : Yes (asgn r) (seeds 18768) :=
  moveClause r 18768 (sparseMask 0x28312833) (by decide +kernel) fun h =>
  let h0 := neg h (eq5427 r) rfl
  let h1 := neg h (eq5426 r) rfl
  h0.1 h1

theorem seed18769 (r : Model) : Yes (asgn r) (seeds 18769) :=
  moveClause r 18769 (sparseMask 0xb232833) (by decide +kernel) fun h =>
  let h0 := neg h (eq5427 r) rfl
  let h1 := neg h (eq1427 r) rfl
  h0.2.1 h1

theorem seed18770 (r : Model) : Yes (asgn r) (seeds 18770) :=
  moveClause r 18770 (sparseMask 0x5272833) (by decide +kernel) fun h =>
  let h0 := neg h (eq5427 r) rfl
  let h1 := neg h (eq661 r) rfl
  h0.2.2 h1

theorem seed18771 (r : Model) : Yes (asgn r) (seeds 18771) :=
  moveClause r 18771 (sparseMask 0x12b2835) (by decide +kernel) fun h =>
  let h0 := neg h (eq5428 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed18772 (r : Model) : Yes (asgn r) (seeds 18772) :=
  moveClause r 18772 (sparseMask 0x30012c2836) (by decide +kernel) fun h =>
  let h0 := pos h (eq5428 r) rfl
  let h1 := pos h (eq151 r) rfl
  let h2 := pos h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18773 (r : Model) : Yes (asgn r) (seeds 18773) :=
  moveClause r 18773 (sparseMask 0x28352837) (by decide +kernel) fun h =>
  let h0 := neg h (eq5429 r) rfl
  let h1 := neg h (eq5428 r) rfl
  h0.1 h1

theorem seed18774 (r : Model) : Yes (asgn r) (seeds 18774) :=
  moveClause r 18774 (sparseMask 0xb812837) (by decide +kernel) fun h =>
  let h0 := neg h (eq5429 r) rfl
  let h1 := neg h (eq1474 r) rfl
  h0.2.1 h1

theorem seed18775 (r : Model) : Yes (asgn r) (seeds 18775) :=
  moveClause r 18775 (sparseMask 0x6212837) (by decide +kernel) fun h =>
  let h0 := neg h (eq5429 r) rfl
  let h1 := neg h (eq786 r) rfl
  h0.2.2 h1

theorem seed18776 (r : Model) : Yes (asgn r) (seeds 18776) :=
  moveClause r 18776 (sparseMask 0x6220b8228362838) (by decide +kernel) fun h =>
  let h0 := pos h (eq5429 r) rfl
  let h1 := pos h (eq5428 r) rfl
  let h2 := pos h (eq1474 r) rfl
  let h3 := pos h (eq786 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18777 (r : Model) : Yes (asgn r) (seeds 18777) :=
  moveClause r 18777 (sparseMask 0x3a0158283a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5430 r) rfl
  let h1 := pos h (eq173 r) rfl
  let h2 := pos h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18778 (r : Model) : Yes (asgn r) (seeds 18778) :=
  moveClause r 18778 (sparseMask 0x2839283b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5431 r) rfl
  let h1 := neg h (eq5430 r) rfl
  h0.1 h1

theorem seed18779 (r : Model) : Yes (asgn r) (seeds 18779) :=
  moveClause r 18779 (sparseMask 0xbc7283b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5431 r) rfl
  let h1 := neg h (eq1509 r) rfl
  h0.2.1 h1

theorem seed18780 (r : Model) : Yes (asgn r) (seeds 18780) :=
  moveClause r 18780 (sparseMask 0x6ff283b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5431 r) rfl
  let h1 := neg h (eq897 r) rfl
  h0.2.2 h1

theorem seed18781 (r : Model) : Yes (asgn r) (seeds 18781) :=
  moveClause r 18781 (sparseMask 0x17d283d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5432 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed18782 (r : Model) : Yes (asgn r) (seeds 18782) :=
  moveClause r 18782 (sparseMask 0x44017e283e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5432 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18783 (r : Model) : Yes (asgn r) (seeds 18783) :=
  moveClause r 18783 (sparseMask 0x283d283f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5433 r) rfl
  let h1 := neg h (eq5432 r) rfl
  h0.1 h1

theorem seed18784 (r : Model) : Yes (asgn r) (seeds 18784) :=
  moveClause r 18784 (sparseMask 0xc0b283f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5433 r) rfl
  let h1 := neg h (eq1543 r) rfl
  h0.2.1 h1

theorem seed18785 (r : Model) : Yes (asgn r) (seeds 18785) :=
  moveClause r 18785 (sparseMask 0x7c7283f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5433 r) rfl
  let h1 := neg h (eq997 r) rfl
  h0.2.2 h1

theorem seed18786 (r : Model) : Yes (asgn r) (seeds 18786) :=
  moveClause r 18786 (sparseMask 0x7c80c0c283e2840) (by decide +kernel) fun h =>
  let h0 := pos h (eq5433 r) rfl
  let h1 := pos h (eq5432 r) rfl
  let h2 := pos h (eq1543 r) rfl
  let h3 := pos h (eq997 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18787 (r : Model) : Yes (asgn r) (seeds 18787) :=
  moveClause r 18787 (sparseMask 0x4e019e2842) (by decide +kernel) fun h =>
  let h0 := pos h (eq5434 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18788 (r : Model) : Yes (asgn r) (seeds 18788) :=
  moveClause r 18788 (sparseMask 0x28412843) (by decide +kernel) fun h =>
  let h0 := neg h (eq5435 r) rfl
  let h1 := neg h (eq5434 r) rfl
  h0.1 h1

theorem seed18789 (r : Model) : Yes (asgn r) (seeds 18789) :=
  moveClause r 18789 (sparseMask 0xc4d2843) (by decide +kernel) fun h =>
  let h0 := neg h (eq5435 r) rfl
  let h1 := neg h (eq1576 r) rfl
  h0.2.1 h1

theorem seed18790 (r : Model) : Yes (asgn r) (seeds 18790) :=
  moveClause r 18790 (sparseMask 0x8792843) (by decide +kernel) fun h =>
  let h0 := neg h (eq5435 r) rfl
  let h1 := neg h (eq1086 r) rfl
  h0.2.2 h1

theorem seed18791 (r : Model) : Yes (asgn r) (seeds 18791) :=
  moveClause r 18791 (sparseMask 0x5801b82846) (by decide +kernel) fun h =>
  let h0 := pos h (eq5436 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq45 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18792 (r : Model) : Yes (asgn r) (seeds 18792) :=
  moveClause r 18792 (sparseMask 0x28452847) (by decide +kernel) fun h =>
  let h0 := neg h (eq5437 r) rfl
  let h1 := neg h (eq5436 r) rfl
  h0.1 h1

theorem seed18793 (r : Model) : Yes (asgn r) (seeds 18793) :=
  moveClause r 18793 (sparseMask 0xc8d2847) (by decide +kernel) fun h =>
  let h0 := neg h (eq5437 r) rfl
  let h1 := neg h (eq1608 r) rfl
  h0.2.1 h1

theorem seed18794 (r : Model) : Yes (asgn r) (seeds 18794) :=
  moveClause r 18794 (sparseMask 0x90f2847) (by decide +kernel) fun h =>
  let h0 := neg h (eq5437 r) rfl
  let h1 := neg h (eq1161 r) rfl
  h0.2.2 h1

theorem seed18796 (r : Model) : Yes (asgn r) (seeds 18796) :=
  moveClause r 18796 (sparseMask 0x6d2849) (by decide +kernel) fun h =>
  let h0 := neg h (eq5438 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.1 h1

theorem seed18797 (r : Model) : Yes (asgn r) (seeds 18797) :=
  moveClause r 18797 (sparseMask 0xa4f284b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5439 r) rfl
  let h1 := neg h (eq1321 r) rfl
  h0.2.1 h1

theorem seed18798 (r : Model) : Yes (asgn r) (seeds 18798) :=
  moveClause r 18798 (sparseMask 0x9d1284b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5439 r) rfl
  let h1 := neg h (eq1258 r) rfl
  h0.2.2 h1

theorem seed18799 (r : Model) : Yes (asgn r) (seeds 18799) :=
  moveClause r 18799 (sparseMask 0x9d20a50284a284c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5439 r) rfl
  let h1 := pos h (eq5438 r) rfl
  let h2 := pos h (eq1321 r) rfl
  let h3 := pos h (eq1258 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18800 (r : Model) : Yes (asgn r) (seeds 18800) :=
  moveClause r 18800 (sparseMask 0x335284d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5440 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.1 h1

theorem seed18801 (r : Model) : Yes (asgn r) (seeds 18801) :=
  moveClause r 18801 (sparseMask 0x227284d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5440 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.2 h1

theorem seed18802 (r : Model) : Yes (asgn r) (seeds 18802) :=
  moveClause r 18802 (sparseMask 0x2280336284e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5440 r) rfl
  let h1 := pos h (eq412 r) rfl
  let h2 := pos h (eq277 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18803 (r : Model) : Yes (asgn r) (seeds 18803) :=
  moveClause r 18803 (sparseMask 0x284d284f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5441 r) rfl
  let h1 := neg h (eq5440 r) rfl
  h0.1 h1

theorem seed18804 (r : Model) : Yes (asgn r) (seeds 18804) :=
  moveClause r 18804 (sparseMask 0xa6d284f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5441 r) rfl
  let h1 := neg h (eq1336 r) rfl
  h0.2.1 h1

theorem seed18805 (r : Model) : Yes (asgn r) (seeds 18805) :=
  moveClause r 18805 (sparseMask 0x9f9284f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5441 r) rfl
  let h1 := neg h (eq1278 r) rfl
  h0.2.2 h1

theorem seed18806 (r : Model) : Yes (asgn r) (seeds 18806) :=
  moveClause r 18806 (sparseMask 0x9fa0a6e284e2850) (by decide +kernel) fun h =>
  let h0 := pos h (eq5441 r) rfl
  let h1 := pos h (eq5440 r) rfl
  let h2 := pos h (eq1336 r) rfl
  let h3 := pos h (eq1278 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18807 (r : Model) : Yes (asgn r) (seeds 18807) :=
  moveClause r 18807 (sparseMask 0x3572851) (by decide +kernel) fun h =>
  let h0 := neg h (eq5442 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed18808 (r : Model) : Yes (asgn r) (seeds 18808) :=
  moveClause r 18808 (sparseMask 0x2492851) (by decide +kernel) fun h =>
  let h0 := neg h (eq5442 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.2 h1

theorem seed18809 (r : Model) : Yes (asgn r) (seeds 18809) :=
  moveClause r 18809 (sparseMask 0x24a03582852) (by decide +kernel) fun h =>
  let h0 := pos h (eq5442 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := pos h (eq294 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18810 (r : Model) : Yes (asgn r) (seeds 18810) :=
  moveClause r 18810 (sparseMask 0x28512853) (by decide +kernel) fun h =>
  let h0 := neg h (eq5443 r) rfl
  let h1 := neg h (eq5442 r) rfl
  h0.1 h1

theorem seed18811 (r : Model) : Yes (asgn r) (seeds 18811) :=
  moveClause r 18811 (sparseMask 0xa7d2853) (by decide +kernel) fun h =>
  let h0 := neg h (eq5443 r) rfl
  let h1 := neg h (eq1344 r) rfl
  h0.2.1 h1

theorem seed18812 (r : Model) : Yes (asgn r) (seeds 18812) :=
  moveClause r 18812 (sparseMask 0xa0d2853) (by decide +kernel) fun h =>
  let h0 := neg h (eq5443 r) rfl
  let h1 := neg h (eq1288 r) rfl
  h0.2.2 h1

theorem seed18813 (r : Model) : Yes (asgn r) (seeds 18813) :=
  moveClause r 18813 (sparseMask 0xa0e0a7e28522854) (by decide +kernel) fun h =>
  let h0 := pos h (eq5443 r) rfl
  let h1 := pos h (eq5442 r) rfl
  let h2 := pos h (eq1344 r) rfl
  let h3 := pos h (eq1288 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18814 (r : Model) : Yes (asgn r) (seeds 18814) :=
  moveClause r 18814 (sparseMask 0x712855) (by decide +kernel) fun h =>
  let h0 := neg h (eq5444 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed18815 (r : Model) : Yes (asgn r) (seeds 18815) :=
  moveClause r 18815 (sparseMask 0x92855) (by decide +kernel) fun h =>
  let h0 := neg h (eq5444 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.2 h1

theorem seed18816 (r : Model) : Yes (asgn r) (seeds 18816) :=
  moveClause r 18816 (sparseMask 0xa00722856) (by decide +kernel) fun h =>
  let h0 := pos h (eq5444 r) rfl
  let h1 := pos h (eq58 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18817 (r : Model) : Yes (asgn r) (seeds 18817) :=
  moveClause r 18817 (sparseMask 0x28552857) (by decide +kernel) fun h =>
  let h0 := neg h (eq5445 r) rfl
  let h1 := neg h (eq5444 r) rfl
  h0.1 h1

theorem seed18818 (r : Model) : Yes (asgn r) (seeds 18818) :=
  moveClause r 18818 (sparseMask 0xa8b2857) (by decide +kernel) fun h =>
  let h0 := neg h (eq5445 r) rfl
  let h1 := neg h (eq1351 r) rfl
  h0.2.1 h1

theorem seed18819 (r : Model) : Yes (asgn r) (seeds 18819) :=
  moveClause r 18819 (sparseMask 0xa1d2857) (by decide +kernel) fun h =>
  let h0 := neg h (eq5445 r) rfl
  let h1 := neg h (eq1296 r) rfl
  h0.2.2 h1

theorem seed18820 (r : Model) : Yes (asgn r) (seeds 18820) :=
  moveClause r 18820 (sparseMask 0xa1e0a8c28562858) (by decide +kernel) fun h =>
  let h0 := pos h (eq5445 r) rfl
  let h1 := pos h (eq5444 r) rfl
  let h2 := pos h (eq1351 r) rfl
  let h3 := pos h (eq1296 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18821 (r : Model) : Yes (asgn r) (seeds 18821) :=
  moveClause r 18821 (sparseMask 0x752859) (by decide +kernel) fun h =>
  let h0 := neg h (eq5446 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed18822 (r : Model) : Yes (asgn r) (seeds 18822) :=
  moveClause r 18822 (sparseMask 0xf2859) (by decide +kernel) fun h =>
  let h0 := neg h (eq5446 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.2 h1

theorem seed18823 (r : Model) : Yes (asgn r) (seeds 18823) :=
  moveClause r 18823 (sparseMask 0x100076285a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5446 r) rfl
  let h1 := pos h (eq60 r) rfl
  let h2 := pos h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18824 (r : Model) : Yes (asgn r) (seeds 18824) :=
  moveClause r 18824 (sparseMask 0x2859285b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5447 r) rfl
  let h1 := neg h (eq5446 r) rfl
  h0.1 h1

theorem seed18825 (r : Model) : Yes (asgn r) (seeds 18825) :=
  moveClause r 18825 (sparseMask 0xa97285b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5447 r) rfl
  let h1 := neg h (eq1357 r) rfl
  h0.2.1 h1

theorem seed18826 (r : Model) : Yes (asgn r) (seeds 18826) :=
  moveClause r 18826 (sparseMask 0xa2b285b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5447 r) rfl
  let h1 := neg h (eq1303 r) rfl
  h0.2.2 h1

theorem seed18827 (r : Model) : Yes (asgn r) (seeds 18827) :=
  moveClause r 18827 (sparseMask 0xa2c0a98285a285c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5447 r) rfl
  let h1 := pos h (eq5446 r) rfl
  let h2 := pos h (eq1357 r) rfl
  let h3 := pos h (eq1303 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18828 (r : Model) : Yes (asgn r) (seeds 18828) :=
  moveClause r 18828 (sparseMask 0x79285d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5448 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed18829 (r : Model) : Yes (asgn r) (seeds 18829) :=
  moveClause r 18829 (sparseMask 0x15285d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5448 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.2 h1

theorem seed18830 (r : Model) : Yes (asgn r) (seeds 18830) :=
  moveClause r 18830 (sparseMask 0x16007a285e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5448 r) rfl
  let h1 := pos h (eq62 r) rfl
  let h2 := pos h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18831 (r : Model) : Yes (asgn r) (seeds 18831) :=
  moveClause r 18831 (sparseMask 0x285d285f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5449 r) rfl
  let h1 := neg h (eq5448 r) rfl
  h0.1 h1

theorem seed18832 (r : Model) : Yes (asgn r) (seeds 18832) :=
  moveClause r 18832 (sparseMask 0xaa1285f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5449 r) rfl
  let h1 := neg h (eq1362 r) rfl
  h0.2.1 h1

theorem seed18833 (r : Model) : Yes (asgn r) (seeds 18833) :=
  moveClause r 18833 (sparseMask 0xa37285f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5449 r) rfl
  let h1 := neg h (eq1309 r) rfl
  h0.2.2 h1

theorem seed18834 (r : Model) : Yes (asgn r) (seeds 18834) :=
  moveClause r 18834 (sparseMask 0xa380aa2285e2860) (by decide +kernel) fun h =>
  let h0 := pos h (eq5449 r) rfl
  let h1 := pos h (eq5448 r) rfl
  let h2 := pos h (eq1362 r) rfl
  let h3 := pos h (eq1309 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18835 (r : Model) : Yes (asgn r) (seeds 18835) :=
  moveClause r 18835 (sparseMask 0x7d2861) (by decide +kernel) fun h =>
  let h0 := neg h (eq5450 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed18836 (r : Model) : Yes (asgn r) (seeds 18836) :=
  moveClause r 18836 (sparseMask 0x1b2861) (by decide +kernel) fun h =>
  let h0 := neg h (eq5450 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.2 h1

theorem seed18837 (r : Model) : Yes (asgn r) (seeds 18837) :=
  moveClause r 18837 (sparseMask 0x1c007e2862) (by decide +kernel) fun h =>
  let h0 := pos h (eq5450 r) rfl
  let h1 := pos h (eq64 r) rfl
  let h2 := pos h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18838 (r : Model) : Yes (asgn r) (seeds 18838) :=
  moveClause r 18838 (sparseMask 0x28612863) (by decide +kernel) fun h =>
  let h0 := neg h (eq5451 r) rfl
  let h1 := neg h (eq5450 r) rfl
  h0.1 h1

theorem seed18839 (r : Model) : Yes (asgn r) (seeds 18839) :=
  moveClause r 18839 (sparseMask 0xaa92863) (by decide +kernel) fun h =>
  let h0 := neg h (eq5451 r) rfl
  let h1 := neg h (eq1366 r) rfl
  h0.2.1 h1

theorem seed18840 (r : Model) : Yes (asgn r) (seeds 18840) :=
  moveClause r 18840 (sparseMask 0xa412863) (by decide +kernel) fun h =>
  let h0 := neg h (eq5451 r) rfl
  let h1 := neg h (eq1314 r) rfl
  h0.2.2 h1

theorem seed18841 (r : Model) : Yes (asgn r) (seeds 18841) :=
  moveClause r 18841 (sparseMask 0xa420aaa28622864) (by decide +kernel) fun h =>
  let h0 := pos h (eq5451 r) rfl
  let h1 := pos h (eq5450 r) rfl
  let h2 := pos h (eq1366 r) rfl
  let h3 := pos h (eq1314 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18842 (r : Model) : Yes (asgn r) (seeds 18842) :=
  moveClause r 18842 (sparseMask 0x812865) (by decide +kernel) fun h =>
  let h0 := neg h (eq5452 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed18843 (r : Model) : Yes (asgn r) (seeds 18843) :=
  moveClause r 18843 (sparseMask 0x212865) (by decide +kernel) fun h =>
  let h0 := neg h (eq5452 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.2 h1

theorem seed18844 (r : Model) : Yes (asgn r) (seeds 18844) :=
  moveClause r 18844 (sparseMask 0x2200822866) (by decide +kernel) fun h =>
  let h0 := pos h (eq5452 r) rfl
  let h1 := pos h (eq66 r) rfl
  let h2 := pos h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18845 (r : Model) : Yes (asgn r) (seeds 18845) :=
  moveClause r 18845 (sparseMask 0x28652867) (by decide +kernel) fun h =>
  let h0 := neg h (eq5453 r) rfl
  let h1 := neg h (eq5452 r) rfl
  h0.1 h1

theorem seed18846 (r : Model) : Yes (asgn r) (seeds 18846) :=
  moveClause r 18846 (sparseMask 0xaaf2867) (by decide +kernel) fun h =>
  let h0 := neg h (eq5453 r) rfl
  let h1 := neg h (eq1369 r) rfl
  h0.2.1 h1

theorem seed18847 (r : Model) : Yes (asgn r) (seeds 18847) :=
  moveClause r 18847 (sparseMask 0xa492867) (by decide +kernel) fun h =>
  let h0 := neg h (eq5453 r) rfl
  let h1 := neg h (eq1318 r) rfl
  h0.2.2 h1

theorem seed18848 (r : Model) : Yes (asgn r) (seeds 18848) :=
  moveClause r 18848 (sparseMask 0xa4a0ab028662868) (by decide +kernel) fun h =>
  let h0 := pos h (eq5453 r) rfl
  let h1 := pos h (eq5452 r) rfl
  let h2 := pos h (eq1369 r) rfl
  let h3 := pos h (eq1318 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18849 (r : Model) : Yes (asgn r) (seeds 18849) :=
  moveClause r 18849 (sparseMask 0x852869) (by decide +kernel) fun h =>
  let h0 := neg h (eq5454 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed18850 (r : Model) : Yes (asgn r) (seeds 18850) :=
  moveClause r 18850 (sparseMask 0x272869) (by decide +kernel) fun h =>
  let h0 := neg h (eq5454 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.2 h1

theorem seed18851 (r : Model) : Yes (asgn r) (seeds 18851) :=
  moveClause r 18851 (sparseMask 0x280086286a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5454 r) rfl
  let h1 := pos h (eq68 r) rfl
  let h2 := pos h (eq21 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18852 (r : Model) : Yes (asgn r) (seeds 18852) :=
  moveClause r 18852 (sparseMask 0x2869286b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5455 r) rfl
  let h1 := neg h (eq5454 r) rfl
  h0.1 h1

theorem seed18853 (r : Model) : Yes (asgn r) (seeds 18853) :=
  moveClause r 18853 (sparseMask 0xab3286b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5455 r) rfl
  let h1 := neg h (eq1371 r) rfl
  h0.2.1 h1

theorem seed18854 (r : Model) : Yes (asgn r) (seeds 18854) :=
  moveClause r 18854 (sparseMask 0xa4d286b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5455 r) rfl
  let h1 := neg h (eq1320 r) rfl
  h0.2.2 h1

theorem seed18855 (r : Model) : Yes (asgn r) (seeds 18855) :=
  moveClause r 18855 (sparseMask 0xa4e0ab4286a286c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5455 r) rfl
  let h1 := pos h (eq5454 r) rfl
  let h2 := pos h (eq1371 r) rfl
  let h3 := pos h (eq1320 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18857 (r : Model) : Yes (asgn r) (seeds 18857) :=
  moveClause r 18857 (sparseMask 0x3286d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5456 r) rfl
  let h1 := neg h (eq3 r) rfl
  h0.2 h1

theorem seed18858 (r : Model) : Yes (asgn r) (seeds 18858) :=
  moveClause r 18858 (sparseMask 0xa4f286f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5457 r) rfl
  let h1 := neg h (eq1321 r) rfl
  h0.2.1 h1

theorem seed18859 (r : Model) : Yes (asgn r) (seeds 18859) :=
  moveClause r 18859 (sparseMask 0x9e9286f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5457 r) rfl
  let h1 := neg h (eq1270 r) rfl
  h0.2.2 h1

theorem seed18860 (r : Model) : Yes (asgn r) (seeds 18860) :=
  moveClause r 18860 (sparseMask 0x9ea0a50286e2870) (by decide +kernel) fun h =>
  let h0 := pos h (eq5457 r) rfl
  let h1 := pos h (eq5456 r) rfl
  let h2 := pos h (eq1321 r) rfl
  let h3 := pos h (eq1270 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18861 (r : Model) : Yes (asgn r) (seeds 18861) :=
  moveClause r 18861 (sparseMask 0x2052871) (by decide +kernel) fun h =>
  let h0 := neg h (eq5458 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.2 h1

theorem seed18862 (r : Model) : Yes (asgn r) (seeds 18862) :=
  moveClause r 18862 (sparseMask 0x20603362872) (by decide +kernel) fun h =>
  let h0 := pos h (eq5458 r) rfl
  let h1 := pos h (eq412 r) rfl
  let h2 := pos h (eq260 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18863 (r : Model) : Yes (asgn r) (seeds 18863) :=
  moveClause r 18863 (sparseMask 0x28712873) (by decide +kernel) fun h =>
  let h0 := neg h (eq5459 r) rfl
  let h1 := neg h (eq5458 r) rfl
  h0.1 h1

theorem seed18864 (r : Model) : Yes (asgn r) (seeds 18864) :=
  moveClause r 18864 (sparseMask 0x9e32873) (by decide +kernel) fun h =>
  let h0 := neg h (eq5459 r) rfl
  let h1 := neg h (eq1267 r) rfl
  h0.2.2 h1

theorem seed18865 (r : Model) : Yes (asgn r) (seeds 18865) :=
  moveClause r 18865 (sparseMask 0x9e40ad228722874) (by decide +kernel) fun h =>
  let h0 := pos h (eq5459 r) rfl
  let h1 := pos h (eq5458 r) rfl
  let h2 := pos h (eq1386 r) rfl
  let h3 := pos h (eq1267 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18866 (r : Model) : Yes (asgn r) (seeds 18866) :=
  moveClause r 18866 (sparseMask 0x45f2875) (by decide +kernel) fun h =>
  let h0 := neg h (eq5460 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed18867 (r : Model) : Yes (asgn r) (seeds 18867) :=
  moveClause r 18867 (sparseMask 0x2492875) (by decide +kernel) fun h =>
  let h0 := neg h (eq5460 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.2 h1

theorem seed18868 (r : Model) : Yes (asgn r) (seeds 18868) :=
  moveClause r 18868 (sparseMask 0x24a04602876) (by decide +kernel) fun h =>
  let h0 := pos h (eq5460 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq294 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18869 (r : Model) : Yes (asgn r) (seeds 18869) :=
  moveClause r 18869 (sparseMask 0x28752877) (by decide +kernel) fun h =>
  let h0 := neg h (eq5461 r) rfl
  let h1 := neg h (eq5460 r) rfl
  h0.1 h1

theorem seed18870 (r : Model) : Yes (asgn r) (seeds 18870) :=
  moveClause r 18870 (sparseMask 0xadf2877) (by decide +kernel) fun h =>
  let h0 := neg h (eq5461 r) rfl
  let h1 := neg h (eq1393 r) rfl
  h0.2.1 h1

theorem seed18871 (r : Model) : Yes (asgn r) (seeds 18871) :=
  moveClause r 18871 (sparseMask 0xa0d2877) (by decide +kernel) fun h =>
  let h0 := neg h (eq5461 r) rfl
  let h1 := neg h (eq1288 r) rfl
  h0.2.2 h1

theorem seed18872 (r : Model) : Yes (asgn r) (seeds 18872) :=
  moveClause r 18872 (sparseMask 0xa0e0ae028762878) (by decide +kernel) fun h =>
  let h0 := pos h (eq5461 r) rfl
  let h1 := pos h (eq5460 r) rfl
  let h2 := pos h (eq1393 r) rfl
  let h3 := pos h (eq1288 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18873 (r : Model) : Yes (asgn r) (seeds 18873) :=
  moveClause r 18873 (sparseMask 0xab2879) (by decide +kernel) fun h =>
  let h0 := neg h (eq5462 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.1 h1

theorem seed18874 (r : Model) : Yes (asgn r) (seeds 18874) :=
  moveClause r 18874 (sparseMask 0x92879) (by decide +kernel) fun h =>
  let h0 := neg h (eq5462 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.2 h1

theorem seed18875 (r : Model) : Yes (asgn r) (seeds 18875) :=
  moveClause r 18875 (sparseMask 0xa00ac287a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5462 r) rfl
  let h1 := pos h (eq87 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18876 (r : Model) : Yes (asgn r) (seeds 18876) :=
  moveClause r 18876 (sparseMask 0x2879287b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5463 r) rfl
  let h1 := neg h (eq5462 r) rfl
  h0.1 h1

theorem seed18877 (r : Model) : Yes (asgn r) (seeds 18877) :=
  moveClause r 18877 (sparseMask 0xaed287b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5463 r) rfl
  let h1 := neg h (eq1400 r) rfl
  h0.2.1 h1

theorem seed18878 (r : Model) : Yes (asgn r) (seeds 18878) :=
  moveClause r 18878 (sparseMask 0xa1d287b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5463 r) rfl
  let h1 := neg h (eq1296 r) rfl
  h0.2.2 h1

theorem seed18879 (r : Model) : Yes (asgn r) (seeds 18879) :=
  moveClause r 18879 (sparseMask 0xa1e0aee287a287c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5463 r) rfl
  let h1 := pos h (eq5462 r) rfl
  let h2 := pos h (eq1400 r) rfl
  let h3 := pos h (eq1296 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18880 (r : Model) : Yes (asgn r) (seeds 18880) :=
  moveClause r 18880 (sparseMask 0xaf287d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5464 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed18881 (r : Model) : Yes (asgn r) (seeds 18881) :=
  moveClause r 18881 (sparseMask 0xf287d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5464 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.2 h1

theorem seed18882 (r : Model) : Yes (asgn r) (seeds 18882) :=
  moveClause r 18882 (sparseMask 0x1000b0287e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5464 r) rfl
  let h1 := pos h (eq89 r) rfl
  let h2 := pos h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18883 (r : Model) : Yes (asgn r) (seeds 18883) :=
  moveClause r 18883 (sparseMask 0x287d287f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5465 r) rfl
  let h1 := neg h (eq5464 r) rfl
  h0.1 h1

theorem seed18884 (r : Model) : Yes (asgn r) (seeds 18884) :=
  moveClause r 18884 (sparseMask 0xaf9287f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5465 r) rfl
  let h1 := neg h (eq1406 r) rfl
  h0.2.1 h1

theorem seed18885 (r : Model) : Yes (asgn r) (seeds 18885) :=
  moveClause r 18885 (sparseMask 0xa2b287f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5465 r) rfl
  let h1 := neg h (eq1303 r) rfl
  h0.2.2 h1

theorem seed18886 (r : Model) : Yes (asgn r) (seeds 18886) :=
  moveClause r 18886 (sparseMask 0xa2c0afa287e2880) (by decide +kernel) fun h =>
  let h0 := pos h (eq5465 r) rfl
  let h1 := pos h (eq5464 r) rfl
  let h2 := pos h (eq1406 r) rfl
  let h3 := pos h (eq1303 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18887 (r : Model) : Yes (asgn r) (seeds 18887) :=
  moveClause r 18887 (sparseMask 0x152881) (by decide +kernel) fun h =>
  let h0 := neg h (eq5466 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.2 h1

theorem seed18888 (r : Model) : Yes (asgn r) (seeds 18888) :=
  moveClause r 18888 (sparseMask 0x1600b42882) (by decide +kernel) fun h =>
  let h0 := pos h (eq5466 r) rfl
  let h1 := pos h (eq91 r) rfl
  let h2 := pos h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18889 (r : Model) : Yes (asgn r) (seeds 18889) :=
  moveClause r 18889 (sparseMask 0x28812883) (by decide +kernel) fun h =>
  let h0 := neg h (eq5467 r) rfl
  let h1 := neg h (eq5466 r) rfl
  h0.1 h1

theorem seed18890 (r : Model) : Yes (asgn r) (seeds 18890) :=
  moveClause r 18890 (sparseMask 0xb032883) (by decide +kernel) fun h =>
  let h0 := neg h (eq5467 r) rfl
  let h1 := neg h (eq1411 r) rfl
  h0.2.1 h1

theorem seed18891 (r : Model) : Yes (asgn r) (seeds 18891) :=
  moveClause r 18891 (sparseMask 0xa372883) (by decide +kernel) fun h =>
  let h0 := neg h (eq5467 r) rfl
  let h1 := neg h (eq1309 r) rfl
  h0.2.2 h1

theorem seed18892 (r : Model) : Yes (asgn r) (seeds 18892) :=
  moveClause r 18892 (sparseMask 0xa380b0428822884) (by decide +kernel) fun h =>
  let h0 := pos h (eq5467 r) rfl
  let h1 := pos h (eq5466 r) rfl
  let h2 := pos h (eq1411 r) rfl
  let h3 := pos h (eq1309 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18893 (r : Model) : Yes (asgn r) (seeds 18893) :=
  moveClause r 18893 (sparseMask 0x1b2885) (by decide +kernel) fun h =>
  let h0 := neg h (eq5468 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.2 h1

theorem seed18894 (r : Model) : Yes (asgn r) (seeds 18894) :=
  moveClause r 18894 (sparseMask 0x1c00b82886) (by decide +kernel) fun h =>
  let h0 := pos h (eq5468 r) rfl
  let h1 := pos h (eq93 r) rfl
  let h2 := pos h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18895 (r : Model) : Yes (asgn r) (seeds 18895) :=
  moveClause r 18895 (sparseMask 0x28852887) (by decide +kernel) fun h =>
  let h0 := neg h (eq5469 r) rfl
  let h1 := neg h (eq5468 r) rfl
  h0.1 h1

theorem seed18896 (r : Model) : Yes (asgn r) (seeds 18896) :=
  moveClause r 18896 (sparseMask 0xb0b2887) (by decide +kernel) fun h =>
  let h0 := neg h (eq5469 r) rfl
  let h1 := neg h (eq1415 r) rfl
  h0.2.1 h1

theorem seed18897 (r : Model) : Yes (asgn r) (seeds 18897) :=
  moveClause r 18897 (sparseMask 0xa412887) (by decide +kernel) fun h =>
  let h0 := neg h (eq5469 r) rfl
  let h1 := neg h (eq1314 r) rfl
  h0.2.2 h1

theorem seed18898 (r : Model) : Yes (asgn r) (seeds 18898) :=
  moveClause r 18898 (sparseMask 0xa420b0c28862888) (by decide +kernel) fun h =>
  let h0 := pos h (eq5469 r) rfl
  let h1 := pos h (eq5468 r) rfl
  let h2 := pos h (eq1415 r) rfl
  let h3 := pos h (eq1314 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18899 (r : Model) : Yes (asgn r) (seeds 18899) :=
  moveClause r 18899 (sparseMask 0xbb2889) (by decide +kernel) fun h =>
  let h0 := neg h (eq5470 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

end ElevenFiveSAT
