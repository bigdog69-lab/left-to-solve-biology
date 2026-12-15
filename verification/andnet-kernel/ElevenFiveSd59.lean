import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed10620 (r : Model) : Yes (asgn r) (seeds 10620) :=
  moveClause r 10620 (sparseMask 0x1661a11) (by decide +kernel) fun h =>
  let h0 := neg h (eq3498 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed10621 (r : Model) : Yes (asgn r) (seeds 10621) :=
  moveClause r 10621 (sparseMask 0x17a1a11) (by decide +kernel) fun h =>
  let h0 := neg h (eq3498 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10622 (r : Model) : Yes (asgn r) (seeds 10622) :=
  moveClause r 10622 (sparseMask 0x16a1a13) (by decide +kernel) fun h =>
  let h0 := neg h (eq3499 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed10623 (r : Model) : Yes (asgn r) (seeds 10623) :=
  moveClause r 10623 (sparseMask 0x17e1a13) (by decide +kernel) fun h =>
  let h0 := neg h (eq3499 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10624 (r : Model) : Yes (asgn r) (seeds 10624) :=
  moveClause r 10624 (sparseMask 0x620169017d1a14) (by decide +kernel) fun h =>
  let h0 := pos h (eq3499 r) rfl
  let h1 := pos h (eq50 r) rfl
  let h2 := neg h (eq182 r) rfl
  let h3 := neg h (eq192 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed10626 (r : Model) : Yes (asgn r) (seeds 10626) :=
  moveClause r 10626 (sparseMask 0x13004e0175) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq188 r) rfl
  let h2 := pos h (eq40 r) rfl
  h2 ((r.q.mono 7 0 8 h0 h1))

theorem seed10627 (r : Model) : Yes (asgn r) (seeds 10627) :=
  moveClause r 10627 (sparseMask 0x4f016f083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq185 r) rfl
  let h1 := neg h (eq41 r) rfl
  let h2 := neg h (eq1057 r) rfl
  r.q.triangle 7 0 8 h0 h1 h2

theorem seed10629 (r : Model) : Yes (asgn r) (seeds 10629) :=
  moveClause r 10629 (sparseMask 0x571a15) (by decide +kernel) fun h =>
  let h0 := neg h (eq3500 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed10630 (r : Model) : Yes (asgn r) (seeds 10630) :=
  moveClause r 10630 (sparseMask 0x17a1a15) (by decide +kernel) fun h =>
  let h0 := neg h (eq3500 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.1

theorem seed10631 (r : Model) : Yes (asgn r) (seeds 10631) :=
  moveClause r 10631 (sparseMask 0x1a41a15) (by decide +kernel) fun h =>
  let h0 := neg h (eq3500 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed10632 (r : Model) : Yes (asgn r) (seeds 10632) :=
  moveClause r 10632 (sparseMask 0x611a17) (by decide +kernel) fun h =>
  let h0 := neg h (eq3501 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed10633 (r : Model) : Yes (asgn r) (seeds 10633) :=
  moveClause r 10633 (sparseMask 0x17e1a17) (by decide +kernel) fun h =>
  let h0 := neg h (eq3501 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.1

theorem seed10634 (r : Model) : Yes (asgn r) (seeds 10634) :=
  moveClause r 10634 (sparseMask 0x1a81a17) (by decide +kernel) fun h =>
  let h0 := neg h (eq3501 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed10636 (r : Model) : Yes (asgn r) (seeds 10636) :=
  moveClause r 10636 (sparseMask 0x1300580179) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq45 r) rfl
  h2 ((r.q.mono 7 0 9 h0 h1))

theorem seed10637 (r : Model) : Yes (asgn r) (seeds 10637) :=
  moveClause r 10637 (sparseMask 0x59016f084d) (by decide +kernel) fun h =>
  let h0 := neg h (eq185 r) rfl
  let h1 := neg h (eq46 r) rfl
  let h2 := neg h (eq1064 r) rfl
  r.q.triangle 7 0 9 h0 h1 h2

theorem seed10639 (r : Model) : Yes (asgn r) (seeds 10639) :=
  moveClause r 10639 (sparseMask 0x17e1a19) (by decide +kernel) fun h =>
  let h0 := neg h (eq3502 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.1

theorem seed10640 (r : Model) : Yes (asgn r) (seeds 10640) :=
  moveClause r 10640 (sparseMask 0x1be1a19) (by decide +kernel) fun h =>
  let h0 := neg h (eq3502 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed10642 (r : Model) : Yes (asgn r) (seeds 10642) :=
  moveClause r 10642 (sparseMask 0x130062017d) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq50 r) rfl
  h2 ((r.q.mono 7 0 10 h0 h1))

theorem seed10645 (r : Model) : Yes (asgn r) (seeds 10645) :=
  moveClause r 10645 0x50000000000000008 (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq35 r) rfl
  let h2 := pos h (eq3 r) rfl
  h2 (swap r 1 0 (r.q.mono 7 1 0 h0 (swap r 0 7 h1)))

theorem seed10646 (r : Model) : Yes (asgn r) (seeds 10646) :=
  moveClause r 10646 (sparseMask 0x10041016f) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq185 r) rfl
  let h2 := neg h (eq2 r) rfl
  r.q.route 7 1 0 h0 h1 h2

theorem seed10648 (r : Model) : Yes (asgn r) (seeds 10648) :=
  moveClause r 10648 (sparseMask 0x81a1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3503 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed10649 (r : Model) : Yes (asgn r) (seeds 10649) :=
  moveClause r 10649 (sparseMask 0xe1a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3504 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed10650 (r : Model) : Yes (asgn r) (seeds 10650) :=
  moveClause r 10650 (sparseMask 0x1a1a1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3505 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed10651 (r : Model) : Yes (asgn r) (seeds 10651) :=
  moveClause r 10651 (sparseMask 0x1761a1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3505 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10652 (r : Model) : Yes (asgn r) (seeds 10652) :=
  moveClause r 10652 (sparseMask 0x211a21) (by decide +kernel) fun h =>
  let h0 := neg h (eq3506 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed10653 (r : Model) : Yes (asgn r) (seeds 10653) :=
  moveClause r 10653 (sparseMask 0x201a21) (by decide +kernel) fun h =>
  let h0 := neg h (eq3506 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed10654 (r : Model) : Yes (asgn r) (seeds 10654) :=
  moveClause r 10654 (sparseMask 0x17a1a21) (by decide +kernel) fun h =>
  let h0 := neg h (eq3506 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10655 (r : Model) : Yes (asgn r) (seeds 10655) :=
  moveClause r 10655 (sparseMask 0x271a23) (by decide +kernel) fun h =>
  let h0 := neg h (eq3507 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed10656 (r : Model) : Yes (asgn r) (seeds 10656) :=
  moveClause r 10656 (sparseMask 0x261a23) (by decide +kernel) fun h =>
  let h0 := neg h (eq3507 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed10657 (r : Model) : Yes (asgn r) (seeds 10657) :=
  moveClause r 10657 (sparseMask 0x17e1a23) (by decide +kernel) fun h =>
  let h0 := neg h (eq3507 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10659 (r : Model) : Yes (asgn r) (seeds 10659) :=
  moveClause r 10659 (sparseMask 0x4100790206) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq62 r) rfl
  let h2 := pos h (eq260 r) rfl
  h2 ((r.q.mono 7 1 2 h0 (swap r 2 7 h1)))

theorem seed10660 (r : Model) : Yes (asgn r) (seeds 10660) :=
  moveClause r 10660 (sparseMask 0x41020703a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq470 r) rfl
  let h2 := neg h (eq261 r) rfl
  r.q.route 7 1 2 h0 h1 h2

theorem seed10662 (r : Model) : Yes (asgn r) (seeds 10662) :=
  moveClause r 10662 (sparseMask 0x8c1a25) (by decide +kernel) fun h =>
  let h0 := neg h (eq3508 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed10663 (r : Model) : Yes (asgn r) (seeds 10663) :=
  moveClause r 10663 (sparseMask 0x901a27) (by decide +kernel) fun h =>
  let h0 := neg h (eq3509 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed10664 (r : Model) : Yes (asgn r) (seeds 10664) :=
  moveClause r 10664 (sparseMask 0x1b1a29) (by decide +kernel) fun h =>
  let h0 := neg h (eq3510 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed10665 (r : Model) : Yes (asgn r) (seeds 10665) :=
  moveClause r 10665 (sparseMask 0x1761a29) (by decide +kernel) fun h =>
  let h0 := neg h (eq3510 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10666 (r : Model) : Yes (asgn r) (seeds 10666) :=
  moveClause r 10666 (sparseMask 0x9c1a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3511 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed10667 (r : Model) : Yes (asgn r) (seeds 10667) :=
  moveClause r 10667 (sparseMask 0x17a1a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3511 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10668 (r : Model) : Yes (asgn r) (seeds 10668) :=
  moveClause r 10668 (sparseMask 0x271a2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3512 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed10669 (r : Model) : Yes (asgn r) (seeds 10669) :=
  moveClause r 10669 (sparseMask 0xa01a2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3512 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed10670 (r : Model) : Yes (asgn r) (seeds 10670) :=
  moveClause r 10670 (sparseMask 0x17e1a2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3512 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10672 (r : Model) : Yes (asgn r) (seeds 10672) :=
  moveClause r 10672 (sparseMask 0x4100b30228) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq91 r) rfl
  let h2 := pos h (eq277 r) rfl
  h2 ((r.q.mono 7 1 3 h0 (swap r 3 7 h1)))

theorem seed10673 (r : Model) : Yes (asgn r) (seeds 10673) :=
  moveClause r 10673 (sparseMask 0x41022904b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq602 r) rfl
  let h2 := neg h (eq278 r) rfl
  r.q.route 7 1 3 h0 h1 h2

theorem seed10675 (r : Model) : Yes (asgn r) (seeds 10675) :=
  moveClause r 10675 (sparseMask 0x91a2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3513 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed10676 (r : Model) : Yes (asgn r) (seeds 10676) :=
  moveClause r 10676 (sparseMask 0xc61a2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3513 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed10677 (r : Model) : Yes (asgn r) (seeds 10677) :=
  moveClause r 10677 (sparseMask 0x1201a2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3513 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed10678 (r : Model) : Yes (asgn r) (seeds 10678) :=
  moveClause r 10678 (sparseMask 0xf1a31) (by decide +kernel) fun h =>
  let h0 := neg h (eq3514 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed10679 (r : Model) : Yes (asgn r) (seeds 10679) :=
  moveClause r 10679 (sparseMask 0xca1a31) (by decide +kernel) fun h =>
  let h0 := neg h (eq3514 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed10680 (r : Model) : Yes (asgn r) (seeds 10680) :=
  moveClause r 10680 (sparseMask 0x14c1a31) (by decide +kernel) fun h =>
  let h0 := neg h (eq3514 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10681 (r : Model) : Yes (asgn r) (seeds 10681) :=
  moveClause r 10681 (sparseMask 0x1b1a33) (by decide +kernel) fun h =>
  let h0 := neg h (eq3515 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed10682 (r : Model) : Yes (asgn r) (seeds 10682) :=
  moveClause r 10682 (sparseMask 0xd21a33) (by decide +kernel) fun h =>
  let h0 := neg h (eq3515 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed10683 (r : Model) : Yes (asgn r) (seeds 10683) :=
  moveClause r 10683 (sparseMask 0x1761a33) (by decide +kernel) fun h =>
  let h0 := neg h (eq3515 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10684 (r : Model) : Yes (asgn r) (seeds 10684) :=
  moveClause r 10684 (sparseMask 0x211a35) (by decide +kernel) fun h =>
  let h0 := neg h (eq3516 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed10685 (r : Model) : Yes (asgn r) (seeds 10685) :=
  moveClause r 10685 (sparseMask 0xd61a35) (by decide +kernel) fun h =>
  let h0 := neg h (eq3516 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed10686 (r : Model) : Yes (asgn r) (seeds 10686) :=
  moveClause r 10686 (sparseMask 0x17a1a35) (by decide +kernel) fun h =>
  let h0 := neg h (eq3516 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10687 (r : Model) : Yes (asgn r) (seeds 10687) :=
  moveClause r 10687 (sparseMask 0x271a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq3517 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed10688 (r : Model) : Yes (asgn r) (seeds 10688) :=
  moveClause r 10688 (sparseMask 0xda1a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq3517 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed10689 (r : Model) : Yes (asgn r) (seeds 10689) :=
  moveClause r 10689 (sparseMask 0x17e1a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq3517 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10691 (r : Model) : Yes (asgn r) (seeds 10691) :=
  moveClause r 10691 (sparseMask 0x4100ed024a) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq120 r) rfl
  let h2 := pos h (eq294 r) rfl
  h2 ((r.q.mono 7 1 4 h0 (swap r 4 7 h1)))

theorem seed10692 (r : Model) : Yes (asgn r) (seeds 10692) :=
  moveClause r 10692 (sparseMask 0x41024b05b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq731 r) rfl
  let h2 := neg h (eq295 r) rfl
  r.q.route 7 1 4 h0 h1 h2

theorem seed10694 (r : Model) : Yes (asgn r) (seeds 10694) :=
  moveClause r 10694 (sparseMask 0x91a39) (by decide +kernel) fun h =>
  let h0 := neg h (eq3518 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed10695 (r : Model) : Yes (asgn r) (seeds 10695) :=
  moveClause r 10695 (sparseMask 0x1201a39) (by decide +kernel) fun h =>
  let h0 := neg h (eq3518 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed10696 (r : Model) : Yes (asgn r) (seeds 10696) :=
  moveClause r 10696 (sparseMask 0xf1a3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3519 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed10697 (r : Model) : Yes (asgn r) (seeds 10697) :=
  moveClause r 10697 (sparseMask 0x1041a3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3519 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed10698 (r : Model) : Yes (asgn r) (seeds 10698) :=
  moveClause r 10698 (sparseMask 0x14c1a3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3519 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10699 (r : Model) : Yes (asgn r) (seeds 10699) :=
  moveClause r 10699 (sparseMask 0x1b1a3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3520 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed10700 (r : Model) : Yes (asgn r) (seeds 10700) :=
  moveClause r 10700 (sparseMask 0x10c1a3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3520 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed10701 (r : Model) : Yes (asgn r) (seeds 10701) :=
  moveClause r 10701 (sparseMask 0x1761a3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3520 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10702 (r : Model) : Yes (asgn r) (seeds 10702) :=
  moveClause r 10702 (sparseMask 0x211a3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3521 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed10703 (r : Model) : Yes (asgn r) (seeds 10703) :=
  moveClause r 10703 (sparseMask 0x1101a3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3521 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed10704 (r : Model) : Yes (asgn r) (seeds 10704) :=
  moveClause r 10704 (sparseMask 0x17a1a3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3521 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10705 (r : Model) : Yes (asgn r) (seeds 10705) :=
  moveClause r 10705 (sparseMask 0x271a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq3522 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed10706 (r : Model) : Yes (asgn r) (seeds 10706) :=
  moveClause r 10706 (sparseMask 0x1141a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq3522 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed10707 (r : Model) : Yes (asgn r) (seeds 10707) :=
  moveClause r 10707 (sparseMask 0x17e1a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq3522 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10709 (r : Model) : Yes (asgn r) (seeds 10709) :=
  moveClause r 10709 (sparseMask 0xa0041011f) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq145 r) rfl
  let h2 := pos h (eq6 r) rfl
  h2 ((r.q.mono 7 1 5 h0 (swap r 5 7 h1)))

theorem seed10710 (r : Model) : Yes (asgn r) (seeds 10710) :=
  moveClause r 10710 (sparseMask 0x410269069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq848 r) rfl
  let h2 := neg h (eq310 r) rfl
  r.q.route 7 1 5 h0 h1 h2

theorem seed10712 (r : Model) : Yes (asgn r) (seeds 10712) :=
  moveClause r 10712 (sparseMask 0xf1a43) (by decide +kernel) fun h =>
  let h0 := neg h (eq3523 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed10713 (r : Model) : Yes (asgn r) (seeds 10713) :=
  moveClause r 10713 (sparseMask 0x1321a43) (by decide +kernel) fun h =>
  let h0 := neg h (eq3523 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed10714 (r : Model) : Yes (asgn r) (seeds 10714) :=
  moveClause r 10714 (sparseMask 0x14c1a43) (by decide +kernel) fun h =>
  let h0 := neg h (eq3523 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10715 (r : Model) : Yes (asgn r) (seeds 10715) :=
  moveClause r 10715 (sparseMask 0x1b1a45) (by decide +kernel) fun h =>
  let h0 := neg h (eq3524 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed10716 (r : Model) : Yes (asgn r) (seeds 10716) :=
  moveClause r 10716 (sparseMask 0x13a1a45) (by decide +kernel) fun h =>
  let h0 := neg h (eq3524 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed10717 (r : Model) : Yes (asgn r) (seeds 10717) :=
  moveClause r 10717 (sparseMask 0x1761a45) (by decide +kernel) fun h =>
  let h0 := neg h (eq3524 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10718 (r : Model) : Yes (asgn r) (seeds 10718) :=
  moveClause r 10718 (sparseMask 0x13e1a47) (by decide +kernel) fun h =>
  let h0 := neg h (eq3525 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed10719 (r : Model) : Yes (asgn r) (seeds 10719) :=
  moveClause r 10719 (sparseMask 0x17a1a47) (by decide +kernel) fun h =>
  let h0 := neg h (eq3525 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10720 (r : Model) : Yes (asgn r) (seeds 10720) :=
  moveClause r 10720 (sparseMask 0x271a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq3526 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed10721 (r : Model) : Yes (asgn r) (seeds 10721) :=
  moveClause r 10721 (sparseMask 0x1421a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq3526 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed10722 (r : Model) : Yes (asgn r) (seeds 10722) :=
  moveClause r 10722 (sparseMask 0x17e1a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq3526 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10724 (r : Model) : Yes (asgn r) (seeds 10724) :=
  moveClause r 10724 (sparseMask 0x100041014b) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq167 r) rfl
  let h2 := pos h (eq9 r) rfl
  h2 ((r.q.mono 7 1 6 h0 (swap r 6 7 h1)))

theorem seed10725 (r : Model) : Yes (asgn r) (seeds 10725) :=
  moveClause r 10725 (sparseMask 0x4102830771) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq954 r) rfl
  let h2 := neg h (eq323 r) rfl
  r.q.route 7 1 6 h0 h1 h2

theorem seed10727 (r : Model) : Yes (asgn r) (seeds 10727) :=
  moveClause r 10727 (sparseMask 0x1b1a4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3527 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed10728 (r : Model) : Yes (asgn r) (seeds 10728) :=
  moveClause r 10728 (sparseMask 0x1621a4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3527 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.1

theorem seed10729 (r : Model) : Yes (asgn r) (seeds 10729) :=
  moveClause r 10729 (sparseMask 0x1761a4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3527 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10730 (r : Model) : Yes (asgn r) (seeds 10730) :=
  moveClause r 10730 (sparseMask 0x211a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3528 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed10731 (r : Model) : Yes (asgn r) (seeds 10731) :=
  moveClause r 10731 (sparseMask 0x1661a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3528 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed10732 (r : Model) : Yes (asgn r) (seeds 10732) :=
  moveClause r 10732 (sparseMask 0x17a1a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3528 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10733 (r : Model) : Yes (asgn r) (seeds 10733) :=
  moveClause r 10733 (sparseMask 0x271a4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3529 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed10734 (r : Model) : Yes (asgn r) (seeds 10734) :=
  moveClause r 10734 (sparseMask 0x16a1a4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3529 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed10735 (r : Model) : Yes (asgn r) (seeds 10735) :=
  moveClause r 10735 (sparseMask 0x17e1a4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3529 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10737 (r : Model) : Yes (asgn r) (seeds 10737) :=
  moveClause r 10737 (sparseMask 0x1c00410175) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq188 r) rfl
  let h2 := pos h (eq15 r) rfl
  h2 ((r.q.mono 7 1 8 h0 h1))

theorem seed10738 (r : Model) : Yes (asgn r) (seeds 10738) :=
  moveClause r 10738 (sparseMask 0x4102b107b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq990 r) rfl
  let h2 := neg h (eq346 r) rfl
  r.q.route 7 1 8 h0 h1 h2

theorem seed10740 (r : Model) : Yes (asgn r) (seeds 10740) :=
  moveClause r 10740 (sparseMask 0x17a1a51) (by decide +kernel) fun h =>
  let h0 := neg h (eq3530 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.1

theorem seed10741 (r : Model) : Yes (asgn r) (seeds 10741) :=
  moveClause r 10741 (sparseMask 0x1a41a51) (by decide +kernel) fun h =>
  let h0 := neg h (eq3530 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed10742 (r : Model) : Yes (asgn r) (seeds 10742) :=
  moveClause r 10742 (sparseMask 0x17e1a53) (by decide +kernel) fun h =>
  let h0 := neg h (eq3531 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.1

theorem seed10743 (r : Model) : Yes (asgn r) (seeds 10743) :=
  moveClause r 10743 (sparseMask 0x1a81a53) (by decide +kernel) fun h =>
  let h0 := neg h (eq3531 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed10745 (r : Model) : Yes (asgn r) (seeds 10745) :=
  moveClause r 10745 (sparseMask 0x2200410179) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq18 r) rfl
  h2 ((r.q.mono 7 1 9 h0 h1))

theorem seed10746 (r : Model) : Yes (asgn r) (seeds 10746) :=
  moveClause r 10746 (sparseMask 0x4102c507bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq993 r) rfl
  let h2 := neg h (eq356 r) rfl
  r.q.route 7 1 9 h0 h1 h2

theorem seed10748 (r : Model) : Yes (asgn r) (seeds 10748) :=
  moveClause r 10748 (sparseMask 0x271a55) (by decide +kernel) fun h =>
  let h0 := neg h (eq3532 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed10749 (r : Model) : Yes (asgn r) (seeds 10749) :=
  moveClause r 10749 (sparseMask 0x17e1a55) (by decide +kernel) fun h =>
  let h0 := neg h (eq3532 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.1

theorem seed10750 (r : Model) : Yes (asgn r) (seeds 10750) :=
  moveClause r 10750 (sparseMask 0x1be1a55) (by decide +kernel) fun h =>
  let h0 := neg h (eq3532 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed10752 (r : Model) : Yes (asgn r) (seeds 10752) :=
  moveClause r 10752 (sparseMask 0x280041017d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq21 r) rfl
  h2 ((r.q.mono 7 1 10 h0 h1))

theorem seed10753 (r : Model) : Yes (asgn r) (seeds 10753) :=
  moveClause r 10753 (sparseMask 0x4102d507c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq996 r) rfl
  let h2 := neg h (eq364 r) rfl
  r.q.route 7 1 10 h0 h1 h2

theorem seed10756 (r : Model) : Yes (asgn r) (seeds 10756) :=
  moveClause r 10756 (sparseMask 0x43006e0093) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq35 r) rfl
  let h2 := pos h (eq56 r) rfl
  h2 (swap r 2 0 (r.q.mono 7 2 0 h0 (swap r 0 7 h1)))

theorem seed10757 (r : Model) : Yes (asgn r) (seeds 10757) :=
  moveClause r 10757 (sparseMask 0x6b0093016f) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq185 r) rfl
  let h2 := neg h (eq55 r) rfl
  r.q.route 7 2 0 h0 h1 h2

theorem seed10759 (r : Model) : Yes (asgn r) (seeds 10759) :=
  moveClause r 10759 (sparseMask 0x81a57) (by decide +kernel) fun h =>
  let h0 := neg h (eq3533 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed10760 (r : Model) : Yes (asgn r) (seeds 10760) :=
  moveClause r 10760 (sparseMask 0xe1a59) (by decide +kernel) fun h =>
  let h0 := neg h (eq3534 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed10761 (r : Model) : Yes (asgn r) (seeds 10761) :=
  moveClause r 10761 (sparseMask 0x7d1a5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3535 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed10762 (r : Model) : Yes (asgn r) (seeds 10762) :=
  moveClause r 10762 (sparseMask 0x1a1a5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3535 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed10763 (r : Model) : Yes (asgn r) (seeds 10763) :=
  moveClause r 10763 (sparseMask 0x1761a5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3535 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10764 (r : Model) : Yes (asgn r) (seeds 10764) :=
  moveClause r 10764 (sparseMask 0x811a5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3536 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed10765 (r : Model) : Yes (asgn r) (seeds 10765) :=
  moveClause r 10765 (sparseMask 0x201a5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3536 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed10766 (r : Model) : Yes (asgn r) (seeds 10766) :=
  moveClause r 10766 (sparseMask 0x17a1a5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3536 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10767 (r : Model) : Yes (asgn r) (seeds 10767) :=
  moveClause r 10767 (sparseMask 0x851a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3537 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed10768 (r : Model) : Yes (asgn r) (seeds 10768) :=
  moveClause r 10768 (sparseMask 0x261a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3537 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed10769 (r : Model) : Yes (asgn r) (seeds 10769) :=
  moveClause r 10769 (sparseMask 0x17e1a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3537 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10771 (r : Model) : Yes (asgn r) (seeds 10771) :=
  moveClause r 10771 (sparseMask 0x1500930206) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq12 r) rfl
  let h2 := pos h (eq260 r) rfl
  h2 (swap r 2 1 (r.q.mono 7 2 1 h0 (swap r 1 7 h1)))

theorem seed10772 (r : Model) : Yes (asgn r) (seeds 10772) :=
  moveClause r 10772 (sparseMask 0x930203029b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq335 r) rfl
  let h2 := neg h (eq259 r) rfl
  r.q.route 7 2 1 h0 h1 h2

theorem seed10774 (r : Model) : Yes (asgn r) (seeds 10774) :=
  moveClause r 10774 (sparseMask 0x2e1a61) (by decide +kernel) fun h =>
  let h0 := neg h (eq3538 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed10775 (r : Model) : Yes (asgn r) (seeds 10775) :=
  moveClause r 10775 (sparseMask 0x381a63) (by decide +kernel) fun h =>
  let h0 := neg h (eq3539 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed10776 (r : Model) : Yes (asgn r) (seeds 10776) :=
  moveClause r 10776 (sparseMask 0x4c1a65) (by decide +kernel) fun h =>
  let h0 := neg h (eq3540 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed10777 (r : Model) : Yes (asgn r) (seeds 10777) :=
  moveClause r 10777 (sparseMask 0x811a67) (by decide +kernel) fun h =>
  let h0 := neg h (eq3541 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed10778 (r : Model) : Yes (asgn r) (seeds 10778) :=
  moveClause r 10778 (sparseMask 0x561a67) (by decide +kernel) fun h =>
  let h0 := neg h (eq3541 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed10779 (r : Model) : Yes (asgn r) (seeds 10779) :=
  moveClause r 10779 (sparseMask 0x17a1a67) (by decide +kernel) fun h =>
  let h0 := neg h (eq3541 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10780 (r : Model) : Yes (asgn r) (seeds 10780) :=
  moveClause r 10780 (sparseMask 0x851a69) (by decide +kernel) fun h =>
  let h0 := neg h (eq3542 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed10781 (r : Model) : Yes (asgn r) (seeds 10781) :=
  moveClause r 10781 (sparseMask 0x601a69) (by decide +kernel) fun h =>
  let h0 := neg h (eq3542 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed10782 (r : Model) : Yes (asgn r) (seeds 10782) :=
  moveClause r 10782 (sparseMask 0x17e1a69) (by decide +kernel) fun h =>
  let h0 := neg h (eq3542 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10784 (r : Model) : Yes (asgn r) (seeds 10784) :=
  moveClause r 10784 (sparseMask 0x9300b30336) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq91 r) rfl
  let h2 := pos h (eq412 r) rfl
  h2 ((r.q.mono 7 2 3 h0 (swap r 3 7 h1)))

theorem seed10785 (r : Model) : Yes (asgn r) (seeds 10785) :=
  moveClause r 10785 (sparseMask 0x93033704b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq602 r) rfl
  let h2 := neg h (eq413 r) rfl
  r.q.route 7 2 3 h0 h1 h2

theorem seed10787 (r : Model) : Yes (asgn r) (seeds 10787) :=
  moveClause r 10787 (sparseMask 0xc61a6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3543 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed10788 (r : Model) : Yes (asgn r) (seeds 10788) :=
  moveClause r 10788 (sparseMask 0x1201a6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3543 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed10789 (r : Model) : Yes (asgn r) (seeds 10789) :=
  moveClause r 10789 (sparseMask 0xca1a6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3544 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed10790 (r : Model) : Yes (asgn r) (seeds 10790) :=
  moveClause r 10790 (sparseMask 0x14c1a6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3544 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10791 (r : Model) : Yes (asgn r) (seeds 10791) :=
  moveClause r 10791 (sparseMask 0x7d1a6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3545 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed10792 (r : Model) : Yes (asgn r) (seeds 10792) :=
  moveClause r 10792 (sparseMask 0xd21a6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3545 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed10793 (r : Model) : Yes (asgn r) (seeds 10793) :=
  moveClause r 10793 (sparseMask 0x1761a6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3545 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10794 (r : Model) : Yes (asgn r) (seeds 10794) :=
  moveClause r 10794 (sparseMask 0xd61a71) (by decide +kernel) fun h =>
  let h0 := neg h (eq3546 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed10795 (r : Model) : Yes (asgn r) (seeds 10795) :=
  moveClause r 10795 (sparseMask 0x17a1a71) (by decide +kernel) fun h =>
  let h0 := neg h (eq3546 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10796 (r : Model) : Yes (asgn r) (seeds 10796) :=
  moveClause r 10796 (sparseMask 0x851a73) (by decide +kernel) fun h =>
  let h0 := neg h (eq3547 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed10797 (r : Model) : Yes (asgn r) (seeds 10797) :=
  moveClause r 10797 (sparseMask 0xda1a73) (by decide +kernel) fun h =>
  let h0 := neg h (eq3547 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed10798 (r : Model) : Yes (asgn r) (seeds 10798) :=
  moveClause r 10798 (sparseMask 0x17e1a73) (by decide +kernel) fun h =>
  let h0 := neg h (eq3547 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
