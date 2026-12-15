import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed12600 (r : Model) : Yes (asgn r) (seeds 12600) :=
  moveClause r 12600 (sparseMask 0x1541ecd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4134 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12601 (r : Model) : Yes (asgn r) (seeds 12601) :=
  moveClause r 12601 (sparseMask 0xb31ecf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4135 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed12602 (r : Model) : Yes (asgn r) (seeds 12602) :=
  moveClause r 12602 (sparseMask 0x941ecf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4135 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed12603 (r : Model) : Yes (asgn r) (seeds 12603) :=
  moveClause r 12603 (sparseMask 0x17a1ecf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4135 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12604 (r : Model) : Yes (asgn r) (seeds 12604) :=
  moveClause r 12604 (sparseMask 0xb71ed1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4136 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed12605 (r : Model) : Yes (asgn r) (seeds 12605) :=
  moveClause r 12605 (sparseMask 0x981ed1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4136 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed12606 (r : Model) : Yes (asgn r) (seeds 12606) :=
  moveClause r 12606 (sparseMask 0x19a1ed1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4136 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12607 (r : Model) : Yes (asgn r) (seeds 12607) :=
  moveClause r 12607 (sparseMask 0xbf1ed3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4137 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed12608 (r : Model) : Yes (asgn r) (seeds 12608) :=
  moveClause r 12608 (sparseMask 0xa01ed3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4137 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed12609 (r : Model) : Yes (asgn r) (seeds 12609) :=
  moveClause r 12609 (sparseMask 0x1b81ed3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4137 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12611 (r : Model) : Yes (asgn r) (seeds 12611) :=
  moveClause r 12611 (sparseMask 0xd500f50460) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq124 r) rfl
  let h2 := pos h (eq561 r) rfl
  h2 ((r.q.mono 9 3 4 h0 (swap r 4 9 h1)))

theorem seed12612 (r : Model) : Yes (asgn r) (seeds 12612) :=
  moveClause r 12612 (sparseMask 0xd5046105dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq562 r) rfl
  r.q.route 9 3 4 h0 h1 h2

theorem seed12614 (r : Model) : Yes (asgn r) (seeds 12614) :=
  moveClause r 12614 (sparseMask 0xab1ed5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4138 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.1 h1

theorem seed12615 (r : Model) : Yes (asgn r) (seeds 12615) :=
  moveClause r 12615 (sparseMask 0x1001ed5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4138 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed12616 (r : Model) : Yes (asgn r) (seeds 12616) :=
  moveClause r 12616 (sparseMask 0x1281ed5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4138 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12617 (r : Model) : Yes (asgn r) (seeds 12617) :=
  moveClause r 12617 (sparseMask 0xaf1ed7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4139 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed12618 (r : Model) : Yes (asgn r) (seeds 12618) :=
  moveClause r 12618 (sparseMask 0x1041ed7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4139 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed12619 (r : Model) : Yes (asgn r) (seeds 12619) :=
  moveClause r 12619 (sparseMask 0x1541ed7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4139 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12620 (r : Model) : Yes (asgn r) (seeds 12620) :=
  moveClause r 12620 (sparseMask 0xb31ed9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4140 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed12621 (r : Model) : Yes (asgn r) (seeds 12621) :=
  moveClause r 12621 (sparseMask 0x1081ed9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4140 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed12622 (r : Model) : Yes (asgn r) (seeds 12622) :=
  moveClause r 12622 (sparseMask 0x17a1ed9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4140 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12623 (r : Model) : Yes (asgn r) (seeds 12623) :=
  moveClause r 12623 (sparseMask 0xb71edb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4141 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed12624 (r : Model) : Yes (asgn r) (seeds 12624) :=
  moveClause r 12624 (sparseMask 0x10c1edb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4141 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed12625 (r : Model) : Yes (asgn r) (seeds 12625) :=
  moveClause r 12625 (sparseMask 0x19a1edb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4141 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12626 (r : Model) : Yes (asgn r) (seeds 12626) :=
  moveClause r 12626 (sparseMask 0xbf1edd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4142 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed12627 (r : Model) : Yes (asgn r) (seeds 12627) :=
  moveClause r 12627 (sparseMask 0x1141edd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4142 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed12628 (r : Model) : Yes (asgn r) (seeds 12628) :=
  moveClause r 12628 (sparseMask 0x1b81edd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4142 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12630 (r : Model) : Yes (asgn r) (seeds 12630) :=
  moveClause r 12630 (sparseMask 0xac00d50127) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := pos h (eq87 r) rfl
  h2 ((r.q.mono 9 3 5 h0 (swap r 5 9 h1)))

theorem seed12631 (r : Model) : Yes (asgn r) (seeds 12631) :=
  moveClause r 12631 (sparseMask 0xd5047f06c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq867 r) rfl
  let h2 := neg h (eq577 r) rfl
  r.q.route 9 3 5 h0 h1 h2

theorem seed12633 (r : Model) : Yes (asgn r) (seeds 12633) :=
  moveClause r 12633 (sparseMask 0xaf1edf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4143 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed12634 (r : Model) : Yes (asgn r) (seeds 12634) :=
  moveClause r 12634 (sparseMask 0x1321edf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4143 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed12635 (r : Model) : Yes (asgn r) (seeds 12635) :=
  moveClause r 12635 (sparseMask 0x1541edf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4143 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12636 (r : Model) : Yes (asgn r) (seeds 12636) :=
  moveClause r 12636 (sparseMask 0x1361ee1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4144 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed12637 (r : Model) : Yes (asgn r) (seeds 12637) :=
  moveClause r 12637 (sparseMask 0x17a1ee1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4144 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12638 (r : Model) : Yes (asgn r) (seeds 12638) :=
  moveClause r 12638 (sparseMask 0xb71ee3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4145 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed12639 (r : Model) : Yes (asgn r) (seeds 12639) :=
  moveClause r 12639 (sparseMask 0x13a1ee3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4145 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed12640 (r : Model) : Yes (asgn r) (seeds 12640) :=
  moveClause r 12640 (sparseMask 0x19a1ee3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4145 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12641 (r : Model) : Yes (asgn r) (seeds 12641) :=
  moveClause r 12641 (sparseMask 0xbf1ee5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4146 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed12642 (r : Model) : Yes (asgn r) (seeds 12642) :=
  moveClause r 12642 (sparseMask 0x1421ee5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4146 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed12643 (r : Model) : Yes (asgn r) (seeds 12643) :=
  moveClause r 12643 (sparseMask 0x1b81ee5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4146 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12645 (r : Model) : Yes (asgn r) (seeds 12645) :=
  moveClause r 12645 (sparseMask 0xb000d50153) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq89 r) rfl
  h2 ((r.q.mono 9 3 6 h0 (swap r 6 9 h1)))

theorem seed12646 (r : Model) : Yes (asgn r) (seeds 12646) :=
  moveClause r 12646 (sparseMask 0xd504990793) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq590 r) rfl
  r.q.route 9 3 6 h0 h1 h2

theorem seed12648 (r : Model) : Yes (asgn r) (seeds 12648) :=
  moveClause r 12648 (sparseMask 0x15e1ee7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4147 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed12649 (r : Model) : Yes (asgn r) (seeds 12649) :=
  moveClause r 12649 (sparseMask 0x17a1ee7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4147 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12650 (r : Model) : Yes (asgn r) (seeds 12650) :=
  moveClause r 12650 (sparseMask 0xb71ee9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4148 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed12651 (r : Model) : Yes (asgn r) (seeds 12651) :=
  moveClause r 12651 (sparseMask 0x1621ee9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4148 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.1

theorem seed12652 (r : Model) : Yes (asgn r) (seeds 12652) :=
  moveClause r 12652 (sparseMask 0x19a1ee9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4148 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12653 (r : Model) : Yes (asgn r) (seeds 12653) :=
  moveClause r 12653 (sparseMask 0xbf1eeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4149 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed12654 (r : Model) : Yes (asgn r) (seeds 12654) :=
  moveClause r 12654 (sparseMask 0x16a1eeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4149 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed12655 (r : Model) : Yes (asgn r) (seeds 12655) :=
  moveClause r 12655 (sparseMask 0x1b81eeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4149 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12657 (r : Model) : Yes (asgn r) (seeds 12657) :=
  moveClause r 12657 (sparseMask 0xb400d50179) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq91 r) rfl
  h2 ((r.q.mono 9 3 7 h0 (swap r 7 9 h1)))

theorem seed12658 (r : Model) : Yes (asgn r) (seeds 12658) :=
  moveClause r 12658 (sparseMask 0xd504b1084d) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1064 r) rfl
  let h2 := neg h (eq602 r) rfl
  r.q.route 9 3 7 h0 h1 h2

theorem seed12660 (r : Model) : Yes (asgn r) (seeds 12660) :=
  moveClause r 12660 (sparseMask 0xb71eed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4150 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed12661 (r : Model) : Yes (asgn r) (seeds 12661) :=
  moveClause r 12661 (sparseMask 0x1841eed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4150 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.1

theorem seed12662 (r : Model) : Yes (asgn r) (seeds 12662) :=
  moveClause r 12662 (sparseMask 0x19a1eed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4150 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12663 (r : Model) : Yes (asgn r) (seeds 12663) :=
  moveClause r 12663 (sparseMask 0xbf1eef) (by decide +kernel) fun h =>
  let h0 := neg h (eq4151 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed12664 (r : Model) : Yes (asgn r) (seeds 12664) :=
  moveClause r 12664 (sparseMask 0x18c1eef) (by decide +kernel) fun h =>
  let h0 := neg h (eq4151 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.1

theorem seed12665 (r : Model) : Yes (asgn r) (seeds 12665) :=
  moveClause r 12665 (sparseMask 0x1b81eef) (by decide +kernel) fun h =>
  let h0 := neg h (eq4151 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12667 (r : Model) : Yes (asgn r) (seeds 12667) :=
  moveClause r 12667 (sparseMask 0xb800d50199) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq93 r) rfl
  h2 ((r.q.mono 9 3 8 h0 (swap r 8 9 h1)))

theorem seed12668 (r : Model) : Yes (asgn r) (seeds 12668) :=
  moveClause r 12668 (sparseMask 0xd504c708f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq613 r) rfl
  r.q.route 9 3 8 h0 h1 h2

theorem seed12670 (r : Model) : Yes (asgn r) (seeds 12670) :=
  moveClause r 12670 (sparseMask 0xbf1ef1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4152 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed12671 (r : Model) : Yes (asgn r) (seeds 12671) :=
  moveClause r 12671 (sparseMask 0x1a81ef1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4152 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.1

theorem seed12672 (r : Model) : Yes (asgn r) (seeds 12672) :=
  moveClause r 12672 (sparseMask 0x1b81ef1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4152 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12674 (r : Model) : Yes (asgn r) (seeds 12674) :=
  moveClause r 12674 (sparseMask 0xc000d501b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq97 r) rfl
  h2 ((r.q.mono 9 3 10 h0 h1))

theorem seed12675 (r : Model) : Yes (asgn r) (seeds 12675) :=
  moveClause r 12675 (sparseMask 0xd504eb090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq631 r) rfl
  r.q.route 9 3 10 h0 h1 h2

theorem seed12676 (r : Model) : Yes (asgn r) (seeds 12676) :=
  moveClause r 12676 (sparseMask 0x41d04db096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq623 r) rfl
  let h1 := neg h (eq528 r) rfl
  let h2 := neg h (eq1209 r) rfl
  r.q.triangle 9 3 10 h0 h1 h2

theorem seed12679 (r : Model) : Yes (asgn r) (seeds 12679) :=
  moveClause r 12679 (sparseMask 0x5700e2010f) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := pos h (eq114 r) rfl
  h2 (swap r 4 0 (r.q.mono 9 4 0 h0 (swap r 0 9 h1)))

theorem seed12680 (r : Model) : Yes (asgn r) (seeds 12680) :=
  moveClause r 12680 (sparseMask 0xdf010f01ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq216 r) rfl
  let h2 := neg h (eq113 r) rfl
  r.q.route 9 4 0 h0 h1 h2

theorem seed12682 (r : Model) : Yes (asgn r) (seeds 12682) :=
  moveClause r 12682 (sparseMask 0x81ef3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4153 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed12683 (r : Model) : Yes (asgn r) (seeds 12683) :=
  moveClause r 12683 (sparseMask 0xe1ef5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4154 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed12684 (r : Model) : Yes (asgn r) (seeds 12684) :=
  moveClause r 12684 (sparseMask 0x141ef7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4155 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed12685 (r : Model) : Yes (asgn r) (seeds 12685) :=
  moveClause r 12685 (sparseMask 0x1a1ef9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4156 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed12686 (r : Model) : Yes (asgn r) (seeds 12686) :=
  moveClause r 12686 (sparseMask 0xf91efb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4157 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed12687 (r : Model) : Yes (asgn r) (seeds 12687) :=
  moveClause r 12687 (sparseMask 0x261efb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4157 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed12688 (r : Model) : Yes (asgn r) (seeds 12688) :=
  moveClause r 12688 (sparseMask 0x1b81efb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4157 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12690 (r : Model) : Yes (asgn r) (seeds 12690) :=
  moveClause r 12690 (sparseMask 0x21010f024a) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := pos h (eq294 r) rfl
  h2 (swap r 4 1 (r.q.mono 9 4 1 h0 (swap r 1 9 h1)))

theorem seed12691 (r : Model) : Yes (asgn r) (seeds 12691) :=
  moveClause r 12691 (sparseMask 0x10f024702c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq293 r) rfl
  r.q.route 9 4 1 h0 h1 h2

theorem seed12693 (r : Model) : Yes (asgn r) (seeds 12693) :=
  moveClause r 12693 (sparseMask 0x2e1efd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4158 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed12694 (r : Model) : Yes (asgn r) (seeds 12694) :=
  moveClause r 12694 (sparseMask 0x1281efd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4158 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12695 (r : Model) : Yes (asgn r) (seeds 12695) :=
  moveClause r 12695 (sparseMask 0xe91eff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4159 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed12696 (r : Model) : Yes (asgn r) (seeds 12696) :=
  moveClause r 12696 (sparseMask 0x381eff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4159 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed12697 (r : Model) : Yes (asgn r) (seeds 12697) :=
  moveClause r 12697 (sparseMask 0x1541eff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4159 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12698 (r : Model) : Yes (asgn r) (seeds 12698) :=
  moveClause r 12698 (sparseMask 0xed1f01) (by decide +kernel) fun h =>
  let h0 := neg h (eq4160 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed12699 (r : Model) : Yes (asgn r) (seeds 12699) :=
  moveClause r 12699 (sparseMask 0x421f01) (by decide +kernel) fun h =>
  let h0 := neg h (eq4160 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed12700 (r : Model) : Yes (asgn r) (seeds 12700) :=
  moveClause r 12700 (sparseMask 0x17a1f01) (by decide +kernel) fun h =>
  let h0 := neg h (eq4160 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12701 (r : Model) : Yes (asgn r) (seeds 12701) :=
  moveClause r 12701 (sparseMask 0xf11f03) (by decide +kernel) fun h =>
  let h0 := neg h (eq4161 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed12702 (r : Model) : Yes (asgn r) (seeds 12702) :=
  moveClause r 12702 (sparseMask 0x4c1f03) (by decide +kernel) fun h =>
  let h0 := neg h (eq4161 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed12703 (r : Model) : Yes (asgn r) (seeds 12703) :=
  moveClause r 12703 (sparseMask 0x19a1f03) (by decide +kernel) fun h =>
  let h0 := neg h (eq4161 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12704 (r : Model) : Yes (asgn r) (seeds 12704) :=
  moveClause r 12704 (sparseMask 0xf91f05) (by decide +kernel) fun h =>
  let h0 := neg h (eq4162 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed12705 (r : Model) : Yes (asgn r) (seeds 12705) :=
  moveClause r 12705 (sparseMask 0x601f05) (by decide +kernel) fun h =>
  let h0 := neg h (eq4162 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed12706 (r : Model) : Yes (asgn r) (seeds 12706) :=
  moveClause r 12706 (sparseMask 0x1b81f05) (by decide +kernel) fun h =>
  let h0 := neg h (eq4162 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12708 (r : Model) : Yes (asgn r) (seeds 12708) :=
  moveClause r 12708 (sparseMask 0x81010f0358) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := pos h (eq429 r) rfl
  h2 (swap r 4 2 (r.q.mono 9 4 2 h0 (swap r 2 9 h1)))

theorem seed12709 (r : Model) : Yes (asgn r) (seeds 12709) :=
  moveClause r 12709 (sparseMask 0x10f035503d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq428 r) rfl
  r.q.route 9 4 2 h0 h1 h2

theorem seed12711 (r : Model) : Yes (asgn r) (seeds 12711) :=
  moveClause r 12711 (sparseMask 0xe51f07) (by decide +kernel) fun h =>
  let h0 := neg h (eq4163 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.1 h1

theorem seed12712 (r : Model) : Yes (asgn r) (seeds 12712) :=
  moveClause r 12712 (sparseMask 0x8c1f07) (by decide +kernel) fun h =>
  let h0 := neg h (eq4163 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed12713 (r : Model) : Yes (asgn r) (seeds 12713) :=
  moveClause r 12713 (sparseMask 0x1281f07) (by decide +kernel) fun h =>
  let h0 := neg h (eq4163 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12714 (r : Model) : Yes (asgn r) (seeds 12714) :=
  moveClause r 12714 (sparseMask 0xe91f09) (by decide +kernel) fun h =>
  let h0 := neg h (eq4164 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed12715 (r : Model) : Yes (asgn r) (seeds 12715) :=
  moveClause r 12715 (sparseMask 0x901f09) (by decide +kernel) fun h =>
  let h0 := neg h (eq4164 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed12716 (r : Model) : Yes (asgn r) (seeds 12716) :=
  moveClause r 12716 (sparseMask 0x1541f09) (by decide +kernel) fun h =>
  let h0 := neg h (eq4164 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12717 (r : Model) : Yes (asgn r) (seeds 12717) :=
  moveClause r 12717 (sparseMask 0xed1f0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4165 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed12718 (r : Model) : Yes (asgn r) (seeds 12718) :=
  moveClause r 12718 (sparseMask 0x941f0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4165 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed12719 (r : Model) : Yes (asgn r) (seeds 12719) :=
  moveClause r 12719 (sparseMask 0x17a1f0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4165 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12720 (r : Model) : Yes (asgn r) (seeds 12720) :=
  moveClause r 12720 (sparseMask 0x9300ee01791f0c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4165 r) rfl
  let h1 := pos h (eq120 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq190 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed12721 (r : Model) : Yes (asgn r) (seeds 12721) :=
  moveClause r 12721 (sparseMask 0xf11f0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4166 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed12722 (r : Model) : Yes (asgn r) (seeds 12722) :=
  moveClause r 12722 (sparseMask 0x981f0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4166 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed12723 (r : Model) : Yes (asgn r) (seeds 12723) :=
  moveClause r 12723 (sparseMask 0x19a1f0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4166 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12724 (r : Model) : Yes (asgn r) (seeds 12724) :=
  moveClause r 12724 (sparseMask 0xf91f0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4167 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed12725 (r : Model) : Yes (asgn r) (seeds 12725) :=
  moveClause r 12725 (sparseMask 0xa01f0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4167 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed12726 (r : Model) : Yes (asgn r) (seeds 12726) :=
  moveClause r 12726 (sparseMask 0x1b81f0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4167 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12728 (r : Model) : Yes (asgn r) (seeds 12728) :=
  moveClause r 12728 (sparseMask 0xbb010f0460) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq95 r) rfl
  let h2 := pos h (eq561 r) rfl
  h2 (swap r 4 3 (r.q.mono 9 4 3 h0 (swap r 3 9 h1)))

theorem seed12729 (r : Model) : Yes (asgn r) (seeds 12729) :=
  moveClause r 12729 (sparseMask 0x10f045d04db) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq560 r) rfl
  r.q.route 9 4 3 h0 h1 h2

theorem seed12731 (r : Model) : Yes (asgn r) (seeds 12731) :=
  moveClause r 12731 (sparseMask 0xe51f11) (by decide +kernel) fun h =>
  let h0 := neg h (eq4168 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.1 h1

theorem seed12732 (r : Model) : Yes (asgn r) (seeds 12732) :=
  moveClause r 12732 (sparseMask 0xc61f11) (by decide +kernel) fun h =>
  let h0 := neg h (eq4168 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed12733 (r : Model) : Yes (asgn r) (seeds 12733) :=
  moveClause r 12733 (sparseMask 0x1281f11) (by decide +kernel) fun h =>
  let h0 := neg h (eq4168 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12734 (r : Model) : Yes (asgn r) (seeds 12734) :=
  moveClause r 12734 (sparseMask 0xe91f13) (by decide +kernel) fun h =>
  let h0 := neg h (eq4169 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed12735 (r : Model) : Yes (asgn r) (seeds 12735) :=
  moveClause r 12735 (sparseMask 0xca1f13) (by decide +kernel) fun h =>
  let h0 := neg h (eq4169 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed12736 (r : Model) : Yes (asgn r) (seeds 12736) :=
  moveClause r 12736 (sparseMask 0x1541f13) (by decide +kernel) fun h =>
  let h0 := neg h (eq4169 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12737 (r : Model) : Yes (asgn r) (seeds 12737) :=
  moveClause r 12737 (sparseMask 0xed1f15) (by decide +kernel) fun h =>
  let h0 := neg h (eq4170 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed12738 (r : Model) : Yes (asgn r) (seeds 12738) :=
  moveClause r 12738 (sparseMask 0xce1f15) (by decide +kernel) fun h =>
  let h0 := neg h (eq4170 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed12739 (r : Model) : Yes (asgn r) (seeds 12739) :=
  moveClause r 12739 (sparseMask 0x17a1f15) (by decide +kernel) fun h =>
  let h0 := neg h (eq4170 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12740 (r : Model) : Yes (asgn r) (seeds 12740) :=
  moveClause r 12740 (sparseMask 0xcd00ee01791f16) (by decide +kernel) fun h =>
  let h0 := pos h (eq4170 r) rfl
  let h1 := pos h (eq120 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq190 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed12741 (r : Model) : Yes (asgn r) (seeds 12741) :=
  moveClause r 12741 (sparseMask 0xf11f17) (by decide +kernel) fun h =>
  let h0 := neg h (eq4171 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed12742 (r : Model) : Yes (asgn r) (seeds 12742) :=
  moveClause r 12742 (sparseMask 0xd21f17) (by decide +kernel) fun h =>
  let h0 := neg h (eq4171 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed12743 (r : Model) : Yes (asgn r) (seeds 12743) :=
  moveClause r 12743 (sparseMask 0x19a1f17) (by decide +kernel) fun h =>
  let h0 := neg h (eq4171 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12744 (r : Model) : Yes (asgn r) (seeds 12744) :=
  moveClause r 12744 (sparseMask 0xf91f19) (by decide +kernel) fun h =>
  let h0 := neg h (eq4172 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed12745 (r : Model) : Yes (asgn r) (seeds 12745) :=
  moveClause r 12745 (sparseMask 0xda1f19) (by decide +kernel) fun h =>
  let h0 := neg h (eq4172 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed12746 (r : Model) : Yes (asgn r) (seeds 12746) :=
  moveClause r 12746 (sparseMask 0x1b81f19) (by decide +kernel) fun h =>
  let h0 := neg h (eq4172 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12748 (r : Model) : Yes (asgn r) (seeds 12748) :=
  moveClause r 12748 (sparseMask 0xe6010f0127) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := pos h (eq116 r) rfl
  h2 ((r.q.mono 9 4 5 h0 (swap r 5 9 h1)))

theorem seed12749 (r : Model) : Yes (asgn r) (seeds 12749) :=
  moveClause r 12749 (sparseMask 0x10f058106c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq867 r) rfl
  let h2 := neg h (eq706 r) rfl
  r.q.route 9 4 5 h0 h1 h2

theorem seed12751 (r : Model) : Yes (asgn r) (seeds 12751) :=
  moveClause r 12751 (sparseMask 0xe91f1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4173 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed12752 (r : Model) : Yes (asgn r) (seeds 12752) :=
  moveClause r 12752 (sparseMask 0x1541f1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4173 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12753 (r : Model) : Yes (asgn r) (seeds 12753) :=
  moveClause r 12753 (sparseMask 0x1361f1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4174 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed12754 (r : Model) : Yes (asgn r) (seeds 12754) :=
  moveClause r 12754 (sparseMask 0x17a1f1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4174 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12755 (r : Model) : Yes (asgn r) (seeds 12755) :=
  moveClause r 12755 (sparseMask 0x13a1f1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4175 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed12756 (r : Model) : Yes (asgn r) (seeds 12756) :=
  moveClause r 12756 (sparseMask 0x19a1f1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4175 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12757 (r : Model) : Yes (asgn r) (seeds 12757) :=
  moveClause r 12757 (sparseMask 0x1b81f21) (by decide +kernel) fun h =>
  let h0 := neg h (eq4176 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12759 (r : Model) : Yes (asgn r) (seeds 12759) :=
  moveClause r 12759 (sparseMask 0xea010f0153) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq118 r) rfl
  h2 ((r.q.mono 9 4 6 h0 (swap r 6 9 h1)))

theorem seed12760 (r : Model) : Yes (asgn r) (seeds 12760) :=
  moveClause r 12760 (sparseMask 0x10f059b0793) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq719 r) rfl
  r.q.route 9 4 6 h0 h1 h2

theorem seed12762 (r : Model) : Yes (asgn r) (seeds 12762) :=
  moveClause r 12762 (sparseMask 0xed1f23) (by decide +kernel) fun h =>
  let h0 := neg h (eq4177 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed12763 (r : Model) : Yes (asgn r) (seeds 12763) :=
  moveClause r 12763 (sparseMask 0x15e1f23) (by decide +kernel) fun h =>
  let h0 := neg h (eq4177 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed12764 (r : Model) : Yes (asgn r) (seeds 12764) :=
  moveClause r 12764 (sparseMask 0x17a1f23) (by decide +kernel) fun h =>
  let h0 := neg h (eq4177 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12765 (r : Model) : Yes (asgn r) (seeds 12765) :=
  moveClause r 12765 (sparseMask 0xf11f25) (by decide +kernel) fun h =>
  let h0 := neg h (eq4178 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed12766 (r : Model) : Yes (asgn r) (seeds 12766) :=
  moveClause r 12766 (sparseMask 0x1621f25) (by decide +kernel) fun h =>
  let h0 := neg h (eq4178 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.1

theorem seed12767 (r : Model) : Yes (asgn r) (seeds 12767) :=
  moveClause r 12767 (sparseMask 0x19a1f25) (by decide +kernel) fun h =>
  let h0 := neg h (eq4178 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12768 (r : Model) : Yes (asgn r) (seeds 12768) :=
  moveClause r 12768 (sparseMask 0xf91f27) (by decide +kernel) fun h =>
  let h0 := neg h (eq4179 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed12769 (r : Model) : Yes (asgn r) (seeds 12769) :=
  moveClause r 12769 (sparseMask 0x16a1f27) (by decide +kernel) fun h =>
  let h0 := neg h (eq4179 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed12770 (r : Model) : Yes (asgn r) (seeds 12770) :=
  moveClause r 12770 (sparseMask 0x1b81f27) (by decide +kernel) fun h =>
  let h0 := neg h (eq4179 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12772 (r : Model) : Yes (asgn r) (seeds 12772) :=
  moveClause r 12772 (sparseMask 0xee010f0179) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq120 r) rfl
  h2 ((r.q.mono 9 4 7 h0 (swap r 7 9 h1)))

theorem seed12773 (r : Model) : Yes (asgn r) (seeds 12773) :=
  moveClause r 12773 (sparseMask 0x10f05b3084d) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1064 r) rfl
  let h2 := neg h (eq731 r) rfl
  r.q.route 9 4 7 h0 h1 h2

theorem seed12775 (r : Model) : Yes (asgn r) (seeds 12775) :=
  moveClause r 12775 (sparseMask 0xf11f29) (by decide +kernel) fun h =>
  let h0 := neg h (eq4180 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed12776 (r : Model) : Yes (asgn r) (seeds 12776) :=
  moveClause r 12776 (sparseMask 0x1841f29) (by decide +kernel) fun h =>
  let h0 := neg h (eq4180 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.1

theorem seed12777 (r : Model) : Yes (asgn r) (seeds 12777) :=
  moveClause r 12777 (sparseMask 0x19a1f29) (by decide +kernel) fun h =>
  let h0 := neg h (eq4180 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12778 (r : Model) : Yes (asgn r) (seeds 12778) :=
  moveClause r 12778 (sparseMask 0xf91f2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4181 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed12779 (r : Model) : Yes (asgn r) (seeds 12779) :=
  moveClause r 12779 (sparseMask 0x18c1f2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4181 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.1

end ElevenFiveSAT
