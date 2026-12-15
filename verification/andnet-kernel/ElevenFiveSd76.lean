import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed13680 (r : Model) : Yes (asgn r) (seeds 13680) :=
  moveClause r 13680 (sparseMask 0x14103ff04eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq513 r) rfl
  r.q.route 10 5 3 h0 h1 h2

theorem seed13682 (r : Model) : Yes (asgn r) (seeds 13682) :=
  moveClause r 13682 (sparseMask 0x11b2133) (by decide +kernel) fun h =>
  let h0 := neg h (eq4475 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed13683 (r : Model) : Yes (asgn r) (seeds 13683) :=
  moveClause r 13683 (sparseMask 0xca2133) (by decide +kernel) fun h =>
  let h0 := neg h (eq4475 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed13684 (r : Model) : Yes (asgn r) (seeds 13684) :=
  moveClause r 13684 (sparseMask 0x1582133) (by decide +kernel) fun h =>
  let h0 := neg h (eq4475 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13685 (r : Model) : Yes (asgn r) (seeds 13685) :=
  moveClause r 13685 (sparseMask 0x11f2135) (by decide +kernel) fun h =>
  let h0 := neg h (eq4476 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed13686 (r : Model) : Yes (asgn r) (seeds 13686) :=
  moveClause r 13686 (sparseMask 0xce2135) (by decide +kernel) fun h =>
  let h0 := neg h (eq4476 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed13687 (r : Model) : Yes (asgn r) (seeds 13687) :=
  moveClause r 13687 (sparseMask 0x17e2135) (by decide +kernel) fun h =>
  let h0 := neg h (eq4476 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13688 (r : Model) : Yes (asgn r) (seeds 13688) :=
  moveClause r 13688 (sparseMask 0x1232137) (by decide +kernel) fun h =>
  let h0 := neg h (eq4477 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed13689 (r : Model) : Yes (asgn r) (seeds 13689) :=
  moveClause r 13689 (sparseMask 0xd22137) (by decide +kernel) fun h =>
  let h0 := neg h (eq4477 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed13690 (r : Model) : Yes (asgn r) (seeds 13690) :=
  moveClause r 13690 (sparseMask 0x19e2137) (by decide +kernel) fun h =>
  let h0 := neg h (eq4477 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13691 (r : Model) : Yes (asgn r) (seeds 13691) :=
  moveClause r 13691 (sparseMask 0xd62139) (by decide +kernel) fun h =>
  let h0 := neg h (eq4478 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed13692 (r : Model) : Yes (asgn r) (seeds 13692) :=
  moveClause r 13692 (sparseMask 0x1b82139) (by decide +kernel) fun h =>
  let h0 := neg h (eq4478 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13694 (r : Model) : Yes (asgn r) (seeds 13694) :=
  moveClause r 13694 (sparseMask 0xff01140141) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := pos h (eq139 r) rfl
  h2 (r.q.trans 10 5 4 h0 h1)

theorem seed13695 (r : Model) : Yes (asgn r) (seeds 13695) :=
  moveClause r 13695 (sparseMask 0xe600f90141) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := pos h (eq116 r) rfl
  h2 (swap r 5 4 (r.q.mono 10 5 4 h0 (swap r 4 10 h1)))

theorem seed13696 (r : Model) : Yes (asgn r) (seeds 13696) :=
  moveClause r 13696 (sparseMask 0x141050705ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq645 r) rfl
  r.q.route 10 5 4 h0 h1 h2

theorem seed13698 (r : Model) : Yes (asgn r) (seeds 13698) :=
  moveClause r 13698 (sparseMask 0x104213b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4479 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed13699 (r : Model) : Yes (asgn r) (seeds 13699) :=
  moveClause r 13699 (sparseMask 0x158213b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4479 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13700 (r : Model) : Yes (asgn r) (seeds 13700) :=
  moveClause r 13700 (sparseMask 0x17e213d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4480 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13701 (r : Model) : Yes (asgn r) (seeds 13701) :=
  moveClause r 13701 (sparseMask 0x19e213f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4481 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13702 (r : Model) : Yes (asgn r) (seeds 13702) :=
  moveClause r 13702 (sparseMask 0x1b82141) (by decide +kernel) fun h =>
  let h0 := neg h (eq4482 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13704 (r : Model) : Yes (asgn r) (seeds 13704) :=
  moveClause r 13704 (sparseMask 0x11c01410157) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq143 r) rfl
  h2 ((r.q.mono 10 5 6 h0 (swap r 6 10 h1)))

theorem seed13705 (r : Model) : Yes (asgn r) (seeds 13705) :=
  moveClause r 13705 (sparseMask 0x1410687079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq837 r) rfl
  r.q.route 10 5 6 h0 h1 h2

theorem seed13707 (r : Model) : Yes (asgn r) (seeds 13707) :=
  moveClause r 13707 (sparseMask 0x17e2143) (by decide +kernel) fun h =>
  let h0 := neg h (eq4483 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13708 (r : Model) : Yes (asgn r) (seeds 13708) :=
  moveClause r 13708 (sparseMask 0x19e2145) (by decide +kernel) fun h =>
  let h0 := neg h (eq4484 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13709 (r : Model) : Yes (asgn r) (seeds 13709) :=
  moveClause r 13709 (sparseMask 0x1662147) (by decide +kernel) fun h =>
  let h0 := neg h (eq4485 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed13710 (r : Model) : Yes (asgn r) (seeds 13710) :=
  moveClause r 13710 (sparseMask 0x1b82147) (by decide +kernel) fun h =>
  let h0 := neg h (eq4485 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13712 (r : Model) : Yes (asgn r) (seeds 13712) :=
  moveClause r 13712 (sparseMask 0x1200141017d) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq145 r) rfl
  h2 ((r.q.mono 10 5 7 h0 (swap r 7 10 h1)))

theorem seed13713 (r : Model) : Yes (asgn r) (seeds 13713) :=
  moveClause r 13713 (sparseMask 0x141069d0857) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq848 r) rfl
  r.q.route 10 5 7 h0 h1 h2

theorem seed13715 (r : Model) : Yes (asgn r) (seeds 13715) :=
  moveClause r 13715 (sparseMask 0x1232149) (by decide +kernel) fun h =>
  let h0 := neg h (eq4486 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed13716 (r : Model) : Yes (asgn r) (seeds 13716) :=
  moveClause r 13716 (sparseMask 0x19e2149) (by decide +kernel) fun h =>
  let h0 := neg h (eq4486 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13717 (r : Model) : Yes (asgn r) (seeds 13717) :=
  moveClause r 13717 (sparseMask 0x1b8214b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4487 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13719 (r : Model) : Yes (asgn r) (seeds 13719) :=
  moveClause r 13719 (sparseMask 0x1240141019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq147 r) rfl
  h2 ((r.q.mono 10 5 8 h0 (swap r 8 10 h1)))

theorem seed13720 (r : Model) : Yes (asgn r) (seeds 13720) :=
  moveClause r 13720 (sparseMask 0x14106b108f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq858 r) rfl
  r.q.route 10 5 8 h0 h1 h2

theorem seed13722 (r : Model) : Yes (asgn r) (seeds 13722) :=
  moveClause r 13722 (sparseMask 0x1a4214d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4488 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.1

theorem seed13723 (r : Model) : Yes (asgn r) (seeds 13723) :=
  moveClause r 13723 (sparseMask 0x1b8214d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4488 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13725 (r : Model) : Yes (asgn r) (seeds 13725) :=
  moveClause r 13725 (sparseMask 0x128014101b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq149 r) rfl
  h2 ((r.q.mono 10 5 9 h0 (swap r 9 10 h1)))

theorem seed13726 (r : Model) : Yes (asgn r) (seeds 13726) :=
  moveClause r 13726 (sparseMask 0x14106c3096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq867 r) rfl
  r.q.route 10 5 9 h0 h1 h2

theorem seed13729 (r : Model) : Yes (asgn r) (seeds 13729) :=
  moveClause r 13729 (sparseMask 0x3a00610169) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq50 r) rfl
  let h2 := pos h (eq30 r) rfl
  h2 (swap r 6 0 (r.q.mono 10 6 0 h0 (swap r 0 10 h1)))

theorem seed13730 (r : Model) : Yes (asgn r) (seeds 13730) :=
  moveClause r 13730 (sparseMask 0x3700600169) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := pos h (eq49 r) rfl
  h2 (r.q.trans 10 6 1 h0 h1)

theorem seed13731 (r : Model) : Yes (asgn r) (seeds 13731) :=
  moveClause r 13731 (sparseMask 0x1000270169) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := pos h (eq9 r) rfl
  h2 (swap r 6 1 (r.q.mono 10 6 1 h0 (swap r 1 10 h1)))

theorem seed13732 (r : Model) : Yes (asgn r) (seeds 13732) :=
  moveClause r 13732 (sparseMask 0x16901e302d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq243 r) rfl
  r.q.route 10 6 1 h0 h1 h2

theorem seed13734 (r : Model) : Yes (asgn r) (seeds 13734) :=
  moveClause r 13734 (sparseMask 0x2e214f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4493 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed13735 (r : Model) : Yes (asgn r) (seeds 13735) :=
  moveClause r 13735 (sparseMask 0x422151) (by decide +kernel) fun h =>
  let h0 := neg h (eq4494 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed13736 (r : Model) : Yes (asgn r) (seeds 13736) :=
  moveClause r 13736 (sparseMask 0x17e2151) (by decide +kernel) fun h =>
  let h0 := neg h (eq4494 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13737 (r : Model) : Yes (asgn r) (seeds 13737) :=
  moveClause r 13737 (sparseMask 0x14f2153) (by decide +kernel) fun h =>
  let h0 := neg h (eq4495 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed13738 (r : Model) : Yes (asgn r) (seeds 13738) :=
  moveClause r 13738 (sparseMask 0x4c2153) (by decide +kernel) fun h =>
  let h0 := neg h (eq4495 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed13739 (r : Model) : Yes (asgn r) (seeds 13739) :=
  moveClause r 13739 (sparseMask 0x19e2153) (by decide +kernel) fun h =>
  let h0 := neg h (eq4495 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13740 (r : Model) : Yes (asgn r) (seeds 13740) :=
  moveClause r 13740 (sparseMask 0x562155) (by decide +kernel) fun h =>
  let h0 := neg h (eq4496 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed13741 (r : Model) : Yes (asgn r) (seeds 13741) :=
  moveClause r 13741 (sparseMask 0x1b82155) (by decide +kernel) fun h =>
  let h0 := neg h (eq4496 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13743 (r : Model) : Yes (asgn r) (seeds 13743) :=
  moveClause r 13743 (sparseMask 0x8f00a00169) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := pos h (eq81 r) rfl
  h2 (r.q.trans 10 6 2 h0 h1)

theorem seed13744 (r : Model) : Yes (asgn r) (seeds 13744) :=
  moveClause r 13744 (sparseMask 0x7600850169) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := pos h (eq60 r) rfl
  h2 (swap r 6 2 (r.q.mono 10 6 2 h0 (swap r 2 10 h1)))

theorem seed13745 (r : Model) : Yes (asgn r) (seeds 13745) :=
  moveClause r 13745 (sparseMask 0x16902f703e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq381 r) rfl
  r.q.route 10 6 2 h0 h1 h2

theorem seed13747 (r : Model) : Yes (asgn r) (seeds 13747) :=
  moveClause r 13747 (sparseMask 0x8c2157) (by decide +kernel) fun h =>
  let h0 := neg h (eq4497 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed13748 (r : Model) : Yes (asgn r) (seeds 13748) :=
  moveClause r 13748 (sparseMask 0x14b2159) (by decide +kernel) fun h =>
  let h0 := neg h (eq4498 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed13749 (r : Model) : Yes (asgn r) (seeds 13749) :=
  moveClause r 13749 (sparseMask 0x942159) (by decide +kernel) fun h =>
  let h0 := neg h (eq4498 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed13750 (r : Model) : Yes (asgn r) (seeds 13750) :=
  moveClause r 13750 (sparseMask 0x17e2159) (by decide +kernel) fun h =>
  let h0 := neg h (eq4498 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13751 (r : Model) : Yes (asgn r) (seeds 13751) :=
  moveClause r 13751 (sparseMask 0x14f215b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4499 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed13752 (r : Model) : Yes (asgn r) (seeds 13752) :=
  moveClause r 13752 (sparseMask 0x98215b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4499 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed13753 (r : Model) : Yes (asgn r) (seeds 13753) :=
  moveClause r 13753 (sparseMask 0x19e215b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4499 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13754 (r : Model) : Yes (asgn r) (seeds 13754) :=
  moveClause r 13754 (sparseMask 0x9c215d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4500 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed13755 (r : Model) : Yes (asgn r) (seeds 13755) :=
  moveClause r 13755 (sparseMask 0x1b8215d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4500 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13757 (r : Model) : Yes (asgn r) (seeds 13757) :=
  moveClause r 13757 (sparseMask 0xc900da0169) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := pos h (eq110 r) rfl
  h2 (r.q.trans 10 6 3 h0 h1)

theorem seed13758 (r : Model) : Yes (asgn r) (seeds 13758) :=
  moveClause r 13758 (sparseMask 0xb000bf0169) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := pos h (eq89 r) rfl
  h2 (swap r 6 3 (r.q.mono 10 6 3 h0 (swap r 3 10 h1)))

theorem seed13759 (r : Model) : Yes (asgn r) (seeds 13759) :=
  moveClause r 13759 (sparseMask 0x169040504eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq516 r) rfl
  r.q.route 10 6 3 h0 h1 h2

theorem seed13761 (r : Model) : Yes (asgn r) (seeds 13761) :=
  moveClause r 13761 (sparseMask 0xc6215f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4501 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed13762 (r : Model) : Yes (asgn r) (seeds 13762) :=
  moveClause r 13762 (sparseMask 0x12c215f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4501 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13763 (r : Model) : Yes (asgn r) (seeds 13763) :=
  moveClause r 13763 (sparseMask 0x17e2161) (by decide +kernel) fun h =>
  let h0 := neg h (eq4502 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13764 (r : Model) : Yes (asgn r) (seeds 13764) :=
  moveClause r 13764 (sparseMask 0xd22163) (by decide +kernel) fun h =>
  let h0 := neg h (eq4503 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed13765 (r : Model) : Yes (asgn r) (seeds 13765) :=
  moveClause r 13765 (sparseMask 0x19e2163) (by decide +kernel) fun h =>
  let h0 := neg h (eq4503 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13766 (r : Model) : Yes (asgn r) (seeds 13766) :=
  moveClause r 13766 (sparseMask 0xd62165) (by decide +kernel) fun h =>
  let h0 := neg h (eq4504 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed13767 (r : Model) : Yes (asgn r) (seeds 13767) :=
  moveClause r 13767 (sparseMask 0x1b82165) (by decide +kernel) fun h =>
  let h0 := neg h (eq4504 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13769 (r : Model) : Yes (asgn r) (seeds 13769) :=
  moveClause r 13769 (sparseMask 0x10301140169) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := pos h (eq139 r) rfl
  h2 (r.q.trans 10 6 4 h0 h1)

theorem seed13770 (r : Model) : Yes (asgn r) (seeds 13770) :=
  moveClause r 13770 (sparseMask 0xea00f90169) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := pos h (eq118 r) rfl
  h2 (swap r 6 4 (r.q.mono 10 6 4 h0 (swap r 4 10 h1)))

theorem seed13771 (r : Model) : Yes (asgn r) (seeds 13771) :=
  moveClause r 13771 (sparseMask 0x169050d05ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq648 r) rfl
  r.q.route 10 6 4 h0 h1 h2

theorem seed13773 (r : Model) : Yes (asgn r) (seeds 13773) :=
  moveClause r 13773 (sparseMask 0x11b2167) (by decide +kernel) fun h =>
  let h0 := neg h (eq4505 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed13774 (r : Model) : Yes (asgn r) (seeds 13774) :=
  moveClause r 13774 (sparseMask 0x1002167) (by decide +kernel) fun h =>
  let h0 := neg h (eq4505 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed13775 (r : Model) : Yes (asgn r) (seeds 13775) :=
  moveClause r 13775 (sparseMask 0x12c2167) (by decide +kernel) fun h =>
  let h0 := neg h (eq4505 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13776 (r : Model) : Yes (asgn r) (seeds 13776) :=
  moveClause r 13776 (sparseMask 0x1082169) (by decide +kernel) fun h =>
  let h0 := neg h (eq4506 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed13777 (r : Model) : Yes (asgn r) (seeds 13777) :=
  moveClause r 13777 (sparseMask 0x17e2169) (by decide +kernel) fun h =>
  let h0 := neg h (eq4506 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13778 (r : Model) : Yes (asgn r) (seeds 13778) :=
  moveClause r 13778 (sparseMask 0x10c216b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4507 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed13779 (r : Model) : Yes (asgn r) (seeds 13779) :=
  moveClause r 13779 (sparseMask 0x19e216b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4507 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13780 (r : Model) : Yes (asgn r) (seeds 13780) :=
  moveClause r 13780 (sparseMask 0x110216d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4508 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed13781 (r : Model) : Yes (asgn r) (seeds 13781) :=
  moveClause r 13781 (sparseMask 0x1b8216d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4508 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13783 (r : Model) : Yes (asgn r) (seeds 13783) :=
  moveClause r 13783 (sparseMask 0x13101420169) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := pos h (eq162 r) rfl
  h2 (r.q.trans 10 6 5 h0 h1)

theorem seed13784 (r : Model) : Yes (asgn r) (seeds 13784) :=
  moveClause r 13784 (sparseMask 0x11c012b0169) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := pos h (eq143 r) rfl
  h2 (swap r 6 5 (r.q.mono 10 6 5 h0 (swap r 5 10 h1)))

theorem seed13785 (r : Model) : Yes (asgn r) (seeds 13785) :=
  moveClause r 13785 (sparseMask 0x169060706d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq773 r) rfl
  r.q.route 10 6 5 h0 h1 h2

theorem seed13787 (r : Model) : Yes (asgn r) (seeds 13787) :=
  moveClause r 13787 (sparseMask 0x136216f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4509 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed13788 (r : Model) : Yes (asgn r) (seeds 13788) :=
  moveClause r 13788 (sparseMask 0x17e216f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4509 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13789 (r : Model) : Yes (asgn r) (seeds 13789) :=
  moveClause r 13789 (sparseMask 0x19e2171) (by decide +kernel) fun h =>
  let h0 := neg h (eq4510 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13790 (r : Model) : Yes (asgn r) (seeds 13790) :=
  moveClause r 13790 (sparseMask 0x1b82173) (by decide +kernel) fun h =>
  let h0 := neg h (eq4511 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13792 (r : Model) : Yes (asgn r) (seeds 13792) :=
  moveClause r 13792 (sparseMask 0x14c0169017d) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq167 r) rfl
  h2 ((r.q.mono 10 6 7 h0 (swap r 7 10 h1)))

theorem seed13793 (r : Model) : Yes (asgn r) (seeds 13793) :=
  moveClause r 13793 (sparseMask 0x16907710857) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq954 r) rfl
  r.q.route 10 6 7 h0 h1 h2

theorem seed13795 (r : Model) : Yes (asgn r) (seeds 13795) :=
  moveClause r 13795 (sparseMask 0x1842175) (by decide +kernel) fun h =>
  let h0 := neg h (eq4512 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.1

theorem seed13796 (r : Model) : Yes (asgn r) (seeds 13796) :=
  moveClause r 13796 (sparseMask 0x19e2175) (by decide +kernel) fun h =>
  let h0 := neg h (eq4512 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13797 (r : Model) : Yes (asgn r) (seeds 13797) :=
  moveClause r 13797 (sparseMask 0x1882177) (by decide +kernel) fun h =>
  let h0 := neg h (eq4513 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.1

theorem seed13798 (r : Model) : Yes (asgn r) (seeds 13798) :=
  moveClause r 13798 (sparseMask 0x1b82177) (by decide +kernel) fun h =>
  let h0 := neg h (eq4513 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13800 (r : Model) : Yes (asgn r) (seeds 13800) :=
  moveClause r 13800 (sparseMask 0x1500169019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq169 r) rfl
  h2 ((r.q.mono 10 6 8 h0 (swap r 8 10 h1)))

theorem seed13801 (r : Model) : Yes (asgn r) (seeds 13801) :=
  moveClause r 13801 (sparseMask 0x169078308f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq963 r) rfl
  r.q.route 10 6 8 h0 h1 h2

theorem seed13802 (r : Model) : Yes (asgn r) (seeds 13802) :=
  moveClause r 13802 (sparseMask 0x6f1079f0877) (by decide +kernel) fun h =>
  let h0 := neg h (eq977 r) rfl
  let h1 := neg h (eq890 r) rfl
  let h2 := neg h (eq1085 r) rfl
  r.q.triangle 10 6 8 h0 h1 h2

theorem seed13804 (r : Model) : Yes (asgn r) (seeds 13804) :=
  moveClause r 13804 (sparseMask 0x1a42179) (by decide +kernel) fun h =>
  let h0 := neg h (eq4514 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.1

theorem seed13805 (r : Model) : Yes (asgn r) (seeds 13805) :=
  moveClause r 13805 (sparseMask 0x1b82179) (by decide +kernel) fun h =>
  let h0 := neg h (eq4514 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13807 (r : Model) : Yes (asgn r) (seeds 13807) :=
  moveClause r 13807 (sparseMask 0x154016901b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq171 r) rfl
  h2 ((r.q.mono 10 6 9 h0 (swap r 9 10 h1)))

theorem seed13810 (r : Model) : Yes (asgn r) (seeds 13810) :=
  moveClause r 13810 (sparseMask 0x440061018b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq50 r) rfl
  let h2 := pos h (eq35 r) rfl
  h2 (swap r 7 0 (r.q.mono 10 7 0 h0 (swap r 0 10 h1)))

theorem seed13812 (r : Model) : Yes (asgn r) (seeds 13812) :=
  moveClause r 13812 (sparseMask 0x8217b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4515 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed13813 (r : Model) : Yes (asgn r) (seeds 13813) :=
  moveClause r 13813 (sparseMask 0xe217d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4516 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed13814 (r : Model) : Yes (asgn r) (seeds 13814) :=
  moveClause r 13814 (sparseMask 0x1a217f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4517 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed13815 (r : Model) : Yes (asgn r) (seeds 13815) :=
  moveClause r 13815 (sparseMask 0x202181) (by decide +kernel) fun h =>
  let h0 := neg h (eq4518 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed13816 (r : Model) : Yes (asgn r) (seeds 13816) :=
  moveClause r 13816 (sparseMask 0x1b82181) (by decide +kernel) fun h =>
  let h0 := neg h (eq4518 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13818 (r : Model) : Yes (asgn r) (seeds 13818) :=
  moveClause r 13818 (sparseMask 0x410060018b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := pos h (eq49 r) rfl
  h2 (r.q.trans 10 7 1 h0 h1)

theorem seed13819 (r : Model) : Yes (asgn r) (seeds 13819) :=
  moveClause r 13819 (sparseMask 0x160027018b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := pos h (eq12 r) rfl
  h2 (swap r 7 1 (r.q.mono 10 7 1 h0 (swap r 1 10 h1)))

theorem seed13820 (r : Model) : Yes (asgn r) (seeds 13820) :=
  moveClause r 13820 (sparseMask 0x18b01e902d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq246 r) rfl
  r.q.route 10 7 1 h0 h1 h2

theorem seed13822 (r : Model) : Yes (asgn r) (seeds 13822) :=
  moveClause r 13822 (sparseMask 0x2e2183) (by decide +kernel) fun h =>
  let h0 := neg h (eq4519 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed13823 (r : Model) : Yes (asgn r) (seeds 13823) :=
  moveClause r 13823 (sparseMask 0x382185) (by decide +kernel) fun h =>
  let h0 := neg h (eq4520 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed13824 (r : Model) : Yes (asgn r) (seeds 13824) :=
  moveClause r 13824 (sparseMask 0x4c2187) (by decide +kernel) fun h =>
  let h0 := neg h (eq4521 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed13825 (r : Model) : Yes (asgn r) (seeds 13825) :=
  moveClause r 13825 (sparseMask 0x19e2187) (by decide +kernel) fun h =>
  let h0 := neg h (eq4521 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13826 (r : Model) : Yes (asgn r) (seeds 13826) :=
  moveClause r 13826 (sparseMask 0x562189) (by decide +kernel) fun h =>
  let h0 := neg h (eq4522 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed13827 (r : Model) : Yes (asgn r) (seeds 13827) :=
  moveClause r 13827 (sparseMask 0x1b82189) (by decide +kernel) fun h =>
  let h0 := neg h (eq4522 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13829 (r : Model) : Yes (asgn r) (seeds 13829) :=
  moveClause r 13829 (sparseMask 0x9300a0018b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := pos h (eq81 r) rfl
  h2 (r.q.trans 10 7 2 h0 h1)

theorem seed13830 (r : Model) : Yes (asgn r) (seeds 13830) :=
  moveClause r 13830 (sparseMask 0x7a0085018b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := pos h (eq62 r) rfl
  h2 (swap r 7 2 (r.q.mono 10 7 2 h0 (swap r 2 10 h1)))

theorem seed13831 (r : Model) : Yes (asgn r) (seeds 13831) :=
  moveClause r 13831 (sparseMask 0x18b02fd03e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq384 r) rfl
  r.q.route 10 7 2 h0 h1 h2

theorem seed13833 (r : Model) : Yes (asgn r) (seeds 13833) :=
  moveClause r 13833 (sparseMask 0x8c218b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4523 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed13834 (r : Model) : Yes (asgn r) (seeds 13834) :=
  moveClause r 13834 (sparseMask 0x12c218b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4523 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13835 (r : Model) : Yes (asgn r) (seeds 13835) :=
  moveClause r 13835 (sparseMask 0x14b218d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4524 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed13836 (r : Model) : Yes (asgn r) (seeds 13836) :=
  moveClause r 13836 (sparseMask 0x90218d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4524 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed13837 (r : Model) : Yes (asgn r) (seeds 13837) :=
  moveClause r 13837 (sparseMask 0x158218d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4524 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13838 (r : Model) : Yes (asgn r) (seeds 13838) :=
  moveClause r 13838 (sparseMask 0x175218f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4525 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed13839 (r : Model) : Yes (asgn r) (seeds 13839) :=
  moveClause r 13839 (sparseMask 0x98218f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4525 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed13840 (r : Model) : Yes (asgn r) (seeds 13840) :=
  moveClause r 13840 (sparseMask 0x19e218f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4525 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13841 (r : Model) : Yes (asgn r) (seeds 13841) :=
  moveClause r 13841 (sparseMask 0x1792191) (by decide +kernel) fun h =>
  let h0 := neg h (eq4526 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed13842 (r : Model) : Yes (asgn r) (seeds 13842) :=
  moveClause r 13842 (sparseMask 0x9c2191) (by decide +kernel) fun h =>
  let h0 := neg h (eq4526 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed13843 (r : Model) : Yes (asgn r) (seeds 13843) :=
  moveClause r 13843 (sparseMask 0x1b82191) (by decide +kernel) fun h =>
  let h0 := neg h (eq4526 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13845 (r : Model) : Yes (asgn r) (seeds 13845) :=
  moveClause r 13845 (sparseMask 0xcd00da018b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := pos h (eq110 r) rfl
  h2 (r.q.trans 10 7 3 h0 h1)

theorem seed13846 (r : Model) : Yes (asgn r) (seeds 13846) :=
  moveClause r 13846 (sparseMask 0xb400bf018b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := pos h (eq91 r) rfl
  h2 (swap r 7 3 (r.q.mono 10 7 3 h0 (swap r 3 10 h1)))

theorem seed13848 (r : Model) : Yes (asgn r) (seeds 13848) :=
  moveClause r 13848 (sparseMask 0xc62193) (by decide +kernel) fun h =>
  let h0 := neg h (eq4527 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed13849 (r : Model) : Yes (asgn r) (seeds 13849) :=
  moveClause r 13849 (sparseMask 0x12c2193) (by decide +kernel) fun h =>
  let h0 := neg h (eq4527 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13850 (r : Model) : Yes (asgn r) (seeds 13850) :=
  moveClause r 13850 (sparseMask 0x14b2195) (by decide +kernel) fun h =>
  let h0 := neg h (eq4528 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed13851 (r : Model) : Yes (asgn r) (seeds 13851) :=
  moveClause r 13851 (sparseMask 0x1582195) (by decide +kernel) fun h =>
  let h0 := neg h (eq4528 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13852 (r : Model) : Yes (asgn r) (seeds 13852) :=
  moveClause r 13852 (sparseMask 0xd22197) (by decide +kernel) fun h =>
  let h0 := neg h (eq4529 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed13853 (r : Model) : Yes (asgn r) (seeds 13853) :=
  moveClause r 13853 (sparseMask 0x19e2197) (by decide +kernel) fun h =>
  let h0 := neg h (eq4529 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13854 (r : Model) : Yes (asgn r) (seeds 13854) :=
  moveClause r 13854 (sparseMask 0xd62199) (by decide +kernel) fun h =>
  let h0 := neg h (eq4530 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed13855 (r : Model) : Yes (asgn r) (seeds 13855) :=
  moveClause r 13855 (sparseMask 0x1b82199) (by decide +kernel) fun h =>
  let h0 := neg h (eq4530 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13857 (r : Model) : Yes (asgn r) (seeds 13857) :=
  moveClause r 13857 (sparseMask 0x1070114018b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := pos h (eq139 r) rfl
  h2 (r.q.trans 10 7 4 h0 h1)

theorem seed13858 (r : Model) : Yes (asgn r) (seeds 13858) :=
  moveClause r 13858 (sparseMask 0xee00f9018b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := pos h (eq120 r) rfl
  h2 (swap r 7 4 (r.q.mono 10 7 4 h0 (swap r 4 10 h1)))

theorem seed13859 (r : Model) : Yes (asgn r) (seeds 13859) :=
  moveClause r 13859 (sparseMask 0x18b051305ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq651 r) rfl
  r.q.route 10 7 4 h0 h1 h2

end ElevenFiveSAT
