import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed19620 (r : Model) : Yes (asgn r) (seeds 19620) :=
  moveClause r 19620 (sparseMask 0x2a3d2a3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5689 r) rfl
  let h1 := neg h (eq5688 r) rfl
  h0.1 h1

theorem seed19621 (r : Model) : Yes (asgn r) (seeds 19621) :=
  moveClause r 19621 (sparseMask 0xab32a3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5689 r) rfl
  let h1 := neg h (eq1371 r) rfl
  h0.2.1 h1

theorem seed19622 (r : Model) : Yes (asgn r) (seeds 19622) :=
  moveClause r 19622 (sparseMask 0x9792a3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5689 r) rfl
  let h1 := neg h (eq1214 r) rfl
  h0.2.2 h1

theorem seed19623 (r : Model) : Yes (asgn r) (seeds 19623) :=
  moveClause r 19623 (sparseMask 0x97a0ab42a3e2a40) (by decide +kernel) fun h =>
  let h0 := pos h (eq5689 r) rfl
  let h1 := pos h (eq5688 r) rfl
  let h2 := pos h (eq1371 r) rfl
  let h3 := pos h (eq1214 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19625 (r : Model) : Yes (asgn r) (seeds 19625) :=
  moveClause r 19625 (sparseMask 0x6d2a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq5690 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.1 h1

theorem seed19626 (r : Model) : Yes (asgn r) (seeds 19626) :=
  moveClause r 19626 (sparseMask 0x9d12a43) (by decide +kernel) fun h =>
  let h0 := neg h (eq5691 r) rfl
  let h1 := neg h (eq1258 r) rfl
  h0.2.1 h1

theorem seed19627 (r : Model) : Yes (asgn r) (seeds 19627) :=
  moveClause r 19627 (sparseMask 0x512a43) (by decide +kernel) fun h =>
  let h0 := neg h (eq5691 r) rfl
  let h1 := neg h (eq42 r) rfl
  h0.2.2 h1

theorem seed19628 (r : Model) : Yes (asgn r) (seeds 19628) :=
  moveClause r 19628 (sparseMask 0x5209d22a422a44) (by decide +kernel) fun h =>
  let h0 := pos h (eq5691 r) rfl
  let h1 := pos h (eq5690 r) rfl
  let h2 := pos h (eq1258 r) rfl
  let h3 := pos h (eq42 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19629 (r : Model) : Yes (asgn r) (seeds 19629) :=
  moveClause r 19629 (sparseMask 0x2052a45) (by decide +kernel) fun h =>
  let h0 := neg h (eq5692 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.1 h1

theorem seed19630 (r : Model) : Yes (asgn r) (seeds 19630) :=
  moveClause r 19630 (sparseMask 0x1c02062a46) (by decide +kernel) fun h =>
  let h0 := pos h (eq5692 r) rfl
  let h1 := pos h (eq260 r) rfl
  let h2 := pos h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19631 (r : Model) : Yes (asgn r) (seeds 19631) :=
  moveClause r 19631 (sparseMask 0x2a452a47) (by decide +kernel) fun h =>
  let h0 := neg h (eq5693 r) rfl
  let h1 := neg h (eq5692 r) rfl
  h0.1 h1

theorem seed19632 (r : Model) : Yes (asgn r) (seeds 19632) :=
  moveClause r 19632 (sparseMask 0xa5f2a47) (by decide +kernel) fun h =>
  let h0 := neg h (eq5693 r) rfl
  let h1 := neg h (eq1329 r) rfl
  h0.2.1 h1

theorem seed19633 (r : Model) : Yes (asgn r) (seeds 19633) :=
  moveClause r 19633 (sparseMask 0x1f12a47) (by decide +kernel) fun h =>
  let h0 := neg h (eq5693 r) rfl
  let h1 := neg h (eq250 r) rfl
  h0.2.2 h1

theorem seed19634 (r : Model) : Yes (asgn r) (seeds 19634) :=
  moveClause r 19634 (sparseMask 0x1f20a602a462a48) (by decide +kernel) fun h =>
  let h0 := pos h (eq5693 r) rfl
  let h1 := pos h (eq5692 r) rfl
  let h2 := pos h (eq1329 r) rfl
  let h3 := pos h (eq250 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19635 (r : Model) : Yes (asgn r) (seeds 19635) :=
  moveClause r 19635 (sparseMask 0x3352a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq5694 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.1 h1

theorem seed19636 (r : Model) : Yes (asgn r) (seeds 19636) :=
  moveClause r 19636 (sparseMask 0xb72a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq5694 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.2 h1

theorem seed19637 (r : Model) : Yes (asgn r) (seeds 19637) :=
  moveClause r 19637 (sparseMask 0xb803362a4a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5694 r) rfl
  let h1 := pos h (eq412 r) rfl
  let h2 := pos h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19638 (r : Model) : Yes (asgn r) (seeds 19638) :=
  moveClause r 19638 (sparseMask 0x2a492a4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5695 r) rfl
  let h1 := neg h (eq5694 r) rfl
  h0.1 h1

theorem seed19639 (r : Model) : Yes (asgn r) (seeds 19639) :=
  moveClause r 19639 (sparseMask 0xa6d2a4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5695 r) rfl
  let h1 := neg h (eq1336 r) rfl
  h0.2.1 h1

theorem seed19640 (r : Model) : Yes (asgn r) (seeds 19640) :=
  moveClause r 19640 (sparseMask 0x4132a4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5695 r) rfl
  let h1 := neg h (eq523 r) rfl
  h0.2.2 h1

theorem seed19641 (r : Model) : Yes (asgn r) (seeds 19641) :=
  moveClause r 19641 (sparseMask 0x4140a6e2a4a2a4c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5695 r) rfl
  let h1 := pos h (eq5694 r) rfl
  let h2 := pos h (eq1336 r) rfl
  let h3 := pos h (eq523 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19642 (r : Model) : Yes (asgn r) (seeds 19642) :=
  moveClause r 19642 (sparseMask 0x3572a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5696 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed19643 (r : Model) : Yes (asgn r) (seeds 19643) :=
  moveClause r 19643 (sparseMask 0xf12a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5696 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.2 h1

theorem seed19644 (r : Model) : Yes (asgn r) (seeds 19644) :=
  moveClause r 19644 (sparseMask 0xf203582a4e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5696 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := pos h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19645 (r : Model) : Yes (asgn r) (seeds 19645) :=
  moveClause r 19645 (sparseMask 0x2a4d2a4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5697 r) rfl
  let h1 := neg h (eq5696 r) rfl
  h0.1 h1

theorem seed19646 (r : Model) : Yes (asgn r) (seeds 19646) :=
  moveClause r 19646 (sparseMask 0xa7d2a4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5697 r) rfl
  let h1 := neg h (eq1344 r) rfl
  h0.2.1 h1

theorem seed19647 (r : Model) : Yes (asgn r) (seeds 19647) :=
  moveClause r 19647 (sparseMask 0x51b2a4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5697 r) rfl
  let h1 := neg h (eq655 r) rfl
  h0.2.2 h1

theorem seed19648 (r : Model) : Yes (asgn r) (seeds 19648) :=
  moveClause r 19648 (sparseMask 0x51c0a7e2a4e2a50) (by decide +kernel) fun h =>
  let h0 := pos h (eq5697 r) rfl
  let h1 := pos h (eq5696 r) rfl
  let h2 := pos h (eq1344 r) rfl
  let h3 := pos h (eq655 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19649 (r : Model) : Yes (asgn r) (seeds 19649) :=
  moveClause r 19649 (sparseMask 0x1232a51) (by decide +kernel) fun h =>
  let h0 := neg h (eq5698 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed19650 (r : Model) : Yes (asgn r) (seeds 19650) :=
  moveClause r 19650 (sparseMask 0x712a51) (by decide +kernel) fun h =>
  let h0 := neg h (eq5698 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.2 h1

theorem seed19651 (r : Model) : Yes (asgn r) (seeds 19651) :=
  moveClause r 19651 (sparseMask 0x7201242a52) (by decide +kernel) fun h =>
  let h0 := pos h (eq5698 r) rfl
  let h1 := pos h (eq147 r) rfl
  let h2 := pos h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19652 (r : Model) : Yes (asgn r) (seeds 19652) :=
  moveClause r 19652 (sparseMask 0x2a512a53) (by decide +kernel) fun h =>
  let h0 := neg h (eq5699 r) rfl
  let h1 := neg h (eq5698 r) rfl
  h0.1 h1

theorem seed19653 (r : Model) : Yes (asgn r) (seeds 19653) :=
  moveClause r 19653 (sparseMask 0xa8b2a53) (by decide +kernel) fun h =>
  let h0 := neg h (eq5699 r) rfl
  let h1 := neg h (eq1351 r) rfl
  h0.2.1 h1

theorem seed19654 (r : Model) : Yes (asgn r) (seeds 19654) :=
  moveClause r 19654 (sparseMask 0x6152a53) (by decide +kernel) fun h =>
  let h0 := neg h (eq5699 r) rfl
  let h1 := neg h (eq780 r) rfl
  h0.2.2 h1

theorem seed19655 (r : Model) : Yes (asgn r) (seeds 19655) :=
  moveClause r 19655 (sparseMask 0x6160a8c2a522a54) (by decide +kernel) fun h =>
  let h0 := pos h (eq5699 r) rfl
  let h1 := pos h (eq5698 r) rfl
  let h2 := pos h (eq1351 r) rfl
  let h3 := pos h (eq780 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19656 (r : Model) : Yes (asgn r) (seeds 19656) :=
  moveClause r 19656 (sparseMask 0x14f2a55) (by decide +kernel) fun h =>
  let h0 := neg h (eq5700 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed19657 (r : Model) : Yes (asgn r) (seeds 19657) :=
  moveClause r 19657 (sparseMask 0x752a55) (by decide +kernel) fun h =>
  let h0 := neg h (eq5700 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.2 h1

theorem seed19658 (r : Model) : Yes (asgn r) (seeds 19658) :=
  moveClause r 19658 (sparseMask 0x7601502a56) (by decide +kernel) fun h =>
  let h0 := pos h (eq5700 r) rfl
  let h1 := pos h (eq169 r) rfl
  let h2 := pos h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19659 (r : Model) : Yes (asgn r) (seeds 19659) :=
  moveClause r 19659 (sparseMask 0x2a552a57) (by decide +kernel) fun h =>
  let h0 := neg h (eq5701 r) rfl
  let h1 := neg h (eq5700 r) rfl
  h0.1 h1

theorem seed19660 (r : Model) : Yes (asgn r) (seeds 19660) :=
  moveClause r 19660 (sparseMask 0xa972a57) (by decide +kernel) fun h =>
  let h0 := neg h (eq5701 r) rfl
  let h1 := neg h (eq1357 r) rfl
  h0.2.1 h1

theorem seed19661 (r : Model) : Yes (asgn r) (seeds 19661) :=
  moveClause r 19661 (sparseMask 0x6f32a57) (by decide +kernel) fun h =>
  let h0 := neg h (eq5701 r) rfl
  let h1 := neg h (eq891 r) rfl
  h0.2.2 h1

theorem seed19662 (r : Model) : Yes (asgn r) (seeds 19662) :=
  moveClause r 19662 (sparseMask 0x6f40a982a562a58) (by decide +kernel) fun h =>
  let h0 := pos h (eq5701 r) rfl
  let h1 := pos h (eq5700 r) rfl
  let h2 := pos h (eq1357 r) rfl
  let h3 := pos h (eq891 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19663 (r : Model) : Yes (asgn r) (seeds 19663) :=
  moveClause r 19663 (sparseMask 0x7a01762a5a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5702 r) rfl
  let h1 := pos h (eq188 r) rfl
  let h2 := pos h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19664 (r : Model) : Yes (asgn r) (seeds 19664) :=
  moveClause r 19664 (sparseMask 0x2a592a5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5703 r) rfl
  let h1 := neg h (eq5702 r) rfl
  h0.1 h1

theorem seed19665 (r : Model) : Yes (asgn r) (seeds 19665) :=
  moveClause r 19665 (sparseMask 0xaa12a5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5703 r) rfl
  let h1 := neg h (eq1362 r) rfl
  h0.2.1 h1

theorem seed19666 (r : Model) : Yes (asgn r) (seeds 19666) :=
  moveClause r 19666 (sparseMask 0x7bb2a5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5703 r) rfl
  let h1 := neg h (eq991 r) rfl
  h0.2.2 h1

theorem seed19667 (r : Model) : Yes (asgn r) (seeds 19667) :=
  moveClause r 19667 (sparseMask 0x1992a5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5704 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed19668 (r : Model) : Yes (asgn r) (seeds 19668) :=
  moveClause r 19668 (sparseMask 0x812a5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5704 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.2 h1

theorem seed19669 (r : Model) : Yes (asgn r) (seeds 19669) :=
  moveClause r 19669 (sparseMask 0x82019a2a5e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5704 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19670 (r : Model) : Yes (asgn r) (seeds 19670) :=
  moveClause r 19670 (sparseMask 0x2a5d2a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5705 r) rfl
  let h1 := neg h (eq5704 r) rfl
  h0.1 h1

theorem seed19671 (r : Model) : Yes (asgn r) (seeds 19671) :=
  moveClause r 19671 (sparseMask 0xaaf2a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5705 r) rfl
  let h1 := neg h (eq1369 r) rfl
  h0.2.1 h1

theorem seed19672 (r : Model) : Yes (asgn r) (seeds 19672) :=
  moveClause r 19672 (sparseMask 0x9092a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5705 r) rfl
  let h1 := neg h (eq1158 r) rfl
  h0.2.2 h1

theorem seed19673 (r : Model) : Yes (asgn r) (seeds 19673) :=
  moveClause r 19673 (sparseMask 0x90a0ab02a5e2a60) (by decide +kernel) fun h =>
  let h0 := pos h (eq5705 r) rfl
  let h1 := pos h (eq5704 r) rfl
  let h2 := pos h (eq1369 r) rfl
  let h3 := pos h (eq1158 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19674 (r : Model) : Yes (asgn r) (seeds 19674) :=
  moveClause r 19674 (sparseMask 0x19d2a61) (by decide +kernel) fun h =>
  let h0 := neg h (eq5706 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed19675 (r : Model) : Yes (asgn r) (seeds 19675) :=
  moveClause r 19675 (sparseMask 0x852a61) (by decide +kernel) fun h =>
  let h0 := neg h (eq5706 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.2 h1

theorem seed19676 (r : Model) : Yes (asgn r) (seeds 19676) :=
  moveClause r 19676 (sparseMask 0x86019e2a62) (by decide +kernel) fun h =>
  let h0 := pos h (eq5706 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq68 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19677 (r : Model) : Yes (asgn r) (seeds 19677) :=
  moveClause r 19677 (sparseMask 0x2a612a63) (by decide +kernel) fun h =>
  let h0 := neg h (eq5707 r) rfl
  let h1 := neg h (eq5706 r) rfl
  h0.1 h1

theorem seed19678 (r : Model) : Yes (asgn r) (seeds 19678) :=
  moveClause r 19678 (sparseMask 0xab32a63) (by decide +kernel) fun h =>
  let h0 := neg h (eq5707 r) rfl
  let h1 := neg h (eq1371 r) rfl
  h0.2.1 h1

theorem seed19679 (r : Model) : Yes (asgn r) (seeds 19679) :=
  moveClause r 19679 (sparseMask 0x97d2a63) (by decide +kernel) fun h =>
  let h0 := neg h (eq5707 r) rfl
  let h1 := neg h (eq1216 r) rfl
  h0.2.2 h1

theorem seed19680 (r : Model) : Yes (asgn r) (seeds 19680) :=
  moveClause r 19680 (sparseMask 0x97e0ab42a622a64) (by decide +kernel) fun h =>
  let h0 := pos h (eq5707 r) rfl
  let h1 := pos h (eq5706 r) rfl
  let h2 := pos h (eq1371 r) rfl
  let h3 := pos h (eq1216 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19682 (r : Model) : Yes (asgn r) (seeds 19682) :=
  moveClause r 19682 (sparseMask 0x6d2a65) (by decide +kernel) fun h =>
  let h0 := neg h (eq5708 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.1 h1

theorem seed19683 (r : Model) : Yes (asgn r) (seeds 19683) :=
  moveClause r 19683 (sparseMask 0x9d12a67) (by decide +kernel) fun h =>
  let h0 := neg h (eq5709 r) rfl
  let h1 := neg h (eq1258 r) rfl
  h0.2.1 h1

theorem seed19684 (r : Model) : Yes (asgn r) (seeds 19684) :=
  moveClause r 19684 (sparseMask 0x5b2a67) (by decide +kernel) fun h =>
  let h0 := neg h (eq5709 r) rfl
  let h1 := neg h (eq47 r) rfl
  h0.2.2 h1

theorem seed19685 (r : Model) : Yes (asgn r) (seeds 19685) :=
  moveClause r 19685 (sparseMask 0x5c09d22a662a68) (by decide +kernel) fun h =>
  let h0 := pos h (eq5709 r) rfl
  let h1 := pos h (eq5708 r) rfl
  let h2 := pos h (eq1258 r) rfl
  let h3 := pos h (eq47 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19686 (r : Model) : Yes (asgn r) (seeds 19686) :=
  moveClause r 19686 (sparseMask 0x2052a69) (by decide +kernel) fun h =>
  let h0 := neg h (eq5710 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.1 h1

theorem seed19687 (r : Model) : Yes (asgn r) (seeds 19687) :=
  moveClause r 19687 (sparseMask 0x2202062a6a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5710 r) rfl
  let h1 := pos h (eq260 r) rfl
  let h2 := pos h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19688 (r : Model) : Yes (asgn r) (seeds 19688) :=
  moveClause r 19688 (sparseMask 0x2a692a6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5711 r) rfl
  let h1 := neg h (eq5710 r) rfl
  h0.1 h1

theorem seed19689 (r : Model) : Yes (asgn r) (seeds 19689) :=
  moveClause r 19689 (sparseMask 0xa5f2a6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5711 r) rfl
  let h1 := neg h (eq1329 r) rfl
  h0.2.1 h1

theorem seed19690 (r : Model) : Yes (asgn r) (seeds 19690) :=
  moveClause r 19690 (sparseMask 0x1f72a6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5711 r) rfl
  let h1 := neg h (eq253 r) rfl
  h0.2.2 h1

theorem seed19691 (r : Model) : Yes (asgn r) (seeds 19691) :=
  moveClause r 19691 (sparseMask 0x1f80a602a6a2a6c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5711 r) rfl
  let h1 := pos h (eq5710 r) rfl
  let h2 := pos h (eq1329 r) rfl
  let h3 := pos h (eq253 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19692 (r : Model) : Yes (asgn r) (seeds 19692) :=
  moveClause r 19692 (sparseMask 0x3352a6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5712 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.1 h1

theorem seed19693 (r : Model) : Yes (asgn r) (seeds 19693) :=
  moveClause r 19693 (sparseMask 0xbb2a6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5712 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.2 h1

theorem seed19694 (r : Model) : Yes (asgn r) (seeds 19694) :=
  moveClause r 19694 (sparseMask 0xbc03362a6e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5712 r) rfl
  let h1 := pos h (eq412 r) rfl
  let h2 := pos h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19695 (r : Model) : Yes (asgn r) (seeds 19695) :=
  moveClause r 19695 (sparseMask 0x2a6d2a6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5713 r) rfl
  let h1 := neg h (eq5712 r) rfl
  h0.1 h1

theorem seed19696 (r : Model) : Yes (asgn r) (seeds 19696) :=
  moveClause r 19696 (sparseMask 0xa6d2a6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5713 r) rfl
  let h1 := neg h (eq1336 r) rfl
  h0.2.1 h1

theorem seed19697 (r : Model) : Yes (asgn r) (seeds 19697) :=
  moveClause r 19697 (sparseMask 0x4192a6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5713 r) rfl
  let h1 := neg h (eq526 r) rfl
  h0.2.2 h1

theorem seed19698 (r : Model) : Yes (asgn r) (seeds 19698) :=
  moveClause r 19698 (sparseMask 0x41a0a6e2a6e2a70) (by decide +kernel) fun h =>
  let h0 := pos h (eq5713 r) rfl
  let h1 := pos h (eq5712 r) rfl
  let h2 := pos h (eq1336 r) rfl
  let h3 := pos h (eq526 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19699 (r : Model) : Yes (asgn r) (seeds 19699) :=
  moveClause r 19699 (sparseMask 0x3572a71) (by decide +kernel) fun h =>
  let h0 := neg h (eq5714 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed19700 (r : Model) : Yes (asgn r) (seeds 19700) :=
  moveClause r 19700 (sparseMask 0xf52a71) (by decide +kernel) fun h =>
  let h0 := neg h (eq5714 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.2 h1

theorem seed19701 (r : Model) : Yes (asgn r) (seeds 19701) :=
  moveClause r 19701 (sparseMask 0xf603582a72) (by decide +kernel) fun h =>
  let h0 := pos h (eq5714 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := pos h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19702 (r : Model) : Yes (asgn r) (seeds 19702) :=
  moveClause r 19702 (sparseMask 0x2a712a73) (by decide +kernel) fun h =>
  let h0 := neg h (eq5715 r) rfl
  let h1 := neg h (eq5714 r) rfl
  h0.1 h1

theorem seed19703 (r : Model) : Yes (asgn r) (seeds 19703) :=
  moveClause r 19703 (sparseMask 0xa7d2a73) (by decide +kernel) fun h =>
  let h0 := neg h (eq5715 r) rfl
  let h1 := neg h (eq1344 r) rfl
  h0.2.1 h1

theorem seed19704 (r : Model) : Yes (asgn r) (seeds 19704) :=
  moveClause r 19704 (sparseMask 0x5212a73) (by decide +kernel) fun h =>
  let h0 := neg h (eq5715 r) rfl
  let h1 := neg h (eq658 r) rfl
  h0.2.2 h1

theorem seed19705 (r : Model) : Yes (asgn r) (seeds 19705) :=
  moveClause r 19705 (sparseMask 0x5220a7e2a722a74) (by decide +kernel) fun h =>
  let h0 := pos h (eq5715 r) rfl
  let h1 := pos h (eq5714 r) rfl
  let h2 := pos h (eq1344 r) rfl
  let h3 := pos h (eq658 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19706 (r : Model) : Yes (asgn r) (seeds 19706) :=
  moveClause r 19706 (sparseMask 0x1272a75) (by decide +kernel) fun h =>
  let h0 := neg h (eq5716 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed19707 (r : Model) : Yes (asgn r) (seeds 19707) :=
  moveClause r 19707 (sparseMask 0x712a75) (by decide +kernel) fun h =>
  let h0 := neg h (eq5716 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.2 h1

theorem seed19708 (r : Model) : Yes (asgn r) (seeds 19708) :=
  moveClause r 19708 (sparseMask 0x7201282a76) (by decide +kernel) fun h =>
  let h0 := pos h (eq5716 r) rfl
  let h1 := pos h (eq149 r) rfl
  let h2 := pos h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19709 (r : Model) : Yes (asgn r) (seeds 19709) :=
  moveClause r 19709 (sparseMask 0x2a752a77) (by decide +kernel) fun h =>
  let h0 := neg h (eq5717 r) rfl
  let h1 := neg h (eq5716 r) rfl
  h0.1 h1

theorem seed19710 (r : Model) : Yes (asgn r) (seeds 19710) :=
  moveClause r 19710 (sparseMask 0xa8b2a77) (by decide +kernel) fun h =>
  let h0 := neg h (eq5717 r) rfl
  let h1 := neg h (eq1351 r) rfl
  h0.2.1 h1

theorem seed19711 (r : Model) : Yes (asgn r) (seeds 19711) :=
  moveClause r 19711 (sparseMask 0x61b2a77) (by decide +kernel) fun h =>
  let h0 := neg h (eq5717 r) rfl
  let h1 := neg h (eq783 r) rfl
  h0.2.2 h1

theorem seed19712 (r : Model) : Yes (asgn r) (seeds 19712) :=
  moveClause r 19712 (sparseMask 0x61c0a8c2a762a78) (by decide +kernel) fun h =>
  let h0 := pos h (eq5717 r) rfl
  let h1 := pos h (eq5716 r) rfl
  let h2 := pos h (eq1351 r) rfl
  let h3 := pos h (eq783 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19713 (r : Model) : Yes (asgn r) (seeds 19713) :=
  moveClause r 19713 (sparseMask 0x1532a79) (by decide +kernel) fun h =>
  let h0 := neg h (eq5718 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed19714 (r : Model) : Yes (asgn r) (seeds 19714) :=
  moveClause r 19714 (sparseMask 0x752a79) (by decide +kernel) fun h =>
  let h0 := neg h (eq5718 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.2 h1

theorem seed19715 (r : Model) : Yes (asgn r) (seeds 19715) :=
  moveClause r 19715 (sparseMask 0x7601542a7a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5718 r) rfl
  let h1 := pos h (eq171 r) rfl
  let h2 := pos h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19716 (r : Model) : Yes (asgn r) (seeds 19716) :=
  moveClause r 19716 (sparseMask 0x2a792a7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5719 r) rfl
  let h1 := neg h (eq5718 r) rfl
  h0.1 h1

theorem seed19717 (r : Model) : Yes (asgn r) (seeds 19717) :=
  moveClause r 19717 (sparseMask 0xa972a7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5719 r) rfl
  let h1 := neg h (eq1357 r) rfl
  h0.2.1 h1

theorem seed19718 (r : Model) : Yes (asgn r) (seeds 19718) :=
  moveClause r 19718 (sparseMask 0x6f92a7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5719 r) rfl
  let h1 := neg h (eq894 r) rfl
  h0.2.2 h1

theorem seed19719 (r : Model) : Yes (asgn r) (seeds 19719) :=
  moveClause r 19719 (sparseMask 0x6fa0a982a7a2a7c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5719 r) rfl
  let h1 := pos h (eq5718 r) rfl
  let h2 := pos h (eq1357 r) rfl
  let h3 := pos h (eq894 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19720 (r : Model) : Yes (asgn r) (seeds 19720) :=
  moveClause r 19720 (sparseMask 0x1792a7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5720 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed19721 (r : Model) : Yes (asgn r) (seeds 19721) :=
  moveClause r 19721 (sparseMask 0x792a7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5720 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.2 h1

theorem seed19722 (r : Model) : Yes (asgn r) (seeds 19722) :=
  moveClause r 19722 (sparseMask 0x7a017a2a7e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5720 r) rfl
  let h1 := pos h (eq190 r) rfl
  let h2 := pos h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19723 (r : Model) : Yes (asgn r) (seeds 19723) :=
  moveClause r 19723 (sparseMask 0x2a7d2a7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5721 r) rfl
  let h1 := neg h (eq5720 r) rfl
  h0.1 h1

theorem seed19724 (r : Model) : Yes (asgn r) (seeds 19724) :=
  moveClause r 19724 (sparseMask 0xaa12a7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5721 r) rfl
  let h1 := neg h (eq1362 r) rfl
  h0.2.1 h1

theorem seed19725 (r : Model) : Yes (asgn r) (seeds 19725) :=
  moveClause r 19725 (sparseMask 0x7c12a7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5721 r) rfl
  let h1 := neg h (eq994 r) rfl
  h0.2.2 h1

theorem seed19726 (r : Model) : Yes (asgn r) (seeds 19726) :=
  moveClause r 19726 (sparseMask 0x7c20aa22a7e2a80) (by decide +kernel) fun h =>
  let h0 := pos h (eq5721 r) rfl
  let h1 := pos h (eq5720 r) rfl
  let h2 := pos h (eq1362 r) rfl
  let h3 := pos h (eq994 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19727 (r : Model) : Yes (asgn r) (seeds 19727) :=
  moveClause r 19727 (sparseMask 0x1992a81) (by decide +kernel) fun h =>
  let h0 := neg h (eq5722 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed19728 (r : Model) : Yes (asgn r) (seeds 19728) :=
  moveClause r 19728 (sparseMask 0x7d2a81) (by decide +kernel) fun h =>
  let h0 := neg h (eq5722 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.2 h1

theorem seed19729 (r : Model) : Yes (asgn r) (seeds 19729) :=
  moveClause r 19729 (sparseMask 0x7e019a2a82) (by decide +kernel) fun h =>
  let h0 := pos h (eq5722 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19730 (r : Model) : Yes (asgn r) (seeds 19730) :=
  moveClause r 19730 (sparseMask 0x2a812a83) (by decide +kernel) fun h =>
  let h0 := neg h (eq5723 r) rfl
  let h1 := neg h (eq5722 r) rfl
  h0.1 h1

theorem seed19731 (r : Model) : Yes (asgn r) (seeds 19731) :=
  moveClause r 19731 (sparseMask 0xaa92a83) (by decide +kernel) fun h =>
  let h0 := neg h (eq5723 r) rfl
  let h1 := neg h (eq1366 r) rfl
  h0.2.1 h1

theorem seed19732 (r : Model) : Yes (asgn r) (seeds 19732) :=
  moveClause r 19732 (sparseMask 0x8732a83) (by decide +kernel) fun h =>
  let h0 := neg h (eq5723 r) rfl
  let h1 := neg h (eq1083 r) rfl
  h0.2.2 h1

theorem seed19733 (r : Model) : Yes (asgn r) (seeds 19733) :=
  moveClause r 19733 (sparseMask 0x8740aaa2a822a84) (by decide +kernel) fun h =>
  let h0 := pos h (eq5723 r) rfl
  let h1 := pos h (eq5722 r) rfl
  let h2 := pos h (eq1366 r) rfl
  let h3 := pos h (eq1083 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19734 (r : Model) : Yes (asgn r) (seeds 19734) :=
  moveClause r 19734 (sparseMask 0x1b72a85) (by decide +kernel) fun h =>
  let h0 := neg h (eq5724 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed19735 (r : Model) : Yes (asgn r) (seeds 19735) :=
  moveClause r 19735 (sparseMask 0x852a85) (by decide +kernel) fun h =>
  let h0 := neg h (eq5724 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.2 h1

theorem seed19736 (r : Model) : Yes (asgn r) (seeds 19736) :=
  moveClause r 19736 (sparseMask 0x8601b82a86) (by decide +kernel) fun h =>
  let h0 := pos h (eq5724 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq68 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19737 (r : Model) : Yes (asgn r) (seeds 19737) :=
  moveClause r 19737 (sparseMask 0x2a852a87) (by decide +kernel) fun h =>
  let h0 := neg h (eq5725 r) rfl
  let h1 := neg h (eq5724 r) rfl
  h0.1 h1

theorem seed19738 (r : Model) : Yes (asgn r) (seeds 19738) :=
  moveClause r 19738 (sparseMask 0xab32a87) (by decide +kernel) fun h =>
  let h0 := neg h (eq5725 r) rfl
  let h1 := neg h (eq1371 r) rfl
  h0.2.1 h1

theorem seed19739 (r : Model) : Yes (asgn r) (seeds 19739) :=
  moveClause r 19739 (sparseMask 0x9812a87) (by decide +kernel) fun h =>
  let h0 := neg h (eq5725 r) rfl
  let h1 := neg h (eq1218 r) rfl
  h0.2.2 h1

theorem seed19740 (r : Model) : Yes (asgn r) (seeds 19740) :=
  moveClause r 19740 (sparseMask 0x9820ab42a862a88) (by decide +kernel) fun h =>
  let h0 := pos h (eq5725 r) rfl
  let h1 := pos h (eq5724 r) rfl
  let h2 := pos h (eq1371 r) rfl
  let h3 := pos h (eq1218 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19742 (r : Model) : Yes (asgn r) (seeds 19742) :=
  moveClause r 19742 (sparseMask 0x6d2a89) (by decide +kernel) fun h =>
  let h0 := neg h (eq5726 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.1 h1

theorem seed19743 (r : Model) : Yes (asgn r) (seeds 19743) :=
  moveClause r 19743 (sparseMask 0x9d12a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5727 r) rfl
  let h1 := neg h (eq1258 r) rfl
  h0.2.1 h1

theorem seed19744 (r : Model) : Yes (asgn r) (seeds 19744) :=
  moveClause r 19744 (sparseMask 0x652a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5727 r) rfl
  let h1 := neg h (eq52 r) rfl
  h0.2.2 h1

theorem seed19745 (r : Model) : Yes (asgn r) (seeds 19745) :=
  moveClause r 19745 (sparseMask 0x6609d22a8a2a8c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5727 r) rfl
  let h1 := pos h (eq5726 r) rfl
  let h2 := pos h (eq1258 r) rfl
  let h3 := pos h (eq52 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19746 (r : Model) : Yes (asgn r) (seeds 19746) :=
  moveClause r 19746 (sparseMask 0x2052a8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5728 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.1 h1

theorem seed19747 (r : Model) : Yes (asgn r) (seeds 19747) :=
  moveClause r 19747 (sparseMask 0x2802062a8e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5728 r) rfl
  let h1 := pos h (eq260 r) rfl
  let h2 := pos h (eq21 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19748 (r : Model) : Yes (asgn r) (seeds 19748) :=
  moveClause r 19748 (sparseMask 0x2a8d2a8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5729 r) rfl
  let h1 := neg h (eq5728 r) rfl
  h0.1 h1

theorem seed19749 (r : Model) : Yes (asgn r) (seeds 19749) :=
  moveClause r 19749 (sparseMask 0xa5f2a8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5729 r) rfl
  let h1 := neg h (eq1329 r) rfl
  h0.2.1 h1

theorem seed19750 (r : Model) : Yes (asgn r) (seeds 19750) :=
  moveClause r 19750 (sparseMask 0x1fd2a8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5729 r) rfl
  let h1 := neg h (eq256 r) rfl
  h0.2.2 h1

theorem seed19751 (r : Model) : Yes (asgn r) (seeds 19751) :=
  moveClause r 19751 (sparseMask 0x1fe0a602a8e2a90) (by decide +kernel) fun h =>
  let h0 := pos h (eq5729 r) rfl
  let h1 := pos h (eq5728 r) rfl
  let h2 := pos h (eq1329 r) rfl
  let h3 := pos h (eq256 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19752 (r : Model) : Yes (asgn r) (seeds 19752) :=
  moveClause r 19752 (sparseMask 0x3352a91) (by decide +kernel) fun h =>
  let h0 := neg h (eq5730 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.1 h1

theorem seed19753 (r : Model) : Yes (asgn r) (seeds 19753) :=
  moveClause r 19753 (sparseMask 0xbf2a91) (by decide +kernel) fun h =>
  let h0 := neg h (eq5730 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.2 h1

theorem seed19754 (r : Model) : Yes (asgn r) (seeds 19754) :=
  moveClause r 19754 (sparseMask 0xc003362a92) (by decide +kernel) fun h =>
  let h0 := pos h (eq5730 r) rfl
  let h1 := pos h (eq412 r) rfl
  let h2 := pos h (eq97 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19755 (r : Model) : Yes (asgn r) (seeds 19755) :=
  moveClause r 19755 (sparseMask 0x2a912a93) (by decide +kernel) fun h =>
  let h0 := neg h (eq5731 r) rfl
  let h1 := neg h (eq5730 r) rfl
  h0.1 h1

theorem seed19756 (r : Model) : Yes (asgn r) (seeds 19756) :=
  moveClause r 19756 (sparseMask 0xa6d2a93) (by decide +kernel) fun h =>
  let h0 := neg h (eq5731 r) rfl
  let h1 := neg h (eq1336 r) rfl
  h0.2.1 h1

theorem seed19757 (r : Model) : Yes (asgn r) (seeds 19757) :=
  moveClause r 19757 (sparseMask 0x41f2a93) (by decide +kernel) fun h =>
  let h0 := neg h (eq5731 r) rfl
  let h1 := neg h (eq529 r) rfl
  h0.2.2 h1

theorem seed19758 (r : Model) : Yes (asgn r) (seeds 19758) :=
  moveClause r 19758 (sparseMask 0x4200a6e2a922a94) (by decide +kernel) fun h =>
  let h0 := pos h (eq5731 r) rfl
  let h1 := pos h (eq5730 r) rfl
  let h2 := pos h (eq1336 r) rfl
  let h3 := pos h (eq529 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19759 (r : Model) : Yes (asgn r) (seeds 19759) :=
  moveClause r 19759 (sparseMask 0x3572a95) (by decide +kernel) fun h =>
  let h0 := neg h (eq5732 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed19760 (r : Model) : Yes (asgn r) (seeds 19760) :=
  moveClause r 19760 (sparseMask 0xf92a95) (by decide +kernel) fun h =>
  let h0 := neg h (eq5732 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.2 h1

theorem seed19761 (r : Model) : Yes (asgn r) (seeds 19761) :=
  moveClause r 19761 (sparseMask 0xfa03582a96) (by decide +kernel) fun h =>
  let h0 := pos h (eq5732 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := pos h (eq126 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19762 (r : Model) : Yes (asgn r) (seeds 19762) :=
  moveClause r 19762 (sparseMask 0x2a952a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq5733 r) rfl
  let h1 := neg h (eq5732 r) rfl
  h0.1 h1

theorem seed19763 (r : Model) : Yes (asgn r) (seeds 19763) :=
  moveClause r 19763 (sparseMask 0xa7d2a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq5733 r) rfl
  let h1 := neg h (eq1344 r) rfl
  h0.2.1 h1

theorem seed19764 (r : Model) : Yes (asgn r) (seeds 19764) :=
  moveClause r 19764 (sparseMask 0x5272a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq5733 r) rfl
  let h1 := neg h (eq661 r) rfl
  h0.2.2 h1

theorem seed19765 (r : Model) : Yes (asgn r) (seeds 19765) :=
  moveClause r 19765 (sparseMask 0x5280a7e2a962a98) (by decide +kernel) fun h =>
  let h0 := pos h (eq5733 r) rfl
  let h1 := pos h (eq5732 r) rfl
  let h2 := pos h (eq1344 r) rfl
  let h3 := pos h (eq661 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19766 (r : Model) : Yes (asgn r) (seeds 19766) :=
  moveClause r 19766 (sparseMask 0x12b2a99) (by decide +kernel) fun h =>
  let h0 := neg h (eq5734 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed19767 (r : Model) : Yes (asgn r) (seeds 19767) :=
  moveClause r 19767 (sparseMask 0x712a99) (by decide +kernel) fun h =>
  let h0 := neg h (eq5734 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.2 h1

theorem seed19768 (r : Model) : Yes (asgn r) (seeds 19768) :=
  moveClause r 19768 (sparseMask 0x72012c2a9a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5734 r) rfl
  let h1 := pos h (eq151 r) rfl
  let h2 := pos h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19769 (r : Model) : Yes (asgn r) (seeds 19769) :=
  moveClause r 19769 (sparseMask 0x2a992a9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5735 r) rfl
  let h1 := neg h (eq5734 r) rfl
  h0.1 h1

theorem seed19770 (r : Model) : Yes (asgn r) (seeds 19770) :=
  moveClause r 19770 (sparseMask 0xa8b2a9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5735 r) rfl
  let h1 := neg h (eq1351 r) rfl
  h0.2.1 h1

theorem seed19771 (r : Model) : Yes (asgn r) (seeds 19771) :=
  moveClause r 19771 (sparseMask 0x6212a9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5735 r) rfl
  let h1 := neg h (eq786 r) rfl
  h0.2.2 h1

theorem seed19772 (r : Model) : Yes (asgn r) (seeds 19772) :=
  moveClause r 19772 (sparseMask 0x6220a8c2a9a2a9c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5735 r) rfl
  let h1 := pos h (eq5734 r) rfl
  let h2 := pos h (eq1351 r) rfl
  let h3 := pos h (eq786 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19773 (r : Model) : Yes (asgn r) (seeds 19773) :=
  moveClause r 19773 (sparseMask 0x1572a9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5736 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed19774 (r : Model) : Yes (asgn r) (seeds 19774) :=
  moveClause r 19774 (sparseMask 0x752a9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5736 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.2 h1

theorem seed19775 (r : Model) : Yes (asgn r) (seeds 19775) :=
  moveClause r 19775 (sparseMask 0x7601582a9e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5736 r) rfl
  let h1 := pos h (eq173 r) rfl
  let h2 := pos h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19776 (r : Model) : Yes (asgn r) (seeds 19776) :=
  moveClause r 19776 (sparseMask 0x2a9d2a9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5737 r) rfl
  let h1 := neg h (eq5736 r) rfl
  h0.1 h1

theorem seed19777 (r : Model) : Yes (asgn r) (seeds 19777) :=
  moveClause r 19777 (sparseMask 0xa972a9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5737 r) rfl
  let h1 := neg h (eq1357 r) rfl
  h0.2.1 h1

theorem seed19778 (r : Model) : Yes (asgn r) (seeds 19778) :=
  moveClause r 19778 (sparseMask 0x6ff2a9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5737 r) rfl
  let h1 := neg h (eq897 r) rfl
  h0.2.2 h1

theorem seed19779 (r : Model) : Yes (asgn r) (seeds 19779) :=
  moveClause r 19779 (sparseMask 0x7000a982a9e2aa0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5737 r) rfl
  let h1 := pos h (eq5736 r) rfl
  let h2 := pos h (eq1357 r) rfl
  let h3 := pos h (eq897 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19780 (r : Model) : Yes (asgn r) (seeds 19780) :=
  moveClause r 19780 (sparseMask 0x17d2aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5738 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed19781 (r : Model) : Yes (asgn r) (seeds 19781) :=
  moveClause r 19781 (sparseMask 0x792aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5738 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.2 h1

theorem seed19782 (r : Model) : Yes (asgn r) (seeds 19782) :=
  moveClause r 19782 (sparseMask 0x7a017e2aa2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5738 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19783 (r : Model) : Yes (asgn r) (seeds 19783) :=
  moveClause r 19783 (sparseMask 0x2aa12aa3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5739 r) rfl
  let h1 := neg h (eq5738 r) rfl
  h0.1 h1

theorem seed19784 (r : Model) : Yes (asgn r) (seeds 19784) :=
  moveClause r 19784 (sparseMask 0xaa12aa3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5739 r) rfl
  let h1 := neg h (eq1362 r) rfl
  h0.2.1 h1

theorem seed19785 (r : Model) : Yes (asgn r) (seeds 19785) :=
  moveClause r 19785 (sparseMask 0x7c72aa3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5739 r) rfl
  let h1 := neg h (eq997 r) rfl
  h0.2.2 h1

theorem seed19786 (r : Model) : Yes (asgn r) (seeds 19786) :=
  moveClause r 19786 (sparseMask 0x7c80aa22aa22aa4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5739 r) rfl
  let h1 := pos h (eq5738 r) rfl
  let h2 := pos h (eq1362 r) rfl
  let h3 := pos h (eq997 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19787 (r : Model) : Yes (asgn r) (seeds 19787) :=
  moveClause r 19787 (sparseMask 0x19d2aa5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5740 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed19788 (r : Model) : Yes (asgn r) (seeds 19788) :=
  moveClause r 19788 (sparseMask 0x7d2aa5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5740 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.2 h1

theorem seed19789 (r : Model) : Yes (asgn r) (seeds 19789) :=
  moveClause r 19789 (sparseMask 0x7e019e2aa6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5740 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19790 (r : Model) : Yes (asgn r) (seeds 19790) :=
  moveClause r 19790 (sparseMask 0x2aa52aa7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5741 r) rfl
  let h1 := neg h (eq5740 r) rfl
  h0.1 h1

theorem seed19791 (r : Model) : Yes (asgn r) (seeds 19791) :=
  moveClause r 19791 (sparseMask 0xaa92aa7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5741 r) rfl
  let h1 := neg h (eq1366 r) rfl
  h0.2.1 h1

theorem seed19792 (r : Model) : Yes (asgn r) (seeds 19792) :=
  moveClause r 19792 (sparseMask 0x8792aa7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5741 r) rfl
  let h1 := neg h (eq1086 r) rfl
  h0.2.2 h1

theorem seed19793 (r : Model) : Yes (asgn r) (seeds 19793) :=
  moveClause r 19793 (sparseMask 0x87a0aaa2aa62aa8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5741 r) rfl
  let h1 := pos h (eq5740 r) rfl
  let h2 := pos h (eq1366 r) rfl
  let h3 := pos h (eq1086 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19794 (r : Model) : Yes (asgn r) (seeds 19794) :=
  moveClause r 19794 (sparseMask 0x1b72aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5742 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed19795 (r : Model) : Yes (asgn r) (seeds 19795) :=
  moveClause r 19795 (sparseMask 0x812aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5742 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.2 h1

theorem seed19796 (r : Model) : Yes (asgn r) (seeds 19796) :=
  moveClause r 19796 (sparseMask 0x8201b82aaa) (by decide +kernel) fun h =>
  let h0 := pos h (eq5742 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19797 (r : Model) : Yes (asgn r) (seeds 19797) :=
  moveClause r 19797 (sparseMask 0x2aa92aab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5743 r) rfl
  let h1 := neg h (eq5742 r) rfl
  h0.1 h1

theorem seed19798 (r : Model) : Yes (asgn r) (seeds 19798) :=
  moveClause r 19798 (sparseMask 0xaaf2aab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5743 r) rfl
  let h1 := neg h (eq1369 r) rfl
  h0.2.1 h1

theorem seed19799 (r : Model) : Yes (asgn r) (seeds 19799) :=
  moveClause r 19799 (sparseMask 0x90f2aab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5743 r) rfl
  let h1 := neg h (eq1161 r) rfl
  h0.2.2 h1

end ElevenFiveSAT
