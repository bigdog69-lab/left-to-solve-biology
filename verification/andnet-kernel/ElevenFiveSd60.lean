import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed10800 (r : Model) : Yes (asgn r) (seeds 10800) :=
  moveClause r 10800 (sparseMask 0x9300ed0358) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq120 r) rfl
  let h2 := pos h (eq429 r) rfl
  h2 ((r.q.mono 7 2 4 h0 (swap r 4 7 h1)))

theorem seed10801 (r : Model) : Yes (asgn r) (seeds 10801) :=
  moveClause r 10801 (sparseMask 0x93035905b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq731 r) rfl
  let h2 := neg h (eq430 r) rfl
  r.q.route 7 2 4 h0 h1 h2

theorem seed10803 (r : Model) : Yes (asgn r) (seeds 10803) :=
  moveClause r 10803 (sparseMask 0x711a75) (by decide +kernel) fun h =>
  let h0 := neg h (eq3548 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed10804 (r : Model) : Yes (asgn r) (seeds 10804) :=
  moveClause r 10804 (sparseMask 0x1001a75) (by decide +kernel) fun h =>
  let h0 := neg h (eq3548 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed10805 (r : Model) : Yes (asgn r) (seeds 10805) :=
  moveClause r 10805 (sparseMask 0x1201a75) (by decide +kernel) fun h =>
  let h0 := neg h (eq3548 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed10806 (r : Model) : Yes (asgn r) (seeds 10806) :=
  moveClause r 10806 (sparseMask 0x751a77) (by decide +kernel) fun h =>
  let h0 := neg h (eq3549 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed10807 (r : Model) : Yes (asgn r) (seeds 10807) :=
  moveClause r 10807 (sparseMask 0x1041a77) (by decide +kernel) fun h =>
  let h0 := neg h (eq3549 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed10808 (r : Model) : Yes (asgn r) (seeds 10808) :=
  moveClause r 10808 (sparseMask 0x14c1a77) (by decide +kernel) fun h =>
  let h0 := neg h (eq3549 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10809 (r : Model) : Yes (asgn r) (seeds 10809) :=
  moveClause r 10809 (sparseMask 0x7d1a79) (by decide +kernel) fun h =>
  let h0 := neg h (eq3550 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed10810 (r : Model) : Yes (asgn r) (seeds 10810) :=
  moveClause r 10810 (sparseMask 0x10c1a79) (by decide +kernel) fun h =>
  let h0 := neg h (eq3550 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed10811 (r : Model) : Yes (asgn r) (seeds 10811) :=
  moveClause r 10811 (sparseMask 0x1761a79) (by decide +kernel) fun h =>
  let h0 := neg h (eq3550 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10812 (r : Model) : Yes (asgn r) (seeds 10812) :=
  moveClause r 10812 (sparseMask 0x811a7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3551 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed10813 (r : Model) : Yes (asgn r) (seeds 10813) :=
  moveClause r 10813 (sparseMask 0x1101a7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3551 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed10814 (r : Model) : Yes (asgn r) (seeds 10814) :=
  moveClause r 10814 (sparseMask 0x17a1a7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3551 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10815 (r : Model) : Yes (asgn r) (seeds 10815) :=
  moveClause r 10815 (sparseMask 0x851a7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3552 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed10816 (r : Model) : Yes (asgn r) (seeds 10816) :=
  moveClause r 10816 (sparseMask 0x1141a7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3552 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed10817 (r : Model) : Yes (asgn r) (seeds 10817) :=
  moveClause r 10817 (sparseMask 0x17e1a7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3552 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10819 (r : Model) : Yes (asgn r) (seeds 10819) :=
  moveClause r 10819 (sparseMask 0x720093011f) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq145 r) rfl
  let h2 := pos h (eq58 r) rfl
  h2 ((r.q.mono 7 2 5 h0 (swap r 5 7 h1)))

theorem seed10820 (r : Model) : Yes (asgn r) (seeds 10820) :=
  moveClause r 10820 (sparseMask 0x930377069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq848 r) rfl
  let h2 := neg h (eq445 r) rfl
  r.q.route 7 2 5 h0 h1 h2

theorem seed10822 (r : Model) : Yes (asgn r) (seeds 10822) :=
  moveClause r 10822 (sparseMask 0x751a7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3553 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed10823 (r : Model) : Yes (asgn r) (seeds 10823) :=
  moveClause r 10823 (sparseMask 0x1321a7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3553 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed10824 (r : Model) : Yes (asgn r) (seeds 10824) :=
  moveClause r 10824 (sparseMask 0x14c1a7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3553 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10825 (r : Model) : Yes (asgn r) (seeds 10825) :=
  moveClause r 10825 (sparseMask 0x13a1a81) (by decide +kernel) fun h =>
  let h0 := neg h (eq3554 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed10826 (r : Model) : Yes (asgn r) (seeds 10826) :=
  moveClause r 10826 (sparseMask 0x1761a81) (by decide +kernel) fun h =>
  let h0 := neg h (eq3554 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10827 (r : Model) : Yes (asgn r) (seeds 10827) :=
  moveClause r 10827 (sparseMask 0x811a83) (by decide +kernel) fun h =>
  let h0 := neg h (eq3555 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed10828 (r : Model) : Yes (asgn r) (seeds 10828) :=
  moveClause r 10828 (sparseMask 0x13e1a83) (by decide +kernel) fun h =>
  let h0 := neg h (eq3555 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed10829 (r : Model) : Yes (asgn r) (seeds 10829) :=
  moveClause r 10829 (sparseMask 0x17a1a83) (by decide +kernel) fun h =>
  let h0 := neg h (eq3555 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10830 (r : Model) : Yes (asgn r) (seeds 10830) :=
  moveClause r 10830 (sparseMask 0x851a85) (by decide +kernel) fun h =>
  let h0 := neg h (eq3556 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed10831 (r : Model) : Yes (asgn r) (seeds 10831) :=
  moveClause r 10831 (sparseMask 0x1421a85) (by decide +kernel) fun h =>
  let h0 := neg h (eq3556 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed10832 (r : Model) : Yes (asgn r) (seeds 10832) :=
  moveClause r 10832 (sparseMask 0x17e1a85) (by decide +kernel) fun h =>
  let h0 := neg h (eq3556 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10834 (r : Model) : Yes (asgn r) (seeds 10834) :=
  moveClause r 10834 (sparseMask 0x760093014b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq167 r) rfl
  let h2 := pos h (eq60 r) rfl
  h2 ((r.q.mono 7 2 6 h0 (swap r 6 7 h1)))

theorem seed10835 (r : Model) : Yes (asgn r) (seeds 10835) :=
  moveClause r 10835 (sparseMask 0x9303910771) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq954 r) rfl
  let h2 := neg h (eq458 r) rfl
  r.q.route 7 2 6 h0 h1 h2

theorem seed10837 (r : Model) : Yes (asgn r) (seeds 10837) :=
  moveClause r 10837 (sparseMask 0x1621a87) (by decide +kernel) fun h =>
  let h0 := neg h (eq3557 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.1

theorem seed10838 (r : Model) : Yes (asgn r) (seeds 10838) :=
  moveClause r 10838 (sparseMask 0x1761a87) (by decide +kernel) fun h =>
  let h0 := neg h (eq3557 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10839 (r : Model) : Yes (asgn r) (seeds 10839) :=
  moveClause r 10839 (sparseMask 0x811a89) (by decide +kernel) fun h =>
  let h0 := neg h (eq3558 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed10840 (r : Model) : Yes (asgn r) (seeds 10840) :=
  moveClause r 10840 (sparseMask 0x1661a89) (by decide +kernel) fun h =>
  let h0 := neg h (eq3558 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed10841 (r : Model) : Yes (asgn r) (seeds 10841) :=
  moveClause r 10841 (sparseMask 0x17a1a89) (by decide +kernel) fun h =>
  let h0 := neg h (eq3558 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10842 (r : Model) : Yes (asgn r) (seeds 10842) :=
  moveClause r 10842 (sparseMask 0x851a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3559 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed10843 (r : Model) : Yes (asgn r) (seeds 10843) :=
  moveClause r 10843 (sparseMask 0x16a1a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3559 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed10844 (r : Model) : Yes (asgn r) (seeds 10844) :=
  moveClause r 10844 (sparseMask 0x17e1a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3559 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10846 (r : Model) : Yes (asgn r) (seeds 10846) :=
  moveClause r 10846 (sparseMask 0x7e00930175) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq188 r) rfl
  let h2 := pos h (eq64 r) rfl
  h2 ((r.q.mono 7 2 8 h0 h1))

theorem seed10847 (r : Model) : Yes (asgn r) (seeds 10847) :=
  moveClause r 10847 (sparseMask 0x9303bf07b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq990 r) rfl
  let h2 := neg h (eq481 r) rfl
  r.q.route 7 2 8 h0 h1 h2

theorem seed10849 (r : Model) : Yes (asgn r) (seeds 10849) :=
  moveClause r 10849 (sparseMask 0x17a1a8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3560 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.1

theorem seed10850 (r : Model) : Yes (asgn r) (seeds 10850) :=
  moveClause r 10850 (sparseMask 0x17e1a8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3561 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.1

theorem seed10852 (r : Model) : Yes (asgn r) (seeds 10852) :=
  moveClause r 10852 (sparseMask 0x8200930179) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq66 r) rfl
  h2 ((r.q.mono 7 2 9 h0 h1))

theorem seed10853 (r : Model) : Yes (asgn r) (seeds 10853) :=
  moveClause r 10853 (sparseMask 0x9303d307bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq993 r) rfl
  let h2 := neg h (eq491 r) rfl
  r.q.route 7 2 9 h0 h1 h2

theorem seed10854 (r : Model) : Yes (asgn r) (seeds 10854) :=
  moveClause r 10854 (sparseMask 0x30903a9084d) (by decide +kernel) fun h =>
  let h0 := neg h (eq470 r) rfl
  let h1 := neg h (eq390 r) rfl
  let h2 := neg h (eq1064 r) rfl
  r.q.triangle 7 2 9 h0 h1 h2

theorem seed10856 (r : Model) : Yes (asgn r) (seeds 10856) :=
  moveClause r 10856 (sparseMask 0x851a91) (by decide +kernel) fun h =>
  let h0 := neg h (eq3562 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed10857 (r : Model) : Yes (asgn r) (seeds 10857) :=
  moveClause r 10857 (sparseMask 0x17e1a91) (by decide +kernel) fun h =>
  let h0 := neg h (eq3562 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.1

theorem seed10858 (r : Model) : Yes (asgn r) (seeds 10858) :=
  moveClause r 10858 (sparseMask 0x1be1a91) (by decide +kernel) fun h =>
  let h0 := neg h (eq3562 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed10860 (r : Model) : Yes (asgn r) (seeds 10860) :=
  moveClause r 10860 (sparseMask 0x860093017d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq68 r) rfl
  h2 ((r.q.mono 7 2 10 h0 h1))

theorem seed10861 (r : Model) : Yes (asgn r) (seeds 10861) :=
  moveClause r 10861 (sparseMask 0x9303e307c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq996 r) rfl
  let h2 := neg h (eq499 r) rfl
  r.q.route 7 2 10 h0 h1 h2

theorem seed10864 (r : Model) : Yes (asgn r) (seeds 10864) :=
  moveClause r 10864 (sparseMask 0x4300a800cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq35 r) rfl
  let h2 := pos h (eq85 r) rfl
  h2 (swap r 3 0 (r.q.mono 7 3 0 h0 (swap r 0 7 h1)))

theorem seed10865 (r : Model) : Yes (asgn r) (seeds 10865) :=
  moveClause r 10865 (sparseMask 0xa500cd016f) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq185 r) rfl
  let h2 := neg h (eq84 r) rfl
  r.q.route 7 3 0 h0 h1 h2

theorem seed10866 (r : Model) : Yes (asgn r) (seeds 10866) :=
  moveClause r 10866 (sparseMask 0x4500a904b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq602 r) rfl
  let h1 := neg h (eq86 r) rfl
  let h2 := neg h (eq36 r) rfl
  r.q.triangle 7 3 0 h0 h1 h2

theorem seed10868 (r : Model) : Yes (asgn r) (seeds 10868) :=
  moveClause r 10868 (sparseMask 0x81a93) (by decide +kernel) fun h =>
  let h0 := neg h (eq3563 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed10869 (r : Model) : Yes (asgn r) (seeds 10869) :=
  moveClause r 10869 (sparseMask 0xe1a95) (by decide +kernel) fun h =>
  let h0 := neg h (eq3564 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed10870 (r : Model) : Yes (asgn r) (seeds 10870) :=
  moveClause r 10870 (sparseMask 0xb71a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq3565 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed10871 (r : Model) : Yes (asgn r) (seeds 10871) :=
  moveClause r 10871 (sparseMask 0x1a1a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq3565 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed10872 (r : Model) : Yes (asgn r) (seeds 10872) :=
  moveClause r 10872 (sparseMask 0x1761a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq3565 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10873 (r : Model) : Yes (asgn r) (seeds 10873) :=
  moveClause r 10873 (sparseMask 0xbb1a99) (by decide +kernel) fun h =>
  let h0 := neg h (eq3566 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed10874 (r : Model) : Yes (asgn r) (seeds 10874) :=
  moveClause r 10874 (sparseMask 0x201a99) (by decide +kernel) fun h =>
  let h0 := neg h (eq3566 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed10875 (r : Model) : Yes (asgn r) (seeds 10875) :=
  moveClause r 10875 (sparseMask 0x17a1a99) (by decide +kernel) fun h =>
  let h0 := neg h (eq3566 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10876 (r : Model) : Yes (asgn r) (seeds 10876) :=
  moveClause r 10876 (sparseMask 0xbf1a9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3567 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed10877 (r : Model) : Yes (asgn r) (seeds 10877) :=
  moveClause r 10877 (sparseMask 0x261a9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3567 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed10878 (r : Model) : Yes (asgn r) (seeds 10878) :=
  moveClause r 10878 (sparseMask 0x17e1a9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3567 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10880 (r : Model) : Yes (asgn r) (seeds 10880) :=
  moveClause r 10880 (sparseMask 0x1500cd0228) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq12 r) rfl
  let h2 := pos h (eq277 r) rfl
  h2 (swap r 3 1 (r.q.mono 7 3 1 h0 (swap r 1 7 h1)))

theorem seed10881 (r : Model) : Yes (asgn r) (seeds 10881) :=
  moveClause r 10881 (sparseMask 0xcd0225029b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq335 r) rfl
  let h2 := neg h (eq276 r) rfl
  r.q.route 7 3 1 h0 h1 h2

theorem seed10883 (r : Model) : Yes (asgn r) (seeds 10883) :=
  moveClause r 10883 (sparseMask 0x2e1a9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3568 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed10884 (r : Model) : Yes (asgn r) (seeds 10884) :=
  moveClause r 10884 (sparseMask 0x381a9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3569 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed10885 (r : Model) : Yes (asgn r) (seeds 10885) :=
  moveClause r 10885 (sparseMask 0xb71aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3570 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed10886 (r : Model) : Yes (asgn r) (seeds 10886) :=
  moveClause r 10886 (sparseMask 0x4c1aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3570 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed10887 (r : Model) : Yes (asgn r) (seeds 10887) :=
  moveClause r 10887 (sparseMask 0x1761aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3570 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10888 (r : Model) : Yes (asgn r) (seeds 10888) :=
  moveClause r 10888 (sparseMask 0xbb1aa3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3571 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed10889 (r : Model) : Yes (asgn r) (seeds 10889) :=
  moveClause r 10889 (sparseMask 0x561aa3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3571 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed10890 (r : Model) : Yes (asgn r) (seeds 10890) :=
  moveClause r 10890 (sparseMask 0x17a1aa3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3571 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10891 (r : Model) : Yes (asgn r) (seeds 10891) :=
  moveClause r 10891 (sparseMask 0xbf1aa5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3572 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed10892 (r : Model) : Yes (asgn r) (seeds 10892) :=
  moveClause r 10892 (sparseMask 0x601aa5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3572 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed10893 (r : Model) : Yes (asgn r) (seeds 10893) :=
  moveClause r 10893 (sparseMask 0x17e1aa5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3572 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10895 (r : Model) : Yes (asgn r) (seeds 10895) :=
  moveClause r 10895 (sparseMask 0x7900cd0336) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq62 r) rfl
  let h2 := pos h (eq412 r) rfl
  h2 (swap r 3 2 (r.q.mono 7 3 2 h0 (swap r 2 7 h1)))

theorem seed10896 (r : Model) : Yes (asgn r) (seeds 10896) :=
  moveClause r 10896 (sparseMask 0xcd033303a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq470 r) rfl
  let h2 := neg h (eq411 r) rfl
  r.q.route 7 3 2 h0 h1 h2

theorem seed10898 (r : Model) : Yes (asgn r) (seeds 10898) :=
  moveClause r 10898 (sparseMask 0x1201aa7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3573 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed10899 (r : Model) : Yes (asgn r) (seeds 10899) :=
  moveClause r 10899 (sparseMask 0x14c1aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3574 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10900 (r : Model) : Yes (asgn r) (seeds 10900) :=
  moveClause r 10900 (sparseMask 0x1761aab) (by decide +kernel) fun h =>
  let h0 := neg h (eq3575 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10901 (r : Model) : Yes (asgn r) (seeds 10901) :=
  moveClause r 10901 (sparseMask 0x9c1aad) (by decide +kernel) fun h =>
  let h0 := neg h (eq3576 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed10902 (r : Model) : Yes (asgn r) (seeds 10902) :=
  moveClause r 10902 (sparseMask 0x17a1aad) (by decide +kernel) fun h =>
  let h0 := neg h (eq3576 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10903 (r : Model) : Yes (asgn r) (seeds 10903) :=
  moveClause r 10903 (sparseMask 0x17e1aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3577 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10905 (r : Model) : Yes (asgn r) (seeds 10905) :=
  moveClause r 10905 (sparseMask 0xcd00ed0460) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq120 r) rfl
  let h2 := pos h (eq561 r) rfl
  h2 ((r.q.mono 7 3 4 h0 (swap r 4 7 h1)))

theorem seed10906 (r : Model) : Yes (asgn r) (seeds 10906) :=
  moveClause r 10906 (sparseMask 0xcd046105b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq731 r) rfl
  let h2 := neg h (eq562 r) rfl
  r.q.route 7 3 4 h0 h1 h2

theorem seed10908 (r : Model) : Yes (asgn r) (seeds 10908) :=
  moveClause r 10908 (sparseMask 0xab1ab1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3578 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.1 h1

theorem seed10909 (r : Model) : Yes (asgn r) (seeds 10909) :=
  moveClause r 10909 (sparseMask 0x1201ab1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3578 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed10910 (r : Model) : Yes (asgn r) (seeds 10910) :=
  moveClause r 10910 (sparseMask 0x1041ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3579 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed10911 (r : Model) : Yes (asgn r) (seeds 10911) :=
  moveClause r 10911 (sparseMask 0x14c1ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3579 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10912 (r : Model) : Yes (asgn r) (seeds 10912) :=
  moveClause r 10912 (sparseMask 0x1761ab5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3580 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10913 (r : Model) : Yes (asgn r) (seeds 10913) :=
  moveClause r 10913 (sparseMask 0xbb1ab7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3581 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed10914 (r : Model) : Yes (asgn r) (seeds 10914) :=
  moveClause r 10914 (sparseMask 0x1101ab7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3581 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed10915 (r : Model) : Yes (asgn r) (seeds 10915) :=
  moveClause r 10915 (sparseMask 0x17a1ab7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3581 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10916 (r : Model) : Yes (asgn r) (seeds 10916) :=
  moveClause r 10916 (sparseMask 0x1141ab9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3582 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed10917 (r : Model) : Yes (asgn r) (seeds 10917) :=
  moveClause r 10917 (sparseMask 0x17e1ab9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3582 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10919 (r : Model) : Yes (asgn r) (seeds 10919) :=
  moveClause r 10919 (sparseMask 0xac00cd011f) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq145 r) rfl
  let h2 := pos h (eq87 r) rfl
  h2 ((r.q.mono 7 3 5 h0 (swap r 5 7 h1)))

theorem seed10920 (r : Model) : Yes (asgn r) (seeds 10920) :=
  moveClause r 10920 (sparseMask 0xcd047f069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq848 r) rfl
  let h2 := neg h (eq577 r) rfl
  r.q.route 7 3 5 h0 h1 h2

theorem seed10921 (r : Model) : Yes (asgn r) (seeds 10921) :=
  moveClause r 10921 (sparseMask 0x3ff04b1060d) (by decide +kernel) fun h =>
  let h0 := neg h (eq602 r) rfl
  let h1 := neg h (eq513 r) rfl
  let h2 := neg h (eq776 r) rfl
  r.q.triangle 7 3 5 h0 h1 h2

theorem seed10923 (r : Model) : Yes (asgn r) (seeds 10923) :=
  moveClause r 10923 (sparseMask 0x1321abb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3583 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed10924 (r : Model) : Yes (asgn r) (seeds 10924) :=
  moveClause r 10924 (sparseMask 0xb71abd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3584 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed10925 (r : Model) : Yes (asgn r) (seeds 10925) :=
  moveClause r 10925 (sparseMask 0x13a1abd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3584 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed10926 (r : Model) : Yes (asgn r) (seeds 10926) :=
  moveClause r 10926 (sparseMask 0x1761abd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3584 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10927 (r : Model) : Yes (asgn r) (seeds 10927) :=
  moveClause r 10927 (sparseMask 0xbb1abf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3585 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed10928 (r : Model) : Yes (asgn r) (seeds 10928) :=
  moveClause r 10928 (sparseMask 0x13e1abf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3585 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed10929 (r : Model) : Yes (asgn r) (seeds 10929) :=
  moveClause r 10929 (sparseMask 0x17a1abf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3585 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10930 (r : Model) : Yes (asgn r) (seeds 10930) :=
  moveClause r 10930 (sparseMask 0xbf1ac1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3586 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed10931 (r : Model) : Yes (asgn r) (seeds 10931) :=
  moveClause r 10931 (sparseMask 0x1421ac1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3586 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed10932 (r : Model) : Yes (asgn r) (seeds 10932) :=
  moveClause r 10932 (sparseMask 0x17e1ac1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3586 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10934 (r : Model) : Yes (asgn r) (seeds 10934) :=
  moveClause r 10934 (sparseMask 0xb000cd014b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq167 r) rfl
  let h2 := pos h (eq89 r) rfl
  h2 ((r.q.mono 7 3 6 h0 (swap r 6 7 h1)))

theorem seed10935 (r : Model) : Yes (asgn r) (seeds 10935) :=
  moveClause r 10935 (sparseMask 0xcd04990771) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq954 r) rfl
  let h2 := neg h (eq590 r) rfl
  r.q.route 7 3 6 h0 h1 h2

theorem seed10937 (r : Model) : Yes (asgn r) (seeds 10937) :=
  moveClause r 10937 (sparseMask 0xb800cd0175) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq188 r) rfl
  let h2 := pos h (eq93 r) rfl
  h2 ((r.q.mono 7 3 8 h0 h1))

theorem seed10938 (r : Model) : Yes (asgn r) (seeds 10938) :=
  moveClause r 10938 (sparseMask 0xcd04c707b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq990 r) rfl
  let h2 := neg h (eq613 r) rfl
  r.q.route 7 3 8 h0 h1 h2

theorem seed10939 (r : Model) : Yes (asgn r) (seeds 10939) :=
  moveClause r 10939 (sparseMask 0x41104b1083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq602 r) rfl
  let h1 := neg h (eq522 r) rfl
  let h2 := neg h (eq1057 r) rfl
  r.q.triangle 7 3 8 h0 h1 h2

theorem seed10941 (r : Model) : Yes (asgn r) (seeds 10941) :=
  moveClause r 10941 (sparseMask 0xbb1ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3590 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed10942 (r : Model) : Yes (asgn r) (seeds 10942) :=
  moveClause r 10942 (sparseMask 0x17a1ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3590 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.1

theorem seed10943 (r : Model) : Yes (asgn r) (seeds 10943) :=
  moveClause r 10943 (sparseMask 0x1a41ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3590 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed10944 (r : Model) : Yes (asgn r) (seeds 10944) :=
  moveClause r 10944 (sparseMask 0xbf1ac5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3591 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed10945 (r : Model) : Yes (asgn r) (seeds 10945) :=
  moveClause r 10945 (sparseMask 0x17e1ac5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3591 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.1

theorem seed10946 (r : Model) : Yes (asgn r) (seeds 10946) :=
  moveClause r 10946 (sparseMask 0x1a81ac5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3591 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed10948 (r : Model) : Yes (asgn r) (seeds 10948) :=
  moveClause r 10948 (sparseMask 0xbc00cd0179) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq95 r) rfl
  h2 ((r.q.mono 7 3 9 h0 h1))

theorem seed10949 (r : Model) : Yes (asgn r) (seeds 10949) :=
  moveClause r 10949 (sparseMask 0xcd04db07bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq993 r) rfl
  let h2 := neg h (eq623 r) rfl
  r.q.route 7 3 9 h0 h1 h2

theorem seed10950 (r : Model) : Yes (asgn r) (seeds 10950) :=
  moveClause r 10950 (sparseMask 0x41704b1084d) (by decide +kernel) fun h =>
  let h0 := neg h (eq602 r) rfl
  let h1 := neg h (eq525 r) rfl
  let h2 := neg h (eq1064 r) rfl
  r.q.triangle 7 3 9 h0 h1 h2

theorem seed10952 (r : Model) : Yes (asgn r) (seeds 10952) :=
  moveClause r 10952 (sparseMask 0xbf1ac7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3592 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed10953 (r : Model) : Yes (asgn r) (seeds 10953) :=
  moveClause r 10953 (sparseMask 0x17e1ac7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3592 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.1

theorem seed10954 (r : Model) : Yes (asgn r) (seeds 10954) :=
  moveClause r 10954 (sparseMask 0x1be1ac7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3592 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed10956 (r : Model) : Yes (asgn r) (seeds 10956) :=
  moveClause r 10956 (sparseMask 0xc000cd017d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq97 r) rfl
  h2 ((r.q.mono 7 3 10 h0 h1))

theorem seed10957 (r : Model) : Yes (asgn r) (seeds 10957) :=
  moveClause r 10957 (sparseMask 0xcd04eb07c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq996 r) rfl
  let h2 := neg h (eq631 r) rfl
  r.q.route 7 3 10 h0 h1 h2

theorem seed10958 (r : Model) : Yes (asgn r) (seeds 10958) :=
  moveClause r 10958 (sparseMask 0x41d04b10857) (by decide +kernel) fun h =>
  let h0 := neg h (eq602 r) rfl
  let h1 := neg h (eq528 r) rfl
  let h2 := neg h (eq1069 r) rfl
  r.q.triangle 7 3 10 h0 h1 h2

theorem seed10961 (r : Model) : Yes (asgn r) (seeds 10961) :=
  moveClause r 10961 (sparseMask 0x4300e20107) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq35 r) rfl
  let h2 := pos h (eq114 r) rfl
  h2 (swap r 4 0 (r.q.mono 7 4 0 h0 (swap r 0 7 h1)))

theorem seed10962 (r : Model) : Yes (asgn r) (seeds 10962) :=
  moveClause r 10962 (sparseMask 0xdf0107016f) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq185 r) rfl
  let h2 := neg h (eq113 r) rfl
  r.q.route 7 4 0 h0 h1 h2

theorem seed10964 (r : Model) : Yes (asgn r) (seeds 10964) :=
  moveClause r 10964 (sparseMask 0x81ac9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3593 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed10965 (r : Model) : Yes (asgn r) (seeds 10965) :=
  moveClause r 10965 (sparseMask 0xe1acb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3594 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed10966 (r : Model) : Yes (asgn r) (seeds 10966) :=
  moveClause r 10966 (sparseMask 0xf11acd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3595 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed10967 (r : Model) : Yes (asgn r) (seeds 10967) :=
  moveClause r 10967 (sparseMask 0x1a1acd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3595 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed10968 (r : Model) : Yes (asgn r) (seeds 10968) :=
  moveClause r 10968 (sparseMask 0x1761acd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3595 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10969 (r : Model) : Yes (asgn r) (seeds 10969) :=
  moveClause r 10969 (sparseMask 0xf51acf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3596 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed10970 (r : Model) : Yes (asgn r) (seeds 10970) :=
  moveClause r 10970 (sparseMask 0x201acf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3596 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed10971 (r : Model) : Yes (asgn r) (seeds 10971) :=
  moveClause r 10971 (sparseMask 0x17a1acf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3596 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10972 (r : Model) : Yes (asgn r) (seeds 10972) :=
  moveClause r 10972 (sparseMask 0xf91ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3597 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed10973 (r : Model) : Yes (asgn r) (seeds 10973) :=
  moveClause r 10973 (sparseMask 0x261ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3597 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed10974 (r : Model) : Yes (asgn r) (seeds 10974) :=
  moveClause r 10974 (sparseMask 0x17e1ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3597 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10976 (r : Model) : Yes (asgn r) (seeds 10976) :=
  moveClause r 10976 (sparseMask 0x150107024a) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq12 r) rfl
  let h2 := pos h (eq294 r) rfl
  h2 (swap r 4 1 (r.q.mono 7 4 1 h0 (swap r 1 7 h1)))

theorem seed10977 (r : Model) : Yes (asgn r) (seeds 10977) :=
  moveClause r 10977 (sparseMask 0x1070247029b) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq335 r) rfl
  let h2 := neg h (eq293 r) rfl
  r.q.route 7 4 1 h0 h1 h2

theorem seed10979 (r : Model) : Yes (asgn r) (seeds 10979) :=
  moveClause r 10979 (sparseMask 0x2e1ad3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3598 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

end ElevenFiveSAT
