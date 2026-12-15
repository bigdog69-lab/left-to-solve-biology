import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed19800 (r : Model) : Yes (asgn r) (seeds 19800) :=
  moveClause r 19800 (sparseMask 0x9100ab02aaa2aac) (by decide +kernel) fun h =>
  let h0 := pos h (eq5743 r) rfl
  let h1 := pos h (eq5742 r) rfl
  let h2 := pos h (eq1369 r) rfl
  let h3 := pos h (eq1161 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19802 (r : Model) : Yes (asgn r) (seeds 19802) :=
  moveClause r 19802 (sparseMask 0xe12aad) (by decide +kernel) fun h =>
  let h0 := neg h (eq5744 r) rfl
  let h1 := neg h (eq114 r) rfl
  h0.1 h1

theorem seed19803 (r : Model) : Yes (asgn r) (seeds 19803) :=
  moveClause r 19803 (sparseMask 0xa72aad) (by decide +kernel) fun h =>
  let h0 := neg h (eq5744 r) rfl
  let h1 := neg h (eq85 r) rfl
  h0.2 h1

theorem seed19804 (r : Model) : Yes (asgn r) (seeds 19804) :=
  moveClause r 19804 (sparseMask 0xa800e22aae) (by decide +kernel) fun h =>
  let h0 := pos h (eq5744 r) rfl
  let h1 := pos h (eq114 r) rfl
  let h2 := pos h (eq85 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19805 (r : Model) : Yes (asgn r) (seeds 19805) :=
  moveClause r 19805 (sparseMask 0x2aad2aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5745 r) rfl
  let h1 := neg h (eq5744 r) rfl
  h0.1 h1

theorem seed19806 (r : Model) : Yes (asgn r) (seeds 19806) :=
  moveClause r 19806 (sparseMask 0x9fd2aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5745 r) rfl
  let h1 := neg h (eq1280 r) rfl
  h0.2.1 h1

theorem seed19807 (r : Model) : Yes (asgn r) (seeds 19807) :=
  moveClause r 19807 (sparseMask 0x9e92aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5745 r) rfl
  let h1 := neg h (eq1270 r) rfl
  h0.2.2 h1

theorem seed19808 (r : Model) : Yes (asgn r) (seeds 19808) :=
  moveClause r 19808 (sparseMask 0x9ea09fe2aae2ab0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5745 r) rfl
  let h1 := pos h (eq5744 r) rfl
  let h2 := pos h (eq1280 r) rfl
  let h3 := pos h (eq1270 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19809 (r : Model) : Yes (asgn r) (seeds 19809) :=
  moveClause r 19809 (sparseMask 0x2492ab1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5746 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed19810 (r : Model) : Yes (asgn r) (seeds 19810) :=
  moveClause r 19810 (sparseMask 0x2272ab1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5746 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.2 h1

theorem seed19811 (r : Model) : Yes (asgn r) (seeds 19811) :=
  moveClause r 19811 (sparseMask 0x228024a2ab2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5746 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := pos h (eq277 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19812 (r : Model) : Yes (asgn r) (seeds 19812) :=
  moveClause r 19812 (sparseMask 0x2ab12ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5747 r) rfl
  let h1 := neg h (eq5746 r) rfl
  h0.1 h1

theorem seed19813 (r : Model) : Yes (asgn r) (seeds 19813) :=
  moveClause r 19813 (sparseMask 0xb252ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5747 r) rfl
  let h1 := neg h (eq1428 r) rfl
  h0.2.1 h1

theorem seed19814 (r : Model) : Yes (asgn r) (seeds 19814) :=
  moveClause r 19814 (sparseMask 0xac32ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5747 r) rfl
  let h1 := neg h (eq1379 r) rfl
  h0.2.2 h1

theorem seed19815 (r : Model) : Yes (asgn r) (seeds 19815) :=
  moveClause r 19815 (sparseMask 0xac40b262ab22ab4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5747 r) rfl
  let h1 := pos h (eq5746 r) rfl
  let h2 := pos h (eq1428 r) rfl
  let h3 := pos h (eq1379 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19816 (r : Model) : Yes (asgn r) (seeds 19816) :=
  moveClause r 19816 (sparseMask 0x3572ab5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5748 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed19817 (r : Model) : Yes (asgn r) (seeds 19817) :=
  moveClause r 19817 (sparseMask 0x3352ab5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5748 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.2 h1

theorem seed19818 (r : Model) : Yes (asgn r) (seeds 19818) :=
  moveClause r 19818 (sparseMask 0x33603582ab6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5748 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := pos h (eq412 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19819 (r : Model) : Yes (asgn r) (seeds 19819) :=
  moveClause r 19819 (sparseMask 0x2ab52ab7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5749 r) rfl
  let h1 := neg h (eq5748 r) rfl
  h0.1 h1

theorem seed19820 (r : Model) : Yes (asgn r) (seeds 19820) :=
  moveClause r 19820 (sparseMask 0xb332ab7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5749 r) rfl
  let h1 := neg h (eq1435 r) rfl
  h0.2.1 h1

theorem seed19821 (r : Model) : Yes (asgn r) (seeds 19821) :=
  moveClause r 19821 (sparseMask 0xad12ab7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5749 r) rfl
  let h1 := neg h (eq1386 r) rfl
  h0.2.2 h1

theorem seed19822 (r : Model) : Yes (asgn r) (seeds 19822) :=
  moveClause r 19822 (sparseMask 0xad20b342ab62ab8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5749 r) rfl
  let h1 := pos h (eq5748 r) rfl
  let h2 := pos h (eq1435 r) rfl
  let h3 := pos h (eq1386 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19823 (r : Model) : Yes (asgn r) (seeds 19823) :=
  moveClause r 19823 (sparseMask 0xe52ab9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5750 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.1 h1

theorem seed19824 (r : Model) : Yes (asgn r) (seeds 19824) :=
  moveClause r 19824 (sparseMask 0xab2ab9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5750 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.2 h1

theorem seed19825 (r : Model) : Yes (asgn r) (seeds 19825) :=
  moveClause r 19825 (sparseMask 0xac00e62aba) (by decide +kernel) fun h =>
  let h0 := pos h (eq5750 r) rfl
  let h1 := pos h (eq116 r) rfl
  let h2 := pos h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19826 (r : Model) : Yes (asgn r) (seeds 19826) :=
  moveClause r 19826 (sparseMask 0x2ab92abb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5751 r) rfl
  let h1 := neg h (eq5750 r) rfl
  h0.1 h1

theorem seed19827 (r : Model) : Yes (asgn r) (seeds 19827) :=
  moveClause r 19827 (sparseMask 0xb4d2abb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5751 r) rfl
  let h1 := neg h (eq1448 r) rfl
  h0.2.1 h1

theorem seed19828 (r : Model) : Yes (asgn r) (seeds 19828) :=
  moveClause r 19828 (sparseMask 0xaed2abb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5751 r) rfl
  let h1 := neg h (eq1400 r) rfl
  h0.2.2 h1

theorem seed19829 (r : Model) : Yes (asgn r) (seeds 19829) :=
  moveClause r 19829 (sparseMask 0xaee0b4e2aba2abc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5751 r) rfl
  let h1 := pos h (eq5750 r) rfl
  let h2 := pos h (eq1448 r) rfl
  let h3 := pos h (eq1400 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19830 (r : Model) : Yes (asgn r) (seeds 19830) :=
  moveClause r 19830 (sparseMask 0xe92abd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5752 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed19831 (r : Model) : Yes (asgn r) (seeds 19831) :=
  moveClause r 19831 (sparseMask 0xaf2abd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5752 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.2 h1

theorem seed19832 (r : Model) : Yes (asgn r) (seeds 19832) :=
  moveClause r 19832 (sparseMask 0xb000ea2abe) (by decide +kernel) fun h =>
  let h0 := pos h (eq5752 r) rfl
  let h1 := pos h (eq118 r) rfl
  let h2 := pos h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19833 (r : Model) : Yes (asgn r) (seeds 19833) :=
  moveClause r 19833 (sparseMask 0x2abd2abf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5753 r) rfl
  let h1 := neg h (eq5752 r) rfl
  h0.1 h1

theorem seed19834 (r : Model) : Yes (asgn r) (seeds 19834) :=
  moveClause r 19834 (sparseMask 0xb592abf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5753 r) rfl
  let h1 := neg h (eq1454 r) rfl
  h0.2.1 h1

theorem seed19835 (r : Model) : Yes (asgn r) (seeds 19835) :=
  moveClause r 19835 (sparseMask 0xaf92abf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5753 r) rfl
  let h1 := neg h (eq1406 r) rfl
  h0.2.2 h1

theorem seed19836 (r : Model) : Yes (asgn r) (seeds 19836) :=
  moveClause r 19836 (sparseMask 0xafa0b5a2abe2ac0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5753 r) rfl
  let h1 := pos h (eq5752 r) rfl
  let h2 := pos h (eq1454 r) rfl
  let h3 := pos h (eq1406 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19837 (r : Model) : Yes (asgn r) (seeds 19837) :=
  moveClause r 19837 (sparseMask 0xed2ac1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5754 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed19838 (r : Model) : Yes (asgn r) (seeds 19838) :=
  moveClause r 19838 (sparseMask 0xb32ac1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5754 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.2 h1

theorem seed19839 (r : Model) : Yes (asgn r) (seeds 19839) :=
  moveClause r 19839 (sparseMask 0xb400ee2ac2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5754 r) rfl
  let h1 := pos h (eq120 r) rfl
  let h2 := pos h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19840 (r : Model) : Yes (asgn r) (seeds 19840) :=
  moveClause r 19840 (sparseMask 0x2ac12ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5755 r) rfl
  let h1 := neg h (eq5754 r) rfl
  h0.1 h1

theorem seed19841 (r : Model) : Yes (asgn r) (seeds 19841) :=
  moveClause r 19841 (sparseMask 0xb632ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5755 r) rfl
  let h1 := neg h (eq1459 r) rfl
  h0.2.1 h1

theorem seed19842 (r : Model) : Yes (asgn r) (seeds 19842) :=
  moveClause r 19842 (sparseMask 0xb032ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5755 r) rfl
  let h1 := neg h (eq1411 r) rfl
  h0.2.2 h1

theorem seed19843 (r : Model) : Yes (asgn r) (seeds 19843) :=
  moveClause r 19843 (sparseMask 0xb040b642ac22ac4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5755 r) rfl
  let h1 := pos h (eq5754 r) rfl
  let h2 := pos h (eq1459 r) rfl
  let h3 := pos h (eq1411 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19844 (r : Model) : Yes (asgn r) (seeds 19844) :=
  moveClause r 19844 (sparseMask 0xf12ac5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5756 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed19845 (r : Model) : Yes (asgn r) (seeds 19845) :=
  moveClause r 19845 (sparseMask 0xb72ac5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5756 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.2 h1

theorem seed19846 (r : Model) : Yes (asgn r) (seeds 19846) :=
  moveClause r 19846 (sparseMask 0xb800f22ac6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5756 r) rfl
  let h1 := pos h (eq122 r) rfl
  let h2 := pos h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19847 (r : Model) : Yes (asgn r) (seeds 19847) :=
  moveClause r 19847 (sparseMask 0x2ac52ac7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5757 r) rfl
  let h1 := neg h (eq5756 r) rfl
  h0.1 h1

theorem seed19848 (r : Model) : Yes (asgn r) (seeds 19848) :=
  moveClause r 19848 (sparseMask 0xb6b2ac7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5757 r) rfl
  let h1 := neg h (eq1463 r) rfl
  h0.2.1 h1

theorem seed19849 (r : Model) : Yes (asgn r) (seeds 19849) :=
  moveClause r 19849 (sparseMask 0xb0b2ac7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5757 r) rfl
  let h1 := neg h (eq1415 r) rfl
  h0.2.2 h1

theorem seed19850 (r : Model) : Yes (asgn r) (seeds 19850) :=
  moveClause r 19850 (sparseMask 0xb0c0b6c2ac62ac8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5757 r) rfl
  let h1 := pos h (eq5756 r) rfl
  let h2 := pos h (eq1463 r) rfl
  let h3 := pos h (eq1415 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19851 (r : Model) : Yes (asgn r) (seeds 19851) :=
  moveClause r 19851 (sparseMask 0xf52ac9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5758 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed19852 (r : Model) : Yes (asgn r) (seeds 19852) :=
  moveClause r 19852 (sparseMask 0xbb2ac9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5758 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.2 h1

theorem seed19853 (r : Model) : Yes (asgn r) (seeds 19853) :=
  moveClause r 19853 (sparseMask 0xbc00f62aca) (by decide +kernel) fun h =>
  let h0 := pos h (eq5758 r) rfl
  let h1 := pos h (eq124 r) rfl
  let h2 := pos h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19854 (r : Model) : Yes (asgn r) (seeds 19854) :=
  moveClause r 19854 (sparseMask 0x2ac92acb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5759 r) rfl
  let h1 := neg h (eq5758 r) rfl
  h0.1 h1

theorem seed19855 (r : Model) : Yes (asgn r) (seeds 19855) :=
  moveClause r 19855 (sparseMask 0xb712acb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5759 r) rfl
  let h1 := neg h (eq1466 r) rfl
  h0.2.1 h1

theorem seed19856 (r : Model) : Yes (asgn r) (seeds 19856) :=
  moveClause r 19856 (sparseMask 0xb112acb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5759 r) rfl
  let h1 := neg h (eq1418 r) rfl
  h0.2.2 h1

theorem seed19857 (r : Model) : Yes (asgn r) (seeds 19857) :=
  moveClause r 19857 (sparseMask 0xb120b722aca2acc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5759 r) rfl
  let h1 := pos h (eq5758 r) rfl
  let h2 := pos h (eq1466 r) rfl
  let h3 := pos h (eq1418 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19858 (r : Model) : Yes (asgn r) (seeds 19858) :=
  moveClause r 19858 (sparseMask 0xf92acd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5760 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed19859 (r : Model) : Yes (asgn r) (seeds 19859) :=
  moveClause r 19859 (sparseMask 0xbf2acd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5760 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.2 h1

theorem seed19860 (r : Model) : Yes (asgn r) (seeds 19860) :=
  moveClause r 19860 (sparseMask 0xc000fa2ace) (by decide +kernel) fun h =>
  let h0 := pos h (eq5760 r) rfl
  let h1 := pos h (eq126 r) rfl
  let h2 := pos h (eq97 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19861 (r : Model) : Yes (asgn r) (seeds 19861) :=
  moveClause r 19861 (sparseMask 0x2acd2acf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5761 r) rfl
  let h1 := neg h (eq5760 r) rfl
  h0.1 h1

theorem seed19862 (r : Model) : Yes (asgn r) (seeds 19862) :=
  moveClause r 19862 (sparseMask 0xb752acf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5761 r) rfl
  let h1 := neg h (eq1468 r) rfl
  h0.2.1 h1

theorem seed19863 (r : Model) : Yes (asgn r) (seeds 19863) :=
  moveClause r 19863 (sparseMask 0xb152acf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5761 r) rfl
  let h1 := neg h (eq1420 r) rfl
  h0.2.2 h1

theorem seed19864 (r : Model) : Yes (asgn r) (seeds 19864) :=
  moveClause r 19864 (sparseMask 0xb160b762ace2ad0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5761 r) rfl
  let h1 := pos h (eq5760 r) rfl
  let h2 := pos h (eq1468 r) rfl
  let h3 := pos h (eq1420 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19866 (r : Model) : Yes (asgn r) (seeds 19866) :=
  moveClause r 19866 (sparseMask 0xa72ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5762 r) rfl
  let h1 := neg h (eq85 r) rfl
  h0.1 h1

theorem seed19867 (r : Model) : Yes (asgn r) (seeds 19867) :=
  moveClause r 19867 (sparseMask 0x3000a82ad2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5762 r) rfl
  let h1 := pos h (eq85 r) rfl
  let h2 := pos h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19868 (r : Model) : Yes (asgn r) (seeds 19868) :=
  moveClause r 19868 (sparseMask 0x2ad12ad3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5763 r) rfl
  let h1 := neg h (eq5762 r) rfl
  h0.1 h1

theorem seed19869 (r : Model) : Yes (asgn r) (seeds 19869) :=
  moveClause r 19869 (sparseMask 0x9e92ad3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5763 r) rfl
  let h1 := neg h (eq1270 r) rfl
  h0.2.1 h1

theorem seed19870 (r : Model) : Yes (asgn r) (seeds 19870) :=
  moveClause r 19870 (sparseMask 0x332ad3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5763 r) rfl
  let h1 := neg h (eq27 r) rfl
  h0.2.2 h1

theorem seed19871 (r : Model) : Yes (asgn r) (seeds 19871) :=
  moveClause r 19871 (sparseMask 0x3409ea2ad22ad4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5763 r) rfl
  let h1 := pos h (eq5762 r) rfl
  let h2 := pos h (eq1270 r) rfl
  let h3 := pos h (eq27 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19872 (r : Model) : Yes (asgn r) (seeds 19872) :=
  moveClause r 19872 (sparseMask 0x2272ad5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5764 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.1 h1

theorem seed19873 (r : Model) : Yes (asgn r) (seeds 19873) :=
  moveClause r 19873 (sparseMask 0x92ad5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5764 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.2 h1

theorem seed19874 (r : Model) : Yes (asgn r) (seeds 19874) :=
  moveClause r 19874 (sparseMask 0xa02282ad6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5764 r) rfl
  let h1 := pos h (eq277 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19875 (r : Model) : Yes (asgn r) (seeds 19875) :=
  moveClause r 19875 (sparseMask 0x2ad52ad7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5765 r) rfl
  let h1 := neg h (eq5764 r) rfl
  h0.1 h1

theorem seed19876 (r : Model) : Yes (asgn r) (seeds 19876) :=
  moveClause r 19876 (sparseMask 0xac32ad7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5765 r) rfl
  let h1 := neg h (eq1379 r) rfl
  h0.2.1 h1

theorem seed19877 (r : Model) : Yes (asgn r) (seeds 19877) :=
  moveClause r 19877 (sparseMask 0x1df2ad7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5765 r) rfl
  let h1 := neg h (eq241 r) rfl
  h0.2.2 h1

theorem seed19878 (r : Model) : Yes (asgn r) (seeds 19878) :=
  moveClause r 19878 (sparseMask 0x1e00ac42ad62ad8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5765 r) rfl
  let h1 := pos h (eq5764 r) rfl
  let h2 := pos h (eq1379 r) rfl
  let h3 := pos h (eq241 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19879 (r : Model) : Yes (asgn r) (seeds 19879) :=
  moveClause r 19879 (sparseMask 0x3352ad9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5766 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.1 h1

theorem seed19880 (r : Model) : Yes (asgn r) (seeds 19880) :=
  moveClause r 19880 (sparseMask 0x712ad9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5766 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.2 h1

theorem seed19881 (r : Model) : Yes (asgn r) (seeds 19881) :=
  moveClause r 19881 (sparseMask 0x7203362ada) (by decide +kernel) fun h =>
  let h0 := pos h (eq5766 r) rfl
  let h1 := pos h (eq412 r) rfl
  let h2 := pos h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19882 (r : Model) : Yes (asgn r) (seeds 19882) :=
  moveClause r 19882 (sparseMask 0x2ad92adb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5767 r) rfl
  let h1 := neg h (eq5766 r) rfl
  h0.1 h1

theorem seed19883 (r : Model) : Yes (asgn r) (seeds 19883) :=
  moveClause r 19883 (sparseMask 0xad12adb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5767 r) rfl
  let h1 := neg h (eq1386 r) rfl
  h0.2.1 h1

theorem seed19884 (r : Model) : Yes (asgn r) (seeds 19884) :=
  moveClause r 19884 (sparseMask 0x2f32adb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5767 r) rfl
  let h1 := neg h (eq379 r) rfl
  h0.2.2 h1

theorem seed19885 (r : Model) : Yes (asgn r) (seeds 19885) :=
  moveClause r 19885 (sparseMask 0x2f40ad22ada2adc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5767 r) rfl
  let h1 := pos h (eq5766 r) rfl
  let h2 := pos h (eq1386 r) rfl
  let h3 := pos h (eq379 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19886 (r : Model) : Yes (asgn r) (seeds 19886) :=
  moveClause r 19886 (sparseMask 0x45f2add) (by decide +kernel) fun h =>
  let h0 := neg h (eq5768 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed19887 (r : Model) : Yes (asgn r) (seeds 19887) :=
  moveClause r 19887 (sparseMask 0xe604602ade) (by decide +kernel) fun h =>
  let h0 := pos h (eq5768 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19888 (r : Model) : Yes (asgn r) (seeds 19888) :=
  moveClause r 19888 (sparseMask 0x2add2adf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5769 r) rfl
  let h1 := neg h (eq5768 r) rfl
  h0.1 h1

theorem seed19889 (r : Model) : Yes (asgn r) (seeds 19889) :=
  moveClause r 19889 (sparseMask 0xadf2adf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5769 r) rfl
  let h1 := neg h (eq1393 r) rfl
  h0.2.1 h1

theorem seed19890 (r : Model) : Yes (asgn r) (seeds 19890) :=
  moveClause r 19890 (sparseMask 0x5092adf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5769 r) rfl
  let h1 := neg h (eq646 r) rfl
  h0.2.2 h1

theorem seed19891 (r : Model) : Yes (asgn r) (seeds 19891) :=
  moveClause r 19891 (sparseMask 0x50a0ae02ade2ae0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5769 r) rfl
  let h1 := pos h (eq5768 r) rfl
  let h2 := pos h (eq1393 r) rfl
  let h3 := pos h (eq646 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19892 (r : Model) : Yes (asgn r) (seeds 19892) :=
  moveClause r 19892 (sparseMask 0x11b2ae1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5770 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed19893 (r : Model) : Yes (asgn r) (seeds 19893) :=
  moveClause r 19893 (sparseMask 0xaf2ae1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5770 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.2 h1

theorem seed19894 (r : Model) : Yes (asgn r) (seeds 19894) :=
  moveClause r 19894 (sparseMask 0xb0011c2ae2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5770 r) rfl
  let h1 := pos h (eq143 r) rfl
  let h2 := pos h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19895 (r : Model) : Yes (asgn r) (seeds 19895) :=
  moveClause r 19895 (sparseMask 0x2ae12ae3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5771 r) rfl
  let h1 := neg h (eq5770 r) rfl
  h0.1 h1

theorem seed19896 (r : Model) : Yes (asgn r) (seeds 19896) :=
  moveClause r 19896 (sparseMask 0xaf92ae3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5771 r) rfl
  let h1 := neg h (eq1406 r) rfl
  h0.2.1 h1

theorem seed19897 (r : Model) : Yes (asgn r) (seeds 19897) :=
  moveClause r 19897 (sparseMask 0x6e72ae3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5771 r) rfl
  let h1 := neg h (eq885 r) rfl
  h0.2.2 h1

theorem seed19898 (r : Model) : Yes (asgn r) (seeds 19898) :=
  moveClause r 19898 (sparseMask 0x6e80afa2ae22ae4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5771 r) rfl
  let h1 := pos h (eq5770 r) rfl
  let h2 := pos h (eq1406 r) rfl
  let h3 := pos h (eq885 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19899 (r : Model) : Yes (asgn r) (seeds 19899) :=
  moveClause r 19899 (sparseMask 0x11f2ae5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5772 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed19900 (r : Model) : Yes (asgn r) (seeds 19900) :=
  moveClause r 19900 (sparseMask 0xb32ae5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5772 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.2 h1

theorem seed19901 (r : Model) : Yes (asgn r) (seeds 19901) :=
  moveClause r 19901 (sparseMask 0xb401202ae6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5772 r) rfl
  let h1 := pos h (eq145 r) rfl
  let h2 := pos h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19902 (r : Model) : Yes (asgn r) (seeds 19902) :=
  moveClause r 19902 (sparseMask 0x2ae52ae7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5773 r) rfl
  let h1 := neg h (eq5772 r) rfl
  h0.1 h1

theorem seed19903 (r : Model) : Yes (asgn r) (seeds 19903) :=
  moveClause r 19903 (sparseMask 0xb032ae7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5773 r) rfl
  let h1 := neg h (eq1411 r) rfl
  h0.2.1 h1

theorem seed19904 (r : Model) : Yes (asgn r) (seeds 19904) :=
  moveClause r 19904 (sparseMask 0x7b12ae7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5773 r) rfl
  let h1 := neg h (eq986 r) rfl
  h0.2.2 h1

theorem seed19905 (r : Model) : Yes (asgn r) (seeds 19905) :=
  moveClause r 19905 (sparseMask 0x7b20b042ae62ae8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5773 r) rfl
  let h1 := pos h (eq5772 r) rfl
  let h2 := pos h (eq1411 r) rfl
  let h3 := pos h (eq986 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19906 (r : Model) : Yes (asgn r) (seeds 19906) :=
  moveClause r 19906 (sparseMask 0x1232ae9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5774 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed19907 (r : Model) : Yes (asgn r) (seeds 19907) :=
  moveClause r 19907 (sparseMask 0xb72ae9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5774 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.2 h1

theorem seed19908 (r : Model) : Yes (asgn r) (seeds 19908) :=
  moveClause r 19908 (sparseMask 0xb801242aea) (by decide +kernel) fun h =>
  let h0 := pos h (eq5774 r) rfl
  let h1 := pos h (eq147 r) rfl
  let h2 := pos h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19909 (r : Model) : Yes (asgn r) (seeds 19909) :=
  moveClause r 19909 (sparseMask 0x2ae92aeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5775 r) rfl
  let h1 := neg h (eq5774 r) rfl
  h0.1 h1

theorem seed19910 (r : Model) : Yes (asgn r) (seeds 19910) :=
  moveClause r 19910 (sparseMask 0xb0b2aeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5775 r) rfl
  let h1 := neg h (eq1415 r) rfl
  h0.2.1 h1

theorem seed19911 (r : Model) : Yes (asgn r) (seeds 19911) :=
  moveClause r 19911 (sparseMask 0x8652aeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5775 r) rfl
  let h1 := neg h (eq1076 r) rfl
  h0.2.2 h1

theorem seed19912 (r : Model) : Yes (asgn r) (seeds 19912) :=
  moveClause r 19912 (sparseMask 0x8660b0c2aea2aec) (by decide +kernel) fun h =>
  let h0 := pos h (eq5775 r) rfl
  let h1 := pos h (eq5774 r) rfl
  let h2 := pos h (eq1415 r) rfl
  let h3 := pos h (eq1076 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19913 (r : Model) : Yes (asgn r) (seeds 19913) :=
  moveClause r 19913 (sparseMask 0x1272aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq5776 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed19914 (r : Model) : Yes (asgn r) (seeds 19914) :=
  moveClause r 19914 (sparseMask 0xbb2aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq5776 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.2 h1

theorem seed19915 (r : Model) : Yes (asgn r) (seeds 19915) :=
  moveClause r 19915 (sparseMask 0xbc01282aee) (by decide +kernel) fun h =>
  let h0 := pos h (eq5776 r) rfl
  let h1 := pos h (eq149 r) rfl
  let h2 := pos h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19916 (r : Model) : Yes (asgn r) (seeds 19916) :=
  moveClause r 19916 (sparseMask 0x2aed2aef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5777 r) rfl
  let h1 := neg h (eq5776 r) rfl
  h0.1 h1

theorem seed19917 (r : Model) : Yes (asgn r) (seeds 19917) :=
  moveClause r 19917 (sparseMask 0xb112aef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5777 r) rfl
  let h1 := neg h (eq1418 r) rfl
  h0.2.1 h1

theorem seed19918 (r : Model) : Yes (asgn r) (seeds 19918) :=
  moveClause r 19918 (sparseMask 0x8fd2aef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5777 r) rfl
  let h1 := neg h (eq1152 r) rfl
  h0.2.2 h1

theorem seed19919 (r : Model) : Yes (asgn r) (seeds 19919) :=
  moveClause r 19919 (sparseMask 0x8fe0b122aee2af0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5777 r) rfl
  let h1 := pos h (eq5776 r) rfl
  let h2 := pos h (eq1418 r) rfl
  let h3 := pos h (eq1152 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19920 (r : Model) : Yes (asgn r) (seeds 19920) :=
  moveClause r 19920 (sparseMask 0x12b2af1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5778 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed19921 (r : Model) : Yes (asgn r) (seeds 19921) :=
  moveClause r 19921 (sparseMask 0xbf2af1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5778 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.2 h1

theorem seed19922 (r : Model) : Yes (asgn r) (seeds 19922) :=
  moveClause r 19922 (sparseMask 0xc0012c2af2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5778 r) rfl
  let h1 := pos h (eq151 r) rfl
  let h2 := pos h (eq97 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19923 (r : Model) : Yes (asgn r) (seeds 19923) :=
  moveClause r 19923 (sparseMask 0x2af12af3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5779 r) rfl
  let h1 := neg h (eq5778 r) rfl
  h0.1 h1

theorem seed19924 (r : Model) : Yes (asgn r) (seeds 19924) :=
  moveClause r 19924 (sparseMask 0xb152af3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5779 r) rfl
  let h1 := neg h (eq1420 r) rfl
  h0.2.1 h1

theorem seed19925 (r : Model) : Yes (asgn r) (seeds 19925) :=
  moveClause r 19925 (sparseMask 0x9712af3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5779 r) rfl
  let h1 := neg h (eq1210 r) rfl
  h0.2.2 h1

theorem seed19926 (r : Model) : Yes (asgn r) (seeds 19926) :=
  moveClause r 19926 (sparseMask 0x9720b162af22af4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5779 r) rfl
  let h1 := pos h (eq5778 r) rfl
  let h2 := pos h (eq1420 r) rfl
  let h3 := pos h (eq1210 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19928 (r : Model) : Yes (asgn r) (seeds 19928) :=
  moveClause r 19928 (sparseMask 0xa72af5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5780 r) rfl
  let h1 := neg h (eq85 r) rfl
  h0.1 h1

theorem seed19929 (r : Model) : Yes (asgn r) (seeds 19929) :=
  moveClause r 19929 (sparseMask 0x3a00a82af6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5780 r) rfl
  let h1 := pos h (eq85 r) rfl
  let h2 := pos h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19930 (r : Model) : Yes (asgn r) (seeds 19930) :=
  moveClause r 19930 (sparseMask 0x2af52af7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5781 r) rfl
  let h1 := neg h (eq5780 r) rfl
  h0.1 h1

theorem seed19931 (r : Model) : Yes (asgn r) (seeds 19931) :=
  moveClause r 19931 (sparseMask 0x9e92af7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5781 r) rfl
  let h1 := neg h (eq1270 r) rfl
  h0.2.1 h1

theorem seed19932 (r : Model) : Yes (asgn r) (seeds 19932) :=
  moveClause r 19932 (sparseMask 0x3d2af7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5781 r) rfl
  let h1 := neg h (eq32 r) rfl
  h0.2.2 h1

theorem seed19933 (r : Model) : Yes (asgn r) (seeds 19933) :=
  moveClause r 19933 (sparseMask 0x3e09ea2af62af8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5781 r) rfl
  let h1 := pos h (eq5780 r) rfl
  let h2 := pos h (eq1270 r) rfl
  let h3 := pos h (eq32 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19934 (r : Model) : Yes (asgn r) (seeds 19934) :=
  moveClause r 19934 (sparseMask 0x2272af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5782 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.1 h1

theorem seed19935 (r : Model) : Yes (asgn r) (seeds 19935) :=
  moveClause r 19935 (sparseMask 0xf2af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5782 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.2 h1

theorem seed19936 (r : Model) : Yes (asgn r) (seeds 19936) :=
  moveClause r 19936 (sparseMask 0x1002282afa) (by decide +kernel) fun h =>
  let h0 := pos h (eq5782 r) rfl
  let h1 := pos h (eq277 r) rfl
  let h2 := pos h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19937 (r : Model) : Yes (asgn r) (seeds 19937) :=
  moveClause r 19937 (sparseMask 0x2af92afb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5783 r) rfl
  let h1 := neg h (eq5782 r) rfl
  h0.1 h1

theorem seed19938 (r : Model) : Yes (asgn r) (seeds 19938) :=
  moveClause r 19938 (sparseMask 0xac32afb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5783 r) rfl
  let h1 := neg h (eq1379 r) rfl
  h0.2.1 h1

theorem seed19939 (r : Model) : Yes (asgn r) (seeds 19939) :=
  moveClause r 19939 (sparseMask 0x1e52afb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5783 r) rfl
  let h1 := neg h (eq244 r) rfl
  h0.2.2 h1

theorem seed19940 (r : Model) : Yes (asgn r) (seeds 19940) :=
  moveClause r 19940 (sparseMask 0x1e60ac42afa2afc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5783 r) rfl
  let h1 := pos h (eq5782 r) rfl
  let h2 := pos h (eq1379 r) rfl
  let h3 := pos h (eq244 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19941 (r : Model) : Yes (asgn r) (seeds 19941) :=
  moveClause r 19941 (sparseMask 0x3352afd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5784 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.1 h1

theorem seed19942 (r : Model) : Yes (asgn r) (seeds 19942) :=
  moveClause r 19942 (sparseMask 0x7603362afe) (by decide +kernel) fun h =>
  let h0 := pos h (eq5784 r) rfl
  let h1 := pos h (eq412 r) rfl
  let h2 := pos h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19943 (r : Model) : Yes (asgn r) (seeds 19943) :=
  moveClause r 19943 (sparseMask 0x2afd2aff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5785 r) rfl
  let h1 := neg h (eq5784 r) rfl
  h0.1 h1

theorem seed19944 (r : Model) : Yes (asgn r) (seeds 19944) :=
  moveClause r 19944 (sparseMask 0xad12aff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5785 r) rfl
  let h1 := neg h (eq1386 r) rfl
  h0.2.1 h1

theorem seed19945 (r : Model) : Yes (asgn r) (seeds 19945) :=
  moveClause r 19945 (sparseMask 0x2f92aff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5785 r) rfl
  let h1 := neg h (eq382 r) rfl
  h0.2.2 h1

theorem seed19946 (r : Model) : Yes (asgn r) (seeds 19946) :=
  moveClause r 19946 (sparseMask 0x2fa0ad22afe2b00) (by decide +kernel) fun h =>
  let h0 := pos h (eq5785 r) rfl
  let h1 := pos h (eq5784 r) rfl
  let h2 := pos h (eq1386 r) rfl
  let h3 := pos h (eq382 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19947 (r : Model) : Yes (asgn r) (seeds 19947) :=
  moveClause r 19947 (sparseMask 0x45f2b01) (by decide +kernel) fun h =>
  let h0 := neg h (eq5786 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed19948 (r : Model) : Yes (asgn r) (seeds 19948) :=
  moveClause r 19948 (sparseMask 0xe92b01) (by decide +kernel) fun h =>
  let h0 := neg h (eq5786 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.2 h1

theorem seed19949 (r : Model) : Yes (asgn r) (seeds 19949) :=
  moveClause r 19949 (sparseMask 0xea04602b02) (by decide +kernel) fun h =>
  let h0 := pos h (eq5786 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19950 (r : Model) : Yes (asgn r) (seeds 19950) :=
  moveClause r 19950 (sparseMask 0x2b012b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq5787 r) rfl
  let h1 := neg h (eq5786 r) rfl
  h0.1 h1

theorem seed19951 (r : Model) : Yes (asgn r) (seeds 19951) :=
  moveClause r 19951 (sparseMask 0xadf2b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq5787 r) rfl
  let h1 := neg h (eq1393 r) rfl
  h0.2.1 h1

theorem seed19952 (r : Model) : Yes (asgn r) (seeds 19952) :=
  moveClause r 19952 (sparseMask 0x50f2b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq5787 r) rfl
  let h1 := neg h (eq649 r) rfl
  h0.2.2 h1

theorem seed19953 (r : Model) : Yes (asgn r) (seeds 19953) :=
  moveClause r 19953 (sparseMask 0x5100ae02b022b04) (by decide +kernel) fun h =>
  let h0 := pos h (eq5787 r) rfl
  let h1 := pos h (eq5786 r) rfl
  let h2 := pos h (eq1393 r) rfl
  let h3 := pos h (eq649 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19954 (r : Model) : Yes (asgn r) (seeds 19954) :=
  moveClause r 19954 (sparseMask 0x11b2b05) (by decide +kernel) fun h =>
  let h0 := neg h (eq5788 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed19955 (r : Model) : Yes (asgn r) (seeds 19955) :=
  moveClause r 19955 (sparseMask 0xab2b05) (by decide +kernel) fun h =>
  let h0 := neg h (eq5788 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.2 h1

theorem seed19956 (r : Model) : Yes (asgn r) (seeds 19956) :=
  moveClause r 19956 (sparseMask 0xac011c2b06) (by decide +kernel) fun h =>
  let h0 := pos h (eq5788 r) rfl
  let h1 := pos h (eq143 r) rfl
  let h2 := pos h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19957 (r : Model) : Yes (asgn r) (seeds 19957) :=
  moveClause r 19957 (sparseMask 0x2b052b07) (by decide +kernel) fun h =>
  let h0 := neg h (eq5789 r) rfl
  let h1 := neg h (eq5788 r) rfl
  h0.1 h1

theorem seed19958 (r : Model) : Yes (asgn r) (seeds 19958) :=
  moveClause r 19958 (sparseMask 0xaed2b07) (by decide +kernel) fun h =>
  let h0 := neg h (eq5789 r) rfl
  let h1 := neg h (eq1400 r) rfl
  h0.2.1 h1

theorem seed19959 (r : Model) : Yes (asgn r) (seeds 19959) :=
  moveClause r 19959 (sparseMask 0x6092b07) (by decide +kernel) fun h =>
  let h0 := neg h (eq5789 r) rfl
  let h1 := neg h (eq774 r) rfl
  h0.2.2 h1

theorem seed19960 (r : Model) : Yes (asgn r) (seeds 19960) :=
  moveClause r 19960 (sparseMask 0x60a0aee2b062b08) (by decide +kernel) fun h =>
  let h0 := pos h (eq5789 r) rfl
  let h1 := pos h (eq5788 r) rfl
  let h2 := pos h (eq1400 r) rfl
  let h3 := pos h (eq774 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19961 (r : Model) : Yes (asgn r) (seeds 19961) :=
  moveClause r 19961 (sparseMask 0x14b2b09) (by decide +kernel) fun h =>
  let h0 := neg h (eq5790 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed19962 (r : Model) : Yes (asgn r) (seeds 19962) :=
  moveClause r 19962 (sparseMask 0xb32b09) (by decide +kernel) fun h =>
  let h0 := neg h (eq5790 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.2 h1

theorem seed19963 (r : Model) : Yes (asgn r) (seeds 19963) :=
  moveClause r 19963 (sparseMask 0xb4014c2b0a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5790 r) rfl
  let h1 := pos h (eq167 r) rfl
  let h2 := pos h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19964 (r : Model) : Yes (asgn r) (seeds 19964) :=
  moveClause r 19964 (sparseMask 0x2b092b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5791 r) rfl
  let h1 := neg h (eq5790 r) rfl
  h0.1 h1

theorem seed19965 (r : Model) : Yes (asgn r) (seeds 19965) :=
  moveClause r 19965 (sparseMask 0xb032b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5791 r) rfl
  let h1 := neg h (eq1411 r) rfl
  h0.2.1 h1

theorem seed19966 (r : Model) : Yes (asgn r) (seeds 19966) :=
  moveClause r 19966 (sparseMask 0x7b52b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5791 r) rfl
  let h1 := neg h (eq988 r) rfl
  h0.2.2 h1

theorem seed19967 (r : Model) : Yes (asgn r) (seeds 19967) :=
  moveClause r 19967 (sparseMask 0x7b60b042b0a2b0c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5791 r) rfl
  let h1 := pos h (eq5790 r) rfl
  let h2 := pos h (eq1411 r) rfl
  let h3 := pos h (eq988 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19968 (r : Model) : Yes (asgn r) (seeds 19968) :=
  moveClause r 19968 (sparseMask 0x14f2b0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5792 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed19969 (r : Model) : Yes (asgn r) (seeds 19969) :=
  moveClause r 19969 (sparseMask 0xb72b0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5792 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.2 h1

theorem seed19970 (r : Model) : Yes (asgn r) (seeds 19970) :=
  moveClause r 19970 (sparseMask 0xb801502b0e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5792 r) rfl
  let h1 := pos h (eq169 r) rfl
  let h2 := pos h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19971 (r : Model) : Yes (asgn r) (seeds 19971) :=
  moveClause r 19971 (sparseMask 0x2b0d2b0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5793 r) rfl
  let h1 := neg h (eq5792 r) rfl
  h0.1 h1

theorem seed19972 (r : Model) : Yes (asgn r) (seeds 19972) :=
  moveClause r 19972 (sparseMask 0xb0b2b0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5793 r) rfl
  let h1 := neg h (eq1415 r) rfl
  h0.2.1 h1

theorem seed19973 (r : Model) : Yes (asgn r) (seeds 19973) :=
  moveClause r 19973 (sparseMask 0x8692b0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5793 r) rfl
  let h1 := neg h (eq1078 r) rfl
  h0.2.2 h1

theorem seed19974 (r : Model) : Yes (asgn r) (seeds 19974) :=
  moveClause r 19974 (sparseMask 0x86a0b0c2b0e2b10) (by decide +kernel) fun h =>
  let h0 := pos h (eq5793 r) rfl
  let h1 := pos h (eq5792 r) rfl
  let h2 := pos h (eq1415 r) rfl
  let h3 := pos h (eq1078 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19975 (r : Model) : Yes (asgn r) (seeds 19975) :=
  moveClause r 19975 (sparseMask 0x1532b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq5794 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed19976 (r : Model) : Yes (asgn r) (seeds 19976) :=
  moveClause r 19976 (sparseMask 0xbb2b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq5794 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.2 h1

theorem seed19977 (r : Model) : Yes (asgn r) (seeds 19977) :=
  moveClause r 19977 (sparseMask 0xbc01542b12) (by decide +kernel) fun h =>
  let h0 := pos h (eq5794 r) rfl
  let h1 := pos h (eq171 r) rfl
  let h2 := pos h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19978 (r : Model) : Yes (asgn r) (seeds 19978) :=
  moveClause r 19978 (sparseMask 0x2b112b13) (by decide +kernel) fun h =>
  let h0 := neg h (eq5795 r) rfl
  let h1 := neg h (eq5794 r) rfl
  h0.1 h1

theorem seed19979 (r : Model) : Yes (asgn r) (seeds 19979) :=
  moveClause r 19979 (sparseMask 0xb112b13) (by decide +kernel) fun h =>
  let h0 := neg h (eq5795 r) rfl
  let h1 := neg h (eq1418 r) rfl
  h0.2.1 h1

end ElevenFiveSAT
