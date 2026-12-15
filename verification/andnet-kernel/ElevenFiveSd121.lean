import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed21780 (r : Model) : Yes (asgn r) (seeds 21780) :=
  moveClause r 21780 (sparseMask 0xe00132fa8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6391 r) rfl
  let h1 := pos h (eq8 r) rfl
  let h2 := neg h (eq11 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21782 (r : Model) : Yes (asgn r) (seeds 21782) :=
  moveClause r 21782 (sparseMask 0x372fa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6392 r) rfl
  let h1 := neg h (eq29 r) rfl
  h0.1 h1

theorem seed21783 (r : Model) : Yes (asgn r) (seeds 21783) :=
  moveClause r 21783 (sparseMask 0x422fa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6392 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2

theorem seed21784 (r : Model) : Yes (asgn r) (seeds 21784) :=
  moveClause r 21784 (sparseMask 0x3800412faa) (by decide +kernel) fun h =>
  let h0 := pos h (eq6392 r) rfl
  let h1 := pos h (eq29 r) rfl
  let h2 := neg h (eq34 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21785 (r : Model) : Yes (asgn r) (seeds 21785) :=
  moveClause r 21785 (sparseMask 0x2fa92fab) (by decide +kernel) fun h =>
  let h0 := neg h (eq6393 r) rfl
  let h1 := neg h (eq6392 r) rfl
  h0.1 h1

theorem seed21786 (r : Model) : Yes (asgn r) (seeds 21786) :=
  moveClause r 21786 (sparseMask 0x2fa72fab) (by decide +kernel) fun h =>
  let h0 := neg h (eq6393 r) rfl
  let h1 := neg h (eq6391 r) rfl
  h0.2 h1

theorem seed21787 (r : Model) : Yes (asgn r) (seeds 21787) :=
  moveClause r 21787 (sparseMask 0x2fa82faa2fac) (by decide +kernel) fun h =>
  let h0 := pos h (eq6393 r) rfl
  let h1 := pos h (eq6392 r) rfl
  let h2 := pos h (eq6391 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21789 (r : Model) : Yes (asgn r) (seeds 21789) :=
  moveClause r 21789 (sparseMask 0x8f2fad) (by decide +kernel) fun h =>
  let h0 := neg h (eq6394 r) rfl
  let h1 := neg h (eq73 r) rfl
  h0.1 h1

theorem seed21790 (r : Model) : Yes (asgn r) (seeds 21790) :=
  moveClause r 21790 (sparseMask 0x942fad) (by decide +kernel) fun h =>
  let h0 := neg h (eq6394 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2

theorem seed21791 (r : Model) : Yes (asgn r) (seeds 21791) :=
  moveClause r 21791 (sparseMask 0x9000932fae) (by decide +kernel) fun h =>
  let h0 := pos h (eq6394 r) rfl
  let h1 := pos h (eq73 r) rfl
  let h2 := neg h (eq75 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21792 (r : Model) : Yes (asgn r) (seeds 21792) :=
  moveClause r 21792 (sparseMask 0x2fad2faf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6395 r) rfl
  let h1 := neg h (eq6394 r) rfl
  h0.1 h1

theorem seed21793 (r : Model) : Yes (asgn r) (seeds 21793) :=
  moveClause r 21793 (sparseMask 0x2fac2faf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6395 r) rfl
  let h1 := pos h (eq6393 r) rfl
  h1 h0.2

theorem seed21794 (r : Model) : Yes (asgn r) (seeds 21794) :=
  moveClause r 21794 (sparseMask 0x2fab2fae2fb0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6395 r) rfl
  let h1 := pos h (eq6394 r) rfl
  let h2 := neg h (eq6393 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21796 (r : Model) : Yes (asgn r) (seeds 21796) :=
  moveClause r 21796 (sparseMask 0xc92fb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6396 r) rfl
  let h1 := neg h (eq102 r) rfl
  h0.1 h1

theorem seed21797 (r : Model) : Yes (asgn r) (seeds 21797) :=
  moveClause r 21797 (sparseMask 0xce2fb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6396 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2

theorem seed21798 (r : Model) : Yes (asgn r) (seeds 21798) :=
  moveClause r 21798 (sparseMask 0xca00cd2fb2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6396 r) rfl
  let h1 := pos h (eq102 r) rfl
  let h2 := neg h (eq104 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21799 (r : Model) : Yes (asgn r) (seeds 21799) :=
  moveClause r 21799 (sparseMask 0x2fb12fb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6397 r) rfl
  let h1 := neg h (eq6396 r) rfl
  h0.1 h1

theorem seed21800 (r : Model) : Yes (asgn r) (seeds 21800) :=
  moveClause r 21800 (sparseMask 0x2fb02fb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6397 r) rfl
  let h1 := pos h (eq6395 r) rfl
  h1 h0.2

theorem seed21801 (r : Model) : Yes (asgn r) (seeds 21801) :=
  moveClause r 21801 (sparseMask 0x2faf2fb22fb4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6397 r) rfl
  let h1 := pos h (eq6396 r) rfl
  let h2 := neg h (eq6395 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21803 (r : Model) : Yes (asgn r) (seeds 21803) :=
  moveClause r 21803 (sparseMask 0x1032fb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6398 r) rfl
  let h1 := neg h (eq131 r) rfl
  h0.1 h1

theorem seed21804 (r : Model) : Yes (asgn r) (seeds 21804) :=
  moveClause r 21804 (sparseMask 0x1082fb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6398 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2

theorem seed21805 (r : Model) : Yes (asgn r) (seeds 21805) :=
  moveClause r 21805 (sparseMask 0x10401072fb6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6398 r) rfl
  let h1 := pos h (eq131 r) rfl
  let h2 := neg h (eq133 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21806 (r : Model) : Yes (asgn r) (seeds 21806) :=
  moveClause r 21806 (sparseMask 0x2fb52fb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6399 r) rfl
  let h1 := neg h (eq6398 r) rfl
  h0.1 h1

theorem seed21807 (r : Model) : Yes (asgn r) (seeds 21807) :=
  moveClause r 21807 (sparseMask 0x2fb42fb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6399 r) rfl
  let h1 := pos h (eq6397 r) rfl
  h1 h0.2

theorem seed21808 (r : Model) : Yes (asgn r) (seeds 21808) :=
  moveClause r 21808 (sparseMask 0x2fb32fb62fb8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6399 r) rfl
  let h1 := pos h (eq6398 r) rfl
  let h2 := neg h (eq6397 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21810 (r : Model) : Yes (asgn r) (seeds 21810) :=
  moveClause r 21810 (sparseMask 0x432fb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6400 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed21811 (r : Model) : Yes (asgn r) (seeds 21811) :=
  moveClause r 21811 (sparseMask 0x3a2fb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6400 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2

theorem seed21812 (r : Model) : Yes (asgn r) (seeds 21812) :=
  moveClause r 21812 (sparseMask 0x3900442fba) (by decide +kernel) fun h =>
  let h0 := pos h (eq6400 r) rfl
  let h1 := pos h (eq35 r) rfl
  let h2 := neg h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21813 (r : Model) : Yes (asgn r) (seeds 21813) :=
  moveClause r 21813 (sparseMask 0x2fb92fbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6401 r) rfl
  let h1 := neg h (eq6400 r) rfl
  h0.1 h1

theorem seed21814 (r : Model) : Yes (asgn r) (seeds 21814) :=
  moveClause r 21814 (sparseMask 0x2fb82fbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6401 r) rfl
  let h1 := pos h (eq6399 r) rfl
  h1 h0.2

theorem seed21815 (r : Model) : Yes (asgn r) (seeds 21815) :=
  moveClause r 21815 (sparseMask 0x2fb72fba2fbc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6401 r) rfl
  let h1 := pos h (eq6400 r) rfl
  let h2 := neg h (eq6399 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21817 (r : Model) : Yes (asgn r) (seeds 21817) :=
  moveClause r 21817 (sparseMask 0x152fbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6402 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed21818 (r : Model) : Yes (asgn r) (seeds 21818) :=
  moveClause r 21818 (sparseMask 0x102fbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6402 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2

theorem seed21819 (r : Model) : Yes (asgn r) (seeds 21819) :=
  moveClause r 21819 (sparseMask 0xf00162fbe) (by decide +kernel) fun h =>
  let h0 := pos h (eq6402 r) rfl
  let h1 := pos h (eq12 r) rfl
  let h2 := neg h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21820 (r : Model) : Yes (asgn r) (seeds 21820) :=
  moveClause r 21820 (sparseMask 0x2fbd2fbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6403 r) rfl
  let h1 := neg h (eq6402 r) rfl
  h0.1 h1

theorem seed21821 (r : Model) : Yes (asgn r) (seeds 21821) :=
  moveClause r 21821 (sparseMask 0x2fbc2fbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6403 r) rfl
  let h1 := pos h (eq6401 r) rfl
  h1 h0.2

theorem seed21822 (r : Model) : Yes (asgn r) (seeds 21822) :=
  moveClause r 21822 (sparseMask 0x2fbb2fbe2fc0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6403 r) rfl
  let h1 := pos h (eq6402 r) rfl
  let h2 := neg h (eq6401 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21824 (r : Model) : Yes (asgn r) (seeds 21824) :=
  moveClause r 21824 (sparseMask 0x792fc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6404 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed21825 (r : Model) : Yes (asgn r) (seeds 21825) :=
  moveClause r 21825 (sparseMask 0x762fc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6404 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2

theorem seed21826 (r : Model) : Yes (asgn r) (seeds 21826) :=
  moveClause r 21826 (sparseMask 0x75007a2fc2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6404 r) rfl
  let h1 := pos h (eq62 r) rfl
  let h2 := neg h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21827 (r : Model) : Yes (asgn r) (seeds 21827) :=
  moveClause r 21827 (sparseMask 0x2fc12fc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6405 r) rfl
  let h1 := neg h (eq6404 r) rfl
  h0.1 h1

theorem seed21828 (r : Model) : Yes (asgn r) (seeds 21828) :=
  moveClause r 21828 (sparseMask 0x2fc02fc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6405 r) rfl
  let h1 := pos h (eq6403 r) rfl
  h1 h0.2

theorem seed21829 (r : Model) : Yes (asgn r) (seeds 21829) :=
  moveClause r 21829 (sparseMask 0x2fbf2fc22fc4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6405 r) rfl
  let h1 := pos h (eq6404 r) rfl
  let h2 := neg h (eq6403 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21831 (r : Model) : Yes (asgn r) (seeds 21831) :=
  moveClause r 21831 (sparseMask 0xb32fc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6406 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed21832 (r : Model) : Yes (asgn r) (seeds 21832) :=
  moveClause r 21832 (sparseMask 0xb02fc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6406 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2

theorem seed21833 (r : Model) : Yes (asgn r) (seeds 21833) :=
  moveClause r 21833 (sparseMask 0xaf00b42fc6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6406 r) rfl
  let h1 := pos h (eq91 r) rfl
  let h2 := neg h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21834 (r : Model) : Yes (asgn r) (seeds 21834) :=
  moveClause r 21834 (sparseMask 0x2fc52fc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6407 r) rfl
  let h1 := neg h (eq6406 r) rfl
  h0.1 h1

theorem seed21835 (r : Model) : Yes (asgn r) (seeds 21835) :=
  moveClause r 21835 (sparseMask 0x2fc42fc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6407 r) rfl
  let h1 := pos h (eq6405 r) rfl
  h1 h0.2

theorem seed21836 (r : Model) : Yes (asgn r) (seeds 21836) :=
  moveClause r 21836 (sparseMask 0x2fc32fc62fc8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6407 r) rfl
  let h1 := pos h (eq6406 r) rfl
  let h2 := neg h (eq6405 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21838 (r : Model) : Yes (asgn r) (seeds 21838) :=
  moveClause r 21838 (sparseMask 0xed2fc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6408 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed21839 (r : Model) : Yes (asgn r) (seeds 21839) :=
  moveClause r 21839 (sparseMask 0xea2fc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6408 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2

theorem seed21840 (r : Model) : Yes (asgn r) (seeds 21840) :=
  moveClause r 21840 (sparseMask 0xe900ee2fca) (by decide +kernel) fun h =>
  let h0 := pos h (eq6408 r) rfl
  let h1 := pos h (eq120 r) rfl
  let h2 := neg h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21841 (r : Model) : Yes (asgn r) (seeds 21841) :=
  moveClause r 21841 (sparseMask 0x2fc92fcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6409 r) rfl
  let h1 := neg h (eq6408 r) rfl
  h0.1 h1

theorem seed21842 (r : Model) : Yes (asgn r) (seeds 21842) :=
  moveClause r 21842 (sparseMask 0x2fc82fcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6409 r) rfl
  let h1 := pos h (eq6407 r) rfl
  h1 h0.2

theorem seed21843 (r : Model) : Yes (asgn r) (seeds 21843) :=
  moveClause r 21843 (sparseMask 0x2fc72fca2fcc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6409 r) rfl
  let h1 := pos h (eq6408 r) rfl
  let h2 := neg h (eq6407 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21845 (r : Model) : Yes (asgn r) (seeds 21845) :=
  moveClause r 21845 (sparseMask 0x11f2fcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6410 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed21846 (r : Model) : Yes (asgn r) (seeds 21846) :=
  moveClause r 21846 (sparseMask 0x11c2fcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6410 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2

theorem seed21847 (r : Model) : Yes (asgn r) (seeds 21847) :=
  moveClause r 21847 (sparseMask 0x2fcc2fcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6411 r) rfl
  let h1 := pos h (eq6409 r) rfl
  h1 h0.2

theorem seed21848 (r : Model) : Yes (asgn r) (seeds 21848) :=
  moveClause r 21848 (sparseMask 0x2fcb2fce2fd0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6411 r) rfl
  let h1 := pos h (eq6410 r) rfl
  let h2 := neg h (eq6409 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21850 (r : Model) : Yes (asgn r) (seeds 21850) :=
  moveClause r 21850 (sparseMask 0x1752fd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6412 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed21851 (r : Model) : Yes (asgn r) (seeds 21851) :=
  moveClause r 21851 (sparseMask 0x1502fd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6412 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed21852 (r : Model) : Yes (asgn r) (seeds 21852) :=
  moveClause r 21852 (sparseMask 0x2fcf2fd22fd4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6413 r) rfl
  let h1 := pos h (eq6412 r) rfl
  let h2 := neg h (eq6411 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21854 (r : Model) : Yes (asgn r) (seeds 21854) :=
  moveClause r 21854 (sparseMask 0x1792fd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6414 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed21855 (r : Model) : Yes (asgn r) (seeds 21855) :=
  moveClause r 21855 (sparseMask 0x1542fd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6414 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed21856 (r : Model) : Yes (asgn r) (seeds 21856) :=
  moveClause r 21856 (sparseMask 0x2fd32fd62fd8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6415 r) rfl
  let h1 := pos h (eq6414 r) rfl
  let h2 := neg h (eq6413 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21859 (r : Model) : Yes (asgn r) (seeds 21859) :=
  moveClause r 21859 (sparseMask 0x132fd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6418 r) rfl
  let h1 := neg h (eq11 r) rfl
  h0.1 h1

theorem seed21860 (r : Model) : Yes (asgn r) (seeds 21860) :=
  moveClause r 21860 (sparseMask 0x1a2fd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6418 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2

theorem seed21861 (r : Model) : Yes (asgn r) (seeds 21861) :=
  moveClause r 21861 (sparseMask 0x1400192fda) (by decide +kernel) fun h =>
  let h0 := pos h (eq6418 r) rfl
  let h1 := pos h (eq11 r) rfl
  let h2 := neg h (eq14 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21863 (r : Model) : Yes (asgn r) (seeds 21863) :=
  moveClause r 21863 (sparseMask 0x412fdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6419 r) rfl
  let h1 := neg h (eq34 r) rfl
  h0.1 h1

theorem seed21864 (r : Model) : Yes (asgn r) (seeds 21864) :=
  moveClause r 21864 (sparseMask 0x4c2fdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6419 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2

theorem seed21865 (r : Model) : Yes (asgn r) (seeds 21865) :=
  moveClause r 21865 (sparseMask 0x42004b2fdc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6419 r) rfl
  let h1 := pos h (eq34 r) rfl
  let h2 := neg h (eq39 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21866 (r : Model) : Yes (asgn r) (seeds 21866) :=
  moveClause r 21866 (sparseMask 0x2fdb2fdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6420 r) rfl
  let h1 := neg h (eq6419 r) rfl
  h0.1 h1

theorem seed21867 (r : Model) : Yes (asgn r) (seeds 21867) :=
  moveClause r 21867 (sparseMask 0x2fd92fdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6420 r) rfl
  let h1 := neg h (eq6418 r) rfl
  h0.2 h1

theorem seed21868 (r : Model) : Yes (asgn r) (seeds 21868) :=
  moveClause r 21868 (sparseMask 0x2fda2fdc2fde) (by decide +kernel) fun h =>
  let h0 := pos h (eq6420 r) rfl
  let h1 := pos h (eq6419 r) rfl
  let h2 := pos h (eq6418 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21870 (r : Model) : Yes (asgn r) (seeds 21870) :=
  moveClause r 21870 (sparseMask 0x932fdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6421 r) rfl
  let h1 := neg h (eq75 r) rfl
  h0.1 h1

theorem seed21871 (r : Model) : Yes (asgn r) (seeds 21871) :=
  moveClause r 21871 (sparseMask 0x982fdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6421 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2

theorem seed21872 (r : Model) : Yes (asgn r) (seeds 21872) :=
  moveClause r 21872 (sparseMask 0x9400972fe0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6421 r) rfl
  let h1 := pos h (eq75 r) rfl
  let h2 := neg h (eq77 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21873 (r : Model) : Yes (asgn r) (seeds 21873) :=
  moveClause r 21873 (sparseMask 0x2fdf2fe1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6422 r) rfl
  let h1 := neg h (eq6421 r) rfl
  h0.1 h1

theorem seed21874 (r : Model) : Yes (asgn r) (seeds 21874) :=
  moveClause r 21874 (sparseMask 0x2fde2fe1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6422 r) rfl
  let h1 := pos h (eq6420 r) rfl
  h1 h0.2

theorem seed21875 (r : Model) : Yes (asgn r) (seeds 21875) :=
  moveClause r 21875 (sparseMask 0x2fdd2fe02fe2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6422 r) rfl
  let h1 := pos h (eq6421 r) rfl
  let h2 := neg h (eq6420 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21877 (r : Model) : Yes (asgn r) (seeds 21877) :=
  moveClause r 21877 (sparseMask 0xcd2fe3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6423 r) rfl
  let h1 := neg h (eq104 r) rfl
  h0.1 h1

theorem seed21878 (r : Model) : Yes (asgn r) (seeds 21878) :=
  moveClause r 21878 (sparseMask 0xd22fe3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6423 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2

theorem seed21879 (r : Model) : Yes (asgn r) (seeds 21879) :=
  moveClause r 21879 (sparseMask 0xce00d12fe4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6423 r) rfl
  let h1 := pos h (eq104 r) rfl
  let h2 := neg h (eq106 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21880 (r : Model) : Yes (asgn r) (seeds 21880) :=
  moveClause r 21880 (sparseMask 0x2fe32fe5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6424 r) rfl
  let h1 := neg h (eq6423 r) rfl
  h0.1 h1

theorem seed21881 (r : Model) : Yes (asgn r) (seeds 21881) :=
  moveClause r 21881 (sparseMask 0x2fe22fe5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6424 r) rfl
  let h1 := pos h (eq6422 r) rfl
  h1 h0.2

theorem seed21882 (r : Model) : Yes (asgn r) (seeds 21882) :=
  moveClause r 21882 (sparseMask 0x2fe12fe42fe6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6424 r) rfl
  let h1 := pos h (eq6423 r) rfl
  let h2 := neg h (eq6422 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21884 (r : Model) : Yes (asgn r) (seeds 21884) :=
  moveClause r 21884 (sparseMask 0x1072fe7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6425 r) rfl
  let h1 := neg h (eq133 r) rfl
  h0.1 h1

theorem seed21885 (r : Model) : Yes (asgn r) (seeds 21885) :=
  moveClause r 21885 (sparseMask 0x10c2fe7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6425 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2

theorem seed21886 (r : Model) : Yes (asgn r) (seeds 21886) :=
  moveClause r 21886 (sparseMask 0x108010b2fe8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6425 r) rfl
  let h1 := pos h (eq133 r) rfl
  let h2 := neg h (eq135 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21887 (r : Model) : Yes (asgn r) (seeds 21887) :=
  moveClause r 21887 (sparseMask 0x2fe72fe9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6426 r) rfl
  let h1 := neg h (eq6425 r) rfl
  h0.1 h1

theorem seed21888 (r : Model) : Yes (asgn r) (seeds 21888) :=
  moveClause r 21888 (sparseMask 0x2fe62fe9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6426 r) rfl
  let h1 := pos h (eq6424 r) rfl
  h1 h0.2

theorem seed21889 (r : Model) : Yes (asgn r) (seeds 21889) :=
  moveClause r 21889 (sparseMask 0x2fe52fe82fea) (by decide +kernel) fun h =>
  let h0 := pos h (eq6426 r) rfl
  let h1 := pos h (eq6425 r) rfl
  let h2 := neg h (eq6424 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21891 (r : Model) : Yes (asgn r) (seeds 21891) :=
  moveClause r 21891 (sparseMask 0x4d2feb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6427 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed21892 (r : Model) : Yes (asgn r) (seeds 21892) :=
  moveClause r 21892 (sparseMask 0x442feb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6427 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2

theorem seed21893 (r : Model) : Yes (asgn r) (seeds 21893) :=
  moveClause r 21893 (sparseMask 0x43004e2fec) (by decide +kernel) fun h =>
  let h0 := pos h (eq6427 r) rfl
  let h1 := pos h (eq40 r) rfl
  let h2 := neg h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21894 (r : Model) : Yes (asgn r) (seeds 21894) :=
  moveClause r 21894 (sparseMask 0x2feb2fed) (by decide +kernel) fun h =>
  let h0 := neg h (eq6428 r) rfl
  let h1 := neg h (eq6427 r) rfl
  h0.1 h1

theorem seed21895 (r : Model) : Yes (asgn r) (seeds 21895) :=
  moveClause r 21895 (sparseMask 0x2fea2fed) (by decide +kernel) fun h =>
  let h0 := neg h (eq6428 r) rfl
  let h1 := pos h (eq6426 r) rfl
  h1 h0.2

theorem seed21896 (r : Model) : Yes (asgn r) (seeds 21896) :=
  moveClause r 21896 (sparseMask 0x2fe92fec2fee) (by decide +kernel) fun h =>
  let h0 := pos h (eq6428 r) rfl
  let h1 := pos h (eq6427 r) rfl
  let h2 := neg h (eq6426 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21898 (r : Model) : Yes (asgn r) (seeds 21898) :=
  moveClause r 21898 (sparseMask 0x1b2fef) (by decide +kernel) fun h =>
  let h0 := neg h (eq6429 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed21899 (r : Model) : Yes (asgn r) (seeds 21899) :=
  moveClause r 21899 (sparseMask 0x162fef) (by decide +kernel) fun h =>
  let h0 := neg h (eq6429 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2

theorem seed21900 (r : Model) : Yes (asgn r) (seeds 21900) :=
  moveClause r 21900 (sparseMask 0x15001c2ff0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6429 r) rfl
  let h1 := pos h (eq15 r) rfl
  let h2 := neg h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21901 (r : Model) : Yes (asgn r) (seeds 21901) :=
  moveClause r 21901 (sparseMask 0x2fee2ff1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6430 r) rfl
  let h1 := pos h (eq6428 r) rfl
  h1 h0.2

theorem seed21902 (r : Model) : Yes (asgn r) (seeds 21902) :=
  moveClause r 21902 (sparseMask 0x2fed2ff02ff2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6430 r) rfl
  let h1 := pos h (eq6429 r) rfl
  let h2 := neg h (eq6428 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21904 (r : Model) : Yes (asgn r) (seeds 21904) :=
  moveClause r 21904 (sparseMask 0x7d2ff3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6431 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed21905 (r : Model) : Yes (asgn r) (seeds 21905) :=
  moveClause r 21905 (sparseMask 0x7a2ff3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6431 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2

theorem seed21906 (r : Model) : Yes (asgn r) (seeds 21906) :=
  moveClause r 21906 (sparseMask 0x79007e2ff4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6431 r) rfl
  let h1 := pos h (eq64 r) rfl
  let h2 := neg h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21907 (r : Model) : Yes (asgn r) (seeds 21907) :=
  moveClause r 21907 (sparseMask 0x2ff32ff5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6432 r) rfl
  let h1 := neg h (eq6431 r) rfl
  h0.1 h1

theorem seed21908 (r : Model) : Yes (asgn r) (seeds 21908) :=
  moveClause r 21908 (sparseMask 0x2ff22ff5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6432 r) rfl
  let h1 := pos h (eq6430 r) rfl
  h1 h0.2

theorem seed21909 (r : Model) : Yes (asgn r) (seeds 21909) :=
  moveClause r 21909 (sparseMask 0x2ff12ff42ff6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6432 r) rfl
  let h1 := pos h (eq6431 r) rfl
  let h2 := neg h (eq6430 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21911 (r : Model) : Yes (asgn r) (seeds 21911) :=
  moveClause r 21911 (sparseMask 0xb72ff7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6433 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed21912 (r : Model) : Yes (asgn r) (seeds 21912) :=
  moveClause r 21912 (sparseMask 0xb42ff7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6433 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2

theorem seed21913 (r : Model) : Yes (asgn r) (seeds 21913) :=
  moveClause r 21913 (sparseMask 0xb300b82ff8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6433 r) rfl
  let h1 := pos h (eq93 r) rfl
  let h2 := neg h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21914 (r : Model) : Yes (asgn r) (seeds 21914) :=
  moveClause r 21914 (sparseMask 0x2ff72ff9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6434 r) rfl
  let h1 := neg h (eq6433 r) rfl
  h0.1 h1

theorem seed21915 (r : Model) : Yes (asgn r) (seeds 21915) :=
  moveClause r 21915 (sparseMask 0x2ff62ff9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6434 r) rfl
  let h1 := pos h (eq6432 r) rfl
  h1 h0.2

theorem seed21916 (r : Model) : Yes (asgn r) (seeds 21916) :=
  moveClause r 21916 (sparseMask 0x2ff52ff82ffa) (by decide +kernel) fun h =>
  let h0 := pos h (eq6434 r) rfl
  let h1 := pos h (eq6433 r) rfl
  let h2 := neg h (eq6432 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21918 (r : Model) : Yes (asgn r) (seeds 21918) :=
  moveClause r 21918 (sparseMask 0xf12ffb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6435 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed21919 (r : Model) : Yes (asgn r) (seeds 21919) :=
  moveClause r 21919 (sparseMask 0xee2ffb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6435 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2

theorem seed21920 (r : Model) : Yes (asgn r) (seeds 21920) :=
  moveClause r 21920 (sparseMask 0xed00f22ffc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6435 r) rfl
  let h1 := pos h (eq122 r) rfl
  let h2 := neg h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21921 (r : Model) : Yes (asgn r) (seeds 21921) :=
  moveClause r 21921 (sparseMask 0x2ffb2ffd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6436 r) rfl
  let h1 := neg h (eq6435 r) rfl
  h0.1 h1

theorem seed21922 (r : Model) : Yes (asgn r) (seeds 21922) :=
  moveClause r 21922 (sparseMask 0x2ffa2ffd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6436 r) rfl
  let h1 := pos h (eq6434 r) rfl
  h1 h0.2

theorem seed21923 (r : Model) : Yes (asgn r) (seeds 21923) :=
  moveClause r 21923 (sparseMask 0x2ff92ffc2ffe) (by decide +kernel) fun h =>
  let h0 := pos h (eq6436 r) rfl
  let h1 := pos h (eq6435 r) rfl
  let h2 := neg h (eq6434 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21925 (r : Model) : Yes (asgn r) (seeds 21925) :=
  moveClause r 21925 (sparseMask 0x1232fff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6437 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed21926 (r : Model) : Yes (asgn r) (seeds 21926) :=
  moveClause r 21926 (sparseMask 0x1202fff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6437 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2

theorem seed21927 (r : Model) : Yes (asgn r) (seeds 21927) :=
  moveClause r 21927 (sparseMask 0x11f01243000) (by decide +kernel) fun h =>
  let h0 := pos h (eq6437 r) rfl
  let h1 := pos h (eq147 r) rfl
  let h2 := neg h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21928 (r : Model) : Yes (asgn r) (seeds 21928) :=
  moveClause r 21928 (sparseMask 0x2fff3001) (by decide +kernel) fun h =>
  let h0 := neg h (eq6438 r) rfl
  let h1 := neg h (eq6437 r) rfl
  h0.1 h1

theorem seed21929 (r : Model) : Yes (asgn r) (seeds 21929) :=
  moveClause r 21929 (sparseMask 0x2ffe3001) (by decide +kernel) fun h =>
  let h0 := neg h (eq6438 r) rfl
  let h1 := pos h (eq6436 r) rfl
  h1 h0.2

theorem seed21930 (r : Model) : Yes (asgn r) (seeds 21930) :=
  moveClause r 21930 (sparseMask 0x2ffd30003002) (by decide +kernel) fun h =>
  let h0 := pos h (eq6438 r) rfl
  let h1 := pos h (eq6437 r) rfl
  let h2 := neg h (eq6436 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21932 (r : Model) : Yes (asgn r) (seeds 21932) :=
  moveClause r 21932 (sparseMask 0x14f3003) (by decide +kernel) fun h =>
  let h0 := neg h (eq6439 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed21933 (r : Model) : Yes (asgn r) (seeds 21933) :=
  moveClause r 21933 (sparseMask 0x14c3003) (by decide +kernel) fun h =>
  let h0 := neg h (eq6439 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2

theorem seed21934 (r : Model) : Yes (asgn r) (seeds 21934) :=
  moveClause r 21934 (sparseMask 0x14b01503004) (by decide +kernel) fun h =>
  let h0 := pos h (eq6439 r) rfl
  let h1 := pos h (eq169 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21935 (r : Model) : Yes (asgn r) (seeds 21935) :=
  moveClause r 21935 (sparseMask 0x30033005) (by decide +kernel) fun h =>
  let h0 := neg h (eq6440 r) rfl
  let h1 := neg h (eq6439 r) rfl
  h0.1 h1

theorem seed21936 (r : Model) : Yes (asgn r) (seeds 21936) :=
  moveClause r 21936 (sparseMask 0x30023005) (by decide +kernel) fun h =>
  let h0 := neg h (eq6440 r) rfl
  let h1 := pos h (eq6438 r) rfl
  h1 h0.2

theorem seed21937 (r : Model) : Yes (asgn r) (seeds 21937) :=
  moveClause r 21937 (sparseMask 0x300130043006) (by decide +kernel) fun h =>
  let h0 := pos h (eq6440 r) rfl
  let h1 := pos h (eq6439 r) rfl
  let h2 := neg h (eq6438 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21939 (r : Model) : Yes (asgn r) (seeds 21939) :=
  moveClause r 21939 (sparseMask 0x1993007) (by decide +kernel) fun h =>
  let h0 := neg h (eq6441 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed21940 (r : Model) : Yes (asgn r) (seeds 21940) :=
  moveClause r 21940 (sparseMask 0x17a3007) (by decide +kernel) fun h =>
  let h0 := neg h (eq6441 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed21941 (r : Model) : Yes (asgn r) (seeds 21941) :=
  moveClause r 21941 (sparseMask 0x30063009) (by decide +kernel) fun h =>
  let h0 := neg h (eq6442 r) rfl
  let h1 := pos h (eq6440 r) rfl
  h1 h0.2

theorem seed21942 (r : Model) : Yes (asgn r) (seeds 21942) :=
  moveClause r 21942 (sparseMask 0x30053008300a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6442 r) rfl
  let h1 := pos h (eq6441 r) rfl
  let h2 := neg h (eq6440 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21945 (r : Model) : Yes (asgn r) (seeds 21945) :=
  moveClause r 21945 (sparseMask 0x19300b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6445 r) rfl
  let h1 := neg h (eq14 r) rfl
  h0.1 h1

theorem seed21946 (r : Model) : Yes (asgn r) (seeds 21946) :=
  moveClause r 21946 (sparseMask 0x20300b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6445 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2

theorem seed21947 (r : Model) : Yes (asgn r) (seeds 21947) :=
  moveClause r 21947 (sparseMask 0x1a001f300c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6445 r) rfl
  let h1 := pos h (eq14 r) rfl
  let h2 := neg h (eq17 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21949 (r : Model) : Yes (asgn r) (seeds 21949) :=
  moveClause r 21949 (sparseMask 0x4b300d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6446 r) rfl
  let h1 := neg h (eq39 r) rfl
  h0.1 h1

theorem seed21950 (r : Model) : Yes (asgn r) (seeds 21950) :=
  moveClause r 21950 (sparseMask 0x56300d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6446 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2

theorem seed21951 (r : Model) : Yes (asgn r) (seeds 21951) :=
  moveClause r 21951 (sparseMask 0x4c0055300e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6446 r) rfl
  let h1 := pos h (eq39 r) rfl
  let h2 := neg h (eq44 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21952 (r : Model) : Yes (asgn r) (seeds 21952) :=
  moveClause r 21952 (sparseMask 0x300d300f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6447 r) rfl
  let h1 := neg h (eq6446 r) rfl
  h0.1 h1

theorem seed21953 (r : Model) : Yes (asgn r) (seeds 21953) :=
  moveClause r 21953 (sparseMask 0x300b300f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6447 r) rfl
  let h1 := neg h (eq6445 r) rfl
  h0.2 h1

theorem seed21954 (r : Model) : Yes (asgn r) (seeds 21954) :=
  moveClause r 21954 (sparseMask 0x300c300e3010) (by decide +kernel) fun h =>
  let h0 := pos h (eq6447 r) rfl
  let h1 := pos h (eq6446 r) rfl
  let h2 := pos h (eq6445 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21956 (r : Model) : Yes (asgn r) (seeds 21956) :=
  moveClause r 21956 (sparseMask 0x973011) (by decide +kernel) fun h =>
  let h0 := neg h (eq6448 r) rfl
  let h1 := neg h (eq77 r) rfl
  h0.1 h1

theorem seed21957 (r : Model) : Yes (asgn r) (seeds 21957) :=
  moveClause r 21957 (sparseMask 0x9c3011) (by decide +kernel) fun h =>
  let h0 := neg h (eq6448 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2

theorem seed21958 (r : Model) : Yes (asgn r) (seeds 21958) :=
  moveClause r 21958 (sparseMask 0x98009b3012) (by decide +kernel) fun h =>
  let h0 := pos h (eq6448 r) rfl
  let h1 := pos h (eq77 r) rfl
  let h2 := neg h (eq79 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21959 (r : Model) : Yes (asgn r) (seeds 21959) :=
  moveClause r 21959 (sparseMask 0x30113013) (by decide +kernel) fun h =>
  let h0 := neg h (eq6449 r) rfl
  let h1 := neg h (eq6448 r) rfl
  h0.1 h1

end ElevenFiveSAT
