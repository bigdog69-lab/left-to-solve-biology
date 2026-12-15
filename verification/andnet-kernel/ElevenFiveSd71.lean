import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed12780 (r : Model) : Yes (asgn r) (seeds 12780) :=
  moveClause r 12780 (sparseMask 0x1b81f2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4181 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12782 (r : Model) : Yes (asgn r) (seeds 12782) :=
  moveClause r 12782 (sparseMask 0xf2010f0199) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq122 r) rfl
  h2 ((r.q.mono 9 4 8 h0 (swap r 8 9 h1)))

theorem seed12783 (r : Model) : Yes (asgn r) (seeds 12783) :=
  moveClause r 12783 (sparseMask 0x10f05c908f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq742 r) rfl
  r.q.route 9 4 8 h0 h1 h2

theorem seed12785 (r : Model) : Yes (asgn r) (seeds 12785) :=
  moveClause r 12785 (sparseMask 0xf91f2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4182 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed12786 (r : Model) : Yes (asgn r) (seeds 12786) :=
  moveClause r 12786 (sparseMask 0x1a81f2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4182 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.1

theorem seed12787 (r : Model) : Yes (asgn r) (seeds 12787) :=
  moveClause r 12787 (sparseMask 0x1b81f2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4182 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12789 (r : Model) : Yes (asgn r) (seeds 12789) :=
  moveClause r 12789 (sparseMask 0xfa010f01b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq126 r) rfl
  h2 ((r.q.mono 9 4 10 h0 h1))

theorem seed12790 (r : Model) : Yes (asgn r) (seeds 12790) :=
  moveClause r 12790 (sparseMask 0x10f05ed090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq760 r) rfl
  r.q.route 9 4 10 h0 h1 h2

theorem seed12793 (r : Model) : Yes (asgn r) (seeds 12793) :=
  moveClause r 12793 (sparseMask 0x300057013d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := pos h (eq25 r) rfl
  h2 (swap r 5 0 (r.q.mono 9 5 0 h0 (swap r 0 9 h1)))

theorem seed12795 (r : Model) : Yes (asgn r) (seeds 12795) :=
  moveClause r 12795 (sparseMask 0xe1f2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4183 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed12796 (r : Model) : Yes (asgn r) (seeds 12796) :=
  moveClause r 12796 (sparseMask 0x141f31) (by decide +kernel) fun h =>
  let h0 := neg h (eq4184 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed12797 (r : Model) : Yes (asgn r) (seeds 12797) :=
  moveClause r 12797 (sparseMask 0x1a1f33) (by decide +kernel) fun h =>
  let h0 := neg h (eq4185 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed12798 (r : Model) : Yes (asgn r) (seeds 12798) :=
  moveClause r 12798 (sparseMask 0x1b81f35) (by decide +kernel) fun h =>
  let h0 := neg h (eq4186 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12800 (r : Model) : Yes (asgn r) (seeds 12800) :=
  moveClause r 12800 (sparseMask 0x2d0056013d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := pos h (eq44 r) rfl
  h2 (r.q.trans 9 5 1 h0 h1)

theorem seed12801 (r : Model) : Yes (asgn r) (seeds 12801) :=
  moveClause r 12801 (sparseMask 0xa0021013d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := pos h (eq6 r) rfl
  h2 (swap r 5 1 (r.q.mono 9 5 1 h0 (swap r 1 9 h1)))

theorem seed12802 (r : Model) : Yes (asgn r) (seeds 12802) :=
  moveClause r 12802 (sparseMask 0x13d01dd02c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq240 r) rfl
  r.q.route 9 5 1 h0 h1 h2

theorem seed12804 (r : Model) : Yes (asgn r) (seeds 12804) :=
  moveClause r 12804 (sparseMask 0x381f37) (by decide +kernel) fun h =>
  let h0 := neg h (eq4187 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed12805 (r : Model) : Yes (asgn r) (seeds 12805) :=
  moveClause r 12805 (sparseMask 0x11f1f39) (by decide +kernel) fun h =>
  let h0 := neg h (eq4188 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed12806 (r : Model) : Yes (asgn r) (seeds 12806) :=
  moveClause r 12806 (sparseMask 0x421f39) (by decide +kernel) fun h =>
  let h0 := neg h (eq4188 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed12807 (r : Model) : Yes (asgn r) (seeds 12807) :=
  moveClause r 12807 (sparseMask 0x17a1f39) (by decide +kernel) fun h =>
  let h0 := neg h (eq4188 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12808 (r : Model) : Yes (asgn r) (seeds 12808) :=
  moveClause r 12808 (sparseMask 0x4c1f3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4189 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed12809 (r : Model) : Yes (asgn r) (seeds 12809) :=
  moveClause r 12809 (sparseMask 0x19a1f3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4189 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12810 (r : Model) : Yes (asgn r) (seeds 12810) :=
  moveClause r 12810 (sparseMask 0x601f3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4190 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed12811 (r : Model) : Yes (asgn r) (seeds 12811) :=
  moveClause r 12811 (sparseMask 0x1b81f3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4190 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12813 (r : Model) : Yes (asgn r) (seeds 12813) :=
  moveClause r 12813 (sparseMask 0x8b009c013d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := pos h (eq79 r) rfl
  h2 (r.q.trans 9 5 2 h0 h1)

theorem seed12814 (r : Model) : Yes (asgn r) (seeds 12814) :=
  moveClause r 12814 (sparseMask 0x720081013d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := pos h (eq58 r) rfl
  h2 (swap r 5 2 (r.q.mono 9 5 2 h0 (swap r 2 9 h1)))

theorem seed12815 (r : Model) : Yes (asgn r) (seeds 12815) :=
  moveClause r 12815 (sparseMask 0x13d02f103d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq378 r) rfl
  r.q.route 9 5 2 h0 h1 h2

theorem seed12817 (r : Model) : Yes (asgn r) (seeds 12817) :=
  moveClause r 12817 (sparseMask 0x11b1f3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4191 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed12818 (r : Model) : Yes (asgn r) (seeds 12818) :=
  moveClause r 12818 (sparseMask 0x901f3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4191 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed12819 (r : Model) : Yes (asgn r) (seeds 12819) :=
  moveClause r 12819 (sparseMask 0x1541f3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4191 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12820 (r : Model) : Yes (asgn r) (seeds 12820) :=
  moveClause r 12820 (sparseMask 0x941f41) (by decide +kernel) fun h =>
  let h0 := neg h (eq4192 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed12821 (r : Model) : Yes (asgn r) (seeds 12821) :=
  moveClause r 12821 (sparseMask 0x17a1f41) (by decide +kernel) fun h =>
  let h0 := neg h (eq4192 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12822 (r : Model) : Yes (asgn r) (seeds 12822) :=
  moveClause r 12822 (sparseMask 0x1231f43) (by decide +kernel) fun h =>
  let h0 := neg h (eq4193 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed12823 (r : Model) : Yes (asgn r) (seeds 12823) :=
  moveClause r 12823 (sparseMask 0x981f43) (by decide +kernel) fun h =>
  let h0 := neg h (eq4193 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed12824 (r : Model) : Yes (asgn r) (seeds 12824) :=
  moveClause r 12824 (sparseMask 0x19a1f43) (by decide +kernel) fun h =>
  let h0 := neg h (eq4193 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12825 (r : Model) : Yes (asgn r) (seeds 12825) :=
  moveClause r 12825 (sparseMask 0xa01f45) (by decide +kernel) fun h =>
  let h0 := neg h (eq4194 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed12826 (r : Model) : Yes (asgn r) (seeds 12826) :=
  moveClause r 12826 (sparseMask 0x1b81f45) (by decide +kernel) fun h =>
  let h0 := neg h (eq4194 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12828 (r : Model) : Yes (asgn r) (seeds 12828) :=
  moveClause r 12828 (sparseMask 0xc500d6013d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := pos h (eq108 r) rfl
  h2 (r.q.trans 9 5 3 h0 h1)

theorem seed12829 (r : Model) : Yes (asgn r) (seeds 12829) :=
  moveClause r 12829 (sparseMask 0xac00bb013d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq95 r) rfl
  let h2 := pos h (eq87 r) rfl
  h2 (swap r 5 3 (r.q.mono 9 5 3 h0 (swap r 3 9 h1)))

theorem seed12830 (r : Model) : Yes (asgn r) (seeds 12830) :=
  moveClause r 12830 (sparseMask 0x13d03ff04db) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq513 r) rfl
  r.q.route 9 5 3 h0 h1 h2

theorem seed12832 (r : Model) : Yes (asgn r) (seeds 12832) :=
  moveClause r 12832 (sparseMask 0xca1f47) (by decide +kernel) fun h =>
  let h0 := neg h (eq4195 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed12833 (r : Model) : Yes (asgn r) (seeds 12833) :=
  moveClause r 12833 (sparseMask 0x1541f47) (by decide +kernel) fun h =>
  let h0 := neg h (eq4195 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12834 (r : Model) : Yes (asgn r) (seeds 12834) :=
  moveClause r 12834 (sparseMask 0x11f1f49) (by decide +kernel) fun h =>
  let h0 := neg h (eq4196 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed12835 (r : Model) : Yes (asgn r) (seeds 12835) :=
  moveClause r 12835 (sparseMask 0xce1f49) (by decide +kernel) fun h =>
  let h0 := neg h (eq4196 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed12836 (r : Model) : Yes (asgn r) (seeds 12836) :=
  moveClause r 12836 (sparseMask 0x17a1f49) (by decide +kernel) fun h =>
  let h0 := neg h (eq4196 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12837 (r : Model) : Yes (asgn r) (seeds 12837) :=
  moveClause r 12837 (sparseMask 0x19a1f4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4197 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12838 (r : Model) : Yes (asgn r) (seeds 12838) :=
  moveClause r 12838 (sparseMask 0xda1f4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4198 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed12839 (r : Model) : Yes (asgn r) (seeds 12839) :=
  moveClause r 12839 (sparseMask 0x1b81f4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4198 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12841 (r : Model) : Yes (asgn r) (seeds 12841) :=
  moveClause r 12841 (sparseMask 0xff0110013d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := pos h (eq137 r) rfl
  h2 (r.q.trans 9 5 4 h0 h1)

theorem seed12842 (r : Model) : Yes (asgn r) (seeds 12842) :=
  moveClause r 12842 (sparseMask 0xe600f5013d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq124 r) rfl
  let h2 := pos h (eq116 r) rfl
  h2 (swap r 5 4 (r.q.mono 9 5 4 h0 (swap r 4 9 h1)))

theorem seed12843 (r : Model) : Yes (asgn r) (seeds 12843) :=
  moveClause r 12843 (sparseMask 0x13d050705dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq645 r) rfl
  r.q.route 9 5 4 h0 h1 h2

theorem seed12845 (r : Model) : Yes (asgn r) (seeds 12845) :=
  moveClause r 12845 (sparseMask 0x1041f4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4199 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed12846 (r : Model) : Yes (asgn r) (seeds 12846) :=
  moveClause r 12846 (sparseMask 0x17a1f51) (by decide +kernel) fun h =>
  let h0 := neg h (eq4200 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12847 (r : Model) : Yes (asgn r) (seeds 12847) :=
  moveClause r 12847 (sparseMask 0x19a1f53) (by decide +kernel) fun h =>
  let h0 := neg h (eq4201 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12848 (r : Model) : Yes (asgn r) (seeds 12848) :=
  moveClause r 12848 (sparseMask 0x1b81f55) (by decide +kernel) fun h =>
  let h0 := neg h (eq4202 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12850 (r : Model) : Yes (asgn r) (seeds 12850) :=
  moveClause r 12850 (sparseMask 0x11c013d0153) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq143 r) rfl
  h2 ((r.q.mono 9 5 6 h0 (swap r 6 9 h1)))

theorem seed12851 (r : Model) : Yes (asgn r) (seeds 12851) :=
  moveClause r 12851 (sparseMask 0x13d06870793) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq837 r) rfl
  r.q.route 9 5 6 h0 h1 h2

theorem seed12853 (r : Model) : Yes (asgn r) (seeds 12853) :=
  moveClause r 12853 (sparseMask 0x15e1f57) (by decide +kernel) fun h =>
  let h0 := neg h (eq4203 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed12854 (r : Model) : Yes (asgn r) (seeds 12854) :=
  moveClause r 12854 (sparseMask 0x17a1f57) (by decide +kernel) fun h =>
  let h0 := neg h (eq4203 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12855 (r : Model) : Yes (asgn r) (seeds 12855) :=
  moveClause r 12855 (sparseMask 0x1621f59) (by decide +kernel) fun h =>
  let h0 := neg h (eq4204 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.1

theorem seed12856 (r : Model) : Yes (asgn r) (seeds 12856) :=
  moveClause r 12856 (sparseMask 0x19a1f59) (by decide +kernel) fun h =>
  let h0 := neg h (eq4204 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12857 (r : Model) : Yes (asgn r) (seeds 12857) :=
  moveClause r 12857 (sparseMask 0x16a1f5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4205 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed12858 (r : Model) : Yes (asgn r) (seeds 12858) :=
  moveClause r 12858 (sparseMask 0x1b81f5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4205 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12860 (r : Model) : Yes (asgn r) (seeds 12860) :=
  moveClause r 12860 (sparseMask 0x120013d0179) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq145 r) rfl
  h2 ((r.q.mono 9 5 7 h0 (swap r 7 9 h1)))

theorem seed12861 (r : Model) : Yes (asgn r) (seeds 12861) :=
  moveClause r 12861 (sparseMask 0x13d069d084d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1064 r) rfl
  let h2 := neg h (eq848 r) rfl
  r.q.route 9 5 7 h0 h1 h2

theorem seed12863 (r : Model) : Yes (asgn r) (seeds 12863) :=
  moveClause r 12863 (sparseMask 0x19a1f5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4206 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12864 (r : Model) : Yes (asgn r) (seeds 12864) :=
  moveClause r 12864 (sparseMask 0x1b81f5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4207 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12866 (r : Model) : Yes (asgn r) (seeds 12866) :=
  moveClause r 12866 (sparseMask 0x124013d0199) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq147 r) rfl
  h2 ((r.q.mono 9 5 8 h0 (swap r 8 9 h1)))

theorem seed12867 (r : Model) : Yes (asgn r) (seeds 12867) :=
  moveClause r 12867 (sparseMask 0x13d06b108f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq858 r) rfl
  r.q.route 9 5 8 h0 h1 h2

theorem seed12869 (r : Model) : Yes (asgn r) (seeds 12869) :=
  moveClause r 12869 (sparseMask 0x1b81f61) (by decide +kernel) fun h =>
  let h0 := neg h (eq4208 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12871 (r : Model) : Yes (asgn r) (seeds 12871) :=
  moveClause r 12871 (sparseMask 0x12c013d01b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq151 r) rfl
  h2 ((r.q.mono 9 5 10 h0 h1))

theorem seed12872 (r : Model) : Yes (asgn r) (seeds 12872) :=
  moveClause r 12872 (sparseMask 0x13d06d1090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq874 r) rfl
  r.q.route 9 5 10 h0 h1 h2

theorem seed12875 (r : Model) : Yes (asgn r) (seeds 12875) :=
  moveClause r 12875 (sparseMask 0x3a00570165) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := pos h (eq30 r) rfl
  h2 (swap r 6 0 (r.q.mono 9 6 0 h0 (swap r 0 9 h1)))

theorem seed12877 (r : Model) : Yes (asgn r) (seeds 12877) :=
  moveClause r 12877 (sparseMask 0x81f63) (by decide +kernel) fun h =>
  let h0 := neg h (eq4209 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed12878 (r : Model) : Yes (asgn r) (seeds 12878) :=
  moveClause r 12878 (sparseMask 0x141f65) (by decide +kernel) fun h =>
  let h0 := neg h (eq4210 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed12879 (r : Model) : Yes (asgn r) (seeds 12879) :=
  moveClause r 12879 (sparseMask 0x1a1f67) (by decide +kernel) fun h =>
  let h0 := neg h (eq4211 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed12880 (r : Model) : Yes (asgn r) (seeds 12880) :=
  moveClause r 12880 (sparseMask 0x1571f69) (by decide +kernel) fun h =>
  let h0 := neg h (eq4212 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed12881 (r : Model) : Yes (asgn r) (seeds 12881) :=
  moveClause r 12881 (sparseMask 0x1b81f69) (by decide +kernel) fun h =>
  let h0 := neg h (eq4212 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12883 (r : Model) : Yes (asgn r) (seeds 12883) :=
  moveClause r 12883 (sparseMask 0x3700560165) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := pos h (eq44 r) rfl
  h2 (r.q.trans 9 6 1 h0 h1)

theorem seed12884 (r : Model) : Yes (asgn r) (seeds 12884) :=
  moveClause r 12884 (sparseMask 0x1000210165) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := pos h (eq9 r) rfl
  h2 (swap r 6 1 (r.q.mono 9 6 1 h0 (swap r 1 9 h1)))

theorem seed12885 (r : Model) : Yes (asgn r) (seeds 12885) :=
  moveClause r 12885 (sparseMask 0x16501e302c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq243 r) rfl
  r.q.route 9 6 1 h0 h1 h2

theorem seed12887 (r : Model) : Yes (asgn r) (seeds 12887) :=
  moveClause r 12887 (sparseMask 0x2e1f6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4213 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed12888 (r : Model) : Yes (asgn r) (seeds 12888) :=
  moveClause r 12888 (sparseMask 0x14b1f6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4214 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed12889 (r : Model) : Yes (asgn r) (seeds 12889) :=
  moveClause r 12889 (sparseMask 0x421f6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4214 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed12890 (r : Model) : Yes (asgn r) (seeds 12890) :=
  moveClause r 12890 (sparseMask 0x17a1f6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4214 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12891 (r : Model) : Yes (asgn r) (seeds 12891) :=
  moveClause r 12891 (sparseMask 0x19a1f6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4215 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12892 (r : Model) : Yes (asgn r) (seeds 12892) :=
  moveClause r 12892 (sparseMask 0x1b81f71) (by decide +kernel) fun h =>
  let h0 := neg h (eq4216 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12894 (r : Model) : Yes (asgn r) (seeds 12894) :=
  moveClause r 12894 (sparseMask 0x8f009c0165) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := pos h (eq79 r) rfl
  h2 (r.q.trans 9 6 2 h0 h1)

theorem seed12895 (r : Model) : Yes (asgn r) (seeds 12895) :=
  moveClause r 12895 (sparseMask 0x7600810165) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := pos h (eq60 r) rfl
  h2 (swap r 6 2 (r.q.mono 9 6 2 h0 (swap r 2 9 h1)))

theorem seed12896 (r : Model) : Yes (asgn r) (seeds 12896) :=
  moveClause r 12896 (sparseMask 0x16502f703d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq381 r) rfl
  r.q.route 9 6 2 h0 h1 h2

theorem seed12898 (r : Model) : Yes (asgn r) (seeds 12898) :=
  moveClause r 12898 (sparseMask 0x8c1f73) (by decide +kernel) fun h =>
  let h0 := neg h (eq4217 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed12899 (r : Model) : Yes (asgn r) (seeds 12899) :=
  moveClause r 12899 (sparseMask 0x14b1f75) (by decide +kernel) fun h =>
  let h0 := neg h (eq4218 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed12900 (r : Model) : Yes (asgn r) (seeds 12900) :=
  moveClause r 12900 (sparseMask 0x941f75) (by decide +kernel) fun h =>
  let h0 := neg h (eq4218 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed12901 (r : Model) : Yes (asgn r) (seeds 12901) :=
  moveClause r 12901 (sparseMask 0x17a1f75) (by decide +kernel) fun h =>
  let h0 := neg h (eq4218 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12902 (r : Model) : Yes (asgn r) (seeds 12902) :=
  moveClause r 12902 (sparseMask 0x981f77) (by decide +kernel) fun h =>
  let h0 := neg h (eq4219 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed12903 (r : Model) : Yes (asgn r) (seeds 12903) :=
  moveClause r 12903 (sparseMask 0x19a1f77) (by decide +kernel) fun h =>
  let h0 := neg h (eq4219 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12904 (r : Model) : Yes (asgn r) (seeds 12904) :=
  moveClause r 12904 (sparseMask 0xa01f79) (by decide +kernel) fun h =>
  let h0 := neg h (eq4220 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed12905 (r : Model) : Yes (asgn r) (seeds 12905) :=
  moveClause r 12905 (sparseMask 0x1b81f79) (by decide +kernel) fun h =>
  let h0 := neg h (eq4220 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12907 (r : Model) : Yes (asgn r) (seeds 12907) :=
  moveClause r 12907 (sparseMask 0xc900d60165) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := pos h (eq108 r) rfl
  h2 (r.q.trans 9 6 3 h0 h1)

theorem seed12908 (r : Model) : Yes (asgn r) (seeds 12908) :=
  moveClause r 12908 (sparseMask 0xb000bb0165) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq95 r) rfl
  let h2 := pos h (eq89 r) rfl
  h2 (swap r 6 3 (r.q.mono 9 6 3 h0 (swap r 3 9 h1)))

theorem seed12909 (r : Model) : Yes (asgn r) (seeds 12909) :=
  moveClause r 12909 (sparseMask 0x165040504db) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq516 r) rfl
  r.q.route 9 6 3 h0 h1 h2

theorem seed12911 (r : Model) : Yes (asgn r) (seeds 12911) :=
  moveClause r 12911 (sparseMask 0xc61f7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4221 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed12912 (r : Model) : Yes (asgn r) (seeds 12912) :=
  moveClause r 12912 (sparseMask 0x1281f7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4221 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12913 (r : Model) : Yes (asgn r) (seeds 12913) :=
  moveClause r 12913 (sparseMask 0x17a1f7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4222 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12914 (r : Model) : Yes (asgn r) (seeds 12914) :=
  moveClause r 12914 (sparseMask 0x19a1f7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4223 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12915 (r : Model) : Yes (asgn r) (seeds 12915) :=
  moveClause r 12915 (sparseMask 0x1b81f81) (by decide +kernel) fun h =>
  let h0 := neg h (eq4224 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12917 (r : Model) : Yes (asgn r) (seeds 12917) :=
  moveClause r 12917 (sparseMask 0x10301100165) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := pos h (eq137 r) rfl
  h2 (r.q.trans 9 6 4 h0 h1)

theorem seed12918 (r : Model) : Yes (asgn r) (seeds 12918) :=
  moveClause r 12918 (sparseMask 0xea00f50165) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq124 r) rfl
  let h2 := pos h (eq118 r) rfl
  h2 (swap r 6 4 (r.q.mono 9 6 4 h0 (swap r 4 9 h1)))

theorem seed12919 (r : Model) : Yes (asgn r) (seeds 12919) :=
  moveClause r 12919 (sparseMask 0x165050d05dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq648 r) rfl
  r.q.route 9 6 4 h0 h1 h2

theorem seed12921 (r : Model) : Yes (asgn r) (seeds 12921) :=
  moveClause r 12921 (sparseMask 0x1001f83) (by decide +kernel) fun h =>
  let h0 := neg h (eq4225 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed12922 (r : Model) : Yes (asgn r) (seeds 12922) :=
  moveClause r 12922 (sparseMask 0x1281f83) (by decide +kernel) fun h =>
  let h0 := neg h (eq4225 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12923 (r : Model) : Yes (asgn r) (seeds 12923) :=
  moveClause r 12923 (sparseMask 0x1081f85) (by decide +kernel) fun h =>
  let h0 := neg h (eq4226 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed12924 (r : Model) : Yes (asgn r) (seeds 12924) :=
  moveClause r 12924 (sparseMask 0x17a1f85) (by decide +kernel) fun h =>
  let h0 := neg h (eq4226 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12925 (r : Model) : Yes (asgn r) (seeds 12925) :=
  moveClause r 12925 (sparseMask 0x19a1f87) (by decide +kernel) fun h =>
  let h0 := neg h (eq4227 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12926 (r : Model) : Yes (asgn r) (seeds 12926) :=
  moveClause r 12926 (sparseMask 0x1141f89) (by decide +kernel) fun h =>
  let h0 := neg h (eq4228 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed12927 (r : Model) : Yes (asgn r) (seeds 12927) :=
  moveClause r 12927 (sparseMask 0x1b81f89) (by decide +kernel) fun h =>
  let h0 := neg h (eq4228 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12929 (r : Model) : Yes (asgn r) (seeds 12929) :=
  moveClause r 12929 (sparseMask 0x131013e0165) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := pos h (eq160 r) rfl
  h2 (r.q.trans 9 6 5 h0 h1)

theorem seed12930 (r : Model) : Yes (asgn r) (seeds 12930) :=
  moveClause r 12930 (sparseMask 0x11c01270165) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := pos h (eq143 r) rfl
  h2 (swap r 6 5 (r.q.mono 9 6 5 h0 (swap r 5 9 h1)))

theorem seed12931 (r : Model) : Yes (asgn r) (seeds 12931) :=
  moveClause r 12931 (sparseMask 0x165060706c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq867 r) rfl
  let h2 := neg h (eq773 r) rfl
  r.q.route 9 6 5 h0 h1 h2

theorem seed12933 (r : Model) : Yes (asgn r) (seeds 12933) :=
  moveClause r 12933 (sparseMask 0x17a1f8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4229 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12934 (r : Model) : Yes (asgn r) (seeds 12934) :=
  moveClause r 12934 (sparseMask 0x19a1f8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4230 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12935 (r : Model) : Yes (asgn r) (seeds 12935) :=
  moveClause r 12935 (sparseMask 0x1421f8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4231 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed12936 (r : Model) : Yes (asgn r) (seeds 12936) :=
  moveClause r 12936 (sparseMask 0x1b81f8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4231 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12938 (r : Model) : Yes (asgn r) (seeds 12938) :=
  moveClause r 12938 (sparseMask 0x14c01650179) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq167 r) rfl
  h2 ((r.q.mono 9 6 7 h0 (swap r 7 9 h1)))

theorem seed12939 (r : Model) : Yes (asgn r) (seeds 12939) :=
  moveClause r 12939 (sparseMask 0x1650771084d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1064 r) rfl
  let h2 := neg h (eq954 r) rfl
  r.q.route 9 6 7 h0 h1 h2

theorem seed12941 (r : Model) : Yes (asgn r) (seeds 12941) :=
  moveClause r 12941 (sparseMask 0x19a1f91) (by decide +kernel) fun h =>
  let h0 := neg h (eq4232 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12942 (r : Model) : Yes (asgn r) (seeds 12942) :=
  moveClause r 12942 (sparseMask 0x1b81f93) (by decide +kernel) fun h =>
  let h0 := neg h (eq4233 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12944 (r : Model) : Yes (asgn r) (seeds 12944) :=
  moveClause r 12944 (sparseMask 0x15001650199) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq169 r) rfl
  h2 ((r.q.mono 9 6 8 h0 (swap r 8 9 h1)))

theorem seed12945 (r : Model) : Yes (asgn r) (seeds 12945) :=
  moveClause r 12945 (sparseMask 0x165078308f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq963 r) rfl
  r.q.route 9 6 8 h0 h1 h2

theorem seed12947 (r : Model) : Yes (asgn r) (seeds 12947) :=
  moveClause r 12947 (sparseMask 0x158016501b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq173 r) rfl
  h2 ((r.q.mono 9 6 10 h0 h1))

theorem seed12948 (r : Model) : Yes (asgn r) (seeds 12948) :=
  moveClause r 12948 (sparseMask 0x165079f090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq977 r) rfl
  r.q.route 9 6 10 h0 h1 h2

theorem seed12951 (r : Model) : Yes (asgn r) (seeds 12951) :=
  moveClause r 12951 (sparseMask 0x4400570187) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := pos h (eq35 r) rfl
  h2 (swap r 7 0 (r.q.mono 9 7 0 h0 (swap r 0 9 h1)))

theorem seed12953 (r : Model) : Yes (asgn r) (seeds 12953) :=
  moveClause r 12953 (sparseMask 0x81f95) (by decide +kernel) fun h =>
  let h0 := neg h (eq4235 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed12954 (r : Model) : Yes (asgn r) (seeds 12954) :=
  moveClause r 12954 (sparseMask 0xe1f97) (by decide +kernel) fun h =>
  let h0 := neg h (eq4236 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed12955 (r : Model) : Yes (asgn r) (seeds 12955) :=
  moveClause r 12955 (sparseMask 0x1a1f99) (by decide +kernel) fun h =>
  let h0 := neg h (eq4237 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed12956 (r : Model) : Yes (asgn r) (seeds 12956) :=
  moveClause r 12956 (sparseMask 0x17d1f9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4238 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed12957 (r : Model) : Yes (asgn r) (seeds 12957) :=
  moveClause r 12957 (sparseMask 0x261f9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4238 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed12958 (r : Model) : Yes (asgn r) (seeds 12958) :=
  moveClause r 12958 (sparseMask 0x1b81f9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4238 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
