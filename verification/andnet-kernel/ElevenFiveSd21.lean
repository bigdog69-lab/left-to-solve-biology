import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed3780 (r : Model) : Yes (asgn r) (seeds 3780) :=
  moveClause r 3780 (sparseMask 0x9820983) (by decide +kernel) fun h =>
  let h0 := neg h (eq1219 r) rfl
  let h1 := pos h (eq1218 r) rfl
  h1 h0.2

theorem seed3781 (r : Model) : Yes (asgn r) (seeds 3781) :=
  moveClause r 3781 (sparseMask 0x1f09810984) (by decide +kernel) fun h =>
  let h0 := pos h (eq1219 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1218 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3782 (r : Model) : Yes (asgn r) (seeds 3782) :=
  moveClause r 3782 (sparseMask 0x9740978097c098009840986) (by decide +kernel) fun h =>
  let h0 := pos h (eq1220 r) rfl
  let h1 := pos h (eq1219 r) rfl
  let h2 := pos h (eq1217 r) rfl
  let h3 := pos h (eq1215 r) rfl
  let h4 := pos h (eq1213 r) rfl
  let h5 := pos h (eq1211 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3783 (r : Model) : Yes (asgn r) (seeds 3783) :=
  moveClause r 3783 (sparseMask 0x2802d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq364 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 (swap r 10 1 (r.q.sub 10 1 h0))

theorem seed3784 (r : Model) : Yes (asgn r) (seeds 3784) :=
  moveClause r 3784 (sparseMask 0x1fb02d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq364 r) rfl
  let h1 := neg h (eq255 r) rfl
  r.q.asymm 10 1 h0 h1

theorem seed3785 (r : Model) : Yes (asgn r) (seeds 3785) :=
  moveClause r 3785 0x400000000000004000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq21 r) rfl
  r.q.gap 10 1 h0 (swap r 1 10 h1)

theorem seed3786 (r : Model) : Yes (asgn r) (seeds 3786) :=
  moveClause r 3786 (sparseMask 0x2e0987) (by decide +kernel) fun h =>
  let h0 := neg h (eq1221 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed3787 (r : Model) : Yes (asgn r) (seeds 3787) :=
  moveClause r 3787 (sparseMask 0x9720987) (by decide +kernel) fun h =>
  let h0 := neg h (eq1221 r) rfl
  let h1 := pos h (eq1210 r) rfl
  h1 h0.2

theorem seed3788 (r : Model) : Yes (asgn r) (seeds 3788) :=
  moveClause r 3788 (sparseMask 0x2d09710988) (by decide +kernel) fun h =>
  let h0 := pos h (eq1221 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq1210 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3789 (r : Model) : Yes (asgn r) (seeds 3789) :=
  moveClause r 3789 (sparseMask 0x380989) (by decide +kernel) fun h =>
  let h0 := neg h (eq1222 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed3790 (r : Model) : Yes (asgn r) (seeds 3790) :=
  moveClause r 3790 (sparseMask 0x9760989) (by decide +kernel) fun h =>
  let h0 := neg h (eq1222 r) rfl
  let h1 := pos h (eq1212 r) rfl
  h1 h0.2

theorem seed3791 (r : Model) : Yes (asgn r) (seeds 3791) :=
  moveClause r 3791 (sparseMask 0x370975098a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1222 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq1212 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3792 (r : Model) : Yes (asgn r) (seeds 3792) :=
  moveClause r 3792 (sparseMask 0x42098b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1223 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed3793 (r : Model) : Yes (asgn r) (seeds 3793) :=
  moveClause r 3793 (sparseMask 0x97a098b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1223 r) rfl
  let h1 := pos h (eq1214 r) rfl
  h1 h0.2

theorem seed3794 (r : Model) : Yes (asgn r) (seeds 3794) :=
  moveClause r 3794 (sparseMask 0x410979098c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1223 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1214 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3795 (r : Model) : Yes (asgn r) (seeds 3795) :=
  moveClause r 3795 (sparseMask 0x4c098d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1224 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed3796 (r : Model) : Yes (asgn r) (seeds 3796) :=
  moveClause r 3796 (sparseMask 0x97e098d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1224 r) rfl
  let h1 := pos h (eq1216 r) rfl
  h1 h0.2

theorem seed3797 (r : Model) : Yes (asgn r) (seeds 3797) :=
  moveClause r 3797 (sparseMask 0x4b097d098e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1224 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq1216 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3798 (r : Model) : Yes (asgn r) (seeds 3798) :=
  moveClause r 3798 (sparseMask 0x56098f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1225 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed3799 (r : Model) : Yes (asgn r) (seeds 3799) :=
  moveClause r 3799 (sparseMask 0x982098f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1225 r) rfl
  let h1 := pos h (eq1218 r) rfl
  h1 h0.2

theorem seed3800 (r : Model) : Yes (asgn r) (seeds 3800) :=
  moveClause r 3800 (sparseMask 0x5509810990) (by decide +kernel) fun h =>
  let h0 := pos h (eq1225 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1218 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3801 (r : Model) : Yes (asgn r) (seeds 3801) :=
  moveClause r 3801 (sparseMask 0x98f0991) (by decide +kernel) fun h =>
  let h0 := neg h (eq1226 r) rfl
  let h1 := neg h (eq1225 r) rfl
  h0.1 h1

theorem seed3802 (r : Model) : Yes (asgn r) (seeds 3802) :=
  moveClause r 3802 (sparseMask 0x98d0991) (by decide +kernel) fun h =>
  let h0 := neg h (eq1226 r) rfl
  let h1 := neg h (eq1224 r) rfl
  h0.2.1 h1

theorem seed3803 (r : Model) : Yes (asgn r) (seeds 3803) :=
  moveClause r 3803 (sparseMask 0x98b0991) (by decide +kernel) fun h =>
  let h0 := neg h (eq1226 r) rfl
  let h1 := neg h (eq1223 r) rfl
  h0.2.2.1 h1

theorem seed3804 (r : Model) : Yes (asgn r) (seeds 3804) :=
  moveClause r 3804 (sparseMask 0x9890991) (by decide +kernel) fun h =>
  let h0 := neg h (eq1226 r) rfl
  let h1 := neg h (eq1222 r) rfl
  h0.2.2.2.1 h1

theorem seed3805 (r : Model) : Yes (asgn r) (seeds 3805) :=
  moveClause r 3805 (sparseMask 0x9870991) (by decide +kernel) fun h =>
  let h0 := neg h (eq1226 r) rfl
  let h1 := neg h (eq1221 r) rfl
  h0.2.2.2.2 h1

theorem seed3806 (r : Model) : Yes (asgn r) (seeds 3806) :=
  moveClause r 3806 (sparseMask 0x988098a098c098e09900992) (by decide +kernel) fun h =>
  let h0 := pos h (eq1226 r) rfl
  let h1 := pos h (eq1225 r) rfl
  let h2 := pos h (eq1224 r) rfl
  let h3 := pos h (eq1223 r) rfl
  let h4 := pos h (eq1222 r) rfl
  let h5 := pos h (eq1221 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3807 (r : Model) : Yes (asgn r) (seeds 3807) :=
  moveClause r 3807 (sparseMask 0x2d50992) (by decide +kernel) fun h =>
  let h0 := neg h (eq364 r) rfl
  let h1 := pos h (eq1226 r) rfl
  h1 ⟨(fun x : q1225 r => r.q.back 10 1 9 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1224 r => r.q.back 10 1 8 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1223 r => r.q.back 10 1 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1222 r => r.q.back 10 1 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1221 r => r.q.back 10 1 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3808 (r : Model) : Yes (asgn r) (seeds 3808) :=
  moveClause r 3808 (sparseMask 0x8603e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq499 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 (swap r 10 2 (r.q.sub 10 2 h0))

theorem seed3809 (r : Model) : Yes (asgn r) (seeds 3809) :=
  moveClause r 3809 (sparseMask 0x30f03e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq499 r) rfl
  let h1 := neg h (eq393 r) rfl
  r.q.asymm 10 2 h0 h1

theorem seed3810 (r : Model) : Yes (asgn r) (seeds 3810) :=
  moveClause r 3810 (sparseMask 0x85009f) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq68 r) rfl
  r.q.gap 10 2 h0 (swap r 2 10 h1)

theorem seed3811 (r : Model) : Yes (asgn r) (seeds 3811) :=
  moveClause r 3811 (sparseMask 0x8c0993) (by decide +kernel) fun h =>
  let h0 := neg h (eq1227 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.1

theorem seed3812 (r : Model) : Yes (asgn r) (seeds 3812) :=
  moveClause r 3812 (sparseMask 0x9720993) (by decide +kernel) fun h =>
  let h0 := neg h (eq1227 r) rfl
  let h1 := pos h (eq1210 r) rfl
  h1 h0.2

theorem seed3813 (r : Model) : Yes (asgn r) (seeds 3813) :=
  moveClause r 3813 (sparseMask 0x8b09710994) (by decide +kernel) fun h =>
  let h0 := pos h (eq1227 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1210 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3814 (r : Model) : Yes (asgn r) (seeds 3814) :=
  moveClause r 3814 (sparseMask 0x900995) (by decide +kernel) fun h =>
  let h0 := neg h (eq1228 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.1

theorem seed3815 (r : Model) : Yes (asgn r) (seeds 3815) :=
  moveClause r 3815 (sparseMask 0x9760995) (by decide +kernel) fun h =>
  let h0 := neg h (eq1228 r) rfl
  let h1 := pos h (eq1212 r) rfl
  h1 h0.2

theorem seed3816 (r : Model) : Yes (asgn r) (seeds 3816) :=
  moveClause r 3816 (sparseMask 0x8f09750996) (by decide +kernel) fun h =>
  let h0 := pos h (eq1228 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1212 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3817 (r : Model) : Yes (asgn r) (seeds 3817) :=
  moveClause r 3817 (sparseMask 0x940997) (by decide +kernel) fun h =>
  let h0 := neg h (eq1229 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.1

theorem seed3818 (r : Model) : Yes (asgn r) (seeds 3818) :=
  moveClause r 3818 (sparseMask 0x97a0997) (by decide +kernel) fun h =>
  let h0 := neg h (eq1229 r) rfl
  let h1 := pos h (eq1214 r) rfl
  h1 h0.2

theorem seed3819 (r : Model) : Yes (asgn r) (seeds 3819) :=
  moveClause r 3819 (sparseMask 0x9309790998) (by decide +kernel) fun h =>
  let h0 := pos h (eq1229 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1214 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3820 (r : Model) : Yes (asgn r) (seeds 3820) :=
  moveClause r 3820 (sparseMask 0x980999) (by decide +kernel) fun h =>
  let h0 := neg h (eq1230 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.1

theorem seed3821 (r : Model) : Yes (asgn r) (seeds 3821) :=
  moveClause r 3821 (sparseMask 0x97e0999) (by decide +kernel) fun h =>
  let h0 := neg h (eq1230 r) rfl
  let h1 := pos h (eq1216 r) rfl
  h1 h0.2

theorem seed3822 (r : Model) : Yes (asgn r) (seeds 3822) :=
  moveClause r 3822 (sparseMask 0x97097d099a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1230 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1216 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3823 (r : Model) : Yes (asgn r) (seeds 3823) :=
  moveClause r 3823 (sparseMask 0x9c099b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1231 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.1

theorem seed3824 (r : Model) : Yes (asgn r) (seeds 3824) :=
  moveClause r 3824 (sparseMask 0x982099b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1231 r) rfl
  let h1 := pos h (eq1218 r) rfl
  h1 h0.2

theorem seed3825 (r : Model) : Yes (asgn r) (seeds 3825) :=
  moveClause r 3825 (sparseMask 0x9b0981099c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1231 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq1218 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3826 (r : Model) : Yes (asgn r) (seeds 3826) :=
  moveClause r 3826 (sparseMask 0x99b099d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1232 r) rfl
  let h1 := neg h (eq1231 r) rfl
  h0.1 h1

theorem seed3827 (r : Model) : Yes (asgn r) (seeds 3827) :=
  moveClause r 3827 (sparseMask 0x999099d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1232 r) rfl
  let h1 := neg h (eq1230 r) rfl
  h0.2.1 h1

theorem seed3828 (r : Model) : Yes (asgn r) (seeds 3828) :=
  moveClause r 3828 (sparseMask 0x997099d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1232 r) rfl
  let h1 := neg h (eq1229 r) rfl
  h0.2.2.1 h1

theorem seed3829 (r : Model) : Yes (asgn r) (seeds 3829) :=
  moveClause r 3829 (sparseMask 0x995099d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1232 r) rfl
  let h1 := neg h (eq1228 r) rfl
  h0.2.2.2.1 h1

theorem seed3830 (r : Model) : Yes (asgn r) (seeds 3830) :=
  moveClause r 3830 (sparseMask 0x993099d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1232 r) rfl
  let h1 := neg h (eq1227 r) rfl
  h0.2.2.2.2 h1

theorem seed3831 (r : Model) : Yes (asgn r) (seeds 3831) :=
  moveClause r 3831 (sparseMask 0x99409960998099a099c099e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1232 r) rfl
  let h1 := pos h (eq1231 r) rfl
  let h2 := pos h (eq1230 r) rfl
  let h3 := pos h (eq1229 r) rfl
  let h4 := pos h (eq1228 r) rfl
  let h5 := pos h (eq1227 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3832 (r : Model) : Yes (asgn r) (seeds 3832) :=
  moveClause r 3832 (sparseMask 0x3e3099e) (by decide +kernel) fun h =>
  let h0 := neg h (eq499 r) rfl
  let h1 := pos h (eq1232 r) rfl
  h1 ⟨(fun x : q1231 r => r.q.back 10 2 9 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1230 r => r.q.back 10 2 8 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1229 r => r.q.back 10 2 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1228 r => r.q.back 10 2 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1227 r => r.q.back 10 2 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3833 (r : Model) : Yes (asgn r) (seeds 3833) :=
  moveClause r 3833 (sparseMask 0xc004eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq631 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 (swap r 10 3 (r.q.sub 10 3 h0))

theorem seed3834 (r : Model) : Yes (asgn r) (seeds 3834) :=
  moveClause r 3834 (sparseMask 0x41d04eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq631 r) rfl
  let h1 := neg h (eq528 r) rfl
  r.q.asymm 10 3 h0 h1

theorem seed3835 (r : Model) : Yes (asgn r) (seeds 3835) :=
  moveClause r 3835 (sparseMask 0xbf00d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq97 r) rfl
  r.q.gap 10 3 h0 (swap r 3 10 h1)

theorem seed3836 (r : Model) : Yes (asgn r) (seeds 3836) :=
  moveClause r 3836 (sparseMask 0xc6099f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1233 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.1

theorem seed3837 (r : Model) : Yes (asgn r) (seeds 3837) :=
  moveClause r 3837 (sparseMask 0x972099f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1233 r) rfl
  let h1 := pos h (eq1210 r) rfl
  h1 h0.2

theorem seed3838 (r : Model) : Yes (asgn r) (seeds 3838) :=
  moveClause r 3838 (sparseMask 0xc5097109a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1233 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1210 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3839 (r : Model) : Yes (asgn r) (seeds 3839) :=
  moveClause r 3839 (sparseMask 0xca09a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1234 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.1

theorem seed3840 (r : Model) : Yes (asgn r) (seeds 3840) :=
  moveClause r 3840 (sparseMask 0x97609a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1234 r) rfl
  let h1 := pos h (eq1212 r) rfl
  h1 h0.2

theorem seed3841 (r : Model) : Yes (asgn r) (seeds 3841) :=
  moveClause r 3841 (sparseMask 0xc9097509a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1234 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1212 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3842 (r : Model) : Yes (asgn r) (seeds 3842) :=
  moveClause r 3842 (sparseMask 0xce09a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1235 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.1

theorem seed3843 (r : Model) : Yes (asgn r) (seeds 3843) :=
  moveClause r 3843 (sparseMask 0x97a09a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1235 r) rfl
  let h1 := pos h (eq1214 r) rfl
  h1 h0.2

theorem seed3844 (r : Model) : Yes (asgn r) (seeds 3844) :=
  moveClause r 3844 (sparseMask 0xcd097909a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1235 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1214 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3845 (r : Model) : Yes (asgn r) (seeds 3845) :=
  moveClause r 3845 (sparseMask 0xd209a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1236 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.1

theorem seed3846 (r : Model) : Yes (asgn r) (seeds 3846) :=
  moveClause r 3846 (sparseMask 0x97e09a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1236 r) rfl
  let h1 := pos h (eq1216 r) rfl
  h1 h0.2

theorem seed3847 (r : Model) : Yes (asgn r) (seeds 3847) :=
  moveClause r 3847 (sparseMask 0xd1097d09a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq1236 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq1216 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3848 (r : Model) : Yes (asgn r) (seeds 3848) :=
  moveClause r 3848 (sparseMask 0xd609a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1237 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.1

theorem seed3849 (r : Model) : Yes (asgn r) (seeds 3849) :=
  moveClause r 3849 (sparseMask 0x98209a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1237 r) rfl
  let h1 := pos h (eq1218 r) rfl
  h1 h0.2

theorem seed3850 (r : Model) : Yes (asgn r) (seeds 3850) :=
  moveClause r 3850 (sparseMask 0xd5098109a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq1237 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := neg h (eq1218 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3851 (r : Model) : Yes (asgn r) (seeds 3851) :=
  moveClause r 3851 (sparseMask 0x9a709a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1238 r) rfl
  let h1 := neg h (eq1237 r) rfl
  h0.1 h1

theorem seed3852 (r : Model) : Yes (asgn r) (seeds 3852) :=
  moveClause r 3852 (sparseMask 0x9a509a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1238 r) rfl
  let h1 := neg h (eq1236 r) rfl
  h0.2.1 h1

theorem seed3853 (r : Model) : Yes (asgn r) (seeds 3853) :=
  moveClause r 3853 (sparseMask 0x9a309a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1238 r) rfl
  let h1 := neg h (eq1235 r) rfl
  h0.2.2.1 h1

theorem seed3854 (r : Model) : Yes (asgn r) (seeds 3854) :=
  moveClause r 3854 (sparseMask 0x9a109a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1238 r) rfl
  let h1 := neg h (eq1234 r) rfl
  h0.2.2.2.1 h1

theorem seed3855 (r : Model) : Yes (asgn r) (seeds 3855) :=
  moveClause r 3855 (sparseMask 0x99f09a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1238 r) rfl
  let h1 := neg h (eq1233 r) rfl
  h0.2.2.2.2 h1

theorem seed3856 (r : Model) : Yes (asgn r) (seeds 3856) :=
  moveClause r 3856 (sparseMask 0x9a009a209a409a609a809aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq1238 r) rfl
  let h1 := pos h (eq1237 r) rfl
  let h2 := pos h (eq1236 r) rfl
  let h3 := pos h (eq1235 r) rfl
  let h4 := pos h (eq1234 r) rfl
  let h5 := pos h (eq1233 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3857 (r : Model) : Yes (asgn r) (seeds 3857) :=
  moveClause r 3857 (sparseMask 0x4eb09aa) (by decide +kernel) fun h =>
  let h0 := neg h (eq631 r) rfl
  let h1 := pos h (eq1238 r) rfl
  h1 ⟨(fun x : q1237 r => r.q.back 10 3 9 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1236 r => r.q.back 10 3 8 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1235 r => r.q.back 10 3 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1234 r => r.q.back 10 3 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1233 r => r.q.back 10 3 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3858 (r : Model) : Yes (asgn r) (seeds 3858) :=
  moveClause r 3858 (sparseMask 0xfa05ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq760 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 (swap r 10 4 (r.q.sub 10 4 h0))

theorem seed3859 (r : Model) : Yes (asgn r) (seeds 3859) :=
  moveClause r 3859 (sparseMask 0x52505ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq760 r) rfl
  let h1 := neg h (eq660 r) rfl
  r.q.asymm 10 4 h0 h1

theorem seed3860 (r : Model) : Yes (asgn r) (seeds 3860) :=
  moveClause r 3860 (sparseMask 0xf90113) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq126 r) rfl
  r.q.gap 10 4 h0 (swap r 4 10 h1)

theorem seed3861 (r : Model) : Yes (asgn r) (seeds 3861) :=
  moveClause r 3861 (sparseMask 0x10009ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1239 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.1

theorem seed3862 (r : Model) : Yes (asgn r) (seeds 3862) :=
  moveClause r 3862 (sparseMask 0x97209ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1239 r) rfl
  let h1 := pos h (eq1210 r) rfl
  h1 h0.2

theorem seed3863 (r : Model) : Yes (asgn r) (seeds 3863) :=
  moveClause r 3863 (sparseMask 0xff097109ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq1239 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1210 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3864 (r : Model) : Yes (asgn r) (seeds 3864) :=
  moveClause r 3864 (sparseMask 0x10409ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1240 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.1

theorem seed3865 (r : Model) : Yes (asgn r) (seeds 3865) :=
  moveClause r 3865 (sparseMask 0x97609ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1240 r) rfl
  let h1 := pos h (eq1212 r) rfl
  h1 h0.2

theorem seed3866 (r : Model) : Yes (asgn r) (seeds 3866) :=
  moveClause r 3866 (sparseMask 0x103097509ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq1240 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq1212 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3867 (r : Model) : Yes (asgn r) (seeds 3867) :=
  moveClause r 3867 (sparseMask 0x10809af) (by decide +kernel) fun h =>
  let h0 := neg h (eq1241 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.1

theorem seed3868 (r : Model) : Yes (asgn r) (seeds 3868) :=
  moveClause r 3868 (sparseMask 0x97a09af) (by decide +kernel) fun h =>
  let h0 := neg h (eq1241 r) rfl
  let h1 := pos h (eq1214 r) rfl
  h1 h0.2

theorem seed3869 (r : Model) : Yes (asgn r) (seeds 3869) :=
  moveClause r 3869 (sparseMask 0x107097909b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1241 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := neg h (eq1214 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3870 (r : Model) : Yes (asgn r) (seeds 3870) :=
  moveClause r 3870 (sparseMask 0x10c09b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1242 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.1

theorem seed3871 (r : Model) : Yes (asgn r) (seeds 3871) :=
  moveClause r 3871 (sparseMask 0x97e09b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1242 r) rfl
  let h1 := pos h (eq1216 r) rfl
  h1 h0.2

theorem seed3872 (r : Model) : Yes (asgn r) (seeds 3872) :=
  moveClause r 3872 (sparseMask 0x10b097d09b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1242 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := neg h (eq1216 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3873 (r : Model) : Yes (asgn r) (seeds 3873) :=
  moveClause r 3873 (sparseMask 0x11009b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1243 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.1

theorem seed3874 (r : Model) : Yes (asgn r) (seeds 3874) :=
  moveClause r 3874 (sparseMask 0x98209b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1243 r) rfl
  let h1 := pos h (eq1218 r) rfl
  h1 h0.2

theorem seed3875 (r : Model) : Yes (asgn r) (seeds 3875) :=
  moveClause r 3875 (sparseMask 0x10f098109b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1243 r) rfl
  let h1 := neg h (eq137 r) rfl
  let h2 := neg h (eq1218 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3876 (r : Model) : Yes (asgn r) (seeds 3876) :=
  moveClause r 3876 (sparseMask 0x9b309b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1244 r) rfl
  let h1 := neg h (eq1243 r) rfl
  h0.1 h1

theorem seed3877 (r : Model) : Yes (asgn r) (seeds 3877) :=
  moveClause r 3877 (sparseMask 0x9b109b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1244 r) rfl
  let h1 := neg h (eq1242 r) rfl
  h0.2.1 h1

theorem seed3878 (r : Model) : Yes (asgn r) (seeds 3878) :=
  moveClause r 3878 (sparseMask 0x9af09b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1244 r) rfl
  let h1 := neg h (eq1241 r) rfl
  h0.2.2.1 h1

theorem seed3879 (r : Model) : Yes (asgn r) (seeds 3879) :=
  moveClause r 3879 (sparseMask 0x9ad09b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1244 r) rfl
  let h1 := neg h (eq1240 r) rfl
  h0.2.2.2.1 h1

theorem seed3880 (r : Model) : Yes (asgn r) (seeds 3880) :=
  moveClause r 3880 (sparseMask 0x9ab09b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1244 r) rfl
  let h1 := neg h (eq1239 r) rfl
  h0.2.2.2.2 h1

theorem seed3881 (r : Model) : Yes (asgn r) (seeds 3881) :=
  moveClause r 3881 (sparseMask 0x9ac09ae09b009b209b409b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq1244 r) rfl
  let h1 := pos h (eq1243 r) rfl
  let h2 := pos h (eq1242 r) rfl
  let h3 := pos h (eq1241 r) rfl
  let h4 := pos h (eq1240 r) rfl
  let h5 := pos h (eq1239 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3882 (r : Model) : Yes (asgn r) (seeds 3882) :=
  moveClause r 3882 (sparseMask 0x5ed09b6) (by decide +kernel) fun h =>
  let h0 := neg h (eq760 r) rfl
  let h1 := pos h (eq1244 r) rfl
  h1 ⟨(fun x : q1243 r => r.q.back 10 4 9 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1242 r => r.q.back 10 4 8 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1241 r => r.q.back 10 4 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1240 r => r.q.back 10 4 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1239 r => r.q.back 10 4 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3883 (r : Model) : Yes (asgn r) (seeds 3883) :=
  moveClause r 3883 (sparseMask 0x12c06d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq874 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 (swap r 10 5 (r.q.sub 10 5 h0))

theorem seed3884 (r : Model) : Yes (asgn r) (seeds 3884) :=
  moveClause r 3884 (sparseMask 0x61f06d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq874 r) rfl
  let h1 := neg h (eq785 r) rfl
  r.q.asymm 10 5 h0 h1

theorem seed3885 (r : Model) : Yes (asgn r) (seeds 3885) :=
  moveClause r 3885 (sparseMask 0x12b0141) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq151 r) rfl
  r.q.gap 10 5 h0 (swap r 5 10 h1)

theorem seed3886 (r : Model) : Yes (asgn r) (seeds 3886) :=
  moveClause r 3886 (sparseMask 0x13209b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1245 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.1

theorem seed3887 (r : Model) : Yes (asgn r) (seeds 3887) :=
  moveClause r 3887 (sparseMask 0x97609b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1245 r) rfl
  let h1 := pos h (eq1212 r) rfl
  h1 h0.2

theorem seed3888 (r : Model) : Yes (asgn r) (seeds 3888) :=
  moveClause r 3888 (sparseMask 0x131097509b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq1245 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := neg h (eq1212 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3889 (r : Model) : Yes (asgn r) (seeds 3889) :=
  moveClause r 3889 (sparseMask 0x13609b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1246 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.1

theorem seed3890 (r : Model) : Yes (asgn r) (seeds 3890) :=
  moveClause r 3890 (sparseMask 0x97a09b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1246 r) rfl
  let h1 := pos h (eq1214 r) rfl
  h1 h0.2

theorem seed3891 (r : Model) : Yes (asgn r) (seeds 3891) :=
  moveClause r 3891 (sparseMask 0x135097909ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq1246 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := neg h (eq1214 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3892 (r : Model) : Yes (asgn r) (seeds 3892) :=
  moveClause r 3892 (sparseMask 0x13a09bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1247 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.1

theorem seed3893 (r : Model) : Yes (asgn r) (seeds 3893) :=
  moveClause r 3893 (sparseMask 0x97e09bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1247 r) rfl
  let h1 := pos h (eq1216 r) rfl
  h1 h0.2

theorem seed3894 (r : Model) : Yes (asgn r) (seeds 3894) :=
  moveClause r 3894 (sparseMask 0x139097d09bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq1247 r) rfl
  let h1 := neg h (eq158 r) rfl
  let h2 := neg h (eq1216 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3895 (r : Model) : Yes (asgn r) (seeds 3895) :=
  moveClause r 3895 (sparseMask 0x13e09bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1248 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.1

theorem seed3896 (r : Model) : Yes (asgn r) (seeds 3896) :=
  moveClause r 3896 (sparseMask 0x98209bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1248 r) rfl
  let h1 := pos h (eq1218 r) rfl
  h1 h0.2

theorem seed3897 (r : Model) : Yes (asgn r) (seeds 3897) :=
  moveClause r 3897 (sparseMask 0x13d098109be) (by decide +kernel) fun h =>
  let h0 := pos h (eq1248 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq1218 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3898 (r : Model) : Yes (asgn r) (seeds 3898) :=
  moveClause r 3898 (sparseMask 0x9bd09bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1249 r) rfl
  let h1 := neg h (eq1248 r) rfl
  h0.1 h1

theorem seed3899 (r : Model) : Yes (asgn r) (seeds 3899) :=
  moveClause r 3899 (sparseMask 0x9bb09bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1249 r) rfl
  let h1 := neg h (eq1247 r) rfl
  h0.2.1 h1

theorem seed3900 (r : Model) : Yes (asgn r) (seeds 3900) :=
  moveClause r 3900 (sparseMask 0x9b909bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1249 r) rfl
  let h1 := neg h (eq1246 r) rfl
  h0.2.2.1 h1

theorem seed3901 (r : Model) : Yes (asgn r) (seeds 3901) :=
  moveClause r 3901 (sparseMask 0x9b709bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1249 r) rfl
  let h1 := neg h (eq1245 r) rfl
  h0.2.2.2 h1

theorem seed3902 (r : Model) : Yes (asgn r) (seeds 3902) :=
  moveClause r 3902 (sparseMask 0x9b809ba09bc09be09c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1249 r) rfl
  let h1 := pos h (eq1248 r) rfl
  let h2 := pos h (eq1247 r) rfl
  let h3 := pos h (eq1246 r) rfl
  let h4 := pos h (eq1245 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed3903 (r : Model) : Yes (asgn r) (seeds 3903) :=
  moveClause r 3903 (sparseMask 0x6d109c0) (by decide +kernel) fun h =>
  let h0 := neg h (eq874 r) rfl
  let h1 := pos h (eq1249 r) rfl
  h1 ⟨(fun x : q1248 r => r.q.back 10 5 9 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1247 r => r.q.back 10 5 8 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1246 r => r.q.back 10 5 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1245 r => r.q.back 10 5 6 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3904 (r : Model) : Yes (asgn r) (seeds 3904) :=
  moveClause r 3904 (sparseMask 0x158079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq977 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 (swap r 10 6 (r.q.sub 10 6 h0))

theorem seed3905 (r : Model) : Yes (asgn r) (seeds 3905) :=
  moveClause r 3905 (sparseMask 0x1570169) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq173 r) rfl
  r.q.gap 10 6 h0 (swap r 6 10 h1)

theorem seed3906 (r : Model) : Yes (asgn r) (seeds 3906) :=
  moveClause r 3906 (sparseMask 0x15e09c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1250 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.1

theorem seed3907 (r : Model) : Yes (asgn r) (seeds 3907) :=
  moveClause r 3907 (sparseMask 0x97a09c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1250 r) rfl
  let h1 := pos h (eq1214 r) rfl
  h1 h0.2

theorem seed3908 (r : Model) : Yes (asgn r) (seeds 3908) :=
  moveClause r 3908 (sparseMask 0x15d097909c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1250 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq1214 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3909 (r : Model) : Yes (asgn r) (seeds 3909) :=
  moveClause r 3909 (sparseMask 0x16209c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1251 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.1

theorem seed3910 (r : Model) : Yes (asgn r) (seeds 3910) :=
  moveClause r 3910 (sparseMask 0x97e09c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1251 r) rfl
  let h1 := pos h (eq1216 r) rfl
  h1 h0.2

theorem seed3911 (r : Model) : Yes (asgn r) (seeds 3911) :=
  moveClause r 3911 (sparseMask 0x161097d09c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1251 r) rfl
  let h1 := neg h (eq178 r) rfl
  let h2 := neg h (eq1216 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3912 (r : Model) : Yes (asgn r) (seeds 3912) :=
  moveClause r 3912 (sparseMask 0x16609c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1252 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.1

theorem seed3913 (r : Model) : Yes (asgn r) (seeds 3913) :=
  moveClause r 3913 (sparseMask 0x98209c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1252 r) rfl
  let h1 := pos h (eq1218 r) rfl
  h1 h0.2

theorem seed3914 (r : Model) : Yes (asgn r) (seeds 3914) :=
  moveClause r 3914 (sparseMask 0x165098109c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq1252 r) rfl
  let h1 := neg h (eq180 r) rfl
  let h2 := neg h (eq1218 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3915 (r : Model) : Yes (asgn r) (seeds 3915) :=
  moveClause r 3915 (sparseMask 0x9c509c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1253 r) rfl
  let h1 := neg h (eq1252 r) rfl
  h0.1 h1

theorem seed3916 (r : Model) : Yes (asgn r) (seeds 3916) :=
  moveClause r 3916 (sparseMask 0x9c309c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1253 r) rfl
  let h1 := neg h (eq1251 r) rfl
  h0.2.1 h1

theorem seed3917 (r : Model) : Yes (asgn r) (seeds 3917) :=
  moveClause r 3917 (sparseMask 0x9c109c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1253 r) rfl
  let h1 := neg h (eq1250 r) rfl
  h0.2.2 h1

theorem seed3918 (r : Model) : Yes (asgn r) (seeds 3918) :=
  moveClause r 3918 (sparseMask 0x9c209c409c609c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq1253 r) rfl
  let h1 := pos h (eq1252 r) rfl
  let h2 := pos h (eq1251 r) rfl
  let h3 := pos h (eq1250 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed3919 (r : Model) : Yes (asgn r) (seeds 3919) :=
  moveClause r 3919 (sparseMask 0x79f09c8) (by decide +kernel) fun h =>
  let h0 := neg h (eq977 r) rfl
  let h1 := pos h (eq1253 r) rfl
  h1 ⟨(fun x : q1252 r => r.q.back 10 6 9 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1251 r => r.q.back 10 6 8 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1250 r => r.q.back 10 6 7 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3920 (r : Model) : Yes (asgn r) (seeds 3920) :=
  moveClause r 3920 (sparseMask 0x17e0857) (by decide +kernel) fun h =>
  let h0 := neg h (eq1069 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 (swap r 10 7 (r.q.sub 10 7 h0))

theorem seed3921 (r : Model) : Yes (asgn r) (seeds 3921) :=
  moveClause r 3921 (sparseMask 0x7c50857) (by decide +kernel) fun h =>
  let h0 := neg h (eq1069 r) rfl
  let h1 := neg h (eq996 r) rfl
  r.q.asymm 10 7 h0 h1

theorem seed3922 (r : Model) : Yes (asgn r) (seeds 3922) :=
  moveClause r 3922 (sparseMask 0x17d018b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq192 r) rfl
  r.q.gap 10 7 h0 (swap r 7 10 h1)

theorem seed3923 (r : Model) : Yes (asgn r) (seeds 3923) :=
  moveClause r 3923 (sparseMask 0x18409c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1254 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.1

theorem seed3924 (r : Model) : Yes (asgn r) (seeds 3924) :=
  moveClause r 3924 (sparseMask 0x97e09c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1254 r) rfl
  let h1 := pos h (eq1216 r) rfl
  h1 h0.2

theorem seed3925 (r : Model) : Yes (asgn r) (seeds 3925) :=
  moveClause r 3925 (sparseMask 0x183097d09ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq1254 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq1216 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3926 (r : Model) : Yes (asgn r) (seeds 3926) :=
  moveClause r 3926 (sparseMask 0x18809cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1255 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.1

theorem seed3927 (r : Model) : Yes (asgn r) (seeds 3927) :=
  moveClause r 3927 (sparseMask 0x98209cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1255 r) rfl
  let h1 := pos h (eq1218 r) rfl
  h1 h0.2

theorem seed3928 (r : Model) : Yes (asgn r) (seeds 3928) :=
  moveClause r 3928 (sparseMask 0x187098109cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq1255 r) rfl
  let h1 := neg h (eq197 r) rfl
  let h2 := neg h (eq1218 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3929 (r : Model) : Yes (asgn r) (seeds 3929) :=
  moveClause r 3929 (sparseMask 0x9cb09cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1256 r) rfl
  let h1 := neg h (eq1255 r) rfl
  h0.1 h1

theorem seed3930 (r : Model) : Yes (asgn r) (seeds 3930) :=
  moveClause r 3930 (sparseMask 0x9c909cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1256 r) rfl
  let h1 := neg h (eq1254 r) rfl
  h0.2 h1

theorem seed3931 (r : Model) : Yes (asgn r) (seeds 3931) :=
  moveClause r 3931 (sparseMask 0x9ca09cc09ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq1256 r) rfl
  let h1 := pos h (eq1255 r) rfl
  let h2 := pos h (eq1254 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3932 (r : Model) : Yes (asgn r) (seeds 3932) :=
  moveClause r 3932 (sparseMask 0x85709ce) (by decide +kernel) fun h =>
  let h0 := neg h (eq1069 r) rfl
  let h1 := pos h (eq1256 r) rfl
  h1 ⟨(fun x : q1255 r => r.q.back 10 7 9 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1254 r => r.q.back 10 7 8 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3933 (r : Model) : Yes (asgn r) (seeds 3933) :=
  moveClause r 3933 (sparseMask 0x19e08f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1149 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 (swap r 10 8 (r.q.sub 10 8 h0))

theorem seed3934 (r : Model) : Yes (asgn r) (seeds 3934) :=
  moveClause r 3934 (sparseMask 0x87708f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1149 r) rfl
  let h1 := neg h (eq1085 r) rfl
  r.q.asymm 10 8 h0 h1

theorem seed3935 (r : Model) : Yes (asgn r) (seeds 3935) :=
  moveClause r 3935 (sparseMask 0x19d01a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq208 r) rfl
  r.q.gap 10 8 h0 (swap r 8 10 h1)

theorem seed3936 (r : Model) : Yes (asgn r) (seeds 3936) :=
  moveClause r 3936 (sparseMask 0x1a409cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1257 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.1

theorem seed3937 (r : Model) : Yes (asgn r) (seeds 3937) :=
  moveClause r 3937 (sparseMask 0x98209cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1257 r) rfl
  let h1 := pos h (eq1218 r) rfl
  h1 h0.2

theorem seed3938 (r : Model) : Yes (asgn r) (seeds 3938) :=
  moveClause r 3938 (sparseMask 0x1a3098109d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1257 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq1218 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3939 (r : Model) : Yes (asgn r) (seeds 3939) :=
  moveClause r 3939 (sparseMask 0x8f709cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1149 r) rfl
  let h1 := neg h (eq1257 r) rfl
  (fun x : q1257 r => r.q.back 10 8 9 h0 x.1 ⟨x.2.2,x.2.1⟩) h1

theorem seed3940 (r : Model) : Yes (asgn r) (seeds 3940) :=
  moveClause r 3940 (sparseMask 0x1b8096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1209 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 (swap r 10 9 (r.q.sub 10 9 h0))

theorem seed3941 (r : Model) : Yes (asgn r) (seeds 3941) :=
  moveClause r 3941 (sparseMask 0x1b701bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq221 r) rfl
  r.q.gap 10 9 h0 (swap r 9 10 h1)

theorem seed3942 (r : Model) : Yes (asgn r) (seeds 3942) :=
  moveClause r 3942 (sparseMask 0x1006f0203) (by decide +kernel) fun h =>
  let h0 := neg h (eq2 r) rfl
  let h1 := neg h (eq259 r) rfl
  let h2 := neg h (eq57 r) rfl
  r.q.triangle 0 1 2 h0 h1 h2

theorem seed3943 (r : Model) : Yes (asgn r) (seeds 3943) :=
  moveClause r 3943 (sparseMask 0x6b09d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq55 r) rfl
  h0.1 h1

theorem seed3944 (r : Model) : Yes (asgn r) (seeds 3944) :=
  moveClause r 3944 (sparseMask 0x6e09d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := pos h (eq56 r) rfl
  h1 h0.2

theorem seed3945 (r : Model) : Yes (asgn r) (seeds 3945) :=
  moveClause r 3945 (sparseMask 0x6c006d09d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1258 r) rfl
  let h1 := pos h (eq55 r) rfl
  let h2 := neg h (eq56 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3946 (r : Model) : Yes (asgn r) (seeds 3946) :=
  moveClause r 3946 (sparseMask 0xa409d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1259 r) rfl
  let h1 := pos h (eq83 r) rfl
  h1 h0.1

theorem seed3947 (r : Model) : Yes (asgn r) (seeds 3947) :=
  moveClause r 3947 (sparseMask 0x31609d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1259 r) rfl
  let h1 := pos h (eq396 r) rfl
  h1 h0.2

theorem seed3948 (r : Model) : Yes (asgn r) (seeds 3948) :=
  moveClause r 3948 (sparseMask 0xa3031509d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1259 r) rfl
  let h1 := neg h (eq83 r) rfl
  let h2 := neg h (eq396 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3950 (r : Model) : Yes (asgn r) (seeds 3950) :=
  moveClause r 3950 (sparseMask 0x8c09d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1260 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed3951 (r : Model) : Yes (asgn r) (seeds 3951) :=
  moveClause r 3951 (sparseMask 0xf09d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1261 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed3952 (r : Model) : Yes (asgn r) (seeds 3952) :=
  moveClause r 3952 (sparseMask 0x3a09d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1261 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed3953 (r : Model) : Yes (asgn r) (seeds 3953) :=
  moveClause r 3953 (sparseMask 0x9009d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1261 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed3954 (r : Model) : Yes (asgn r) (seeds 3954) :=
  moveClause r 3954 (sparseMask 0x1509d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1262 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed3955 (r : Model) : Yes (asgn r) (seeds 3955) :=
  moveClause r 3955 (sparseMask 0x4409d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1262 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed3956 (r : Model) : Yes (asgn r) (seeds 3956) :=
  moveClause r 3956 (sparseMask 0x9409d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1262 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed3957 (r : Model) : Yes (asgn r) (seeds 3957) :=
  moveClause r 3957 (sparseMask 0x1b09db) (by decide +kernel) fun h =>
  let h0 := neg h (eq1263 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed3958 (r : Model) : Yes (asgn r) (seeds 3958) :=
  moveClause r 3958 (sparseMask 0x4e09db) (by decide +kernel) fun h =>
  let h0 := neg h (eq1263 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed3959 (r : Model) : Yes (asgn r) (seeds 3959) :=
  moveClause r 3959 (sparseMask 0x9809db) (by decide +kernel) fun h =>
  let h0 := neg h (eq1263 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
