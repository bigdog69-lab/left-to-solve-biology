import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed6840 (r : Model) : Yes (asgn r) (seeds 6840) :=
  moveClause r 6840 (sparseMask 0x188108b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2134 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed6841 (r : Model) : Yes (asgn r) (seeds 6841) :=
  moveClause r 6841 (sparseMask 0x12b108d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2135 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed6842 (r : Model) : Yes (asgn r) (seeds 6842) :=
  moveClause r 6842 (sparseMask 0x86108d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2135 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6843 (r : Model) : Yes (asgn r) (seeds 6843) :=
  moveClause r 6843 (sparseMask 0x18c108d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2135 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed6846 (r : Model) : Yes (asgn r) (seeds 6846) :=
  moveClause r 6846 (sparseMask 0x2f103bf0613) (by decide +kernel) fun h =>
  let h0 := neg h (eq378 r) rfl
  let h1 := neg h (eq779 r) rfl
  let h2 := neg h (eq481 r) rfl
  r.q.triangle 2 5 8 h0 h1 h2

theorem seed6848 (r : Model) : Yes (asgn r) (seeds 6848) :=
  moveClause r 6848 (sparseMask 0x1a4108f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2136 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed6849 (r : Model) : Yes (asgn r) (seeds 6849) :=
  moveClause r 6849 (sparseMask 0x12b1091) (by decide +kernel) fun h =>
  let h0 := neg h (eq2137 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed6852 (r : Model) : Yes (asgn r) (seeds 6852) :=
  moveClause r 6852 (sparseMask 0x2f103d30619) (by decide +kernel) fun h =>
  let h0 := neg h (eq378 r) rfl
  let h1 := neg h (eq782 r) rfl
  let h2 := neg h (eq491 r) rfl
  r.q.triangle 2 5 9 h0 h1 h2

theorem seed6854 (r : Model) : Yes (asgn r) (seeds 6854) :=
  moveClause r 6854 (sparseMask 0x12b1093) (by decide +kernel) fun h =>
  let h0 := neg h (eq2138 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed6855 (r : Model) : Yes (asgn r) (seeds 6855) :=
  moveClause r 6855 (sparseMask 0x1be1093) (by decide +kernel) fun h =>
  let h0 := neg h (eq2138 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed6858 (r : Model) : Yes (asgn r) (seeds 6858) :=
  moveClause r 6858 (sparseMask 0x2f103e3061f) (by decide +kernel) fun h =>
  let h0 := neg h (eq378 r) rfl
  let h1 := neg h (eq785 r) rfl
  let h2 := neg h (eq499 r) rfl
  r.q.triangle 2 5 10 h0 h1 h2

theorem seed6862 (r : Model) : Yes (asgn r) (seeds 6862) :=
  moveClause r 6862 (sparseMask 0x6b014702f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq381 r) rfl
  let h1 := neg h (eq165 r) rfl
  let h2 := neg h (eq55 r) rfl
  r.q.triangle 2 6 0 h0 h1 h2

theorem seed6864 (r : Model) : Yes (asgn r) (seeds 6864) :=
  moveClause r 6864 (sparseMask 0x81095) (by decide +kernel) fun h =>
  let h0 := neg h (eq2139 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed6865 (r : Model) : Yes (asgn r) (seeds 6865) :=
  moveClause r 6865 (sparseMask 0x141097) (by decide +kernel) fun h =>
  let h0 := neg h (eq2140 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed6866 (r : Model) : Yes (asgn r) (seeds 6866) :=
  moveClause r 6866 (sparseMask 0x7a1097) (by decide +kernel) fun h =>
  let h0 := neg h (eq2140 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.2

theorem seed6867 (r : Model) : Yes (asgn r) (seeds 6867) :=
  moveClause r 6867 (sparseMask 0x1a1099) (by decide +kernel) fun h =>
  let h0 := neg h (eq2141 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed6868 (r : Model) : Yes (asgn r) (seeds 6868) :=
  moveClause r 6868 (sparseMask 0x7e1099) (by decide +kernel) fun h =>
  let h0 := neg h (eq2141 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.2

theorem seed6869 (r : Model) : Yes (asgn r) (seeds 6869) :=
  moveClause r 6869 (sparseMask 0x20109b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2142 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed6870 (r : Model) : Yes (asgn r) (seeds 6870) :=
  moveClause r 6870 (sparseMask 0x82109b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2142 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.2

theorem seed6871 (r : Model) : Yes (asgn r) (seeds 6871) :=
  moveClause r 6871 (sparseMask 0x157109d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2143 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed6872 (r : Model) : Yes (asgn r) (seeds 6872) :=
  moveClause r 6872 (sparseMask 0x26109d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2143 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed6873 (r : Model) : Yes (asgn r) (seeds 6873) :=
  moveClause r 6873 (sparseMask 0x86109d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2143 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.2

theorem seed6875 (r : Model) : Yes (asgn r) (seeds 6875) :=
  moveClause r 6875 (sparseMask 0x203028302f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq381 r) rfl
  let h1 := neg h (eq323 r) rfl
  let h2 := neg h (eq259 r) rfl
  r.q.triangle 2 6 1 h0 h1 h2

theorem seed6877 (r : Model) : Yes (asgn r) (seeds 6877) :=
  moveClause r 6877 (sparseMask 0x2e109f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2144 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed6878 (r : Model) : Yes (asgn r) (seeds 6878) :=
  moveClause r 6878 (sparseMask 0x4210a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2145 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed6879 (r : Model) : Yes (asgn r) (seeds 6879) :=
  moveClause r 6879 (sparseMask 0x7a10a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2145 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.2

theorem seed6880 (r : Model) : Yes (asgn r) (seeds 6880) :=
  moveClause r 6880 (sparseMask 0x4c10a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2146 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed6881 (r : Model) : Yes (asgn r) (seeds 6881) :=
  moveClause r 6881 (sparseMask 0x7e10a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2146 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.2

theorem seed6882 (r : Model) : Yes (asgn r) (seeds 6882) :=
  moveClause r 6882 (sparseMask 0x5610a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2147 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed6883 (r : Model) : Yes (asgn r) (seeds 6883) :=
  moveClause r 6883 (sparseMask 0x8210a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2147 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.2

theorem seed6884 (r : Model) : Yes (asgn r) (seeds 6884) :=
  moveClause r 6884 (sparseMask 0x15710a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2148 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed6885 (r : Model) : Yes (asgn r) (seeds 6885) :=
  moveClause r 6885 (sparseMask 0x6010a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2148 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed6886 (r : Model) : Yes (asgn r) (seeds 6886) :=
  moveClause r 6886 (sparseMask 0x8610a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2148 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.2

theorem seed6888 (r : Model) : Yes (asgn r) (seeds 6888) :=
  moveClause r 6888 (sparseMask 0x2f703370499) (by decide +kernel) fun h =>
  let h0 := neg h (eq381 r) rfl
  let h1 := neg h (eq590 r) rfl
  let h2 := neg h (eq413 r) rfl
  r.q.triangle 2 6 3 h0 h1 h2

theorem seed6890 (r : Model) : Yes (asgn r) (seeds 6890) :=
  moveClause r 6890 (sparseMask 0xc610a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2149 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed6891 (r : Model) : Yes (asgn r) (seeds 6891) :=
  moveClause r 6891 (sparseMask 0x7a10ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2150 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6892 (r : Model) : Yes (asgn r) (seeds 6892) :=
  moveClause r 6892 (sparseMask 0xce10ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2150 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed6893 (r : Model) : Yes (asgn r) (seeds 6893) :=
  moveClause r 6893 (sparseMask 0x7e10ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2151 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6894 (r : Model) : Yes (asgn r) (seeds 6894) :=
  moveClause r 6894 (sparseMask 0xd210ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2151 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed6895 (r : Model) : Yes (asgn r) (seeds 6895) :=
  moveClause r 6895 (sparseMask 0x8210af) (by decide +kernel) fun h =>
  let h0 := neg h (eq2152 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6896 (r : Model) : Yes (asgn r) (seeds 6896) :=
  moveClause r 6896 (sparseMask 0xd610af) (by decide +kernel) fun h =>
  let h0 := neg h (eq2152 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed6897 (r : Model) : Yes (asgn r) (seeds 6897) :=
  moveClause r 6897 (sparseMask 0xda10b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2153 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed6900 (r : Model) : Yes (asgn r) (seeds 6900) :=
  moveClause r 6900 (sparseMask 0x2f70359059b) (by decide +kernel) fun h =>
  let h0 := neg h (eq381 r) rfl
  let h1 := neg h (eq719 r) rfl
  let h2 := neg h (eq430 r) rfl
  r.q.triangle 2 6 4 h0 h1 h2

theorem seed6902 (r : Model) : Yes (asgn r) (seeds 6902) :=
  moveClause r 6902 (sparseMask 0x11b10b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2154 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed6903 (r : Model) : Yes (asgn r) (seeds 6903) :=
  moveClause r 6903 (sparseMask 0x7210b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2154 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.1

theorem seed6904 (r : Model) : Yes (asgn r) (seeds 6904) :=
  moveClause r 6904 (sparseMask 0x10810b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2155 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed6905 (r : Model) : Yes (asgn r) (seeds 6905) :=
  moveClause r 6905 (sparseMask 0x7e10b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2156 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6906 (r : Model) : Yes (asgn r) (seeds 6906) :=
  moveClause r 6906 (sparseMask 0x10c10b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2156 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed6907 (r : Model) : Yes (asgn r) (seeds 6907) :=
  moveClause r 6907 (sparseMask 0x8210b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2157 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6908 (r : Model) : Yes (asgn r) (seeds 6908) :=
  moveClause r 6908 (sparseMask 0x11010b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2157 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed6909 (r : Model) : Yes (asgn r) (seeds 6909) :=
  moveClause r 6909 (sparseMask 0x11410bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2158 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed6912 (r : Model) : Yes (asgn r) (seeds 6912) :=
  moveClause r 6912 (sparseMask 0x2f703770687) (by decide +kernel) fun h =>
  let h0 := neg h (eq381 r) rfl
  let h1 := neg h (eq837 r) rfl
  let h2 := neg h (eq445 r) rfl
  r.q.triangle 2 6 5 h0 h1 h2

theorem seed6915 (r : Model) : Yes (asgn r) (seeds 6915) :=
  moveClause r 6915 (sparseMask 0x2f703a906eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq381 r) rfl
  let h1 := neg h (eq887 r) rfl
  let h2 := neg h (eq470 r) rfl
  r.q.triangle 2 6 7 h0 h1 h2

theorem seed6917 (r : Model) : Yes (asgn r) (seeds 6917) :=
  moveClause r 6917 (sparseMask 0x7e10bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2163 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6918 (r : Model) : Yes (asgn r) (seeds 6918) :=
  moveClause r 6918 (sparseMask 0x8210bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2164 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6919 (r : Model) : Yes (asgn r) (seeds 6919) :=
  moveClause r 6919 (sparseMask 0x18810bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2164 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed6920 (r : Model) : Yes (asgn r) (seeds 6920) :=
  moveClause r 6920 (sparseMask 0x8610c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2165 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6921 (r : Model) : Yes (asgn r) (seeds 6921) :=
  moveClause r 6921 (sparseMask 0x18c10c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2165 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed6925 (r : Model) : Yes (asgn r) (seeds 6925) :=
  moveClause r 6925 (sparseMask 0x8210c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2166 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6926 (r : Model) : Yes (asgn r) (seeds 6926) :=
  moveClause r 6926 (sparseMask 0x1a410c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2166 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed6927 (r : Model) : Yes (asgn r) (seeds 6927) :=
  moveClause r 6927 (sparseMask 0x8610c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2167 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6928 (r : Model) : Yes (asgn r) (seeds 6928) :=
  moveClause r 6928 (sparseMask 0x1a810c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2167 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed6932 (r : Model) : Yes (asgn r) (seeds 6932) :=
  moveClause r 6932 (sparseMask 0x1be10c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2168 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed6935 (r : Model) : Yes (asgn r) (seeds 6935) :=
  moveClause r 6935 (sparseMask 0x2f703e306fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq381 r) rfl
  let h1 := neg h (eq896 r) rfl
  let h2 := neg h (eq499 r) rfl
  r.q.triangle 2 6 10 h0 h1 h2

theorem seed6939 (r : Model) : Yes (asgn r) (seeds 6939) :=
  moveClause r 6939 (sparseMask 0x6b016f02fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq384 r) rfl
  let h1 := neg h (eq185 r) rfl
  let h2 := neg h (eq55 r) rfl
  r.q.triangle 2 7 0 h0 h1 h2

theorem seed6941 (r : Model) : Yes (asgn r) (seeds 6941) :=
  moveClause r 6941 (sparseMask 0x810c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2169 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed6942 (r : Model) : Yes (asgn r) (seeds 6942) :=
  moveClause r 6942 (sparseMask 0xe10cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2170 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed6943 (r : Model) : Yes (asgn r) (seeds 6943) :=
  moveClause r 6943 (sparseMask 0x1a10cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2171 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed6944 (r : Model) : Yes (asgn r) (seeds 6944) :=
  moveClause r 6944 (sparseMask 0x17910cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2172 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed6945 (r : Model) : Yes (asgn r) (seeds 6945) :=
  moveClause r 6945 (sparseMask 0x8210cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2172 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.2

theorem seed6946 (r : Model) : Yes (asgn r) (seeds 6946) :=
  moveClause r 6946 (sparseMask 0x8610d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2173 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.2

theorem seed6949 (r : Model) : Yes (asgn r) (seeds 6949) :=
  moveClause r 6949 (sparseMask 0x2e10d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2174 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed6950 (r : Model) : Yes (asgn r) (seeds 6950) :=
  moveClause r 6950 (sparseMask 0x3810d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2175 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed6951 (r : Model) : Yes (asgn r) (seeds 6951) :=
  moveClause r 6951 (sparseMask 0x7e10d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2176 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.2

theorem seed6952 (r : Model) : Yes (asgn r) (seeds 6952) :=
  moveClause r 6952 (sparseMask 0x8210d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2177 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.2

theorem seed6953 (r : Model) : Yes (asgn r) (seeds 6953) :=
  moveClause r 6953 (sparseMask 0x6010db) (by decide +kernel) fun h =>
  let h0 := neg h (eq2178 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed6954 (r : Model) : Yes (asgn r) (seeds 6954) :=
  moveClause r 6954 (sparseMask 0x8610db) (by decide +kernel) fun h =>
  let h0 := neg h (eq2178 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.2

theorem seed6956 (r : Model) : Yes (asgn r) (seeds 6956) :=
  moveClause r 6956 (sparseMask 0x2fd033704b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq384 r) rfl
  let h1 := neg h (eq602 r) rfl
  let h2 := neg h (eq413 r) rfl
  r.q.triangle 2 7 3 h0 h1 h2

theorem seed6958 (r : Model) : Yes (asgn r) (seeds 6958) :=
  moveClause r 6958 (sparseMask 0xc610dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2179 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed6959 (r : Model) : Yes (asgn r) (seeds 6959) :=
  moveClause r 6959 (sparseMask 0x7610df) (by decide +kernel) fun h =>
  let h0 := neg h (eq2180 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed6960 (r : Model) : Yes (asgn r) (seeds 6960) :=
  moveClause r 6960 (sparseMask 0xca10df) (by decide +kernel) fun h =>
  let h0 := neg h (eq2180 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed6961 (r : Model) : Yes (asgn r) (seeds 6961) :=
  moveClause r 6961 (sparseMask 0x7e10e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2181 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6962 (r : Model) : Yes (asgn r) (seeds 6962) :=
  moveClause r 6962 (sparseMask 0xd210e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2181 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed6963 (r : Model) : Yes (asgn r) (seeds 6963) :=
  moveClause r 6963 (sparseMask 0x8210e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2182 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6964 (r : Model) : Yes (asgn r) (seeds 6964) :=
  moveClause r 6964 (sparseMask 0xd610e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2182 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed6965 (r : Model) : Yes (asgn r) (seeds 6965) :=
  moveClause r 6965 (sparseMask 0x8610e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2183 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6966 (r : Model) : Yes (asgn r) (seeds 6966) :=
  moveClause r 6966 (sparseMask 0xda10e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2183 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed6969 (r : Model) : Yes (asgn r) (seeds 6969) :=
  moveClause r 6969 (sparseMask 0x2fd035905b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq384 r) rfl
  let h1 := neg h (eq731 r) rfl
  let h2 := neg h (eq430 r) rfl
  r.q.triangle 2 7 4 h0 h1 h2

theorem seed6971 (r : Model) : Yes (asgn r) (seeds 6971) :=
  moveClause r 6971 (sparseMask 0x7210e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2184 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.1

theorem seed6972 (r : Model) : Yes (asgn r) (seeds 6972) :=
  moveClause r 6972 (sparseMask 0x7610e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2185 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed6973 (r : Model) : Yes (asgn r) (seeds 6973) :=
  moveClause r 6973 (sparseMask 0x7e10eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2186 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6974 (r : Model) : Yes (asgn r) (seeds 6974) :=
  moveClause r 6974 (sparseMask 0x10c10eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2186 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed6975 (r : Model) : Yes (asgn r) (seeds 6975) :=
  moveClause r 6975 (sparseMask 0x17910ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2187 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed6976 (r : Model) : Yes (asgn r) (seeds 6976) :=
  moveClause r 6976 (sparseMask 0x11010ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2187 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed6977 (r : Model) : Yes (asgn r) (seeds 6977) :=
  moveClause r 6977 (sparseMask 0x11410ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq2188 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed6980 (r : Model) : Yes (asgn r) (seeds 6980) :=
  moveClause r 6980 (sparseMask 0x2fd0377069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq384 r) rfl
  let h1 := neg h (eq848 r) rfl
  let h2 := neg h (eq445 r) rfl
  r.q.triangle 2 7 5 h0 h1 h2

theorem seed6982 (r : Model) : Yes (asgn r) (seeds 6982) :=
  moveClause r 6982 (sparseMask 0x13210f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2189 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed6983 (r : Model) : Yes (asgn r) (seeds 6983) :=
  moveClause r 6983 (sparseMask 0x7e10f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2190 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6984 (r : Model) : Yes (asgn r) (seeds 6984) :=
  moveClause r 6984 (sparseMask 0x13a10f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2190 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed6985 (r : Model) : Yes (asgn r) (seeds 6985) :=
  moveClause r 6985 (sparseMask 0x13e10f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2191 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed6986 (r : Model) : Yes (asgn r) (seeds 6986) :=
  moveClause r 6986 (sparseMask 0x8610f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2192 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6987 (r : Model) : Yes (asgn r) (seeds 6987) :=
  moveClause r 6987 (sparseMask 0x14210f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2192 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed6990 (r : Model) : Yes (asgn r) (seeds 6990) :=
  moveClause r 6990 (sparseMask 0x2fd03910771) (by decide +kernel) fun h =>
  let h0 := neg h (eq384 r) rfl
  let h1 := neg h (eq954 r) rfl
  let h2 := neg h (eq458 r) rfl
  r.q.triangle 2 7 6 h0 h1 h2

theorem seed6992 (r : Model) : Yes (asgn r) (seeds 6992) :=
  moveClause r 6992 (sparseMask 0x7e10f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2193 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6993 (r : Model) : Yes (asgn r) (seeds 6993) :=
  moveClause r 6993 (sparseMask 0x17910fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2194 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed6994 (r : Model) : Yes (asgn r) (seeds 6994) :=
  moveClause r 6994 (sparseMask 0x8210fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2194 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6995 (r : Model) : Yes (asgn r) (seeds 6995) :=
  moveClause r 6995 (sparseMask 0x17d10fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2195 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed6996 (r : Model) : Yes (asgn r) (seeds 6996) :=
  moveClause r 6996 (sparseMask 0x8610fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2195 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6999 (r : Model) : Yes (asgn r) (seeds 6999) :=
  moveClause r 6999 (sparseMask 0x2fd03bf07b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq384 r) rfl
  let h1 := neg h (eq990 r) rfl
  let h2 := neg h (eq481 r) rfl
  r.q.triangle 2 7 8 h0 h1 h2

theorem seed7002 (r : Model) : Yes (asgn r) (seeds 7002) :=
  moveClause r 7002 (sparseMask 0x2fd03d307bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq384 r) rfl
  let h1 := neg h (eq993 r) rfl
  let h2 := neg h (eq491 r) rfl
  r.q.triangle 2 7 9 h0 h1 h2

theorem seed7004 (r : Model) : Yes (asgn r) (seeds 7004) :=
  moveClause r 7004 (sparseMask 0x17d10ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2198 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed7007 (r : Model) : Yes (asgn r) (seeds 7007) :=
  moveClause r 7007 (sparseMask 0x2fd03e307c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq384 r) rfl
  let h1 := neg h (eq996 r) rfl
  let h2 := neg h (eq499 r) rfl
  r.q.triangle 2 7 10 h0 h1 h2

theorem seed7011 (r : Model) : Yes (asgn r) (seeds 7011) :=
  moveClause r 7011 (sparseMask 0x6b01910303) (by decide +kernel) fun h =>
  let h0 := neg h (eq387 r) rfl
  let h1 := neg h (eq202 r) rfl
  let h2 := neg h (eq55 r) rfl
  r.q.triangle 2 8 0 h0 h1 h2

theorem seed7013 (r : Model) : Yes (asgn r) (seeds 7013) :=
  moveClause r 7013 (sparseMask 0x81101) (by decide +kernel) fun h =>
  let h0 := neg h (eq2199 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed7014 (r : Model) : Yes (asgn r) (seeds 7014) :=
  moveClause r 7014 (sparseMask 0xe1103) (by decide +kernel) fun h =>
  let h0 := neg h (eq2200 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed7015 (r : Model) : Yes (asgn r) (seeds 7015) :=
  moveClause r 7015 (sparseMask 0x141105) (by decide +kernel) fun h =>
  let h0 := neg h (eq2201 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed7016 (r : Model) : Yes (asgn r) (seeds 7016) :=
  moveClause r 7016 (sparseMask 0x821107) (by decide +kernel) fun h =>
  let h0 := neg h (eq2202 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.2

theorem seed7017 (r : Model) : Yes (asgn r) (seeds 7017) :=
  moveClause r 7017 (sparseMask 0x861109) (by decide +kernel) fun h =>
  let h0 := neg h (eq2203 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
