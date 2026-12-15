import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed10080 (r : Model) : Yes (asgn r) (seeds 10080) :=
  moveClause r 10080 (sparseMask 0x9418ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq3294 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed10081 (r : Model) : Yes (asgn r) (seeds 10081) :=
  moveClause r 10081 (sparseMask 0x14c18ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq3294 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10082 (r : Model) : Yes (asgn r) (seeds 10082) :=
  moveClause r 10082 (sparseMask 0x9818ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq3295 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed10083 (r : Model) : Yes (asgn r) (seeds 10083) :=
  moveClause r 10083 (sparseMask 0x15018ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq3295 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10084 (r : Model) : Yes (asgn r) (seeds 10084) :=
  moveClause r 10084 (sparseMask 0xbb18af) (by decide +kernel) fun h =>
  let h0 := neg h (eq3296 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed10085 (r : Model) : Yes (asgn r) (seeds 10085) :=
  moveClause r 10085 (sparseMask 0x9c18af) (by decide +kernel) fun h =>
  let h0 := neg h (eq3296 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed10086 (r : Model) : Yes (asgn r) (seeds 10086) :=
  moveClause r 10086 (sparseMask 0x15418af) (by decide +kernel) fun h =>
  let h0 := neg h (eq3296 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10087 (r : Model) : Yes (asgn r) (seeds 10087) :=
  moveClause r 10087 (sparseMask 0xbf18b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3297 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed10088 (r : Model) : Yes (asgn r) (seeds 10088) :=
  moveClause r 10088 (sparseMask 0xa018b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3297 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed10089 (r : Model) : Yes (asgn r) (seeds 10089) :=
  moveClause r 10089 (sparseMask 0x15818b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3297 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10091 (r : Model) : Yes (asgn r) (seeds 10091) :=
  moveClause r 10091 (sparseMask 0xc900e90460) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq118 r) rfl
  let h2 := pos h (eq561 r) rfl
  h2 ((r.q.mono 6 3 4 h0 (swap r 4 6 h1)))

theorem seed10092 (r : Model) : Yes (asgn r) (seeds 10092) :=
  moveClause r 10092 (sparseMask 0xc90461059b) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq719 r) rfl
  let h2 := neg h (eq562 r) rfl
  r.q.route 6 3 4 h0 h1 h2

theorem seed10094 (r : Model) : Yes (asgn r) (seeds 10094) :=
  moveClause r 10094 (sparseMask 0x11c18b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3298 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed10095 (r : Model) : Yes (asgn r) (seeds 10095) :=
  moveClause r 10095 (sparseMask 0x14c18b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3299 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10096 (r : Model) : Yes (asgn r) (seeds 10096) :=
  moveClause r 10096 (sparseMask 0x15018b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3300 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10097 (r : Model) : Yes (asgn r) (seeds 10097) :=
  moveClause r 10097 (sparseMask 0x15418b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3301 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10098 (r : Model) : Yes (asgn r) (seeds 10098) :=
  moveClause r 10098 (sparseMask 0x15818bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3302 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10100 (r : Model) : Yes (asgn r) (seeds 10100) :=
  moveClause r 10100 (sparseMask 0xac00c9011b) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq143 r) rfl
  let h2 := pos h (eq87 r) rfl
  h2 ((r.q.mono 6 3 5 h0 (swap r 5 6 h1)))

theorem seed10101 (r : Model) : Yes (asgn r) (seeds 10101) :=
  moveClause r 10101 (sparseMask 0xc9047f0687) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq837 r) rfl
  let h2 := neg h (eq577 r) rfl
  r.q.route 6 3 5 h0 h1 h2

theorem seed10103 (r : Model) : Yes (asgn r) (seeds 10103) :=
  moveClause r 10103 (sparseMask 0xb400c9014b) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq167 r) rfl
  let h2 := pos h (eq91 r) rfl
  h2 ((r.q.mono 6 3 7 h0 h1))

theorem seed10104 (r : Model) : Yes (asgn r) (seeds 10104) :=
  moveClause r 10104 (sparseMask 0xc904b106eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq887 r) rfl
  let h2 := neg h (eq602 r) rfl
  r.q.route 6 3 7 h0 h1 h2

theorem seed10105 (r : Model) : Yes (asgn r) (seeds 10105) :=
  moveClause r 10105 (sparseMask 0x40b04990771) (by decide +kernel) fun h =>
  let h0 := neg h (eq590 r) rfl
  let h1 := neg h (eq519 r) rfl
  let h2 := neg h (eq954 r) rfl
  r.q.triangle 6 3 7 h0 h1 h2

theorem seed10107 (r : Model) : Yes (asgn r) (seeds 10107) :=
  moveClause r 10107 (sparseMask 0x15018bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3307 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.1

theorem seed10108 (r : Model) : Yes (asgn r) (seeds 10108) :=
  moveClause r 10108 (sparseMask 0x15418bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3308 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.1

theorem seed10109 (r : Model) : Yes (asgn r) (seeds 10109) :=
  moveClause r 10109 (sparseMask 0x15818c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3309 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed10111 (r : Model) : Yes (asgn r) (seeds 10111) :=
  moveClause r 10111 (sparseMask 0xb800c9014f) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := pos h (eq93 r) rfl
  h2 ((r.q.mono 6 3 8 h0 h1))

theorem seed10112 (r : Model) : Yes (asgn r) (seeds 10112) :=
  moveClause r 10112 (sparseMask 0xc904c706f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq890 r) rfl
  let h2 := neg h (eq613 r) rfl
  r.q.route 6 3 8 h0 h1 h2

theorem seed10113 (r : Model) : Yes (asgn r) (seeds 10113) :=
  moveClause r 10113 (sparseMask 0x41104990783) (by decide +kernel) fun h =>
  let h0 := neg h (eq590 r) rfl
  let h1 := neg h (eq522 r) rfl
  let h2 := neg h (eq963 r) rfl
  r.q.triangle 6 3 8 h0 h1 h2

theorem seed10115 (r : Model) : Yes (asgn r) (seeds 10115) :=
  moveClause r 10115 (sparseMask 0xbb18c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3310 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed10116 (r : Model) : Yes (asgn r) (seeds 10116) :=
  moveClause r 10116 (sparseMask 0x15418c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3310 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.1

theorem seed10117 (r : Model) : Yes (asgn r) (seeds 10117) :=
  moveClause r 10117 (sparseMask 0x1a418c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3310 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed10118 (r : Model) : Yes (asgn r) (seeds 10118) :=
  moveClause r 10118 (sparseMask 0x15818c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3311 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed10119 (r : Model) : Yes (asgn r) (seeds 10119) :=
  moveClause r 10119 (sparseMask 0x1a818c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3311 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed10121 (r : Model) : Yes (asgn r) (seeds 10121) :=
  moveClause r 10121 (sparseMask 0xbc00c90153) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq95 r) rfl
  h2 ((r.q.mono 6 3 9 h0 h1))

theorem seed10122 (r : Model) : Yes (asgn r) (seeds 10122) :=
  moveClause r 10122 (sparseMask 0xc904db06f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq893 r) rfl
  let h2 := neg h (eq623 r) rfl
  r.q.route 6 3 9 h0 h1 h2

theorem seed10123 (r : Model) : Yes (asgn r) (seeds 10123) :=
  moveClause r 10123 (sparseMask 0x41704990793) (by decide +kernel) fun h =>
  let h0 := neg h (eq590 r) rfl
  let h1 := neg h (eq525 r) rfl
  let h2 := neg h (eq971 r) rfl
  r.q.triangle 6 3 9 h0 h1 h2

theorem seed10125 (r : Model) : Yes (asgn r) (seeds 10125) :=
  moveClause r 10125 (sparseMask 0xbf18c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3312 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed10126 (r : Model) : Yes (asgn r) (seeds 10126) :=
  moveClause r 10126 (sparseMask 0x15818c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3312 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed10127 (r : Model) : Yes (asgn r) (seeds 10127) :=
  moveClause r 10127 (sparseMask 0x1be18c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3312 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed10129 (r : Model) : Yes (asgn r) (seeds 10129) :=
  moveClause r 10129 (sparseMask 0xc000c90157) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq97 r) rfl
  h2 ((r.q.mono 6 3 10 h0 h1))

theorem seed10130 (r : Model) : Yes (asgn r) (seeds 10130) :=
  moveClause r 10130 (sparseMask 0xc904eb06fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq896 r) rfl
  let h2 := neg h (eq631 r) rfl
  r.q.route 6 3 10 h0 h1 h2

theorem seed10131 (r : Model) : Yes (asgn r) (seeds 10131) :=
  moveClause r 10131 (sparseMask 0x41d0499079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq590 r) rfl
  let h1 := neg h (eq528 r) rfl
  let h2 := neg h (eq977 r) rfl
  r.q.triangle 6 3 10 h0 h1 h2

theorem seed10134 (r : Model) : Yes (asgn r) (seeds 10134) :=
  moveClause r 10134 (sparseMask 0x3900e20103) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq30 r) rfl
  let h2 := pos h (eq114 r) rfl
  h2 (swap r 4 0 (r.q.mono 6 4 0 h0 (swap r 0 6 h1)))

theorem seed10135 (r : Model) : Yes (asgn r) (seeds 10135) :=
  moveClause r 10135 (sparseMask 0xdf01030147) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq165 r) rfl
  let h2 := neg h (eq113 r) rfl
  r.q.route 6 4 0 h0 h1 h2

theorem seed10137 (r : Model) : Yes (asgn r) (seeds 10137) :=
  moveClause r 10137 (sparseMask 0x818c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3313 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed10138 (r : Model) : Yes (asgn r) (seeds 10138) :=
  moveClause r 10138 (sparseMask 0x1418cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3314 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed10139 (r : Model) : Yes (asgn r) (seeds 10139) :=
  moveClause r 10139 (sparseMask 0x14c18cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3314 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10140 (r : Model) : Yes (asgn r) (seeds 10140) :=
  moveClause r 10140 (sparseMask 0x1a18cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3315 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed10141 (r : Model) : Yes (asgn r) (seeds 10141) :=
  moveClause r 10141 (sparseMask 0x15018cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3315 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10142 (r : Model) : Yes (asgn r) (seeds 10142) :=
  moveClause r 10142 (sparseMask 0xf518cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3316 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed10143 (r : Model) : Yes (asgn r) (seeds 10143) :=
  moveClause r 10143 (sparseMask 0x2018cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3316 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed10144 (r : Model) : Yes (asgn r) (seeds 10144) :=
  moveClause r 10144 (sparseMask 0x15418cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3316 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10145 (r : Model) : Yes (asgn r) (seeds 10145) :=
  moveClause r 10145 (sparseMask 0xf918d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3317 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed10146 (r : Model) : Yes (asgn r) (seeds 10146) :=
  moveClause r 10146 (sparseMask 0x2618d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3317 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed10147 (r : Model) : Yes (asgn r) (seeds 10147) :=
  moveClause r 10147 (sparseMask 0x15818d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3317 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10149 (r : Model) : Yes (asgn r) (seeds 10149) :=
  moveClause r 10149 (sparseMask 0xf0103024a) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq9 r) rfl
  let h2 := pos h (eq294 r) rfl
  h2 (swap r 4 1 (r.q.mono 6 4 1 h0 (swap r 1 6 h1)))

theorem seed10150 (r : Model) : Yes (asgn r) (seeds 10150) :=
  moveClause r 10150 (sparseMask 0x10302470283) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq323 r) rfl
  let h2 := neg h (eq293 r) rfl
  r.q.route 6 4 1 h0 h1 h2

theorem seed10152 (r : Model) : Yes (asgn r) (seeds 10152) :=
  moveClause r 10152 (sparseMask 0x2e18d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3318 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed10153 (r : Model) : Yes (asgn r) (seeds 10153) :=
  moveClause r 10153 (sparseMask 0xed18d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3319 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed10154 (r : Model) : Yes (asgn r) (seeds 10154) :=
  moveClause r 10154 (sparseMask 0x4218d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3319 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed10155 (r : Model) : Yes (asgn r) (seeds 10155) :=
  moveClause r 10155 (sparseMask 0x14c18d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3319 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10156 (r : Model) : Yes (asgn r) (seeds 10156) :=
  moveClause r 10156 (sparseMask 0xf118d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3320 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed10157 (r : Model) : Yes (asgn r) (seeds 10157) :=
  moveClause r 10157 (sparseMask 0x4c18d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3320 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed10158 (r : Model) : Yes (asgn r) (seeds 10158) :=
  moveClause r 10158 (sparseMask 0x15018d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3320 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10159 (r : Model) : Yes (asgn r) (seeds 10159) :=
  moveClause r 10159 (sparseMask 0xf518d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3321 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed10160 (r : Model) : Yes (asgn r) (seeds 10160) :=
  moveClause r 10160 (sparseMask 0x5618d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3321 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed10161 (r : Model) : Yes (asgn r) (seeds 10161) :=
  moveClause r 10161 (sparseMask 0x15418d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3321 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10162 (r : Model) : Yes (asgn r) (seeds 10162) :=
  moveClause r 10162 (sparseMask 0xf918db) (by decide +kernel) fun h =>
  let h0 := neg h (eq3322 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed10163 (r : Model) : Yes (asgn r) (seeds 10163) :=
  moveClause r 10163 (sparseMask 0x6018db) (by decide +kernel) fun h =>
  let h0 := neg h (eq3322 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed10164 (r : Model) : Yes (asgn r) (seeds 10164) :=
  moveClause r 10164 (sparseMask 0x15818db) (by decide +kernel) fun h =>
  let h0 := neg h (eq3322 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10166 (r : Model) : Yes (asgn r) (seeds 10166) :=
  moveClause r 10166 (sparseMask 0x7501030358) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq60 r) rfl
  let h2 := pos h (eq429 r) rfl
  h2 (swap r 4 2 (r.q.mono 6 4 2 h0 (swap r 2 6 h1)))

theorem seed10167 (r : Model) : Yes (asgn r) (seeds 10167) :=
  moveClause r 10167 (sparseMask 0x10303550391) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq458 r) rfl
  let h2 := neg h (eq428 r) rfl
  r.q.route 6 4 2 h0 h1 h2

theorem seed10169 (r : Model) : Yes (asgn r) (seeds 10169) :=
  moveClause r 10169 (sparseMask 0x8c18dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3323 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed10170 (r : Model) : Yes (asgn r) (seeds 10170) :=
  moveClause r 10170 (sparseMask 0xed18df) (by decide +kernel) fun h =>
  let h0 := neg h (eq3324 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed10171 (r : Model) : Yes (asgn r) (seeds 10171) :=
  moveClause r 10171 (sparseMask 0x9418df) (by decide +kernel) fun h =>
  let h0 := neg h (eq3324 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed10172 (r : Model) : Yes (asgn r) (seeds 10172) :=
  moveClause r 10172 (sparseMask 0x14c18df) (by decide +kernel) fun h =>
  let h0 := neg h (eq3324 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10173 (r : Model) : Yes (asgn r) (seeds 10173) :=
  moveClause r 10173 (sparseMask 0xf118e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3325 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed10174 (r : Model) : Yes (asgn r) (seeds 10174) :=
  moveClause r 10174 (sparseMask 0x9818e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3325 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed10175 (r : Model) : Yes (asgn r) (seeds 10175) :=
  moveClause r 10175 (sparseMask 0x15018e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3325 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10176 (r : Model) : Yes (asgn r) (seeds 10176) :=
  moveClause r 10176 (sparseMask 0xf518e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3326 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed10177 (r : Model) : Yes (asgn r) (seeds 10177) :=
  moveClause r 10177 (sparseMask 0x9c18e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3326 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed10178 (r : Model) : Yes (asgn r) (seeds 10178) :=
  moveClause r 10178 (sparseMask 0x15418e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3326 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10179 (r : Model) : Yes (asgn r) (seeds 10179) :=
  moveClause r 10179 (sparseMask 0xf918e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3327 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed10180 (r : Model) : Yes (asgn r) (seeds 10180) :=
  moveClause r 10180 (sparseMask 0xa018e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3327 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed10181 (r : Model) : Yes (asgn r) (seeds 10181) :=
  moveClause r 10181 (sparseMask 0x15818e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3327 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10183 (r : Model) : Yes (asgn r) (seeds 10183) :=
  moveClause r 10183 (sparseMask 0xaf01030460) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq89 r) rfl
  let h2 := pos h (eq561 r) rfl
  h2 (swap r 4 3 (r.q.mono 6 4 3 h0 (swap r 3 6 h1)))

theorem seed10184 (r : Model) : Yes (asgn r) (seeds 10184) :=
  moveClause r 10184 (sparseMask 0x103045d0499) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq590 r) rfl
  let h2 := neg h (eq560 r) rfl
  r.q.route 6 4 3 h0 h1 h2

theorem seed10186 (r : Model) : Yes (asgn r) (seeds 10186) :=
  moveClause r 10186 (sparseMask 0x11c18e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3328 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed10187 (r : Model) : Yes (asgn r) (seeds 10187) :=
  moveClause r 10187 (sparseMask 0x14c18e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3329 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10188 (r : Model) : Yes (asgn r) (seeds 10188) :=
  moveClause r 10188 (sparseMask 0x15018eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3330 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10189 (r : Model) : Yes (asgn r) (seeds 10189) :=
  moveClause r 10189 (sparseMask 0x15418ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq3331 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10190 (r : Model) : Yes (asgn r) (seeds 10190) :=
  moveClause r 10190 (sparseMask 0x15818ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq3332 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10192 (r : Model) : Yes (asgn r) (seeds 10192) :=
  moveClause r 10192 (sparseMask 0xe60103011b) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq143 r) rfl
  let h2 := pos h (eq116 r) rfl
  h2 ((r.q.mono 6 4 5 h0 (swap r 5 6 h1)))

theorem seed10193 (r : Model) : Yes (asgn r) (seeds 10193) :=
  moveClause r 10193 (sparseMask 0x10305810687) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq837 r) rfl
  let h2 := neg h (eq706 r) rfl
  r.q.route 6 4 5 h0 h1 h2

theorem seed10195 (r : Model) : Yes (asgn r) (seeds 10195) :=
  moveClause r 10195 (sparseMask 0x13618f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3333 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed10196 (r : Model) : Yes (asgn r) (seeds 10196) :=
  moveClause r 10196 (sparseMask 0x14c18f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3333 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10197 (r : Model) : Yes (asgn r) (seeds 10197) :=
  moveClause r 10197 (sparseMask 0x15018f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3334 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10198 (r : Model) : Yes (asgn r) (seeds 10198) :=
  moveClause r 10198 (sparseMask 0x15418f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3335 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10199 (r : Model) : Yes (asgn r) (seeds 10199) :=
  moveClause r 10199 (sparseMask 0x15818f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3336 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10201 (r : Model) : Yes (asgn r) (seeds 10201) :=
  moveClause r 10201 (sparseMask 0xee0103014b) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq167 r) rfl
  let h2 := pos h (eq120 r) rfl
  h2 ((r.q.mono 6 4 7 h0 h1))

theorem seed10202 (r : Model) : Yes (asgn r) (seeds 10202) :=
  moveClause r 10202 (sparseMask 0x10305b306eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq887 r) rfl
  let h2 := neg h (eq731 r) rfl
  r.q.route 6 4 7 h0 h1 h2

theorem seed10204 (r : Model) : Yes (asgn r) (seeds 10204) :=
  moveClause r 10204 (sparseMask 0xf118f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3337 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed10205 (r : Model) : Yes (asgn r) (seeds 10205) :=
  moveClause r 10205 (sparseMask 0x15018f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3337 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.1

theorem seed10206 (r : Model) : Yes (asgn r) (seeds 10206) :=
  moveClause r 10206 (sparseMask 0x18418f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3337 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed10207 (r : Model) : Yes (asgn r) (seeds 10207) :=
  moveClause r 10207 (sparseMask 0xf2014f018318fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq3337 r) rfl
  let h1 := pos h (eq122 r) rfl
  let h2 := neg h (eq169 r) rfl
  let h3 := neg h (eq195 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed10208 (r : Model) : Yes (asgn r) (seeds 10208) :=
  moveClause r 10208 (sparseMask 0xf518fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3338 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed10209 (r : Model) : Yes (asgn r) (seeds 10209) :=
  moveClause r 10209 (sparseMask 0x15418fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3338 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.1

theorem seed10210 (r : Model) : Yes (asgn r) (seeds 10210) :=
  moveClause r 10210 (sparseMask 0x18818fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3338 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed10211 (r : Model) : Yes (asgn r) (seeds 10211) :=
  moveClause r 10211 (sparseMask 0xf918fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3339 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed10212 (r : Model) : Yes (asgn r) (seeds 10212) :=
  moveClause r 10212 (sparseMask 0x15818fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3339 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed10213 (r : Model) : Yes (asgn r) (seeds 10213) :=
  moveClause r 10213 (sparseMask 0x18c18fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3339 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed10215 (r : Model) : Yes (asgn r) (seeds 10215) :=
  moveClause r 10215 (sparseMask 0xf20103014f) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := pos h (eq122 r) rfl
  h2 ((r.q.mono 6 4 8 h0 h1))

theorem seed10216 (r : Model) : Yes (asgn r) (seeds 10216) :=
  moveClause r 10216 (sparseMask 0x10305c906f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq890 r) rfl
  let h2 := neg h (eq742 r) rfl
  r.q.route 6 4 8 h0 h1 h2

theorem seed10217 (r : Model) : Yes (asgn r) (seeds 10217) :=
  moveClause r 10217 (sparseMask 0x519059b0783) (by decide +kernel) fun h =>
  let h0 := neg h (eq719 r) rfl
  let h1 := neg h (eq654 r) rfl
  let h2 := neg h (eq963 r) rfl
  r.q.triangle 6 4 8 h0 h1 h2

theorem seed10219 (r : Model) : Yes (asgn r) (seeds 10219) :=
  moveClause r 10219 (sparseMask 0xf518ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3340 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed10220 (r : Model) : Yes (asgn r) (seeds 10220) :=
  moveClause r 10220 (sparseMask 0x15418ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3340 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.1

theorem seed10221 (r : Model) : Yes (asgn r) (seeds 10221) :=
  moveClause r 10221 (sparseMask 0x1a418ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3340 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed10222 (r : Model) : Yes (asgn r) (seeds 10222) :=
  moveClause r 10222 (sparseMask 0xf91901) (by decide +kernel) fun h =>
  let h0 := neg h (eq3341 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed10223 (r : Model) : Yes (asgn r) (seeds 10223) :=
  moveClause r 10223 (sparseMask 0x1581901) (by decide +kernel) fun h =>
  let h0 := neg h (eq3341 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed10224 (r : Model) : Yes (asgn r) (seeds 10224) :=
  moveClause r 10224 (sparseMask 0x1a81901) (by decide +kernel) fun h =>
  let h0 := neg h (eq3341 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed10226 (r : Model) : Yes (asgn r) (seeds 10226) :=
  moveClause r 10226 (sparseMask 0xf601030153) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq124 r) rfl
  h2 ((r.q.mono 6 4 9 h0 h1))

theorem seed10227 (r : Model) : Yes (asgn r) (seeds 10227) :=
  moveClause r 10227 (sparseMask 0x10305dd06f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq893 r) rfl
  let h2 := neg h (eq752 r) rfl
  r.q.route 6 4 9 h0 h1 h2

theorem seed10228 (r : Model) : Yes (asgn r) (seeds 10228) :=
  moveClause r 10228 (sparseMask 0x51f059b0793) (by decide +kernel) fun h =>
  let h0 := neg h (eq719 r) rfl
  let h1 := neg h (eq657 r) rfl
  let h2 := neg h (eq971 r) rfl
  r.q.triangle 6 4 9 h0 h1 h2

theorem seed10230 (r : Model) : Yes (asgn r) (seeds 10230) :=
  moveClause r 10230 (sparseMask 0xf91903) (by decide +kernel) fun h =>
  let h0 := neg h (eq3342 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed10231 (r : Model) : Yes (asgn r) (seeds 10231) :=
  moveClause r 10231 (sparseMask 0x1581903) (by decide +kernel) fun h =>
  let h0 := neg h (eq3342 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed10232 (r : Model) : Yes (asgn r) (seeds 10232) :=
  moveClause r 10232 (sparseMask 0x1be1903) (by decide +kernel) fun h =>
  let h0 := neg h (eq3342 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed10234 (r : Model) : Yes (asgn r) (seeds 10234) :=
  moveClause r 10234 (sparseMask 0xfa01030157) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq126 r) rfl
  h2 ((r.q.mono 6 4 10 h0 h1))

theorem seed10235 (r : Model) : Yes (asgn r) (seeds 10235) :=
  moveClause r 10235 (sparseMask 0x10305ed06fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq896 r) rfl
  let h2 := neg h (eq760 r) rfl
  r.q.route 6 4 10 h0 h1 h2

theorem seed10238 (r : Model) : Yes (asgn r) (seeds 10238) :=
  moveClause r 10238 (sparseMask 0x3000390131) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq30 r) rfl
  let h2 := pos h (eq25 r) rfl
  h2 (swap r 5 0 (r.q.mono 6 5 0 h0 (swap r 0 6 h1)))

theorem seed10239 (r : Model) : Yes (asgn r) (seeds 10239) :=
  moveClause r 10239 (sparseMask 0x3101310147) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq165 r) rfl
  let h2 := neg h (eq26 r) rfl
  r.q.route 6 5 0 h0 h1 h2

theorem seed10241 (r : Model) : Yes (asgn r) (seeds 10241) :=
  moveClause r 10241 (sparseMask 0x141905) (by decide +kernel) fun h =>
  let h0 := neg h (eq3343 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed10242 (r : Model) : Yes (asgn r) (seeds 10242) :=
  moveClause r 10242 (sparseMask 0x14c1905) (by decide +kernel) fun h =>
  let h0 := neg h (eq3343 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10243 (r : Model) : Yes (asgn r) (seeds 10243) :=
  moveClause r 10243 (sparseMask 0x1a1907) (by decide +kernel) fun h =>
  let h0 := neg h (eq3344 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed10244 (r : Model) : Yes (asgn r) (seeds 10244) :=
  moveClause r 10244 (sparseMask 0x1501907) (by decide +kernel) fun h =>
  let h0 := neg h (eq3344 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10245 (r : Model) : Yes (asgn r) (seeds 10245) :=
  moveClause r 10245 (sparseMask 0x1271909) (by decide +kernel) fun h =>
  let h0 := neg h (eq3345 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed10246 (r : Model) : Yes (asgn r) (seeds 10246) :=
  moveClause r 10246 (sparseMask 0x201909) (by decide +kernel) fun h =>
  let h0 := neg h (eq3345 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed10247 (r : Model) : Yes (asgn r) (seeds 10247) :=
  moveClause r 10247 (sparseMask 0x1541909) (by decide +kernel) fun h =>
  let h0 := neg h (eq3345 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10248 (r : Model) : Yes (asgn r) (seeds 10248) :=
  moveClause r 10248 (sparseMask 0x12b190b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3346 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed10249 (r : Model) : Yes (asgn r) (seeds 10249) :=
  moveClause r 10249 (sparseMask 0x158190b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3346 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10251 (r : Model) : Yes (asgn r) (seeds 10251) :=
  moveClause r 10251 (sparseMask 0xa000f0131) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq9 r) rfl
  let h2 := pos h (eq6 r) rfl
  h2 (swap r 5 1 (r.q.mono 6 5 1 h0 (swap r 1 6 h1)))

theorem seed10252 (r : Model) : Yes (asgn r) (seeds 10252) :=
  moveClause r 10252 (sparseMask 0x13101dd0283) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq323 r) rfl
  let h2 := neg h (eq240 r) rfl
  r.q.route 6 5 1 h0 h1 h2

theorem seed10253 (r : Model) : Yes (asgn r) (seeds 10253) :=
  moveClause r 10253 (sparseMask 0x1e302690687) (by decide +kernel) fun h =>
  let h0 := neg h (eq837 r) rfl
  let h1 := neg h (eq310 r) rfl
  let h2 := neg h (eq243 r) rfl
  r.q.triangle 6 5 1 h0 h1 h2

theorem seed10255 (r : Model) : Yes (asgn r) (seeds 10255) :=
  moveClause r 10255 (sparseMask 0x42190d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3347 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed10256 (r : Model) : Yes (asgn r) (seeds 10256) :=
  moveClause r 10256 (sparseMask 0x14c190d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3347 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10257 (r : Model) : Yes (asgn r) (seeds 10257) :=
  moveClause r 10257 (sparseMask 0x123190f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3348 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed10258 (r : Model) : Yes (asgn r) (seeds 10258) :=
  moveClause r 10258 (sparseMask 0x4c190f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3348 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed10259 (r : Model) : Yes (asgn r) (seeds 10259) :=
  moveClause r 10259 (sparseMask 0x150190f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3348 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
