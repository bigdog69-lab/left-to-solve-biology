import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed12060 (r : Model) : Yes (asgn r) (seeds 12060) :=
  moveClause r 12060 (sparseMask 0x1141d81) (by decide +kernel) fun h =>
  let h0 := neg h (eq3948 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed12061 (r : Model) : Yes (asgn r) (seeds 12061) :=
  moveClause r 12061 (sparseMask 0x19e1d81) (by decide +kernel) fun h =>
  let h0 := neg h (eq3948 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12063 (r : Model) : Yes (asgn r) (seeds 12063) :=
  moveClause r 12063 (sparseMask 0x131013a0161) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := pos h (eq158 r) rfl
  h2 (r.q.trans 8 6 5 h0 h1)

theorem seed12064 (r : Model) : Yes (asgn r) (seeds 12064) :=
  moveClause r 12064 (sparseMask 0x11c01230161) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq147 r) rfl
  let h2 := pos h (eq143 r) rfl
  h2 (swap r 6 5 (r.q.mono 8 6 5 h0 (swap r 5 8 h1)))

theorem seed12065 (r : Model) : Yes (asgn r) (seeds 12065) :=
  moveClause r 12065 (sparseMask 0x161060706b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq858 r) rfl
  let h2 := neg h (eq773 r) rfl
  r.q.route 8 6 5 h0 h1 h2

theorem seed12067 (r : Model) : Yes (asgn r) (seeds 12067) :=
  moveClause r 12067 (sparseMask 0x1761d83) (by decide +kernel) fun h =>
  let h0 := neg h (eq3949 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed12068 (r : Model) : Yes (asgn r) (seeds 12068) :=
  moveClause r 12068 (sparseMask 0x13e1d85) (by decide +kernel) fun h =>
  let h0 := neg h (eq3950 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed12069 (r : Model) : Yes (asgn r) (seeds 12069) :=
  moveClause r 12069 (sparseMask 0x19a1d85) (by decide +kernel) fun h =>
  let h0 := neg h (eq3950 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12070 (r : Model) : Yes (asgn r) (seeds 12070) :=
  moveClause r 12070 (sparseMask 0x1421d87) (by decide +kernel) fun h =>
  let h0 := neg h (eq3951 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed12071 (r : Model) : Yes (asgn r) (seeds 12071) :=
  moveClause r 12071 (sparseMask 0x19e1d87) (by decide +kernel) fun h =>
  let h0 := neg h (eq3951 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12073 (r : Model) : Yes (asgn r) (seeds 12073) :=
  moveClause r 12073 (sparseMask 0x14c01610175) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq188 r) rfl
  let h2 := pos h (eq167 r) rfl
  h2 ((r.q.mono 8 6 7 h0 (swap r 7 8 h1)))

theorem seed12075 (r : Model) : Yes (asgn r) (seeds 12075) :=
  moveClause r 12075 (sparseMask 0x1881d89) (by decide +kernel) fun h =>
  let h0 := neg h (eq3952 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.1

theorem seed12076 (r : Model) : Yes (asgn r) (seeds 12076) :=
  moveClause r 12076 (sparseMask 0x19a1d89) (by decide +kernel) fun h =>
  let h0 := neg h (eq3952 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12077 (r : Model) : Yes (asgn r) (seeds 12077) :=
  moveClause r 12077 (sparseMask 0x19e1d8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3953 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12079 (r : Model) : Yes (asgn r) (seeds 12079) :=
  moveClause r 12079 (sparseMask 0x15401610199) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq171 r) rfl
  h2 ((r.q.mono 8 6 9 h0 h1))

theorem seed12080 (r : Model) : Yes (asgn r) (seeds 12080) :=
  moveClause r 12080 (sparseMask 0x16107930871) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1082 r) rfl
  let h2 := neg h (eq971 r) rfl
  r.q.route 8 6 9 h0 h1 h2

theorem seed12082 (r : Model) : Yes (asgn r) (seeds 12082) :=
  moveClause r 12082 (sparseMask 0x19e1d8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3954 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.1

theorem seed12083 (r : Model) : Yes (asgn r) (seeds 12083) :=
  moveClause r 12083 (sparseMask 0x1be1d8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3954 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed12085 (r : Model) : Yes (asgn r) (seeds 12085) :=
  moveClause r 12085 (sparseMask 0x1580161019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq173 r) rfl
  h2 ((r.q.mono 8 6 10 h0 h1))

theorem seed12086 (r : Model) : Yes (asgn r) (seeds 12086) :=
  moveClause r 12086 (sparseMask 0x161079f0877) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq977 r) rfl
  r.q.route 8 6 10 h0 h1 h2

theorem seed12089 (r : Model) : Yes (asgn r) (seeds 12089) :=
  moveClause r 12089 (sparseMask 0x44004d0183) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq40 r) rfl
  let h2 := pos h (eq35 r) rfl
  h2 (swap r 7 0 (r.q.mono 8 7 0 h0 (swap r 0 8 h1)))

theorem seed12090 (r : Model) : Yes (asgn r) (seeds 12090) :=
  moveClause r 12090 (sparseMask 0x4501830191) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq202 r) rfl
  let h2 := neg h (eq36 r) rfl
  r.q.route 8 7 0 h0 h1 h2

theorem seed12092 (r : Model) : Yes (asgn r) (seeds 12092) :=
  moveClause r 12092 (sparseMask 0x81d8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3955 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed12093 (r : Model) : Yes (asgn r) (seeds 12093) :=
  moveClause r 12093 (sparseMask 0xe1d91) (by decide +kernel) fun h =>
  let h0 := neg h (eq3956 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed12094 (r : Model) : Yes (asgn r) (seeds 12094) :=
  moveClause r 12094 (sparseMask 0x19a1d93) (by decide +kernel) fun h =>
  let h0 := neg h (eq3957 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12095 (r : Model) : Yes (asgn r) (seeds 12095) :=
  moveClause r 12095 (sparseMask 0x19e1d95) (by decide +kernel) fun h =>
  let h0 := neg h (eq3958 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12097 (r : Model) : Yes (asgn r) (seeds 12097) :=
  moveClause r 12097 (sparseMask 0x41004c0183) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := pos h (eq39 r) rfl
  h2 (r.q.trans 8 7 1 h0 h1)

theorem seed12098 (r : Model) : Yes (asgn r) (seeds 12098) :=
  moveClause r 12098 (sparseMask 0x16001b0183) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq15 r) rfl
  let h2 := pos h (eq12 r) rfl
  h2 (swap r 7 1 (r.q.mono 8 7 1 h0 (swap r 1 8 h1)))

theorem seed12099 (r : Model) : Yes (asgn r) (seeds 12099) :=
  moveClause r 12099 (sparseMask 0x18301e902b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq346 r) rfl
  let h2 := neg h (eq246 r) rfl
  r.q.route 8 7 1 h0 h1 h2

theorem seed12101 (r : Model) : Yes (asgn r) (seeds 12101) :=
  moveClause r 12101 (sparseMask 0x2e1d97) (by decide +kernel) fun h =>
  let h0 := neg h (eq3959 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed12102 (r : Model) : Yes (asgn r) (seeds 12102) :=
  moveClause r 12102 (sparseMask 0x381d99) (by decide +kernel) fun h =>
  let h0 := neg h (eq3960 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed12103 (r : Model) : Yes (asgn r) (seeds 12103) :=
  moveClause r 12103 (sparseMask 0x1791d9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3961 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed12104 (r : Model) : Yes (asgn r) (seeds 12104) :=
  moveClause r 12104 (sparseMask 0x19a1d9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3961 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12105 (r : Model) : Yes (asgn r) (seeds 12105) :=
  moveClause r 12105 (sparseMask 0x601d9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3962 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed12106 (r : Model) : Yes (asgn r) (seeds 12106) :=
  moveClause r 12106 (sparseMask 0x19e1d9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3962 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12108 (r : Model) : Yes (asgn r) (seeds 12108) :=
  moveClause r 12108 (sparseMask 0x9300980183) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := pos h (eq77 r) rfl
  h2 (r.q.trans 8 7 2 h0 h1)

theorem seed12109 (r : Model) : Yes (asgn r) (seeds 12109) :=
  moveClause r 12109 (sparseMask 0x7a007d0183) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq64 r) rfl
  let h2 := pos h (eq62 r) rfl
  h2 (swap r 7 2 (r.q.mono 8 7 2 h0 (swap r 2 8 h1)))

theorem seed12110 (r : Model) : Yes (asgn r) (seeds 12110) :=
  moveClause r 12110 (sparseMask 0x18302fd03bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq481 r) rfl
  let h2 := neg h (eq384 r) rfl
  r.q.route 8 7 2 h0 h1 h2

theorem seed12112 (r : Model) : Yes (asgn r) (seeds 12112) :=
  moveClause r 12112 (sparseMask 0xcd00d20183) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := pos h (eq106 r) rfl
  h2 (r.q.trans 8 7 3 h0 h1)

theorem seed12113 (r : Model) : Yes (asgn r) (seeds 12113) :=
  moveClause r 12113 (sparseMask 0xb400b70183) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq93 r) rfl
  let h2 := pos h (eq91 r) rfl
  h2 (swap r 7 3 (r.q.mono 8 7 3 h0 (swap r 3 8 h1)))

theorem seed12114 (r : Model) : Yes (asgn r) (seeds 12114) :=
  moveClause r 12114 (sparseMask 0x183040b04c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq519 r) rfl
  r.q.route 8 7 3 h0 h1 h2

theorem seed12116 (r : Model) : Yes (asgn r) (seeds 12116) :=
  moveClause r 12116 (sparseMask 0xc61d9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3967 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed12117 (r : Model) : Yes (asgn r) (seeds 12117) :=
  moveClause r 12117 (sparseMask 0x1241d9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3967 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed12118 (r : Model) : Yes (asgn r) (seeds 12118) :=
  moveClause r 12118 (sparseMask 0x14b1da1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3968 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed12119 (r : Model) : Yes (asgn r) (seeds 12119) :=
  moveClause r 12119 (sparseMask 0xca1da1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3968 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed12120 (r : Model) : Yes (asgn r) (seeds 12120) :=
  moveClause r 12120 (sparseMask 0x1501da1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3968 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed12121 (r : Model) : Yes (asgn r) (seeds 12121) :=
  moveClause r 12121 (sparseMask 0x19a1da3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3969 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12122 (r : Model) : Yes (asgn r) (seeds 12122) :=
  moveClause r 12122 (sparseMask 0x19e1da5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3970 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12124 (r : Model) : Yes (asgn r) (seeds 12124) :=
  moveClause r 12124 (sparseMask 0x107010c0183) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := pos h (eq135 r) rfl
  h2 (r.q.trans 8 7 4 h0 h1)

theorem seed12125 (r : Model) : Yes (asgn r) (seeds 12125) :=
  moveClause r 12125 (sparseMask 0xee00f10183) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq122 r) rfl
  let h2 := pos h (eq120 r) rfl
  h2 (swap r 7 4 (r.q.mono 8 7 4 h0 (swap r 4 8 h1)))

theorem seed12126 (r : Model) : Yes (asgn r) (seeds 12126) :=
  moveClause r 12126 (sparseMask 0x183051305c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq742 r) rfl
  let h2 := neg h (eq651 r) rfl
  r.q.route 8 7 4 h0 h1 h2

theorem seed12128 (r : Model) : Yes (asgn r) (seeds 12128) :=
  moveClause r 12128 (sparseMask 0x1241da7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3971 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed12129 (r : Model) : Yes (asgn r) (seeds 12129) :=
  moveClause r 12129 (sparseMask 0x14b1da9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3972 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed12130 (r : Model) : Yes (asgn r) (seeds 12130) :=
  moveClause r 12130 (sparseMask 0x1041da9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3972 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed12131 (r : Model) : Yes (asgn r) (seeds 12131) :=
  moveClause r 12131 (sparseMask 0x19a1dab) (by decide +kernel) fun h =>
  let h0 := neg h (eq3973 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12132 (r : Model) : Yes (asgn r) (seeds 12132) :=
  moveClause r 12132 (sparseMask 0x19e1dad) (by decide +kernel) fun h =>
  let h0 := neg h (eq3974 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12134 (r : Model) : Yes (asgn r) (seeds 12134) :=
  moveClause r 12134 (sparseMask 0x135013a0183) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := pos h (eq158 r) rfl
  h2 (r.q.trans 8 7 5 h0 h1)

theorem seed12135 (r : Model) : Yes (asgn r) (seeds 12135) :=
  moveClause r 12135 (sparseMask 0x12001230183) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq147 r) rfl
  let h2 := pos h (eq145 r) rfl
  h2 (swap r 7 5 (r.q.mono 8 7 5 h0 (swap r 5 8 h1)))

theorem seed12136 (r : Model) : Yes (asgn r) (seeds 12136) :=
  moveClause r 12136 (sparseMask 0x183060d06b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq858 r) rfl
  let h2 := neg h (eq776 r) rfl
  r.q.route 8 7 5 h0 h1 h2

theorem seed12138 (r : Model) : Yes (asgn r) (seeds 12138) :=
  moveClause r 12138 (sparseMask 0x1501daf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3975 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed12139 (r : Model) : Yes (asgn r) (seeds 12139) :=
  moveClause r 12139 (sparseMask 0x19a1db1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3976 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12140 (r : Model) : Yes (asgn r) (seeds 12140) :=
  moveClause r 12140 (sparseMask 0x19e1db3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3977 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12142 (r : Model) : Yes (asgn r) (seeds 12142) :=
  moveClause r 12142 (sparseMask 0x15d01620183) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := pos h (eq178 r) rfl
  h2 (r.q.trans 8 7 6 h0 h1)

theorem seed12143 (r : Model) : Yes (asgn r) (seeds 12143) :=
  moveClause r 12143 (sparseMask 0x14c014f0183) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := pos h (eq167 r) rfl
  h2 (swap r 7 6 (r.q.mono 8 7 6 h0 (swap r 6 8 h1)))

theorem seed12144 (r : Model) : Yes (asgn r) (seeds 12144) :=
  moveClause r 12144 (sparseMask 0x18306eb0783) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq963 r) rfl
  let h2 := neg h (eq887 r) rfl
  r.q.route 8 7 6 h0 h1 h2

theorem seed12145 (r : Model) : Yes (asgn r) (seeds 12145) :=
  moveClause r 12145 (sparseMask 0x6f10771083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1057 r) rfl
  let h1 := neg h (eq954 r) rfl
  let h2 := neg h (eq890 r) rfl
  r.q.triangle 8 7 6 h0 h1 h2

theorem seed12147 (r : Model) : Yes (asgn r) (seeds 12147) :=
  moveClause r 12147 (sparseMask 0x1661db5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3978 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed12148 (r : Model) : Yes (asgn r) (seeds 12148) :=
  moveClause r 12148 (sparseMask 0x19a1db5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3978 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12149 (r : Model) : Yes (asgn r) (seeds 12149) :=
  moveClause r 12149 (sparseMask 0x16a1db7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3979 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed12150 (r : Model) : Yes (asgn r) (seeds 12150) :=
  moveClause r 12150 (sparseMask 0x19e1db7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3979 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12152 (r : Model) : Yes (asgn r) (seeds 12152) :=
  moveClause r 12152 (sparseMask 0x17a01830199) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq190 r) rfl
  h2 ((r.q.mono 8 7 9 h0 h1))

theorem seed12153 (r : Model) : Yes (asgn r) (seeds 12153) :=
  moveClause r 12153 (sparseMask 0x183084d0871) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1082 r) rfl
  let h2 := neg h (eq1064 r) rfl
  r.q.route 8 7 9 h0 h1 h2

theorem seed12155 (r : Model) : Yes (asgn r) (seeds 12155) :=
  moveClause r 12155 (sparseMask 0x19e1db9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3980 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.1

theorem seed12157 (r : Model) : Yes (asgn r) (seeds 12157) :=
  moveClause r 12157 (sparseMask 0x17e0183019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq192 r) rfl
  h2 ((r.q.mono 8 7 10 h0 h1))

theorem seed12158 (r : Model) : Yes (asgn r) (seeds 12158) :=
  moveClause r 12158 (sparseMask 0x18308570877) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq1069 r) rfl
  r.q.route 8 7 10 h0 h1 h2

theorem seed12162 (r : Model) : Yes (asgn r) (seeds 12162) :=
  moveClause r 12162 (sparseMask 0x81dbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3981 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed12163 (r : Model) : Yes (asgn r) (seeds 12163) :=
  moveClause r 12163 (sparseMask 0xe1dbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3982 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed12164 (r : Model) : Yes (asgn r) (seeds 12164) :=
  moveClause r 12164 (sparseMask 0x141dbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3983 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed12165 (r : Model) : Yes (asgn r) (seeds 12165) :=
  moveClause r 12165 (sparseMask 0x1b71dc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3984 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed12166 (r : Model) : Yes (asgn r) (seeds 12166) :=
  moveClause r 12166 (sparseMask 0x261dc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3984 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed12168 (r : Model) : Yes (asgn r) (seeds 12168) :=
  moveClause r 12168 (sparseMask 0x1ef02c50871) (by decide +kernel) fun h =>
  let h0 := neg h (eq1082 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq249 r) rfl
  r.q.triangle 8 9 1 h0 h1 h2

theorem seed12169 (r : Model) : Yes (asgn r) (seeds 12169) :=
  moveClause r 12169 (sparseMask 0x30303d30871) (by decide +kernel) fun h =>
  let h0 := neg h (eq1082 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq387 r) rfl
  r.q.triangle 8 9 2 h0 h1 h2

theorem seed12171 (r : Model) : Yes (asgn r) (seeds 12171) :=
  moveClause r 12171 (sparseMask 0x8c1dc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3989 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed12172 (r : Model) : Yes (asgn r) (seeds 12172) :=
  moveClause r 12172 (sparseMask 0x901dc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3990 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed12173 (r : Model) : Yes (asgn r) (seeds 12173) :=
  moveClause r 12173 (sparseMask 0x941dc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3991 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed12174 (r : Model) : Yes (asgn r) (seeds 12174) :=
  moveClause r 12174 (sparseMask 0x19e1dc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3992 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12176 (r : Model) : Yes (asgn r) (seeds 12176) :=
  moveClause r 12176 (sparseMask 0x41104db0871) (by decide +kernel) fun h =>
  let h0 := neg h (eq1082 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq522 r) rfl
  r.q.triangle 8 9 3 h0 h1 h2

theorem seed12178 (r : Model) : Yes (asgn r) (seeds 12178) :=
  moveClause r 12178 (sparseMask 0x1271dcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3993 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed12179 (r : Model) : Yes (asgn r) (seeds 12179) :=
  moveClause r 12179 (sparseMask 0xc61dcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3993 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed12180 (r : Model) : Yes (asgn r) (seeds 12180) :=
  moveClause r 12180 (sparseMask 0xca1dcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3994 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed12181 (r : Model) : Yes (asgn r) (seeds 12181) :=
  moveClause r 12181 (sparseMask 0x1501dcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3994 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed12182 (r : Model) : Yes (asgn r) (seeds 12182) :=
  moveClause r 12182 (sparseMask 0xce1dcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3995 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed12183 (r : Model) : Yes (asgn r) (seeds 12183) :=
  moveClause r 12183 (sparseMask 0x1761dcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3995 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed12184 (r : Model) : Yes (asgn r) (seeds 12184) :=
  moveClause r 12184 (sparseMask 0xda1dd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3996 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed12185 (r : Model) : Yes (asgn r) (seeds 12185) :=
  moveClause r 12185 (sparseMask 0x19e1dd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3996 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12188 (r : Model) : Yes (asgn r) (seeds 12188) :=
  moveClause r 12188 (sparseMask 0x1001dd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3997 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed12189 (r : Model) : Yes (asgn r) (seeds 12189) :=
  moveClause r 12189 (sparseMask 0x1241dd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3997 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed12190 (r : Model) : Yes (asgn r) (seeds 12190) :=
  moveClause r 12190 (sparseMask 0x1041dd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3998 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed12191 (r : Model) : Yes (asgn r) (seeds 12191) :=
  moveClause r 12191 (sparseMask 0x1501dd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3998 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed12192 (r : Model) : Yes (asgn r) (seeds 12192) :=
  moveClause r 12192 (sparseMask 0x1081dd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3999 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed12193 (r : Model) : Yes (asgn r) (seeds 12193) :=
  moveClause r 12193 (sparseMask 0x1761dd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3999 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed12194 (r : Model) : Yes (asgn r) (seeds 12194) :=
  moveClause r 12194 (sparseMask 0x1b71dd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4000 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed12195 (r : Model) : Yes (asgn r) (seeds 12195) :=
  moveClause r 12195 (sparseMask 0x1141dd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4000 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed12196 (r : Model) : Yes (asgn r) (seeds 12196) :=
  moveClause r 12196 (sparseMask 0x19e1dd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4000 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12200 (r : Model) : Yes (asgn r) (seeds 12200) :=
  moveClause r 12200 (sparseMask 0x15e1ddb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4004 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed12201 (r : Model) : Yes (asgn r) (seeds 12201) :=
  moveClause r 12201 (sparseMask 0x1761ddb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4004 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed12202 (r : Model) : Yes (asgn r) (seeds 12202) :=
  moveClause r 12202 (sparseMask 0x19e1ddd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4005 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12205 (r : Model) : Yes (asgn r) (seeds 12205) :=
  moveClause r 12205 (sparseMask 0x19e1ddf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4006 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12207 (r : Model) : Yes (asgn r) (seeds 12207) :=
  moveClause r 12207 (sparseMask 0x87108f7090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1082 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq1149 r) rfl
  r.q.triangle 8 9 10 h0 h1 h2

theorem seed12212 (r : Model) : Yes (asgn r) (seeds 12212) :=
  moveClause r 12212 (sparseMask 0x2e1de1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4011 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed12213 (r : Model) : Yes (asgn r) (seeds 12213) :=
  moveClause r 12213 (sparseMask 0x381de3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4012 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed12214 (r : Model) : Yes (asgn r) (seeds 12214) :=
  moveClause r 12214 (sparseMask 0x421de5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4013 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed12215 (r : Model) : Yes (asgn r) (seeds 12215) :=
  moveClause r 12215 (sparseMask 0x1b71de7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4014 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed12216 (r : Model) : Yes (asgn r) (seeds 12216) :=
  moveClause r 12216 (sparseMask 0x19a1de7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4014 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12219 (r : Model) : Yes (asgn r) (seeds 12219) :=
  moveClause r 12219 (sparseMask 0x8c1de9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4015 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed12220 (r : Model) : Yes (asgn r) (seeds 12220) :=
  moveClause r 12220 (sparseMask 0x1241de9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4015 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed12221 (r : Model) : Yes (asgn r) (seeds 12221) :=
  moveClause r 12221 (sparseMask 0x901deb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4016 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed12222 (r : Model) : Yes (asgn r) (seeds 12222) :=
  moveClause r 12222 (sparseMask 0x1501deb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4016 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed12223 (r : Model) : Yes (asgn r) (seeds 12223) :=
  moveClause r 12223 (sparseMask 0x1761ded) (by decide +kernel) fun h =>
  let h0 := neg h (eq4017 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed12224 (r : Model) : Yes (asgn r) (seeds 12224) :=
  moveClause r 12224 (sparseMask 0x9c1def) (by decide +kernel) fun h =>
  let h0 := neg h (eq4018 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed12225 (r : Model) : Yes (asgn r) (seeds 12225) :=
  moveClause r 12225 (sparseMask 0x19a1def) (by decide +kernel) fun h =>
  let h0 := neg h (eq4018 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12227 (r : Model) : Yes (asgn r) (seeds 12227) :=
  moveClause r 12227 (sparseMask 0x41104eb0877) (by decide +kernel) fun h =>
  let h0 := neg h (eq1085 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq522 r) rfl
  r.q.triangle 8 10 3 h0 h1 h2

theorem seed12229 (r : Model) : Yes (asgn r) (seeds 12229) :=
  moveClause r 12229 (sparseMask 0xc61df1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4019 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed12230 (r : Model) : Yes (asgn r) (seeds 12230) :=
  moveClause r 12230 (sparseMask 0x1241df1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4019 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed12231 (r : Model) : Yes (asgn r) (seeds 12231) :=
  moveClause r 12231 (sparseMask 0x1501df3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4020 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed12232 (r : Model) : Yes (asgn r) (seeds 12232) :=
  moveClause r 12232 (sparseMask 0x1761df5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4021 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed12233 (r : Model) : Yes (asgn r) (seeds 12233) :=
  moveClause r 12233 (sparseMask 0x19a1df7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4022 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12236 (r : Model) : Yes (asgn r) (seeds 12236) :=
  moveClause r 12236 (sparseMask 0x12b1df9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4023 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed12237 (r : Model) : Yes (asgn r) (seeds 12237) :=
  moveClause r 12237 (sparseMask 0x1001df9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4023 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed12238 (r : Model) : Yes (asgn r) (seeds 12238) :=
  moveClause r 12238 (sparseMask 0x1241df9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4023 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed12239 (r : Model) : Yes (asgn r) (seeds 12239) :=
  moveClause r 12239 (sparseMask 0x1041dfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4024 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

end ElevenFiveSAT
