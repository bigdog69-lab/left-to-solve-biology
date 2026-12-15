import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed12960 (r : Model) : Yes (asgn r) (seeds 12960) :=
  moveClause r 12960 (sparseMask 0x4100560187) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := pos h (eq44 r) rfl
  h2 (r.q.trans 9 7 1 h0 h1)

theorem seed12961 (r : Model) : Yes (asgn r) (seeds 12961) :=
  moveClause r 12961 (sparseMask 0x1600210187) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := pos h (eq12 r) rfl
  h2 (swap r 7 1 (r.q.mono 9 7 1 h0 (swap r 1 9 h1)))

theorem seed12962 (r : Model) : Yes (asgn r) (seeds 12962) :=
  moveClause r 12962 (sparseMask 0x18701e902c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq246 r) rfl
  r.q.route 9 7 1 h0 h1 h2

theorem seed12964 (r : Model) : Yes (asgn r) (seeds 12964) :=
  moveClause r 12964 (sparseMask 0x2e1f9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4239 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed12965 (r : Model) : Yes (asgn r) (seeds 12965) :=
  moveClause r 12965 (sparseMask 0x381f9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4240 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed12966 (r : Model) : Yes (asgn r) (seeds 12966) :=
  moveClause r 12966 (sparseMask 0x19a1fa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4241 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12967 (r : Model) : Yes (asgn r) (seeds 12967) :=
  moveClause r 12967 (sparseMask 0x1b81fa3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4242 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12969 (r : Model) : Yes (asgn r) (seeds 12969) :=
  moveClause r 12969 (sparseMask 0x93009c0187) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := pos h (eq79 r) rfl
  h2 (r.q.trans 9 7 2 h0 h1)

theorem seed12970 (r : Model) : Yes (asgn r) (seeds 12970) :=
  moveClause r 12970 (sparseMask 0x7a00810187) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := pos h (eq62 r) rfl
  h2 (swap r 7 2 (r.q.mono 9 7 2 h0 (swap r 2 9 h1)))

theorem seed12971 (r : Model) : Yes (asgn r) (seeds 12971) :=
  moveClause r 12971 (sparseMask 0x18702fd03d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq384 r) rfl
  r.q.route 9 7 2 h0 h1 h2

theorem seed12973 (r : Model) : Yes (asgn r) (seeds 12973) :=
  moveClause r 12973 (sparseMask 0x8c1fa5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4243 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed12974 (r : Model) : Yes (asgn r) (seeds 12974) :=
  moveClause r 12974 (sparseMask 0x901fa7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4244 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed12975 (r : Model) : Yes (asgn r) (seeds 12975) :=
  moveClause r 12975 (sparseMask 0x1541fa7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4244 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12976 (r : Model) : Yes (asgn r) (seeds 12976) :=
  moveClause r 12976 (sparseMask 0x981fa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4245 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed12977 (r : Model) : Yes (asgn r) (seeds 12977) :=
  moveClause r 12977 (sparseMask 0x19a1fa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4245 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12978 (r : Model) : Yes (asgn r) (seeds 12978) :=
  moveClause r 12978 (sparseMask 0x1b81fab) (by decide +kernel) fun h =>
  let h0 := neg h (eq4246 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12980 (r : Model) : Yes (asgn r) (seeds 12980) :=
  moveClause r 12980 (sparseMask 0xcd00d60187) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := pos h (eq108 r) rfl
  h2 (r.q.trans 9 7 3 h0 h1)

theorem seed12981 (r : Model) : Yes (asgn r) (seeds 12981) :=
  moveClause r 12981 (sparseMask 0xb400bb0187) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq95 r) rfl
  let h2 := pos h (eq91 r) rfl
  h2 (swap r 7 3 (r.q.mono 9 7 3 h0 (swap r 3 9 h1)))

theorem seed12982 (r : Model) : Yes (asgn r) (seeds 12982) :=
  moveClause r 12982 (sparseMask 0x187040b04db) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq519 r) rfl
  r.q.route 9 7 3 h0 h1 h2

theorem seed12984 (r : Model) : Yes (asgn r) (seeds 12984) :=
  moveClause r 12984 (sparseMask 0xc61fad) (by decide +kernel) fun h =>
  let h0 := neg h (eq4247 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed12985 (r : Model) : Yes (asgn r) (seeds 12985) :=
  moveClause r 12985 (sparseMask 0x1281fad) (by decide +kernel) fun h =>
  let h0 := neg h (eq4247 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12986 (r : Model) : Yes (asgn r) (seeds 12986) :=
  moveClause r 12986 (sparseMask 0x14b1faf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4248 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed12987 (r : Model) : Yes (asgn r) (seeds 12987) :=
  moveClause r 12987 (sparseMask 0xca1faf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4248 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed12988 (r : Model) : Yes (asgn r) (seeds 12988) :=
  moveClause r 12988 (sparseMask 0x1541faf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4248 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12989 (r : Model) : Yes (asgn r) (seeds 12989) :=
  moveClause r 12989 (sparseMask 0xd21fb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4249 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed12990 (r : Model) : Yes (asgn r) (seeds 12990) :=
  moveClause r 12990 (sparseMask 0x19a1fb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4249 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12991 (r : Model) : Yes (asgn r) (seeds 12991) :=
  moveClause r 12991 (sparseMask 0x17d1fb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4250 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed12992 (r : Model) : Yes (asgn r) (seeds 12992) :=
  moveClause r 12992 (sparseMask 0xda1fb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4250 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed12993 (r : Model) : Yes (asgn r) (seeds 12993) :=
  moveClause r 12993 (sparseMask 0x1b81fb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4250 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12995 (r : Model) : Yes (asgn r) (seeds 12995) :=
  moveClause r 12995 (sparseMask 0x10701100187) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := pos h (eq137 r) rfl
  h2 (r.q.trans 9 7 4 h0 h1)

theorem seed12996 (r : Model) : Yes (asgn r) (seeds 12996) :=
  moveClause r 12996 (sparseMask 0xee00f50187) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq124 r) rfl
  let h2 := pos h (eq120 r) rfl
  h2 (swap r 7 4 (r.q.mono 9 7 4 h0 (swap r 4 9 h1)))

theorem seed12997 (r : Model) : Yes (asgn r) (seeds 12997) :=
  moveClause r 12997 (sparseMask 0x187051305dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq651 r) rfl
  r.q.route 9 7 4 h0 h1 h2

theorem seed12999 (r : Model) : Yes (asgn r) (seeds 12999) :=
  moveClause r 12999 (sparseMask 0x11f1fb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4251 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed13000 (r : Model) : Yes (asgn r) (seeds 13000) :=
  moveClause r 13000 (sparseMask 0x1001fb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4251 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed13001 (r : Model) : Yes (asgn r) (seeds 13001) :=
  moveClause r 13001 (sparseMask 0x1281fb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4251 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed13002 (r : Model) : Yes (asgn r) (seeds 13002) :=
  moveClause r 13002 (sparseMask 0x1041fb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4252 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed13003 (r : Model) : Yes (asgn r) (seeds 13003) :=
  moveClause r 13003 (sparseMask 0x1541fb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4252 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed13004 (r : Model) : Yes (asgn r) (seeds 13004) :=
  moveClause r 13004 (sparseMask 0x19a1fb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4253 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed13005 (r : Model) : Yes (asgn r) (seeds 13005) :=
  moveClause r 13005 (sparseMask 0x1141fbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4254 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed13006 (r : Model) : Yes (asgn r) (seeds 13006) :=
  moveClause r 13006 (sparseMask 0x1b81fbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4254 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13008 (r : Model) : Yes (asgn r) (seeds 13008) :=
  moveClause r 13008 (sparseMask 0x135013e0187) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := pos h (eq160 r) rfl
  h2 (r.q.trans 9 7 5 h0 h1)

theorem seed13009 (r : Model) : Yes (asgn r) (seeds 13009) :=
  moveClause r 13009 (sparseMask 0x12001270187) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := pos h (eq145 r) rfl
  h2 (swap r 7 5 (r.q.mono 9 7 5 h0 (swap r 5 9 h1)))

theorem seed13010 (r : Model) : Yes (asgn r) (seeds 13010) :=
  moveClause r 13010 (sparseMask 0x187060d06c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq867 r) rfl
  let h2 := neg h (eq776 r) rfl
  r.q.route 9 7 5 h0 h1 h2

theorem seed13012 (r : Model) : Yes (asgn r) (seeds 13012) :=
  moveClause r 13012 (sparseMask 0x1541fbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4255 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed13013 (r : Model) : Yes (asgn r) (seeds 13013) :=
  moveClause r 13013 (sparseMask 0x19a1fbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4256 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed13014 (r : Model) : Yes (asgn r) (seeds 13014) :=
  moveClause r 13014 (sparseMask 0x1b81fc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4257 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13016 (r : Model) : Yes (asgn r) (seeds 13016) :=
  moveClause r 13016 (sparseMask 0x15d01660187) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := pos h (eq180 r) rfl
  h2 (r.q.trans 9 7 6 h0 h1)

theorem seed13017 (r : Model) : Yes (asgn r) (seeds 13017) :=
  moveClause r 13017 (sparseMask 0x14c01530187) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq167 r) rfl
  h2 (swap r 7 6 (r.q.mono 9 7 6 h0 (swap r 6 9 h1)))

theorem seed13018 (r : Model) : Yes (asgn r) (seeds 13018) :=
  moveClause r 13018 (sparseMask 0x18706eb0793) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq887 r) rfl
  r.q.route 9 7 6 h0 h1 h2

theorem seed13020 (r : Model) : Yes (asgn r) (seeds 13020) :=
  moveClause r 13020 (sparseMask 0x17601870199) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq188 r) rfl
  h2 ((r.q.mono 9 7 8 h0 (swap r 8 9 h1)))

theorem seed13021 (r : Model) : Yes (asgn r) (seeds 13021) :=
  moveClause r 13021 (sparseMask 0x187083f08f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq1057 r) rfl
  r.q.route 9 7 8 h0 h1 h2

theorem seed13023 (r : Model) : Yes (asgn r) (seeds 13023) :=
  moveClause r 13023 (sparseMask 0x1a81fc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4260 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.1

theorem seed13024 (r : Model) : Yes (asgn r) (seeds 13024) :=
  moveClause r 13024 (sparseMask 0x1b81fc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4260 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13026 (r : Model) : Yes (asgn r) (seeds 13026) :=
  moveClause r 13026 (sparseMask 0x17e018701b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq192 r) rfl
  h2 ((r.q.mono 9 7 10 h0 h1))

theorem seed13027 (r : Model) : Yes (asgn r) (seeds 13027) :=
  moveClause r 13027 (sparseMask 0x1870857090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq1069 r) rfl
  r.q.route 9 7 10 h0 h1 h2

theorem seed13028 (r : Model) : Yes (asgn r) (seeds 13028) :=
  moveClause r 13028 (sparseMask 0x7c5084d096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1064 r) rfl
  let h1 := neg h (eq996 r) rfl
  let h2 := neg h (eq1209 r) rfl
  r.q.triangle 9 7 10 h0 h1 h2

theorem seed13031 (r : Model) : Yes (asgn r) (seeds 13031) :=
  moveClause r 13031 (sparseMask 0x4e005701a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := pos h (eq40 r) rfl
  h2 (swap r 8 0 (r.q.mono 9 8 0 h0 (swap r 0 9 h1)))

theorem seed13032 (r : Model) : Yes (asgn r) (seeds 13032) :=
  moveClause r 13032 (sparseMask 0x4f01a301ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq216 r) rfl
  let h2 := neg h (eq41 r) rfl
  r.q.route 9 8 0 h0 h1 h2

theorem seed13034 (r : Model) : Yes (asgn r) (seeds 13034) :=
  moveClause r 13034 (sparseMask 0x81fc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4261 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed13035 (r : Model) : Yes (asgn r) (seeds 13035) :=
  moveClause r 13035 (sparseMask 0xe1fc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4262 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed13036 (r : Model) : Yes (asgn r) (seeds 13036) :=
  moveClause r 13036 (sparseMask 0x141fc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4263 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed13037 (r : Model) : Yes (asgn r) (seeds 13037) :=
  moveClause r 13037 (sparseMask 0x19d1fcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4264 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed13038 (r : Model) : Yes (asgn r) (seeds 13038) :=
  moveClause r 13038 (sparseMask 0x1b81fcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4264 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13040 (r : Model) : Yes (asgn r) (seeds 13040) :=
  moveClause r 13040 (sparseMask 0x4b005601a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := pos h (eq44 r) rfl
  h2 (r.q.trans 9 8 1 h0 h1)

theorem seed13041 (r : Model) : Yes (asgn r) (seeds 13041) :=
  moveClause r 13041 (sparseMask 0x1c002101a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := pos h (eq15 r) rfl
  h2 (swap r 8 1 (r.q.mono 9 8 1 h0 (swap r 1 9 h1)))

theorem seed13042 (r : Model) : Yes (asgn r) (seeds 13042) :=
  moveClause r 13042 (sparseMask 0x1a301ef02c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq249 r) rfl
  r.q.route 9 8 1 h0 h1 h2

theorem seed13044 (r : Model) : Yes (asgn r) (seeds 13044) :=
  moveClause r 13044 (sparseMask 0x2e1fcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4265 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed13045 (r : Model) : Yes (asgn r) (seeds 13045) :=
  moveClause r 13045 (sparseMask 0x381fcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4266 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed13046 (r : Model) : Yes (asgn r) (seeds 13046) :=
  moveClause r 13046 (sparseMask 0x421fd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4267 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed13047 (r : Model) : Yes (asgn r) (seeds 13047) :=
  moveClause r 13047 (sparseMask 0x601fd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4268 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed13049 (r : Model) : Yes (asgn r) (seeds 13049) :=
  moveClause r 13049 (sparseMask 0x97009c01a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := pos h (eq79 r) rfl
  h2 (r.q.trans 9 8 2 h0 h1)

theorem seed13050 (r : Model) : Yes (asgn r) (seeds 13050) :=
  moveClause r 13050 (sparseMask 0x7e008101a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := pos h (eq64 r) rfl
  h2 (swap r 8 2 (r.q.mono 9 8 2 h0 (swap r 2 9 h1)))

theorem seed13051 (r : Model) : Yes (asgn r) (seeds 13051) :=
  moveClause r 13051 (sparseMask 0x1a3030303d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq387 r) rfl
  r.q.route 9 8 2 h0 h1 h2

theorem seed13053 (r : Model) : Yes (asgn r) (seeds 13053) :=
  moveClause r 13053 (sparseMask 0x8c1fd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4269 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed13054 (r : Model) : Yes (asgn r) (seeds 13054) :=
  moveClause r 13054 (sparseMask 0x1281fd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4269 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed13055 (r : Model) : Yes (asgn r) (seeds 13055) :=
  moveClause r 13055 (sparseMask 0x901fd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4270 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed13056 (r : Model) : Yes (asgn r) (seeds 13056) :=
  moveClause r 13056 (sparseMask 0x1541fd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4270 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed13057 (r : Model) : Yes (asgn r) (seeds 13057) :=
  moveClause r 13057 (sparseMask 0x17a1fd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4271 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed13058 (r : Model) : Yes (asgn r) (seeds 13058) :=
  moveClause r 13058 (sparseMask 0x1b81fdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4272 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13060 (r : Model) : Yes (asgn r) (seeds 13060) :=
  moveClause r 13060 (sparseMask 0xd100d601a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := pos h (eq108 r) rfl
  h2 (r.q.trans 9 8 3 h0 h1)

theorem seed13061 (r : Model) : Yes (asgn r) (seeds 13061) :=
  moveClause r 13061 (sparseMask 0xb800bb01a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq95 r) rfl
  let h2 := pos h (eq93 r) rfl
  h2 (swap r 8 3 (r.q.mono 9 8 3 h0 (swap r 3 9 h1)))

theorem seed13062 (r : Model) : Yes (asgn r) (seeds 13062) :=
  moveClause r 13062 (sparseMask 0x1a3041104db) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq522 r) rfl
  r.q.route 9 8 3 h0 h1 h2

theorem seed13064 (r : Model) : Yes (asgn r) (seeds 13064) :=
  moveClause r 13064 (sparseMask 0xc61fdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4273 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed13065 (r : Model) : Yes (asgn r) (seeds 13065) :=
  moveClause r 13065 (sparseMask 0x1281fdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4273 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed13066 (r : Model) : Yes (asgn r) (seeds 13066) :=
  moveClause r 13066 (sparseMask 0x14f1fdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4274 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed13067 (r : Model) : Yes (asgn r) (seeds 13067) :=
  moveClause r 13067 (sparseMask 0xca1fdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4274 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed13068 (r : Model) : Yes (asgn r) (seeds 13068) :=
  moveClause r 13068 (sparseMask 0x1541fdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4274 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed13069 (r : Model) : Yes (asgn r) (seeds 13069) :=
  moveClause r 13069 (sparseMask 0x1751fe1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4275 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed13070 (r : Model) : Yes (asgn r) (seeds 13070) :=
  moveClause r 13070 (sparseMask 0xce1fe1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4275 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed13071 (r : Model) : Yes (asgn r) (seeds 13071) :=
  moveClause r 13071 (sparseMask 0x17a1fe1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4275 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed13072 (r : Model) : Yes (asgn r) (seeds 13072) :=
  moveClause r 13072 (sparseMask 0xda1fe3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4276 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed13073 (r : Model) : Yes (asgn r) (seeds 13073) :=
  moveClause r 13073 (sparseMask 0x1b81fe3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4276 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13075 (r : Model) : Yes (asgn r) (seeds 13075) :=
  moveClause r 13075 (sparseMask 0x10b011001a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := pos h (eq137 r) rfl
  h2 (r.q.trans 9 8 4 h0 h1)

theorem seed13076 (r : Model) : Yes (asgn r) (seeds 13076) :=
  moveClause r 13076 (sparseMask 0xf200f501a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq124 r) rfl
  let h2 := pos h (eq122 r) rfl
  h2 (swap r 8 4 (r.q.mono 9 8 4 h0 (swap r 4 9 h1)))

theorem seed13077 (r : Model) : Yes (asgn r) (seeds 13077) :=
  moveClause r 13077 (sparseMask 0x1a3051905dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq654 r) rfl
  r.q.route 9 8 4 h0 h1 h2

theorem seed13079 (r : Model) : Yes (asgn r) (seeds 13079) :=
  moveClause r 13079 (sparseMask 0x1231fe5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4277 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed13080 (r : Model) : Yes (asgn r) (seeds 13080) :=
  moveClause r 13080 (sparseMask 0x1281fe5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4277 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed13081 (r : Model) : Yes (asgn r) (seeds 13081) :=
  moveClause r 13081 (sparseMask 0x1041fe7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4278 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed13082 (r : Model) : Yes (asgn r) (seeds 13082) :=
  moveClause r 13082 (sparseMask 0x1541fe7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4278 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed13083 (r : Model) : Yes (asgn r) (seeds 13083) :=
  moveClause r 13083 (sparseMask 0x1081fe9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4279 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed13084 (r : Model) : Yes (asgn r) (seeds 13084) :=
  moveClause r 13084 (sparseMask 0x17a1fe9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4279 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed13085 (r : Model) : Yes (asgn r) (seeds 13085) :=
  moveClause r 13085 (sparseMask 0x19d1feb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4280 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed13086 (r : Model) : Yes (asgn r) (seeds 13086) :=
  moveClause r 13086 (sparseMask 0x1141feb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4280 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed13087 (r : Model) : Yes (asgn r) (seeds 13087) :=
  moveClause r 13087 (sparseMask 0x1b81feb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4280 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13089 (r : Model) : Yes (asgn r) (seeds 13089) :=
  moveClause r 13089 (sparseMask 0x139013e01a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq158 r) rfl
  let h2 := pos h (eq160 r) rfl
  h2 (r.q.trans 9 8 5 h0 h1)

theorem seed13090 (r : Model) : Yes (asgn r) (seeds 13090) :=
  moveClause r 13090 (sparseMask 0x124012701a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := pos h (eq147 r) rfl
  h2 (swap r 8 5 (r.q.mono 9 8 5 h0 (swap r 5 9 h1)))

theorem seed13091 (r : Model) : Yes (asgn r) (seeds 13091) :=
  moveClause r 13091 (sparseMask 0x1a3061306c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq867 r) rfl
  let h2 := neg h (eq779 r) rfl
  r.q.route 9 8 5 h0 h1 h2

theorem seed13093 (r : Model) : Yes (asgn r) (seeds 13093) :=
  moveClause r 13093 (sparseMask 0x161016601a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq178 r) rfl
  let h2 := pos h (eq180 r) rfl
  h2 (r.q.trans 9 8 6 h0 h1)

theorem seed13094 (r : Model) : Yes (asgn r) (seeds 13094) :=
  moveClause r 13094 (sparseMask 0x150015301a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq169 r) rfl
  h2 (swap r 8 6 (r.q.mono 9 8 6 h0 (swap r 6 9 h1)))

theorem seed13095 (r : Model) : Yes (asgn r) (seeds 13095) :=
  moveClause r 13095 (sparseMask 0x1a306f10793) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq890 r) rfl
  r.q.route 9 8 6 h0 h1 h2

theorem seed13097 (r : Model) : Yes (asgn r) (seeds 13097) :=
  moveClause r 13097 (sparseMask 0x1751fed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4284 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed13098 (r : Model) : Yes (asgn r) (seeds 13098) :=
  moveClause r 13098 (sparseMask 0x1b81fef) (by decide +kernel) fun h =>
  let h0 := neg h (eq4285 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13100 (r : Model) : Yes (asgn r) (seeds 13100) :=
  moveClause r 13100 (sparseMask 0x183018801a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := pos h (eq197 r) rfl
  h2 (r.q.trans 9 8 7 h0 h1)

theorem seed13101 (r : Model) : Yes (asgn r) (seeds 13101) :=
  moveClause r 13101 (sparseMask 0x176017901a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq188 r) rfl
  h2 (swap r 8 7 (r.q.mono 9 8 7 h0 (swap r 7 9 h1)))

theorem seed13102 (r : Model) : Yes (asgn r) (seeds 13102) :=
  moveClause r 13102 (sparseMask 0x1a307b9084d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1064 r) rfl
  let h2 := neg h (eq990 r) rfl
  r.q.route 9 8 7 h0 h1 h2

theorem seed13104 (r : Model) : Yes (asgn r) (seeds 13104) :=
  moveClause r 13104 (sparseMask 0x19d1ff1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4286 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed13105 (r : Model) : Yes (asgn r) (seeds 13105) :=
  moveClause r 13105 (sparseMask 0x1b81ff1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4286 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13107 (r : Model) : Yes (asgn r) (seeds 13107) :=
  moveClause r 13107 (sparseMask 0x19e01a301b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq208 r) rfl
  h2 ((r.q.mono 9 8 10 h0 h1))

theorem seed13108 (r : Model) : Yes (asgn r) (seeds 13108) :=
  moveClause r 13108 (sparseMask 0x1a308f7090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq1149 r) rfl
  r.q.route 9 8 10 h0 h1 h2

theorem seed13112 (r : Model) : Yes (asgn r) (seeds 13112) :=
  moveClause r 13112 (sparseMask 0x1f502d5090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1160 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq252 r) rfl
  r.q.triangle 9 10 1 h0 h1 h2

theorem seed13114 (r : Model) : Yes (asgn r) (seeds 13114) :=
  moveClause r 13114 (sparseMask 0x8c1ff3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4295 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed13115 (r : Model) : Yes (asgn r) (seeds 13115) :=
  moveClause r 13115 (sparseMask 0x1281ff3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4295 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed13116 (r : Model) : Yes (asgn r) (seeds 13116) :=
  moveClause r 13116 (sparseMask 0x901ff5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4296 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed13117 (r : Model) : Yes (asgn r) (seeds 13117) :=
  moveClause r 13117 (sparseMask 0x1541ff5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4296 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed13118 (r : Model) : Yes (asgn r) (seeds 13118) :=
  moveClause r 13118 (sparseMask 0x17a1ff7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4297 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed13119 (r : Model) : Yes (asgn r) (seeds 13119) :=
  moveClause r 13119 (sparseMask 0x19a1ff9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4298 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed13121 (r : Model) : Yes (asgn r) (seeds 13121) :=
  moveClause r 13121 (sparseMask 0x41704eb090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1160 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq525 r) rfl
  r.q.triangle 9 10 3 h0 h1 h2

theorem seed13123 (r : Model) : Yes (asgn r) (seeds 13123) :=
  moveClause r 13123 (sparseMask 0xc61ffb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4299 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed13124 (r : Model) : Yes (asgn r) (seeds 13124) :=
  moveClause r 13124 (sparseMask 0x1281ffb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4299 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed13125 (r : Model) : Yes (asgn r) (seeds 13125) :=
  moveClause r 13125 (sparseMask 0xca1ffd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4300 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed13126 (r : Model) : Yes (asgn r) (seeds 13126) :=
  moveClause r 13126 (sparseMask 0x1541ffd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4300 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed13127 (r : Model) : Yes (asgn r) (seeds 13127) :=
  moveClause r 13127 (sparseMask 0xce1fff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4301 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed13128 (r : Model) : Yes (asgn r) (seeds 13128) :=
  moveClause r 13128 (sparseMask 0x17a1fff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4301 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed13129 (r : Model) : Yes (asgn r) (seeds 13129) :=
  moveClause r 13129 (sparseMask 0x19a2001) (by decide +kernel) fun h =>
  let h0 := neg h (eq4302 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed13131 (r : Model) : Yes (asgn r) (seeds 13131) :=
  moveClause r 13131 (sparseMask 0x1282003) (by decide +kernel) fun h =>
  let h0 := neg h (eq4303 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed13132 (r : Model) : Yes (asgn r) (seeds 13132) :=
  moveClause r 13132 (sparseMask 0x1542005) (by decide +kernel) fun h =>
  let h0 := neg h (eq4304 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed13133 (r : Model) : Yes (asgn r) (seeds 13133) :=
  moveClause r 13133 (sparseMask 0x1082007) (by decide +kernel) fun h =>
  let h0 := neg h (eq4305 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed13134 (r : Model) : Yes (asgn r) (seeds 13134) :=
  moveClause r 13134 (sparseMask 0x17a2007) (by decide +kernel) fun h =>
  let h0 := neg h (eq4305 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed13135 (r : Model) : Yes (asgn r) (seeds 13135) :=
  moveClause r 13135 (sparseMask 0x19a2009) (by decide +kernel) fun h =>
  let h0 := neg h (eq4306 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed13138 (r : Model) : Yes (asgn r) (seeds 13138) :=
  moveClause r 13138 (sparseMask 0x132200b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4307 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed13139 (r : Model) : Yes (asgn r) (seeds 13139) :=
  moveClause r 13139 (sparseMask 0x154200b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4307 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
