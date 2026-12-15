import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed19080 (r : Model) : Yes (asgn r) (seeds 19080) :=
  moveClause r 19080 (sparseMask 0x15328f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5524 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed19081 (r : Model) : Yes (asgn r) (seeds 19081) :=
  moveClause r 19081 (sparseMask 0x2128f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5524 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.2 h1

theorem seed19082 (r : Model) : Yes (asgn r) (seeds 19082) :=
  moveClause r 19082 (sparseMask 0x22015428f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5524 r) rfl
  let h1 := pos h (eq171 r) rfl
  let h2 := pos h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19083 (r : Model) : Yes (asgn r) (seeds 19083) :=
  moveClause r 19083 (sparseMask 0x28f528f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5525 r) rfl
  let h1 := neg h (eq5524 r) rfl
  h0.1 h1

theorem seed19084 (r : Model) : Yes (asgn r) (seeds 19084) :=
  moveClause r 19084 (sparseMask 0xa4928f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5525 r) rfl
  let h1 := neg h (eq1318 r) rfl
  h0.2.1 h1

theorem seed19085 (r : Model) : Yes (asgn r) (seeds 19085) :=
  moveClause r 19085 (sparseMask 0x90128f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5525 r) rfl
  let h1 := neg h (eq1154 r) rfl
  h0.2.2 h1

theorem seed19086 (r : Model) : Yes (asgn r) (seeds 19086) :=
  moveClause r 19086 (sparseMask 0x9020a4a28f628f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5525 r) rfl
  let h1 := pos h (eq5524 r) rfl
  let h2 := pos h (eq1318 r) rfl
  let h3 := pos h (eq1154 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19087 (r : Model) : Yes (asgn r) (seeds 19087) :=
  moveClause r 19087 (sparseMask 0x15728f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5526 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed19088 (r : Model) : Yes (asgn r) (seeds 19088) :=
  moveClause r 19088 (sparseMask 0x2728f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5526 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.2 h1

theorem seed19089 (r : Model) : Yes (asgn r) (seeds 19089) :=
  moveClause r 19089 (sparseMask 0x28015828fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq5526 r) rfl
  let h1 := pos h (eq173 r) rfl
  let h2 := pos h (eq21 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19090 (r : Model) : Yes (asgn r) (seeds 19090) :=
  moveClause r 19090 (sparseMask 0x28f928fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5527 r) rfl
  let h1 := neg h (eq5526 r) rfl
  h0.1 h1

theorem seed19091 (r : Model) : Yes (asgn r) (seeds 19091) :=
  moveClause r 19091 (sparseMask 0xa4d28fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5527 r) rfl
  let h1 := neg h (eq1320 r) rfl
  h0.2.1 h1

theorem seed19092 (r : Model) : Yes (asgn r) (seeds 19092) :=
  moveClause r 19092 (sparseMask 0x97528fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5527 r) rfl
  let h1 := neg h (eq1212 r) rfl
  h0.2.2 h1

theorem seed19093 (r : Model) : Yes (asgn r) (seeds 19093) :=
  moveClause r 19093 (sparseMask 0x9760a4e28fa28fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5527 r) rfl
  let h1 := pos h (eq5526 r) rfl
  let h2 := pos h (eq1320 r) rfl
  let h3 := pos h (eq1212 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19095 (r : Model) : Yes (asgn r) (seeds 19095) :=
  moveClause r 19095 (sparseMask 0x328fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5528 r) rfl
  let h1 := neg h (eq3 r) rfl
  h0.2 h1

theorem seed19096 (r : Model) : Yes (asgn r) (seeds 19096) :=
  moveClause r 19096 (sparseMask 0xa4f28ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5529 r) rfl
  let h1 := neg h (eq1321 r) rfl
  h0.2.1 h1

theorem seed19097 (r : Model) : Yes (asgn r) (seeds 19097) :=
  moveClause r 19097 (sparseMask 0x4728ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5529 r) rfl
  let h1 := neg h (eq37 r) rfl
  h0.2.2 h1

theorem seed19098 (r : Model) : Yes (asgn r) (seeds 19098) :=
  moveClause r 19098 (sparseMask 0x480a5028fe2900) (by decide +kernel) fun h =>
  let h0 := pos h (eq5529 r) rfl
  let h1 := pos h (eq5528 r) rfl
  let h2 := pos h (eq1321 r) rfl
  let h3 := pos h (eq37 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19099 (r : Model) : Yes (asgn r) (seeds 19099) :=
  moveClause r 19099 (sparseMask 0x2052901) (by decide +kernel) fun h =>
  let h0 := neg h (eq5530 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.1 h1

theorem seed19100 (r : Model) : Yes (asgn r) (seeds 19100) :=
  moveClause r 19100 (sparseMask 0x792901) (by decide +kernel) fun h =>
  let h0 := neg h (eq5530 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.2 h1

theorem seed19101 (r : Model) : Yes (asgn r) (seeds 19101) :=
  moveClause r 19101 (sparseMask 0x7a02062902) (by decide +kernel) fun h =>
  let h0 := pos h (eq5530 r) rfl
  let h1 := pos h (eq260 r) rfl
  let h2 := pos h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19102 (r : Model) : Yes (asgn r) (seeds 19102) :=
  moveClause r 19102 (sparseMask 0x29012903) (by decide +kernel) fun h =>
  let h0 := neg h (eq5531 r) rfl
  let h1 := neg h (eq5530 r) rfl
  h0.1 h1

theorem seed19103 (r : Model) : Yes (asgn r) (seeds 19103) :=
  moveClause r 19103 (sparseMask 0x9e32903) (by decide +kernel) fun h =>
  let h0 := neg h (eq5531 r) rfl
  let h1 := neg h (eq1267 r) rfl
  h0.2.1 h1

theorem seed19104 (r : Model) : Yes (asgn r) (seeds 19104) :=
  moveClause r 19104 (sparseMask 0x2ff2903) (by decide +kernel) fun h =>
  let h0 := neg h (eq5531 r) rfl
  let h1 := neg h (eq385 r) rfl
  h0.2.2 h1

theorem seed19105 (r : Model) : Yes (asgn r) (seeds 19105) :=
  moveClause r 19105 (sparseMask 0x30009e429022904) (by decide +kernel) fun h =>
  let h0 := pos h (eq5531 r) rfl
  let h1 := pos h (eq5530 r) rfl
  let h2 := pos h (eq1267 r) rfl
  let h3 := pos h (eq385 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19106 (r : Model) : Yes (asgn r) (seeds 19106) :=
  moveClause r 19106 (sparseMask 0x2272905) (by decide +kernel) fun h =>
  let h0 := neg h (eq5532 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.1 h1

theorem seed19107 (r : Model) : Yes (asgn r) (seeds 19107) :=
  moveClause r 19107 (sparseMask 0xb32905) (by decide +kernel) fun h =>
  let h0 := neg h (eq5532 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.2 h1

theorem seed19108 (r : Model) : Yes (asgn r) (seeds 19108) :=
  moveClause r 19108 (sparseMask 0xb402282906) (by decide +kernel) fun h =>
  let h0 := pos h (eq5532 r) rfl
  let h1 := pos h (eq277 r) rfl
  let h2 := pos h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19109 (r : Model) : Yes (asgn r) (seeds 19109) :=
  moveClause r 19109 (sparseMask 0x29052907) (by decide +kernel) fun h =>
  let h0 := neg h (eq5533 r) rfl
  let h1 := neg h (eq5532 r) rfl
  h0.1 h1

theorem seed19110 (r : Model) : Yes (asgn r) (seeds 19110) :=
  moveClause r 19110 (sparseMask 0x9f92907) (by decide +kernel) fun h =>
  let h0 := neg h (eq5533 r) rfl
  let h1 := neg h (eq1278 r) rfl
  h0.2.1 h1

theorem seed19111 (r : Model) : Yes (asgn r) (seeds 19111) :=
  moveClause r 19111 (sparseMask 0x40d2907) (by decide +kernel) fun h =>
  let h0 := neg h (eq5533 r) rfl
  let h1 := neg h (eq520 r) rfl
  h0.2.2 h1

theorem seed19112 (r : Model) : Yes (asgn r) (seeds 19112) :=
  moveClause r 19112 (sparseMask 0x40e09fa29062908) (by decide +kernel) fun h =>
  let h0 := pos h (eq5533 r) rfl
  let h1 := pos h (eq5532 r) rfl
  let h2 := pos h (eq1278 r) rfl
  let h3 := pos h (eq520 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19113 (r : Model) : Yes (asgn r) (seeds 19113) :=
  moveClause r 19113 (sparseMask 0x2492909) (by decide +kernel) fun h =>
  let h0 := neg h (eq5534 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed19114 (r : Model) : Yes (asgn r) (seeds 19114) :=
  moveClause r 19114 (sparseMask 0xed2909) (by decide +kernel) fun h =>
  let h0 := neg h (eq5534 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.2 h1

theorem seed19115 (r : Model) : Yes (asgn r) (seeds 19115) :=
  moveClause r 19115 (sparseMask 0xee024a290a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5534 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := pos h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19116 (r : Model) : Yes (asgn r) (seeds 19116) :=
  moveClause r 19116 (sparseMask 0x2909290b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5535 r) rfl
  let h1 := neg h (eq5534 r) rfl
  h0.1 h1

theorem seed19117 (r : Model) : Yes (asgn r) (seeds 19117) :=
  moveClause r 19117 (sparseMask 0xa0d290b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5535 r) rfl
  let h1 := neg h (eq1288 r) rfl
  h0.2.1 h1

theorem seed19118 (r : Model) : Yes (asgn r) (seeds 19118) :=
  moveClause r 19118 (sparseMask 0x515290b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5535 r) rfl
  let h1 := neg h (eq652 r) rfl
  h0.2.2 h1

theorem seed19119 (r : Model) : Yes (asgn r) (seeds 19119) :=
  moveClause r 19119 (sparseMask 0x5160a0e290a290c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5535 r) rfl
  let h1 := pos h (eq5534 r) rfl
  let h2 := pos h (eq1288 r) rfl
  let h3 := pos h (eq652 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19120 (r : Model) : Yes (asgn r) (seeds 19120) :=
  moveClause r 19120 (sparseMask 0x11f290d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5536 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed19121 (r : Model) : Yes (asgn r) (seeds 19121) :=
  moveClause r 19121 (sparseMask 0x9290d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5536 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.2 h1

theorem seed19122 (r : Model) : Yes (asgn r) (seeds 19122) :=
  moveClause r 19122 (sparseMask 0xa0120290e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5536 r) rfl
  let h1 := pos h (eq145 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19123 (r : Model) : Yes (asgn r) (seeds 19123) :=
  moveClause r 19123 (sparseMask 0x290d290f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5537 r) rfl
  let h1 := neg h (eq5536 r) rfl
  h0.1 h1

theorem seed19124 (r : Model) : Yes (asgn r) (seeds 19124) :=
  moveClause r 19124 (sparseMask 0xa1d290f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5537 r) rfl
  let h1 := neg h (eq1296 r) rfl
  h0.2.1 h1

theorem seed19125 (r : Model) : Yes (asgn r) (seeds 19125) :=
  moveClause r 19125 (sparseMask 0x60f290f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5537 r) rfl
  let h1 := neg h (eq777 r) rfl
  h0.2.2 h1

theorem seed19126 (r : Model) : Yes (asgn r) (seeds 19126) :=
  moveClause r 19126 (sparseMask 0x6100a1e290e2910) (by decide +kernel) fun h =>
  let h0 := pos h (eq5537 r) rfl
  let h1 := pos h (eq5536 r) rfl
  let h2 := pos h (eq1296 r) rfl
  let h3 := pos h (eq777 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19127 (r : Model) : Yes (asgn r) (seeds 19127) :=
  moveClause r 19127 (sparseMask 0x14b2911) (by decide +kernel) fun h =>
  let h0 := neg h (eq5538 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed19128 (r : Model) : Yes (asgn r) (seeds 19128) :=
  moveClause r 19128 (sparseMask 0xf2911) (by decide +kernel) fun h =>
  let h0 := neg h (eq5538 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.2 h1

theorem seed19129 (r : Model) : Yes (asgn r) (seeds 19129) :=
  moveClause r 19129 (sparseMask 0x10014c2912) (by decide +kernel) fun h =>
  let h0 := pos h (eq5538 r) rfl
  let h1 := pos h (eq167 r) rfl
  let h2 := pos h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19130 (r : Model) : Yes (asgn r) (seeds 19130) :=
  moveClause r 19130 (sparseMask 0x29112913) (by decide +kernel) fun h =>
  let h0 := neg h (eq5539 r) rfl
  let h1 := neg h (eq5538 r) rfl
  h0.1 h1

theorem seed19131 (r : Model) : Yes (asgn r) (seeds 19131) :=
  moveClause r 19131 (sparseMask 0xa2b2913) (by decide +kernel) fun h =>
  let h0 := neg h (eq5539 r) rfl
  let h1 := neg h (eq1303 r) rfl
  h0.2.1 h1

theorem seed19132 (r : Model) : Yes (asgn r) (seeds 19132) :=
  moveClause r 19132 (sparseMask 0x6ed2913) (by decide +kernel) fun h =>
  let h0 := neg h (eq5539 r) rfl
  let h1 := neg h (eq888 r) rfl
  h0.2.2 h1

theorem seed19133 (r : Model) : Yes (asgn r) (seeds 19133) :=
  moveClause r 19133 (sparseMask 0x6ee0a2c29122914) (by decide +kernel) fun h =>
  let h0 := pos h (eq5539 r) rfl
  let h1 := pos h (eq5538 r) rfl
  let h2 := pos h (eq1303 r) rfl
  let h3 := pos h (eq888 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19134 (r : Model) : Yes (asgn r) (seeds 19134) :=
  moveClause r 19134 (sparseMask 0x1752915) (by decide +kernel) fun h =>
  let h0 := neg h (eq5540 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed19135 (r : Model) : Yes (asgn r) (seeds 19135) :=
  moveClause r 19135 (sparseMask 0x1b2915) (by decide +kernel) fun h =>
  let h0 := neg h (eq5540 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.2 h1

theorem seed19136 (r : Model) : Yes (asgn r) (seeds 19136) :=
  moveClause r 19136 (sparseMask 0x1c01762916) (by decide +kernel) fun h =>
  let h0 := pos h (eq5540 r) rfl
  let h1 := pos h (eq188 r) rfl
  let h2 := pos h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19137 (r : Model) : Yes (asgn r) (seeds 19137) :=
  moveClause r 19137 (sparseMask 0x29152917) (by decide +kernel) fun h =>
  let h0 := neg h (eq5541 r) rfl
  let h1 := neg h (eq5540 r) rfl
  h0.1 h1

theorem seed19138 (r : Model) : Yes (asgn r) (seeds 19138) :=
  moveClause r 19138 (sparseMask 0xa412917) (by decide +kernel) fun h =>
  let h0 := neg h (eq5541 r) rfl
  let h1 := neg h (eq1314 r) rfl
  h0.2.1 h1

theorem seed19139 (r : Model) : Yes (asgn r) (seeds 19139) :=
  moveClause r 19139 (sparseMask 0x86d2917) (by decide +kernel) fun h =>
  let h0 := neg h (eq5541 r) rfl
  let h1 := neg h (eq1080 r) rfl
  h0.2.2 h1

theorem seed19140 (r : Model) : Yes (asgn r) (seeds 19140) :=
  moveClause r 19140 (sparseMask 0x86e0a4229162918) (by decide +kernel) fun h =>
  let h0 := pos h (eq5541 r) rfl
  let h1 := pos h (eq5540 r) rfl
  let h2 := pos h (eq1314 r) rfl
  let h3 := pos h (eq1080 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19141 (r : Model) : Yes (asgn r) (seeds 19141) :=
  moveClause r 19141 (sparseMask 0x1792919) (by decide +kernel) fun h =>
  let h0 := neg h (eq5542 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed19142 (r : Model) : Yes (asgn r) (seeds 19142) :=
  moveClause r 19142 (sparseMask 0x22017a291a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5542 r) rfl
  let h1 := pos h (eq190 r) rfl
  let h2 := pos h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19143 (r : Model) : Yes (asgn r) (seeds 19143) :=
  moveClause r 19143 (sparseMask 0x2919291b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5543 r) rfl
  let h1 := neg h (eq5542 r) rfl
  h0.1 h1

theorem seed19144 (r : Model) : Yes (asgn r) (seeds 19144) :=
  moveClause r 19144 (sparseMask 0xa49291b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5543 r) rfl
  let h1 := neg h (eq1318 r) rfl
  h0.2.1 h1

theorem seed19145 (r : Model) : Yes (asgn r) (seeds 19145) :=
  moveClause r 19145 (sparseMask 0x905291b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5543 r) rfl
  let h1 := neg h (eq1156 r) rfl
  h0.2.2 h1

theorem seed19146 (r : Model) : Yes (asgn r) (seeds 19146) :=
  moveClause r 19146 (sparseMask 0x17d291d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5544 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed19147 (r : Model) : Yes (asgn r) (seeds 19147) :=
  moveClause r 19147 (sparseMask 0x27291d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5544 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.2 h1

theorem seed19148 (r : Model) : Yes (asgn r) (seeds 19148) :=
  moveClause r 19148 (sparseMask 0x28017e291e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5544 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq21 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19149 (r : Model) : Yes (asgn r) (seeds 19149) :=
  moveClause r 19149 (sparseMask 0x291d291f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5545 r) rfl
  let h1 := neg h (eq5544 r) rfl
  h0.1 h1

theorem seed19150 (r : Model) : Yes (asgn r) (seeds 19150) :=
  moveClause r 19150 (sparseMask 0xa4d291f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5545 r) rfl
  let h1 := neg h (eq1320 r) rfl
  h0.2.1 h1

theorem seed19151 (r : Model) : Yes (asgn r) (seeds 19151) :=
  moveClause r 19151 (sparseMask 0x979291f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5545 r) rfl
  let h1 := neg h (eq1214 r) rfl
  h0.2.2 h1

theorem seed19152 (r : Model) : Yes (asgn r) (seeds 19152) :=
  moveClause r 19152 (sparseMask 0x97a0a4e291e2920) (by decide +kernel) fun h =>
  let h0 := pos h (eq5545 r) rfl
  let h1 := pos h (eq5544 r) rfl
  let h2 := pos h (eq1320 r) rfl
  let h3 := pos h (eq1214 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19154 (r : Model) : Yes (asgn r) (seeds 19154) :=
  moveClause r 19154 (sparseMask 0x32921) (by decide +kernel) fun h =>
  let h0 := neg h (eq5546 r) rfl
  let h1 := neg h (eq3 r) rfl
  h0.2 h1

theorem seed19155 (r : Model) : Yes (asgn r) (seeds 19155) :=
  moveClause r 19155 (sparseMask 0xa4f2923) (by decide +kernel) fun h =>
  let h0 := neg h (eq5547 r) rfl
  let h1 := neg h (eq1321 r) rfl
  h0.2.1 h1

theorem seed19156 (r : Model) : Yes (asgn r) (seeds 19156) :=
  moveClause r 19156 (sparseMask 0x512923) (by decide +kernel) fun h =>
  let h0 := neg h (eq5547 r) rfl
  let h1 := neg h (eq42 r) rfl
  h0.2.2 h1

theorem seed19157 (r : Model) : Yes (asgn r) (seeds 19157) :=
  moveClause r 19157 (sparseMask 0x520a5029222924) (by decide +kernel) fun h =>
  let h0 := pos h (eq5547 r) rfl
  let h1 := pos h (eq5546 r) rfl
  let h2 := pos h (eq1321 r) rfl
  let h3 := pos h (eq42 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19158 (r : Model) : Yes (asgn r) (seeds 19158) :=
  moveClause r 19158 (sparseMask 0x2052925) (by decide +kernel) fun h =>
  let h0 := neg h (eq5548 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.1 h1

theorem seed19159 (r : Model) : Yes (asgn r) (seeds 19159) :=
  moveClause r 19159 (sparseMask 0x7e02062926) (by decide +kernel) fun h =>
  let h0 := pos h (eq5548 r) rfl
  let h1 := pos h (eq260 r) rfl
  let h2 := pos h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19160 (r : Model) : Yes (asgn r) (seeds 19160) :=
  moveClause r 19160 (sparseMask 0x29252927) (by decide +kernel) fun h =>
  let h0 := neg h (eq5549 r) rfl
  let h1 := neg h (eq5548 r) rfl
  h0.1 h1

theorem seed19161 (r : Model) : Yes (asgn r) (seeds 19161) :=
  moveClause r 19161 (sparseMask 0x9e32927) (by decide +kernel) fun h =>
  let h0 := neg h (eq5549 r) rfl
  let h1 := neg h (eq1267 r) rfl
  h0.2.1 h1

theorem seed19162 (r : Model) : Yes (asgn r) (seeds 19162) :=
  moveClause r 19162 (sparseMask 0x3052927) (by decide +kernel) fun h =>
  let h0 := neg h (eq5549 r) rfl
  let h1 := neg h (eq388 r) rfl
  h0.2.2 h1

theorem seed19163 (r : Model) : Yes (asgn r) (seeds 19163) :=
  moveClause r 19163 (sparseMask 0x30609e429262928) (by decide +kernel) fun h =>
  let h0 := pos h (eq5549 r) rfl
  let h1 := pos h (eq5548 r) rfl
  let h2 := pos h (eq1267 r) rfl
  let h3 := pos h (eq388 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19164 (r : Model) : Yes (asgn r) (seeds 19164) :=
  moveClause r 19164 (sparseMask 0x2272929) (by decide +kernel) fun h =>
  let h0 := neg h (eq5550 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.1 h1

theorem seed19165 (r : Model) : Yes (asgn r) (seeds 19165) :=
  moveClause r 19165 (sparseMask 0xb72929) (by decide +kernel) fun h =>
  let h0 := neg h (eq5550 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.2 h1

theorem seed19166 (r : Model) : Yes (asgn r) (seeds 19166) :=
  moveClause r 19166 (sparseMask 0xb80228292a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5550 r) rfl
  let h1 := pos h (eq277 r) rfl
  let h2 := pos h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19167 (r : Model) : Yes (asgn r) (seeds 19167) :=
  moveClause r 19167 (sparseMask 0x2929292b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5551 r) rfl
  let h1 := neg h (eq5550 r) rfl
  h0.1 h1

theorem seed19168 (r : Model) : Yes (asgn r) (seeds 19168) :=
  moveClause r 19168 (sparseMask 0x9f9292b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5551 r) rfl
  let h1 := neg h (eq1278 r) rfl
  h0.2.1 h1

theorem seed19169 (r : Model) : Yes (asgn r) (seeds 19169) :=
  moveClause r 19169 (sparseMask 0x413292b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5551 r) rfl
  let h1 := neg h (eq523 r) rfl
  h0.2.2 h1

theorem seed19170 (r : Model) : Yes (asgn r) (seeds 19170) :=
  moveClause r 19170 (sparseMask 0x41409fa292a292c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5551 r) rfl
  let h1 := pos h (eq5550 r) rfl
  let h2 := pos h (eq1278 r) rfl
  let h3 := pos h (eq523 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19171 (r : Model) : Yes (asgn r) (seeds 19171) :=
  moveClause r 19171 (sparseMask 0x249292d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5552 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed19172 (r : Model) : Yes (asgn r) (seeds 19172) :=
  moveClause r 19172 (sparseMask 0xf1292d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5552 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.2 h1

theorem seed19173 (r : Model) : Yes (asgn r) (seeds 19173) :=
  moveClause r 19173 (sparseMask 0xf2024a292e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5552 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := pos h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19174 (r : Model) : Yes (asgn r) (seeds 19174) :=
  moveClause r 19174 (sparseMask 0x292d292f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5553 r) rfl
  let h1 := neg h (eq5552 r) rfl
  h0.1 h1

theorem seed19175 (r : Model) : Yes (asgn r) (seeds 19175) :=
  moveClause r 19175 (sparseMask 0xa0d292f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5553 r) rfl
  let h1 := neg h (eq1288 r) rfl
  h0.2.1 h1

theorem seed19176 (r : Model) : Yes (asgn r) (seeds 19176) :=
  moveClause r 19176 (sparseMask 0x51b292f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5553 r) rfl
  let h1 := neg h (eq655 r) rfl
  h0.2.2 h1

theorem seed19177 (r : Model) : Yes (asgn r) (seeds 19177) :=
  moveClause r 19177 (sparseMask 0x51c0a0e292e2930) (by decide +kernel) fun h =>
  let h0 := pos h (eq5553 r) rfl
  let h1 := pos h (eq5552 r) rfl
  let h2 := pos h (eq1288 r) rfl
  let h3 := pos h (eq655 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19178 (r : Model) : Yes (asgn r) (seeds 19178) :=
  moveClause r 19178 (sparseMask 0x1232931) (by decide +kernel) fun h =>
  let h0 := neg h (eq5554 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed19179 (r : Model) : Yes (asgn r) (seeds 19179) :=
  moveClause r 19179 (sparseMask 0x92931) (by decide +kernel) fun h =>
  let h0 := neg h (eq5554 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.2 h1

theorem seed19180 (r : Model) : Yes (asgn r) (seeds 19180) :=
  moveClause r 19180 (sparseMask 0xa01242932) (by decide +kernel) fun h =>
  let h0 := pos h (eq5554 r) rfl
  let h1 := pos h (eq147 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19181 (r : Model) : Yes (asgn r) (seeds 19181) :=
  moveClause r 19181 (sparseMask 0x29312933) (by decide +kernel) fun h =>
  let h0 := neg h (eq5555 r) rfl
  let h1 := neg h (eq5554 r) rfl
  h0.1 h1

theorem seed19182 (r : Model) : Yes (asgn r) (seeds 19182) :=
  moveClause r 19182 (sparseMask 0xa1d2933) (by decide +kernel) fun h =>
  let h0 := neg h (eq5555 r) rfl
  let h1 := neg h (eq1296 r) rfl
  h0.2.1 h1

theorem seed19183 (r : Model) : Yes (asgn r) (seeds 19183) :=
  moveClause r 19183 (sparseMask 0x6152933) (by decide +kernel) fun h =>
  let h0 := neg h (eq5555 r) rfl
  let h1 := neg h (eq780 r) rfl
  h0.2.2 h1

theorem seed19184 (r : Model) : Yes (asgn r) (seeds 19184) :=
  moveClause r 19184 (sparseMask 0x6160a1e29322934) (by decide +kernel) fun h =>
  let h0 := pos h (eq5555 r) rfl
  let h1 := pos h (eq5554 r) rfl
  let h2 := pos h (eq1296 r) rfl
  let h3 := pos h (eq780 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19185 (r : Model) : Yes (asgn r) (seeds 19185) :=
  moveClause r 19185 (sparseMask 0x14f2935) (by decide +kernel) fun h =>
  let h0 := neg h (eq5556 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed19186 (r : Model) : Yes (asgn r) (seeds 19186) :=
  moveClause r 19186 (sparseMask 0xf2935) (by decide +kernel) fun h =>
  let h0 := neg h (eq5556 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.2 h1

theorem seed19187 (r : Model) : Yes (asgn r) (seeds 19187) :=
  moveClause r 19187 (sparseMask 0x1001502936) (by decide +kernel) fun h =>
  let h0 := pos h (eq5556 r) rfl
  let h1 := pos h (eq169 r) rfl
  let h2 := pos h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19188 (r : Model) : Yes (asgn r) (seeds 19188) :=
  moveClause r 19188 (sparseMask 0x29352937) (by decide +kernel) fun h =>
  let h0 := neg h (eq5557 r) rfl
  let h1 := neg h (eq5556 r) rfl
  h0.1 h1

theorem seed19189 (r : Model) : Yes (asgn r) (seeds 19189) :=
  moveClause r 19189 (sparseMask 0xa2b2937) (by decide +kernel) fun h =>
  let h0 := neg h (eq5557 r) rfl
  let h1 := neg h (eq1303 r) rfl
  h0.2.1 h1

theorem seed19190 (r : Model) : Yes (asgn r) (seeds 19190) :=
  moveClause r 19190 (sparseMask 0x6f32937) (by decide +kernel) fun h =>
  let h0 := neg h (eq5557 r) rfl
  let h1 := neg h (eq891 r) rfl
  h0.2.2 h1

theorem seed19191 (r : Model) : Yes (asgn r) (seeds 19191) :=
  moveClause r 19191 (sparseMask 0x6f40a2c29362938) (by decide +kernel) fun h =>
  let h0 := pos h (eq5557 r) rfl
  let h1 := pos h (eq5556 r) rfl
  let h2 := pos h (eq1303 r) rfl
  let h3 := pos h (eq891 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19192 (r : Model) : Yes (asgn r) (seeds 19192) :=
  moveClause r 19192 (sparseMask 0x1752939) (by decide +kernel) fun h =>
  let h0 := neg h (eq5558 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed19193 (r : Model) : Yes (asgn r) (seeds 19193) :=
  moveClause r 19193 (sparseMask 0x152939) (by decide +kernel) fun h =>
  let h0 := neg h (eq5558 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.2 h1

theorem seed19194 (r : Model) : Yes (asgn r) (seeds 19194) :=
  moveClause r 19194 (sparseMask 0x160176293a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5558 r) rfl
  let h1 := pos h (eq188 r) rfl
  let h2 := pos h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19195 (r : Model) : Yes (asgn r) (seeds 19195) :=
  moveClause r 19195 (sparseMask 0x2939293b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5559 r) rfl
  let h1 := neg h (eq5558 r) rfl
  h0.1 h1

theorem seed19196 (r : Model) : Yes (asgn r) (seeds 19196) :=
  moveClause r 19196 (sparseMask 0xa37293b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5559 r) rfl
  let h1 := neg h (eq1309 r) rfl
  h0.2.1 h1

theorem seed19197 (r : Model) : Yes (asgn r) (seeds 19197) :=
  moveClause r 19197 (sparseMask 0x7bb293b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5559 r) rfl
  let h1 := neg h (eq991 r) rfl
  h0.2.2 h1

theorem seed19198 (r : Model) : Yes (asgn r) (seeds 19198) :=
  moveClause r 19198 (sparseMask 0x7bc0a38293a293c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5559 r) rfl
  let h1 := pos h (eq5558 r) rfl
  let h2 := pos h (eq1309 r) rfl
  let h3 := pos h (eq991 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19199 (r : Model) : Yes (asgn r) (seeds 19199) :=
  moveClause r 19199 (sparseMask 0x199293d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5560 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed19200 (r : Model) : Yes (asgn r) (seeds 19200) :=
  moveClause r 19200 (sparseMask 0x21293d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5560 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.2 h1

theorem seed19201 (r : Model) : Yes (asgn r) (seeds 19201) :=
  moveClause r 19201 (sparseMask 0x22019a293e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5560 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19202 (r : Model) : Yes (asgn r) (seeds 19202) :=
  moveClause r 19202 (sparseMask 0x293d293f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5561 r) rfl
  let h1 := neg h (eq5560 r) rfl
  h0.1 h1

theorem seed19203 (r : Model) : Yes (asgn r) (seeds 19203) :=
  moveClause r 19203 (sparseMask 0xa49293f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5561 r) rfl
  let h1 := neg h (eq1318 r) rfl
  h0.2.1 h1

theorem seed19204 (r : Model) : Yes (asgn r) (seeds 19204) :=
  moveClause r 19204 (sparseMask 0x909293f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5561 r) rfl
  let h1 := neg h (eq1158 r) rfl
  h0.2.2 h1

theorem seed19205 (r : Model) : Yes (asgn r) (seeds 19205) :=
  moveClause r 19205 (sparseMask 0x90a0a4a293e2940) (by decide +kernel) fun h =>
  let h0 := pos h (eq5561 r) rfl
  let h1 := pos h (eq5560 r) rfl
  let h2 := pos h (eq1318 r) rfl
  let h3 := pos h (eq1158 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19206 (r : Model) : Yes (asgn r) (seeds 19206) :=
  moveClause r 19206 (sparseMask 0x272941) (by decide +kernel) fun h =>
  let h0 := neg h (eq5562 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.2 h1

theorem seed19207 (r : Model) : Yes (asgn r) (seeds 19207) :=
  moveClause r 19207 (sparseMask 0x28019e2942) (by decide +kernel) fun h =>
  let h0 := pos h (eq5562 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq21 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19208 (r : Model) : Yes (asgn r) (seeds 19208) :=
  moveClause r 19208 (sparseMask 0x29412943) (by decide +kernel) fun h =>
  let h0 := neg h (eq5563 r) rfl
  let h1 := neg h (eq5562 r) rfl
  h0.1 h1

theorem seed19209 (r : Model) : Yes (asgn r) (seeds 19209) :=
  moveClause r 19209 (sparseMask 0xa4d2943) (by decide +kernel) fun h =>
  let h0 := neg h (eq5563 r) rfl
  let h1 := neg h (eq1320 r) rfl
  h0.2.1 h1

theorem seed19210 (r : Model) : Yes (asgn r) (seeds 19210) :=
  moveClause r 19210 (sparseMask 0x97d2943) (by decide +kernel) fun h =>
  let h0 := neg h (eq5563 r) rfl
  let h1 := neg h (eq1216 r) rfl
  h0.2.2 h1

theorem seed19211 (r : Model) : Yes (asgn r) (seeds 19211) :=
  moveClause r 19211 (sparseMask 0x97e0a4e29422944) (by decide +kernel) fun h =>
  let h0 := pos h (eq5563 r) rfl
  let h1 := pos h (eq5562 r) rfl
  let h2 := pos h (eq1320 r) rfl
  let h3 := pos h (eq1216 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19213 (r : Model) : Yes (asgn r) (seeds 19213) :=
  moveClause r 19213 (sparseMask 0x32945) (by decide +kernel) fun h =>
  let h0 := neg h (eq5564 r) rfl
  let h1 := neg h (eq3 r) rfl
  h0.2 h1

theorem seed19214 (r : Model) : Yes (asgn r) (seeds 19214) :=
  moveClause r 19214 (sparseMask 0xa4f2947) (by decide +kernel) fun h =>
  let h0 := neg h (eq5565 r) rfl
  let h1 := neg h (eq1321 r) rfl
  h0.2.1 h1

theorem seed19215 (r : Model) : Yes (asgn r) (seeds 19215) :=
  moveClause r 19215 (sparseMask 0x5b2947) (by decide +kernel) fun h =>
  let h0 := neg h (eq5565 r) rfl
  let h1 := neg h (eq47 r) rfl
  h0.2.2 h1

theorem seed19216 (r : Model) : Yes (asgn r) (seeds 19216) :=
  moveClause r 19216 (sparseMask 0x5c0a5029462948) (by decide +kernel) fun h =>
  let h0 := pos h (eq5565 r) rfl
  let h1 := pos h (eq5564 r) rfl
  let h2 := pos h (eq1321 r) rfl
  let h3 := pos h (eq47 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19217 (r : Model) : Yes (asgn r) (seeds 19217) :=
  moveClause r 19217 (sparseMask 0x2052949) (by decide +kernel) fun h =>
  let h0 := neg h (eq5566 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.1 h1

theorem seed19218 (r : Model) : Yes (asgn r) (seeds 19218) :=
  moveClause r 19218 (sparseMask 0x820206294a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5566 r) rfl
  let h1 := pos h (eq260 r) rfl
  let h2 := pos h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19219 (r : Model) : Yes (asgn r) (seeds 19219) :=
  moveClause r 19219 (sparseMask 0x2949294b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5567 r) rfl
  let h1 := neg h (eq5566 r) rfl
  h0.1 h1

theorem seed19220 (r : Model) : Yes (asgn r) (seeds 19220) :=
  moveClause r 19220 (sparseMask 0x9e3294b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5567 r) rfl
  let h1 := neg h (eq1267 r) rfl
  h0.2.1 h1

theorem seed19221 (r : Model) : Yes (asgn r) (seeds 19221) :=
  moveClause r 19221 (sparseMask 0x30b294b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5567 r) rfl
  let h1 := neg h (eq391 r) rfl
  h0.2.2 h1

theorem seed19222 (r : Model) : Yes (asgn r) (seeds 19222) :=
  moveClause r 19222 (sparseMask 0x30c09e4294a294c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5567 r) rfl
  let h1 := pos h (eq5566 r) rfl
  let h2 := pos h (eq1267 r) rfl
  let h3 := pos h (eq391 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19223 (r : Model) : Yes (asgn r) (seeds 19223) :=
  moveClause r 19223 (sparseMask 0x227294d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5568 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.1 h1

theorem seed19224 (r : Model) : Yes (asgn r) (seeds 19224) :=
  moveClause r 19224 (sparseMask 0xbc0228294e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5568 r) rfl
  let h1 := pos h (eq277 r) rfl
  let h2 := pos h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19225 (r : Model) : Yes (asgn r) (seeds 19225) :=
  moveClause r 19225 (sparseMask 0x294d294f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5569 r) rfl
  let h1 := neg h (eq5568 r) rfl
  h0.1 h1

theorem seed19226 (r : Model) : Yes (asgn r) (seeds 19226) :=
  moveClause r 19226 (sparseMask 0x9f9294f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5569 r) rfl
  let h1 := neg h (eq1278 r) rfl
  h0.2.1 h1

theorem seed19227 (r : Model) : Yes (asgn r) (seeds 19227) :=
  moveClause r 19227 (sparseMask 0x419294f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5569 r) rfl
  let h1 := neg h (eq526 r) rfl
  h0.2.2 h1

theorem seed19228 (r : Model) : Yes (asgn r) (seeds 19228) :=
  moveClause r 19228 (sparseMask 0x41a09fa294e2950) (by decide +kernel) fun h =>
  let h0 := pos h (eq5569 r) rfl
  let h1 := pos h (eq5568 r) rfl
  let h2 := pos h (eq1278 r) rfl
  let h3 := pos h (eq526 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19229 (r : Model) : Yes (asgn r) (seeds 19229) :=
  moveClause r 19229 (sparseMask 0x2492951) (by decide +kernel) fun h =>
  let h0 := neg h (eq5570 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed19230 (r : Model) : Yes (asgn r) (seeds 19230) :=
  moveClause r 19230 (sparseMask 0xf52951) (by decide +kernel) fun h =>
  let h0 := neg h (eq5570 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.2 h1

theorem seed19231 (r : Model) : Yes (asgn r) (seeds 19231) :=
  moveClause r 19231 (sparseMask 0xf6024a2952) (by decide +kernel) fun h =>
  let h0 := pos h (eq5570 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := pos h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19232 (r : Model) : Yes (asgn r) (seeds 19232) :=
  moveClause r 19232 (sparseMask 0x29512953) (by decide +kernel) fun h =>
  let h0 := neg h (eq5571 r) rfl
  let h1 := neg h (eq5570 r) rfl
  h0.1 h1

theorem seed19233 (r : Model) : Yes (asgn r) (seeds 19233) :=
  moveClause r 19233 (sparseMask 0xa0d2953) (by decide +kernel) fun h =>
  let h0 := neg h (eq5571 r) rfl
  let h1 := neg h (eq1288 r) rfl
  h0.2.1 h1

theorem seed19234 (r : Model) : Yes (asgn r) (seeds 19234) :=
  moveClause r 19234 (sparseMask 0x5212953) (by decide +kernel) fun h =>
  let h0 := neg h (eq5571 r) rfl
  let h1 := neg h (eq658 r) rfl
  h0.2.2 h1

theorem seed19235 (r : Model) : Yes (asgn r) (seeds 19235) :=
  moveClause r 19235 (sparseMask 0x5220a0e29522954) (by decide +kernel) fun h =>
  let h0 := pos h (eq5571 r) rfl
  let h1 := pos h (eq5570 r) rfl
  let h2 := pos h (eq1288 r) rfl
  let h3 := pos h (eq658 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19236 (r : Model) : Yes (asgn r) (seeds 19236) :=
  moveClause r 19236 (sparseMask 0x1272955) (by decide +kernel) fun h =>
  let h0 := neg h (eq5572 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed19237 (r : Model) : Yes (asgn r) (seeds 19237) :=
  moveClause r 19237 (sparseMask 0x92955) (by decide +kernel) fun h =>
  let h0 := neg h (eq5572 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.2 h1

theorem seed19238 (r : Model) : Yes (asgn r) (seeds 19238) :=
  moveClause r 19238 (sparseMask 0xa01282956) (by decide +kernel) fun h =>
  let h0 := pos h (eq5572 r) rfl
  let h1 := pos h (eq149 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19239 (r : Model) : Yes (asgn r) (seeds 19239) :=
  moveClause r 19239 (sparseMask 0x29552957) (by decide +kernel) fun h =>
  let h0 := neg h (eq5573 r) rfl
  let h1 := neg h (eq5572 r) rfl
  h0.1 h1

theorem seed19240 (r : Model) : Yes (asgn r) (seeds 19240) :=
  moveClause r 19240 (sparseMask 0xa1d2957) (by decide +kernel) fun h =>
  let h0 := neg h (eq5573 r) rfl
  let h1 := neg h (eq1296 r) rfl
  h0.2.1 h1

theorem seed19241 (r : Model) : Yes (asgn r) (seeds 19241) :=
  moveClause r 19241 (sparseMask 0x61b2957) (by decide +kernel) fun h =>
  let h0 := neg h (eq5573 r) rfl
  let h1 := neg h (eq783 r) rfl
  h0.2.2 h1

theorem seed19242 (r : Model) : Yes (asgn r) (seeds 19242) :=
  moveClause r 19242 (sparseMask 0x61c0a1e29562958) (by decide +kernel) fun h =>
  let h0 := pos h (eq5573 r) rfl
  let h1 := pos h (eq5572 r) rfl
  let h2 := pos h (eq1296 r) rfl
  let h3 := pos h (eq783 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19243 (r : Model) : Yes (asgn r) (seeds 19243) :=
  moveClause r 19243 (sparseMask 0x1532959) (by decide +kernel) fun h =>
  let h0 := neg h (eq5574 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed19244 (r : Model) : Yes (asgn r) (seeds 19244) :=
  moveClause r 19244 (sparseMask 0xf2959) (by decide +kernel) fun h =>
  let h0 := neg h (eq5574 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.2 h1

theorem seed19245 (r : Model) : Yes (asgn r) (seeds 19245) :=
  moveClause r 19245 (sparseMask 0x100154295a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5574 r) rfl
  let h1 := pos h (eq171 r) rfl
  let h2 := pos h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19246 (r : Model) : Yes (asgn r) (seeds 19246) :=
  moveClause r 19246 (sparseMask 0x2959295b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5575 r) rfl
  let h1 := neg h (eq5574 r) rfl
  h0.1 h1

theorem seed19247 (r : Model) : Yes (asgn r) (seeds 19247) :=
  moveClause r 19247 (sparseMask 0xa2b295b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5575 r) rfl
  let h1 := neg h (eq1303 r) rfl
  h0.2.1 h1

theorem seed19248 (r : Model) : Yes (asgn r) (seeds 19248) :=
  moveClause r 19248 (sparseMask 0x6f9295b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5575 r) rfl
  let h1 := neg h (eq894 r) rfl
  h0.2.2 h1

theorem seed19249 (r : Model) : Yes (asgn r) (seeds 19249) :=
  moveClause r 19249 (sparseMask 0x6fa0a2c295a295c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5575 r) rfl
  let h1 := pos h (eq5574 r) rfl
  let h2 := pos h (eq1303 r) rfl
  let h3 := pos h (eq894 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19250 (r : Model) : Yes (asgn r) (seeds 19250) :=
  moveClause r 19250 (sparseMask 0x179295d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5576 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed19251 (r : Model) : Yes (asgn r) (seeds 19251) :=
  moveClause r 19251 (sparseMask 0x15295d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5576 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.2 h1

theorem seed19252 (r : Model) : Yes (asgn r) (seeds 19252) :=
  moveClause r 19252 (sparseMask 0x16017a295e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5576 r) rfl
  let h1 := pos h (eq190 r) rfl
  let h2 := pos h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19253 (r : Model) : Yes (asgn r) (seeds 19253) :=
  moveClause r 19253 (sparseMask 0x295d295f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5577 r) rfl
  let h1 := neg h (eq5576 r) rfl
  h0.1 h1

theorem seed19254 (r : Model) : Yes (asgn r) (seeds 19254) :=
  moveClause r 19254 (sparseMask 0xa37295f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5577 r) rfl
  let h1 := neg h (eq1309 r) rfl
  h0.2.1 h1

theorem seed19255 (r : Model) : Yes (asgn r) (seeds 19255) :=
  moveClause r 19255 (sparseMask 0x7c1295f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5577 r) rfl
  let h1 := neg h (eq994 r) rfl
  h0.2.2 h1

theorem seed19256 (r : Model) : Yes (asgn r) (seeds 19256) :=
  moveClause r 19256 (sparseMask 0x7c20a38295e2960) (by decide +kernel) fun h =>
  let h0 := pos h (eq5577 r) rfl
  let h1 := pos h (eq5576 r) rfl
  let h2 := pos h (eq1309 r) rfl
  let h3 := pos h (eq994 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19257 (r : Model) : Yes (asgn r) (seeds 19257) :=
  moveClause r 19257 (sparseMask 0x1992961) (by decide +kernel) fun h =>
  let h0 := neg h (eq5578 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed19258 (r : Model) : Yes (asgn r) (seeds 19258) :=
  moveClause r 19258 (sparseMask 0x1b2961) (by decide +kernel) fun h =>
  let h0 := neg h (eq5578 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.2 h1

theorem seed19259 (r : Model) : Yes (asgn r) (seeds 19259) :=
  moveClause r 19259 (sparseMask 0x1c019a2962) (by decide +kernel) fun h =>
  let h0 := pos h (eq5578 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq15 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
