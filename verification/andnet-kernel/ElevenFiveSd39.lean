import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed7020 (r : Model) : Yes (asgn r) (seeds 7020) :=
  moveClause r 7020 (sparseMask 0x2e110b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2204 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed7021 (r : Model) : Yes (asgn r) (seeds 7021) :=
  moveClause r 7021 (sparseMask 0x72110b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2204 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.2

theorem seed7022 (r : Model) : Yes (asgn r) (seeds 7022) :=
  moveClause r 7022 (sparseMask 0x38110d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2205 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed7023 (r : Model) : Yes (asgn r) (seeds 7023) :=
  moveClause r 7023 (sparseMask 0x76110d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2205 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.2

theorem seed7024 (r : Model) : Yes (asgn r) (seeds 7024) :=
  moveClause r 7024 (sparseMask 0x42110f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2206 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed7025 (r : Model) : Yes (asgn r) (seeds 7025) :=
  moveClause r 7025 (sparseMask 0x7a110f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2206 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.2

theorem seed7026 (r : Model) : Yes (asgn r) (seeds 7026) :=
  moveClause r 7026 (sparseMask 0x561111) (by decide +kernel) fun h =>
  let h0 := neg h (eq2207 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed7027 (r : Model) : Yes (asgn r) (seeds 7027) :=
  moveClause r 7027 (sparseMask 0x601113) (by decide +kernel) fun h =>
  let h0 := neg h (eq2208 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed7029 (r : Model) : Yes (asgn r) (seeds 7029) :=
  moveClause r 7029 (sparseMask 0x303033704c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq387 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq413 r) rfl
  r.q.triangle 2 8 3 h0 h1 h2

theorem seed7031 (r : Model) : Yes (asgn r) (seeds 7031) :=
  moveClause r 7031 (sparseMask 0x1231115) (by decide +kernel) fun h =>
  let h0 := neg h (eq2209 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed7032 (r : Model) : Yes (asgn r) (seeds 7032) :=
  moveClause r 7032 (sparseMask 0x14f1117) (by decide +kernel) fun h =>
  let h0 := neg h (eq2210 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed7033 (r : Model) : Yes (asgn r) (seeds 7033) :=
  moveClause r 7033 (sparseMask 0x1751119) (by decide +kernel) fun h =>
  let h0 := neg h (eq2211 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed7034 (r : Model) : Yes (asgn r) (seeds 7034) :=
  moveClause r 7034 (sparseMask 0x82111b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2212 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed7035 (r : Model) : Yes (asgn r) (seeds 7035) :=
  moveClause r 7035 (sparseMask 0x19d111d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2213 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed7039 (r : Model) : Yes (asgn r) (seeds 7039) :=
  moveClause r 7039 (sparseMask 0x123111f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2214 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed7040 (r : Model) : Yes (asgn r) (seeds 7040) :=
  moveClause r 7040 (sparseMask 0x72111f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2214 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.1

theorem seed7041 (r : Model) : Yes (asgn r) (seeds 7041) :=
  moveClause r 7041 (sparseMask 0x100111f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2214 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed7042 (r : Model) : Yes (asgn r) (seeds 7042) :=
  moveClause r 7042 (sparseMask 0x761121) (by decide +kernel) fun h =>
  let h0 := neg h (eq2215 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed7043 (r : Model) : Yes (asgn r) (seeds 7043) :=
  moveClause r 7043 (sparseMask 0x1041121) (by decide +kernel) fun h =>
  let h0 := neg h (eq2215 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed7044 (r : Model) : Yes (asgn r) (seeds 7044) :=
  moveClause r 7044 (sparseMask 0x7a1123) (by decide +kernel) fun h =>
  let h0 := neg h (eq2216 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed7045 (r : Model) : Yes (asgn r) (seeds 7045) :=
  moveClause r 7045 (sparseMask 0x1081123) (by decide +kernel) fun h =>
  let h0 := neg h (eq2216 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed7046 (r : Model) : Yes (asgn r) (seeds 7046) :=
  moveClause r 7046 (sparseMask 0x821125) (by decide +kernel) fun h =>
  let h0 := neg h (eq2217 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed7047 (r : Model) : Yes (asgn r) (seeds 7047) :=
  moveClause r 7047 (sparseMask 0x1101125) (by decide +kernel) fun h =>
  let h0 := neg h (eq2217 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed7048 (r : Model) : Yes (asgn r) (seeds 7048) :=
  moveClause r 7048 (sparseMask 0x861127) (by decide +kernel) fun h =>
  let h0 := neg h (eq2218 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed7049 (r : Model) : Yes (asgn r) (seeds 7049) :=
  moveClause r 7049 (sparseMask 0x1141127) (by decide +kernel) fun h =>
  let h0 := neg h (eq2218 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed7052 (r : Model) : Yes (asgn r) (seeds 7052) :=
  moveClause r 7052 (sparseMask 0x303037706b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq387 r) rfl
  let h1 := neg h (eq858 r) rfl
  let h2 := neg h (eq445 r) rfl
  r.q.triangle 2 8 5 h0 h1 h2

theorem seed7054 (r : Model) : Yes (asgn r) (seeds 7054) :=
  moveClause r 7054 (sparseMask 0x14f1129) (by decide +kernel) fun h =>
  let h0 := neg h (eq2219 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed7055 (r : Model) : Yes (asgn r) (seeds 7055) :=
  moveClause r 7055 (sparseMask 0x1321129) (by decide +kernel) fun h =>
  let h0 := neg h (eq2219 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed7056 (r : Model) : Yes (asgn r) (seeds 7056) :=
  moveClause r 7056 (sparseMask 0x175112b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2220 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed7057 (r : Model) : Yes (asgn r) (seeds 7057) :=
  moveClause r 7057 (sparseMask 0x7a112b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2220 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed7058 (r : Model) : Yes (asgn r) (seeds 7058) :=
  moveClause r 7058 (sparseMask 0x13e112d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2221 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed7059 (r : Model) : Yes (asgn r) (seeds 7059) :=
  moveClause r 7059 (sparseMask 0x19d112f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2222 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed7060 (r : Model) : Yes (asgn r) (seeds 7060) :=
  moveClause r 7060 (sparseMask 0x86112f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2222 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed7061 (r : Model) : Yes (asgn r) (seeds 7061) :=
  moveClause r 7061 (sparseMask 0x142112f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2222 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed7065 (r : Model) : Yes (asgn r) (seeds 7065) :=
  moveClause r 7065 (sparseMask 0x1751131) (by decide +kernel) fun h =>
  let h0 := neg h (eq2223 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed7066 (r : Model) : Yes (asgn r) (seeds 7066) :=
  moveClause r 7066 (sparseMask 0x7a1131) (by decide +kernel) fun h =>
  let h0 := neg h (eq2223 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed7067 (r : Model) : Yes (asgn r) (seeds 7067) :=
  moveClause r 7067 (sparseMask 0x821133) (by decide +kernel) fun h =>
  let h0 := neg h (eq2224 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed7068 (r : Model) : Yes (asgn r) (seeds 7068) :=
  moveClause r 7068 (sparseMask 0x1661133) (by decide +kernel) fun h =>
  let h0 := neg h (eq2224 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed7069 (r : Model) : Yes (asgn r) (seeds 7069) :=
  moveClause r 7069 (sparseMask 0x19d1135) (by decide +kernel) fun h =>
  let h0 := neg h (eq2225 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed7070 (r : Model) : Yes (asgn r) (seeds 7070) :=
  moveClause r 7070 (sparseMask 0x861135) (by decide +kernel) fun h =>
  let h0 := neg h (eq2225 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed7071 (r : Model) : Yes (asgn r) (seeds 7071) :=
  moveClause r 7071 (sparseMask 0x16a1135) (by decide +kernel) fun h =>
  let h0 := neg h (eq2225 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed7074 (r : Model) : Yes (asgn r) (seeds 7074) :=
  moveClause r 7074 (sparseMask 0x30303a9083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq387 r) rfl
  let h1 := neg h (eq1057 r) rfl
  let h2 := neg h (eq470 r) rfl
  r.q.triangle 2 8 7 h0 h1 h2

theorem seed7076 (r : Model) : Yes (asgn r) (seeds 7076) :=
  moveClause r 7076 (sparseMask 0x821137) (by decide +kernel) fun h =>
  let h0 := neg h (eq2226 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed7077 (r : Model) : Yes (asgn r) (seeds 7077) :=
  moveClause r 7077 (sparseMask 0x19d1139) (by decide +kernel) fun h =>
  let h0 := neg h (eq2227 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed7081 (r : Model) : Yes (asgn r) (seeds 7081) :=
  moveClause r 7081 (sparseMask 0x1be113b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2228 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed7084 (r : Model) : Yes (asgn r) (seeds 7084) :=
  moveClause r 7084 (sparseMask 0x30303e30877) (by decide +kernel) fun h =>
  let h0 := neg h (eq387 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq499 r) rfl
  r.q.triangle 2 8 10 h0 h1 h2

theorem seed7089 (r : Model) : Yes (asgn r) (seeds 7089) :=
  moveClause r 7089 (sparseMask 0x8113d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2229 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed7090 (r : Model) : Yes (asgn r) (seeds 7090) :=
  moveClause r 7090 (sparseMask 0xe113f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2230 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed7091 (r : Model) : Yes (asgn r) (seeds 7091) :=
  moveClause r 7091 (sparseMask 0x141141) (by decide +kernel) fun h =>
  let h0 := neg h (eq2231 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed7092 (r : Model) : Yes (asgn r) (seeds 7092) :=
  moveClause r 7092 (sparseMask 0x1a1143) (by decide +kernel) fun h =>
  let h0 := neg h (eq2232 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed7093 (r : Model) : Yes (asgn r) (seeds 7093) :=
  moveClause r 7093 (sparseMask 0x1b71145) (by decide +kernel) fun h =>
  let h0 := neg h (eq2233 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed7094 (r : Model) : Yes (asgn r) (seeds 7094) :=
  moveClause r 7094 (sparseMask 0x261145) (by decide +kernel) fun h =>
  let h0 := neg h (eq2233 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed7095 (r : Model) : Yes (asgn r) (seeds 7095) :=
  moveClause r 7095 (sparseMask 0x861145) (by decide +kernel) fun h =>
  let h0 := neg h (eq2233 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.2

theorem seed7097 (r : Model) : Yes (asgn r) (seeds 7097) :=
  moveClause r 7097 (sparseMask 0x20302c50309) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq259 r) rfl
  r.q.triangle 2 9 1 h0 h1 h2

theorem seed7099 (r : Model) : Yes (asgn r) (seeds 7099) :=
  moveClause r 7099 (sparseMask 0x2e1147) (by decide +kernel) fun h =>
  let h0 := neg h (eq2234 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed7100 (r : Model) : Yes (asgn r) (seeds 7100) :=
  moveClause r 7100 (sparseMask 0x381149) (by decide +kernel) fun h =>
  let h0 := neg h (eq2235 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed7101 (r : Model) : Yes (asgn r) (seeds 7101) :=
  moveClause r 7101 (sparseMask 0x7a114b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2236 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.2

theorem seed7102 (r : Model) : Yes (asgn r) (seeds 7102) :=
  moveClause r 7102 (sparseMask 0x199114d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2237 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed7103 (r : Model) : Yes (asgn r) (seeds 7103) :=
  moveClause r 7103 (sparseMask 0x7e114d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2237 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.2

theorem seed7104 (r : Model) : Yes (asgn r) (seeds 7104) :=
  moveClause r 7104 (sparseMask 0x60114f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2238 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed7106 (r : Model) : Yes (asgn r) (seeds 7106) :=
  moveClause r 7106 (sparseMask 0x309033704db) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq413 r) rfl
  r.q.triangle 2 9 3 h0 h1 h2

theorem seed7108 (r : Model) : Yes (asgn r) (seeds 7108) :=
  moveClause r 7108 (sparseMask 0x721151) (by decide +kernel) fun h =>
  let h0 := neg h (eq2239 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.1

theorem seed7109 (r : Model) : Yes (asgn r) (seeds 7109) :=
  moveClause r 7109 (sparseMask 0xc61151) (by decide +kernel) fun h =>
  let h0 := neg h (eq2239 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed7110 (r : Model) : Yes (asgn r) (seeds 7110) :=
  moveClause r 7110 (sparseMask 0x761153) (by decide +kernel) fun h =>
  let h0 := neg h (eq2240 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed7111 (r : Model) : Yes (asgn r) (seeds 7111) :=
  moveClause r 7111 (sparseMask 0xca1153) (by decide +kernel) fun h =>
  let h0 := neg h (eq2240 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed7112 (r : Model) : Yes (asgn r) (seeds 7112) :=
  moveClause r 7112 (sparseMask 0x7a1155) (by decide +kernel) fun h =>
  let h0 := neg h (eq2241 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed7113 (r : Model) : Yes (asgn r) (seeds 7113) :=
  moveClause r 7113 (sparseMask 0xce1155) (by decide +kernel) fun h =>
  let h0 := neg h (eq2241 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed7114 (r : Model) : Yes (asgn r) (seeds 7114) :=
  moveClause r 7114 (sparseMask 0x7e1157) (by decide +kernel) fun h =>
  let h0 := neg h (eq2242 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed7115 (r : Model) : Yes (asgn r) (seeds 7115) :=
  moveClause r 7115 (sparseMask 0xd21157) (by decide +kernel) fun h =>
  let h0 := neg h (eq2242 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed7116 (r : Model) : Yes (asgn r) (seeds 7116) :=
  moveClause r 7116 (sparseMask 0xda1159) (by decide +kernel) fun h =>
  let h0 := neg h (eq2243 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed7119 (r : Model) : Yes (asgn r) (seeds 7119) :=
  moveClause r 7119 (sparseMask 0x309035905dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq430 r) rfl
  r.q.triangle 2 9 4 h0 h1 h2

theorem seed7121 (r : Model) : Yes (asgn r) (seeds 7121) :=
  moveClause r 7121 (sparseMask 0x127115b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2244 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed7122 (r : Model) : Yes (asgn r) (seeds 7122) :=
  moveClause r 7122 (sparseMask 0x72115b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2244 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.1

theorem seed7123 (r : Model) : Yes (asgn r) (seeds 7123) :=
  moveClause r 7123 (sparseMask 0x76115d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2245 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed7124 (r : Model) : Yes (asgn r) (seeds 7124) :=
  moveClause r 7124 (sparseMask 0x104115d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2245 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed7125 (r : Model) : Yes (asgn r) (seeds 7125) :=
  moveClause r 7125 (sparseMask 0x7a115f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2246 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed7126 (r : Model) : Yes (asgn r) (seeds 7126) :=
  moveClause r 7126 (sparseMask 0x108115f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2246 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed7127 (r : Model) : Yes (asgn r) (seeds 7127) :=
  moveClause r 7127 (sparseMask 0x7e1161) (by decide +kernel) fun h =>
  let h0 := neg h (eq2247 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed7128 (r : Model) : Yes (asgn r) (seeds 7128) :=
  moveClause r 7128 (sparseMask 0x10c1161) (by decide +kernel) fun h =>
  let h0 := neg h (eq2247 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed7129 (r : Model) : Yes (asgn r) (seeds 7129) :=
  moveClause r 7129 (sparseMask 0x1141163) (by decide +kernel) fun h =>
  let h0 := neg h (eq2248 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed7133 (r : Model) : Yes (asgn r) (seeds 7133) :=
  moveClause r 7133 (sparseMask 0x1531165) (by decide +kernel) fun h =>
  let h0 := neg h (eq2249 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed7134 (r : Model) : Yes (asgn r) (seeds 7134) :=
  moveClause r 7134 (sparseMask 0x7a1167) (by decide +kernel) fun h =>
  let h0 := neg h (eq2250 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed7135 (r : Model) : Yes (asgn r) (seeds 7135) :=
  moveClause r 7135 (sparseMask 0x1361167) (by decide +kernel) fun h =>
  let h0 := neg h (eq2250 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed7136 (r : Model) : Yes (asgn r) (seeds 7136) :=
  moveClause r 7136 (sparseMask 0x7e1169) (by decide +kernel) fun h =>
  let h0 := neg h (eq2251 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed7137 (r : Model) : Yes (asgn r) (seeds 7137) :=
  moveClause r 7137 (sparseMask 0x13a1169) (by decide +kernel) fun h =>
  let h0 := neg h (eq2251 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed7138 (r : Model) : Yes (asgn r) (seeds 7138) :=
  moveClause r 7138 (sparseMask 0x1b7116b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2252 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed7139 (r : Model) : Yes (asgn r) (seeds 7139) :=
  moveClause r 7139 (sparseMask 0x142116b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2252 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed7142 (r : Model) : Yes (asgn r) (seeds 7142) :=
  moveClause r 7142 (sparseMask 0x30903910793) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq458 r) rfl
  r.q.triangle 2 9 6 h0 h1 h2

theorem seed7144 (r : Model) : Yes (asgn r) (seeds 7144) :=
  moveClause r 7144 (sparseMask 0x7a116d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2253 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed7145 (r : Model) : Yes (asgn r) (seeds 7145) :=
  moveClause r 7145 (sparseMask 0x7e116f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2254 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed7146 (r : Model) : Yes (asgn r) (seeds 7146) :=
  moveClause r 7146 (sparseMask 0x16a1171) (by decide +kernel) fun h =>
  let h0 := neg h (eq2255 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed7151 (r : Model) : Yes (asgn r) (seeds 7151) :=
  moveClause r 7151 (sparseMask 0x30903bf08f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq481 r) rfl
  r.q.triangle 2 9 8 h0 h1 h2

theorem seed7153 (r : Model) : Yes (asgn r) (seeds 7153) :=
  moveClause r 7153 (sparseMask 0x1a81173) (by decide +kernel) fun h =>
  let h0 := neg h (eq2258 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed7156 (r : Model) : Yes (asgn r) (seeds 7156) :=
  moveClause r 7156 (sparseMask 0x30903e3090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq499 r) rfl
  r.q.triangle 2 9 10 h0 h1 h2

theorem seed7160 (r : Model) : Yes (asgn r) (seeds 7160) :=
  moveClause r 7160 (sparseMask 0x6b01c1030f) (by decide +kernel) fun h =>
  let h0 := neg h (eq393 r) rfl
  let h1 := neg h (eq226 r) rfl
  let h2 := neg h (eq55 r) rfl
  r.q.triangle 2 10 0 h0 h1 h2

theorem seed7162 (r : Model) : Yes (asgn r) (seeds 7162) :=
  moveClause r 7162 (sparseMask 0x81175) (by decide +kernel) fun h =>
  let h0 := neg h (eq2259 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed7163 (r : Model) : Yes (asgn r) (seeds 7163) :=
  moveClause r 7163 (sparseMask 0xe1177) (by decide +kernel) fun h =>
  let h0 := neg h (eq2260 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed7164 (r : Model) : Yes (asgn r) (seeds 7164) :=
  moveClause r 7164 (sparseMask 0x141179) (by decide +kernel) fun h =>
  let h0 := neg h (eq2261 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed7165 (r : Model) : Yes (asgn r) (seeds 7165) :=
  moveClause r 7165 (sparseMask 0x1a117b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2262 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed7166 (r : Model) : Yes (asgn r) (seeds 7166) :=
  moveClause r 7166 (sparseMask 0x20117d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2263 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed7169 (r : Model) : Yes (asgn r) (seeds 7169) :=
  moveClause r 7169 (sparseMask 0x2e117f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2264 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed7170 (r : Model) : Yes (asgn r) (seeds 7170) :=
  moveClause r 7170 (sparseMask 0x72117f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2264 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.2

theorem seed7171 (r : Model) : Yes (asgn r) (seeds 7171) :=
  moveClause r 7171 (sparseMask 0x381181) (by decide +kernel) fun h =>
  let h0 := neg h (eq2265 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed7172 (r : Model) : Yes (asgn r) (seeds 7172) :=
  moveClause r 7172 (sparseMask 0x761181) (by decide +kernel) fun h =>
  let h0 := neg h (eq2265 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.2

theorem seed7173 (r : Model) : Yes (asgn r) (seeds 7173) :=
  moveClause r 7173 (sparseMask 0x421183) (by decide +kernel) fun h =>
  let h0 := neg h (eq2266 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed7174 (r : Model) : Yes (asgn r) (seeds 7174) :=
  moveClause r 7174 (sparseMask 0x7a1183) (by decide +kernel) fun h =>
  let h0 := neg h (eq2266 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.2

theorem seed7175 (r : Model) : Yes (asgn r) (seeds 7175) :=
  moveClause r 7175 (sparseMask 0x4c1185) (by decide +kernel) fun h =>
  let h0 := neg h (eq2267 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed7176 (r : Model) : Yes (asgn r) (seeds 7176) :=
  moveClause r 7176 (sparseMask 0x7e1185) (by decide +kernel) fun h =>
  let h0 := neg h (eq2267 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.2

theorem seed7177 (r : Model) : Yes (asgn r) (seeds 7177) :=
  moveClause r 7177 (sparseMask 0x561187) (by decide +kernel) fun h =>
  let h0 := neg h (eq2268 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed7178 (r : Model) : Yes (asgn r) (seeds 7178) :=
  moveClause r 7178 (sparseMask 0x821187) (by decide +kernel) fun h =>
  let h0 := neg h (eq2268 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.2

theorem seed7180 (r : Model) : Yes (asgn r) (seeds 7180) :=
  moveClause r 7180 (sparseMask 0x30f033704eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq393 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq413 r) rfl
  r.q.triangle 2 10 3 h0 h1 h2

theorem seed7182 (r : Model) : Yes (asgn r) (seeds 7182) :=
  moveClause r 7182 (sparseMask 0x721189) (by decide +kernel) fun h =>
  let h0 := neg h (eq2269 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.1

theorem seed7183 (r : Model) : Yes (asgn r) (seeds 7183) :=
  moveClause r 7183 (sparseMask 0xca118b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2270 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed7184 (r : Model) : Yes (asgn r) (seeds 7184) :=
  moveClause r 7184 (sparseMask 0x7a118d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2271 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed7185 (r : Model) : Yes (asgn r) (seeds 7185) :=
  moveClause r 7185 (sparseMask 0xd2118f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2272 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed7186 (r : Model) : Yes (asgn r) (seeds 7186) :=
  moveClause r 7186 (sparseMask 0x821191) (by decide +kernel) fun h =>
  let h0 := neg h (eq2273 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed7190 (r : Model) : Yes (asgn r) (seeds 7190) :=
  moveClause r 7190 (sparseMask 0x721193) (by decide +kernel) fun h =>
  let h0 := neg h (eq2274 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.1

theorem seed7191 (r : Model) : Yes (asgn r) (seeds 7191) :=
  moveClause r 7191 (sparseMask 0x1001193) (by decide +kernel) fun h =>
  let h0 := neg h (eq2274 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed7192 (r : Model) : Yes (asgn r) (seeds 7192) :=
  moveClause r 7192 (sparseMask 0x761195) (by decide +kernel) fun h =>
  let h0 := neg h (eq2275 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed7193 (r : Model) : Yes (asgn r) (seeds 7193) :=
  moveClause r 7193 (sparseMask 0x1041195) (by decide +kernel) fun h =>
  let h0 := neg h (eq2275 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed7194 (r : Model) : Yes (asgn r) (seeds 7194) :=
  moveClause r 7194 (sparseMask 0x7a1197) (by decide +kernel) fun h =>
  let h0 := neg h (eq2276 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed7195 (r : Model) : Yes (asgn r) (seeds 7195) :=
  moveClause r 7195 (sparseMask 0x7e1199) (by decide +kernel) fun h =>
  let h0 := neg h (eq2277 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed7196 (r : Model) : Yes (asgn r) (seeds 7196) :=
  moveClause r 7196 (sparseMask 0x10c1199) (by decide +kernel) fun h =>
  let h0 := neg h (eq2277 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed7197 (r : Model) : Yes (asgn r) (seeds 7197) :=
  moveClause r 7197 (sparseMask 0x82119b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2278 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed7198 (r : Model) : Yes (asgn r) (seeds 7198) :=
  moveClause r 7198 (sparseMask 0x110119b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2278 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
