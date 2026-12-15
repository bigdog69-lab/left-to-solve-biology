import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed13140 (r : Model) : Yes (asgn r) (seeds 13140) :=
  moveClause r 13140 (sparseMask 0x17d200d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4308 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed13141 (r : Model) : Yes (asgn r) (seeds 13141) :=
  moveClause r 13141 (sparseMask 0x17a200d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4308 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed13142 (r : Model) : Yes (asgn r) (seeds 13142) :=
  moveClause r 13142 (sparseMask 0x19a200f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4309 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed13145 (r : Model) : Yes (asgn r) (seeds 13145) :=
  moveClause r 13145 (sparseMask 0x17d2011) (by decide +kernel) fun h =>
  let h0 := neg h (eq4310 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed13146 (r : Model) : Yes (asgn r) (seeds 13146) :=
  moveClause r 13146 (sparseMask 0x17a2011) (by decide +kernel) fun h =>
  let h0 := neg h (eq4310 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed13147 (r : Model) : Yes (asgn r) (seeds 13147) :=
  moveClause r 13147 (sparseMask 0x19a2013) (by decide +kernel) fun h =>
  let h0 := neg h (eq4311 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed13150 (r : Model) : Yes (asgn r) (seeds 13150) :=
  moveClause r 13150 (sparseMask 0x19d2015) (by decide +kernel) fun h =>
  let h0 := neg h (eq4312 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed13151 (r : Model) : Yes (asgn r) (seeds 13151) :=
  moveClause r 13151 (sparseMask 0x19a2015) (by decide +kernel) fun h =>
  let h0 := neg h (eq4312 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed13155 (r : Model) : Yes (asgn r) (seeds 13155) :=
  moveClause r 13155 0x5000000008 (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := pos h (eq3 r) rfl
  h2 ((r.q.mono 10 0 1 h0 (swap r 1 10 h1)))

theorem seed13156 (r : Model) : Yes (asgn r) (seeds 13156) :=
  moveClause r 13156 (sparseMask 0x5002502d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq4 r) rfl
  r.q.route 10 0 1 h0 h1 h2

theorem seed13157 (r : Model) : Yes (asgn r) (seeds 13157) :=
  moveClause r 13157 (sparseMask 0x25006e0085) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := pos h (eq56 r) rfl
  h2 ((r.q.mono 10 0 2 h0 (swap r 2 10 h1)))

theorem seed13158 (r : Model) : Yes (asgn r) (seeds 13158) :=
  moveClause r 13158 (sparseMask 0x25006f03e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq57 r) rfl
  r.q.route 10 0 2 h0 h1 h2

theorem seed13160 (r : Model) : Yes (asgn r) (seeds 13160) :=
  moveClause r 13160 (sparseMask 0x8c2017) (by decide +kernel) fun h =>
  let h0 := neg h (eq4318 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed13161 (r : Model) : Yes (asgn r) (seeds 13161) :=
  moveClause r 13161 (sparseMask 0x902019) (by decide +kernel) fun h =>
  let h0 := neg h (eq4319 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed13162 (r : Model) : Yes (asgn r) (seeds 13162) :=
  moveClause r 13162 (sparseMask 0x43201b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4320 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed13163 (r : Model) : Yes (asgn r) (seeds 13163) :=
  moveClause r 13163 (sparseMask 0x94201b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4320 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed13164 (r : Model) : Yes (asgn r) (seeds 13164) :=
  moveClause r 13164 (sparseMask 0x98201d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4321 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed13165 (r : Model) : Yes (asgn r) (seeds 13165) :=
  moveClause r 13165 (sparseMask 0x19e201d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4321 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13166 (r : Model) : Yes (asgn r) (seeds 13166) :=
  moveClause r 13166 (sparseMask 0x9c201f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4322 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed13167 (r : Model) : Yes (asgn r) (seeds 13167) :=
  moveClause r 13167 (sparseMask 0x1b8201f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4322 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13169 (r : Model) : Yes (asgn r) (seeds 13169) :=
  moveClause r 13169 (sparseMask 0x2500a800bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := pos h (eq85 r) rfl
  h2 ((r.q.mono 10 0 3 h0 (swap r 3 10 h1)))

theorem seed13170 (r : Model) : Yes (asgn r) (seeds 13170) :=
  moveClause r 13170 (sparseMask 0x2500a904eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq86 r) rfl
  r.q.route 10 0 3 h0 h1 h2

theorem seed13172 (r : Model) : Yes (asgn r) (seeds 13172) :=
  moveClause r 13172 (sparseMask 0x2500e200f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := pos h (eq114 r) rfl
  h2 ((r.q.mono 10 0 4 h0 (swap r 4 10 h1)))

theorem seed13173 (r : Model) : Yes (asgn r) (seeds 13173) :=
  moveClause r 13173 (sparseMask 0x2500e305ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq115 r) rfl
  r.q.route 10 0 4 h0 h1 h2

theorem seed13175 (r : Model) : Yes (asgn r) (seeds 13175) :=
  moveClause r 13175 (sparseMask 0x250030012b) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := pos h (eq25 r) rfl
  h2 ((r.q.mono 10 0 5 h0 (swap r 5 10 h1)))

theorem seed13176 (r : Model) : Yes (asgn r) (seeds 13176) :=
  moveClause r 13176 (sparseMask 0x25011906d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq142 r) rfl
  r.q.route 10 0 5 h0 h1 h2

theorem seed13178 (r : Model) : Yes (asgn r) (seeds 13178) :=
  moveClause r 13178 (sparseMask 0x1322021) (by decide +kernel) fun h =>
  let h0 := neg h (eq4333 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed13179 (r : Model) : Yes (asgn r) (seeds 13179) :=
  moveClause r 13179 (sparseMask 0x1582021) (by decide +kernel) fun h =>
  let h0 := neg h (eq4333 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13180 (r : Model) : Yes (asgn r) (seeds 13180) :=
  moveClause r 13180 (sparseMask 0x17e2023) (by decide +kernel) fun h =>
  let h0 := neg h (eq4334 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13181 (r : Model) : Yes (asgn r) (seeds 13181) :=
  moveClause r 13181 (sparseMask 0x13a2025) (by decide +kernel) fun h =>
  let h0 := neg h (eq4335 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed13182 (r : Model) : Yes (asgn r) (seeds 13182) :=
  moveClause r 13182 (sparseMask 0x19e2025) (by decide +kernel) fun h =>
  let h0 := neg h (eq4335 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13183 (r : Model) : Yes (asgn r) (seeds 13183) :=
  moveClause r 13183 (sparseMask 0x13e2027) (by decide +kernel) fun h =>
  let h0 := neg h (eq4336 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed13185 (r : Model) : Yes (asgn r) (seeds 13185) :=
  moveClause r 13185 (sparseMask 0x25003a0157) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq30 r) rfl
  h2 ((r.q.mono 10 0 6 h0 (swap r 6 10 h1)))

theorem seed13186 (r : Model) : Yes (asgn r) (seeds 13186) :=
  moveClause r 13186 (sparseMask 0x250147079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq165 r) rfl
  r.q.route 10 0 6 h0 h1 h2

theorem seed13188 (r : Model) : Yes (asgn r) (seeds 13188) :=
  moveClause r 13188 (sparseMask 0x17e2029) (by decide +kernel) fun h =>
  let h0 := neg h (eq4337 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13189 (r : Model) : Yes (asgn r) (seeds 13189) :=
  moveClause r 13189 (sparseMask 0x162202b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4338 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.1

theorem seed13190 (r : Model) : Yes (asgn r) (seeds 13190) :=
  moveClause r 13190 (sparseMask 0x166202d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4339 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed13192 (r : Model) : Yes (asgn r) (seeds 13192) :=
  moveClause r 13192 (sparseMask 0x250044017d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq35 r) rfl
  h2 ((r.q.mono 10 0 7 h0 (swap r 7 10 h1)))

theorem seed13193 (r : Model) : Yes (asgn r) (seeds 13193) :=
  moveClause r 13193 (sparseMask 0x25016f0857) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq185 r) rfl
  r.q.route 10 0 7 h0 h1 h2

theorem seed13195 (r : Model) : Yes (asgn r) (seeds 13195) :=
  moveClause r 13195 (sparseMask 0x184202f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4340 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.1

theorem seed13196 (r : Model) : Yes (asgn r) (seeds 13196) :=
  moveClause r 13196 (sparseMask 0x19e202f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4340 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13197 (r : Model) : Yes (asgn r) (seeds 13197) :=
  moveClause r 13197 (sparseMask 0x1882031) (by decide +kernel) fun h =>
  let h0 := neg h (eq4341 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.1

theorem seed13198 (r : Model) : Yes (asgn r) (seeds 13198) :=
  moveClause r 13198 (sparseMask 0x1b82031) (by decide +kernel) fun h =>
  let h0 := neg h (eq4341 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13200 (r : Model) : Yes (asgn r) (seeds 13200) :=
  moveClause r 13200 (sparseMask 0x25004e019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq40 r) rfl
  h2 ((r.q.mono 10 0 8 h0 (swap r 8 10 h1)))

theorem seed13201 (r : Model) : Yes (asgn r) (seeds 13201) :=
  moveClause r 13201 (sparseMask 0x25019108f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq202 r) rfl
  r.q.route 10 0 8 h0 h1 h2

theorem seed13203 (r : Model) : Yes (asgn r) (seeds 13203) :=
  moveClause r 13203 (sparseMask 0x25005801b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq45 r) rfl
  h2 ((r.q.mono 10 0 9 h0 (swap r 9 10 h1)))

theorem seed13204 (r : Model) : Yes (asgn r) (seeds 13204) :=
  moveClause r 13204 (sparseMask 0x2501ad096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq216 r) rfl
  r.q.route 10 0 9 h0 h1 h2

theorem seed13207 (r : Model) : Yes (asgn r) (seeds 13207) :=
  moveClause r 13207 (sparseMask 0x1005f01c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq226 r) rfl
  let h2 := neg h (eq2 r) rfl
  r.q.route 10 1 0 h0 h1 h2

theorem seed13209 (r : Model) : Yes (asgn r) (seeds 13209) :=
  moveClause r 13209 (sparseMask 0x82033) (by decide +kernel) fun h =>
  let h0 := neg h (eq4343 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed13210 (r : Model) : Yes (asgn r) (seeds 13210) :=
  moveClause r 13210 (sparseMask 0xe2035) (by decide +kernel) fun h =>
  let h0 := neg h (eq4344 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed13211 (r : Model) : Yes (asgn r) (seeds 13211) :=
  moveClause r 13211 (sparseMask 0x142037) (by decide +kernel) fun h =>
  let h0 := neg h (eq4345 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed13212 (r : Model) : Yes (asgn r) (seeds 13212) :=
  moveClause r 13212 (sparseMask 0x1a2039) (by decide +kernel) fun h =>
  let h0 := neg h (eq4346 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed13213 (r : Model) : Yes (asgn r) (seeds 13213) :=
  moveClause r 13213 (sparseMask 0x20203b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4347 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed13215 (r : Model) : Yes (asgn r) (seeds 13215) :=
  moveClause r 13215 (sparseMask 0x5f00850206) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := pos h (eq260 r) rfl
  h2 ((r.q.mono 10 1 2 h0 (swap r 2 10 h1)))

theorem seed13216 (r : Model) : Yes (asgn r) (seeds 13216) :=
  moveClause r 13216 (sparseMask 0x5f020703e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq261 r) rfl
  r.q.route 10 1 2 h0 h1 h2

theorem seed13218 (r : Model) : Yes (asgn r) (seeds 13218) :=
  moveClause r 13218 (sparseMask 0x8c203d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4348 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed13219 (r : Model) : Yes (asgn r) (seeds 13219) :=
  moveClause r 13219 (sparseMask 0xf203f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4349 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed13220 (r : Model) : Yes (asgn r) (seeds 13220) :=
  moveClause r 13220 (sparseMask 0x90203f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4349 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed13221 (r : Model) : Yes (asgn r) (seeds 13221) :=
  moveClause r 13221 (sparseMask 0x158203f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4349 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13222 (r : Model) : Yes (asgn r) (seeds 13222) :=
  moveClause r 13222 (sparseMask 0x152041) (by decide +kernel) fun h =>
  let h0 := neg h (eq4350 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed13223 (r : Model) : Yes (asgn r) (seeds 13223) :=
  moveClause r 13223 (sparseMask 0x942041) (by decide +kernel) fun h =>
  let h0 := neg h (eq4350 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed13224 (r : Model) : Yes (asgn r) (seeds 13224) :=
  moveClause r 13224 (sparseMask 0x17e2041) (by decide +kernel) fun h =>
  let h0 := neg h (eq4350 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13225 (r : Model) : Yes (asgn r) (seeds 13225) :=
  moveClause r 13225 (sparseMask 0x1b2043) (by decide +kernel) fun h =>
  let h0 := neg h (eq4351 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed13226 (r : Model) : Yes (asgn r) (seeds 13226) :=
  moveClause r 13226 (sparseMask 0x982043) (by decide +kernel) fun h =>
  let h0 := neg h (eq4351 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed13227 (r : Model) : Yes (asgn r) (seeds 13227) :=
  moveClause r 13227 (sparseMask 0x19e2043) (by decide +kernel) fun h =>
  let h0 := neg h (eq4351 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13228 (r : Model) : Yes (asgn r) (seeds 13228) :=
  moveClause r 13228 (sparseMask 0x9c2045) (by decide +kernel) fun h =>
  let h0 := neg h (eq4352 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed13229 (r : Model) : Yes (asgn r) (seeds 13229) :=
  moveClause r 13229 (sparseMask 0x1b82045) (by decide +kernel) fun h =>
  let h0 := neg h (eq4352 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13231 (r : Model) : Yes (asgn r) (seeds 13231) :=
  moveClause r 13231 (sparseMask 0x5f00bf0228) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := pos h (eq277 r) rfl
  h2 ((r.q.mono 10 1 3 h0 (swap r 3 10 h1)))

theorem seed13232 (r : Model) : Yes (asgn r) (seeds 13232) :=
  moveClause r 13232 (sparseMask 0x5f022904eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq278 r) rfl
  r.q.route 10 1 3 h0 h1 h2

theorem seed13234 (r : Model) : Yes (asgn r) (seeds 13234) :=
  moveClause r 13234 (sparseMask 0x92047) (by decide +kernel) fun h =>
  let h0 := neg h (eq4353 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed13235 (r : Model) : Yes (asgn r) (seeds 13235) :=
  moveClause r 13235 (sparseMask 0xc62047) (by decide +kernel) fun h =>
  let h0 := neg h (eq4353 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed13236 (r : Model) : Yes (asgn r) (seeds 13236) :=
  moveClause r 13236 (sparseMask 0x12c2047) (by decide +kernel) fun h =>
  let h0 := neg h (eq4353 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13237 (r : Model) : Yes (asgn r) (seeds 13237) :=
  moveClause r 13237 (sparseMask 0xf2049) (by decide +kernel) fun h =>
  let h0 := neg h (eq4354 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed13238 (r : Model) : Yes (asgn r) (seeds 13238) :=
  moveClause r 13238 (sparseMask 0xca2049) (by decide +kernel) fun h =>
  let h0 := neg h (eq4354 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed13239 (r : Model) : Yes (asgn r) (seeds 13239) :=
  moveClause r 13239 (sparseMask 0x1582049) (by decide +kernel) fun h =>
  let h0 := neg h (eq4354 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13240 (r : Model) : Yes (asgn r) (seeds 13240) :=
  moveClause r 13240 (sparseMask 0x15204b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4355 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed13241 (r : Model) : Yes (asgn r) (seeds 13241) :=
  moveClause r 13241 (sparseMask 0xce204b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4355 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed13242 (r : Model) : Yes (asgn r) (seeds 13242) :=
  moveClause r 13242 (sparseMask 0x17e204b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4355 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13243 (r : Model) : Yes (asgn r) (seeds 13243) :=
  moveClause r 13243 (sparseMask 0xd2204d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4356 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed13244 (r : Model) : Yes (asgn r) (seeds 13244) :=
  moveClause r 13244 (sparseMask 0x19e204d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4356 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13245 (r : Model) : Yes (asgn r) (seeds 13245) :=
  moveClause r 13245 (sparseMask 0xd6204f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4357 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed13246 (r : Model) : Yes (asgn r) (seeds 13246) :=
  moveClause r 13246 (sparseMask 0x1b8204f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4357 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13248 (r : Model) : Yes (asgn r) (seeds 13248) :=
  moveClause r 13248 (sparseMask 0x5f00f9024a) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := pos h (eq294 r) rfl
  h2 ((r.q.mono 10 1 4 h0 (swap r 4 10 h1)))

theorem seed13249 (r : Model) : Yes (asgn r) (seeds 13249) :=
  moveClause r 13249 (sparseMask 0x5f024b05ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq295 r) rfl
  r.q.route 10 1 4 h0 h1 h2

theorem seed13251 (r : Model) : Yes (asgn r) (seeds 13251) :=
  moveClause r 13251 (sparseMask 0x92051) (by decide +kernel) fun h =>
  let h0 := neg h (eq4358 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed13252 (r : Model) : Yes (asgn r) (seeds 13252) :=
  moveClause r 13252 (sparseMask 0x1002051) (by decide +kernel) fun h =>
  let h0 := neg h (eq4358 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed13253 (r : Model) : Yes (asgn r) (seeds 13253) :=
  moveClause r 13253 (sparseMask 0x12c2051) (by decide +kernel) fun h =>
  let h0 := neg h (eq4358 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13254 (r : Model) : Yes (asgn r) (seeds 13254) :=
  moveClause r 13254 (sparseMask 0x1042053) (by decide +kernel) fun h =>
  let h0 := neg h (eq4359 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed13255 (r : Model) : Yes (asgn r) (seeds 13255) :=
  moveClause r 13255 (sparseMask 0x1582053) (by decide +kernel) fun h =>
  let h0 := neg h (eq4359 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13256 (r : Model) : Yes (asgn r) (seeds 13256) :=
  moveClause r 13256 (sparseMask 0x152055) (by decide +kernel) fun h =>
  let h0 := neg h (eq4360 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed13257 (r : Model) : Yes (asgn r) (seeds 13257) :=
  moveClause r 13257 (sparseMask 0x1082055) (by decide +kernel) fun h =>
  let h0 := neg h (eq4360 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed13258 (r : Model) : Yes (asgn r) (seeds 13258) :=
  moveClause r 13258 (sparseMask 0x17e2055) (by decide +kernel) fun h =>
  let h0 := neg h (eq4360 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13259 (r : Model) : Yes (asgn r) (seeds 13259) :=
  moveClause r 13259 (sparseMask 0x10c2057) (by decide +kernel) fun h =>
  let h0 := neg h (eq4361 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed13260 (r : Model) : Yes (asgn r) (seeds 13260) :=
  moveClause r 13260 (sparseMask 0x19e2057) (by decide +kernel) fun h =>
  let h0 := neg h (eq4361 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13261 (r : Model) : Yes (asgn r) (seeds 13261) :=
  moveClause r 13261 (sparseMask 0x1102059) (by decide +kernel) fun h =>
  let h0 := neg h (eq4362 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed13262 (r : Model) : Yes (asgn r) (seeds 13262) :=
  moveClause r 13262 (sparseMask 0x1b82059) (by decide +kernel) fun h =>
  let h0 := neg h (eq4362 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13264 (r : Model) : Yes (asgn r) (seeds 13264) :=
  moveClause r 13264 (sparseMask 0xa005f012b) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := pos h (eq6 r) rfl
  h2 ((r.q.mono 10 1 5 h0 (swap r 5 10 h1)))

theorem seed13265 (r : Model) : Yes (asgn r) (seeds 13265) :=
  moveClause r 13265 (sparseMask 0x5f026906d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq310 r) rfl
  r.q.route 10 1 5 h0 h1 h2

theorem seed13267 (r : Model) : Yes (asgn r) (seeds 13267) :=
  moveClause r 13267 (sparseMask 0xf205b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4363 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed13268 (r : Model) : Yes (asgn r) (seeds 13268) :=
  moveClause r 13268 (sparseMask 0x132205b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4363 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed13269 (r : Model) : Yes (asgn r) (seeds 13269) :=
  moveClause r 13269 (sparseMask 0x158205b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4363 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13270 (r : Model) : Yes (asgn r) (seeds 13270) :=
  moveClause r 13270 (sparseMask 0x15205d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4364 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed13271 (r : Model) : Yes (asgn r) (seeds 13271) :=
  moveClause r 13271 (sparseMask 0x136205d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4364 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed13272 (r : Model) : Yes (asgn r) (seeds 13272) :=
  moveClause r 13272 (sparseMask 0x17e205d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4364 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13273 (r : Model) : Yes (asgn r) (seeds 13273) :=
  moveClause r 13273 (sparseMask 0x1b205f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4365 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed13274 (r : Model) : Yes (asgn r) (seeds 13274) :=
  moveClause r 13274 (sparseMask 0x13a205f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4365 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed13275 (r : Model) : Yes (asgn r) (seeds 13275) :=
  moveClause r 13275 (sparseMask 0x19e205f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4365 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13276 (r : Model) : Yes (asgn r) (seeds 13276) :=
  moveClause r 13276 (sparseMask 0x13e2061) (by decide +kernel) fun h =>
  let h0 := neg h (eq4366 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed13277 (r : Model) : Yes (asgn r) (seeds 13277) :=
  moveClause r 13277 (sparseMask 0x1b82061) (by decide +kernel) fun h =>
  let h0 := neg h (eq4366 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13279 (r : Model) : Yes (asgn r) (seeds 13279) :=
  moveClause r 13279 (sparseMask 0x10005f0157) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq9 r) rfl
  h2 ((r.q.mono 10 1 6 h0 (swap r 6 10 h1)))

theorem seed13280 (r : Model) : Yes (asgn r) (seeds 13280) :=
  moveClause r 13280 (sparseMask 0x5f0283079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq323 r) rfl
  r.q.route 10 1 6 h0 h1 h2

theorem seed13282 (r : Model) : Yes (asgn r) (seeds 13282) :=
  moveClause r 13282 (sparseMask 0x152063) (by decide +kernel) fun h =>
  let h0 := neg h (eq4367 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed13283 (r : Model) : Yes (asgn r) (seeds 13283) :=
  moveClause r 13283 (sparseMask 0x15e2063) (by decide +kernel) fun h =>
  let h0 := neg h (eq4367 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed13284 (r : Model) : Yes (asgn r) (seeds 13284) :=
  moveClause r 13284 (sparseMask 0x17e2063) (by decide +kernel) fun h =>
  let h0 := neg h (eq4367 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13285 (r : Model) : Yes (asgn r) (seeds 13285) :=
  moveClause r 13285 (sparseMask 0x1b2065) (by decide +kernel) fun h =>
  let h0 := neg h (eq4368 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed13286 (r : Model) : Yes (asgn r) (seeds 13286) :=
  moveClause r 13286 (sparseMask 0x1622065) (by decide +kernel) fun h =>
  let h0 := neg h (eq4368 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.1

theorem seed13287 (r : Model) : Yes (asgn r) (seeds 13287) :=
  moveClause r 13287 (sparseMask 0x19e2065) (by decide +kernel) fun h =>
  let h0 := neg h (eq4368 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13288 (r : Model) : Yes (asgn r) (seeds 13288) :=
  moveClause r 13288 (sparseMask 0x1662067) (by decide +kernel) fun h =>
  let h0 := neg h (eq4369 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed13289 (r : Model) : Yes (asgn r) (seeds 13289) :=
  moveClause r 13289 (sparseMask 0x1b82067) (by decide +kernel) fun h =>
  let h0 := neg h (eq4369 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13291 (r : Model) : Yes (asgn r) (seeds 13291) :=
  moveClause r 13291 (sparseMask 0x16005f017d) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq12 r) rfl
  h2 ((r.q.mono 10 1 7 h0 (swap r 7 10 h1)))

theorem seed13292 (r : Model) : Yes (asgn r) (seeds 13292) :=
  moveClause r 13292 (sparseMask 0x5f029b0857) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq335 r) rfl
  r.q.route 10 1 7 h0 h1 h2

theorem seed13294 (r : Model) : Yes (asgn r) (seeds 13294) :=
  moveClause r 13294 (sparseMask 0x1b2069) (by decide +kernel) fun h =>
  let h0 := neg h (eq4370 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed13295 (r : Model) : Yes (asgn r) (seeds 13295) :=
  moveClause r 13295 (sparseMask 0x1842069) (by decide +kernel) fun h =>
  let h0 := neg h (eq4370 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.1

theorem seed13296 (r : Model) : Yes (asgn r) (seeds 13296) :=
  moveClause r 13296 (sparseMask 0x19e2069) (by decide +kernel) fun h =>
  let h0 := neg h (eq4370 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13297 (r : Model) : Yes (asgn r) (seeds 13297) :=
  moveClause r 13297 (sparseMask 0x188206b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4371 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.1

theorem seed13298 (r : Model) : Yes (asgn r) (seeds 13298) :=
  moveClause r 13298 (sparseMask 0x1b8206b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4371 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13300 (r : Model) : Yes (asgn r) (seeds 13300) :=
  moveClause r 13300 (sparseMask 0x1c005f019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq15 r) rfl
  h2 ((r.q.mono 10 1 8 h0 (swap r 8 10 h1)))

theorem seed13301 (r : Model) : Yes (asgn r) (seeds 13301) :=
  moveClause r 13301 (sparseMask 0x5f02b108f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq346 r) rfl
  r.q.route 10 1 8 h0 h1 h2

theorem seed13303 (r : Model) : Yes (asgn r) (seeds 13303) :=
  moveClause r 13303 (sparseMask 0x1b8206d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4372 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13305 (r : Model) : Yes (asgn r) (seeds 13305) :=
  moveClause r 13305 (sparseMask 0x22005f01b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq18 r) rfl
  h2 ((r.q.mono 10 1 9 h0 (swap r 9 10 h1)))

theorem seed13306 (r : Model) : Yes (asgn r) (seeds 13306) :=
  moveClause r 13306 (sparseMask 0x5f02c5096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq356 r) rfl
  r.q.route 10 1 9 h0 h1 h2

theorem seed13309 (r : Model) : Yes (asgn r) (seeds 13309) :=
  moveClause r 13309 (sparseMask 0x6b009f01c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq226 r) rfl
  let h2 := neg h (eq55 r) rfl
  r.q.route 10 2 0 h0 h1 h2

theorem seed13311 (r : Model) : Yes (asgn r) (seeds 13311) :=
  moveClause r 13311 (sparseMask 0x8206f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4373 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed13312 (r : Model) : Yes (asgn r) (seeds 13312) :=
  moveClause r 13312 (sparseMask 0xe2071) (by decide +kernel) fun h =>
  let h0 := neg h (eq4374 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed13313 (r : Model) : Yes (asgn r) (seeds 13313) :=
  moveClause r 13313 (sparseMask 0x142073) (by decide +kernel) fun h =>
  let h0 := neg h (eq4375 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed13314 (r : Model) : Yes (asgn r) (seeds 13314) :=
  moveClause r 13314 (sparseMask 0x1a2075) (by decide +kernel) fun h =>
  let h0 := neg h (eq4376 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed13315 (r : Model) : Yes (asgn r) (seeds 13315) :=
  moveClause r 13315 (sparseMask 0x202077) (by decide +kernel) fun h =>
  let h0 := neg h (eq4377 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed13317 (r : Model) : Yes (asgn r) (seeds 13317) :=
  moveClause r 13317 (sparseMask 0x27009f0206) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := pos h (eq260 r) rfl
  h2 (swap r 2 1 (r.q.mono 10 2 1 h0 (swap r 1 10 h1)))

theorem seed13318 (r : Model) : Yes (asgn r) (seeds 13318) :=
  moveClause r 13318 (sparseMask 0x9f020302d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq259 r) rfl
  r.q.route 10 2 1 h0 h1 h2

end ElevenFiveSAT
