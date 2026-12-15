import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed12240 (r : Model) : Yes (asgn r) (seeds 12240) :=
  moveClause r 12240 (sparseMask 0x1501dfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4024 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed12241 (r : Model) : Yes (asgn r) (seeds 12241) :=
  moveClause r 12241 (sparseMask 0x17d1dfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4025 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed12242 (r : Model) : Yes (asgn r) (seeds 12242) :=
  moveClause r 12242 (sparseMask 0x1081dfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4025 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed12243 (r : Model) : Yes (asgn r) (seeds 12243) :=
  moveClause r 12243 (sparseMask 0x1761dfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4025 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed12244 (r : Model) : Yes (asgn r) (seeds 12244) :=
  moveClause r 12244 (sparseMask 0x1101dff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4026 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed12245 (r : Model) : Yes (asgn r) (seeds 12245) :=
  moveClause r 12245 (sparseMask 0x19a1dff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4026 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12248 (r : Model) : Yes (asgn r) (seeds 12248) :=
  moveClause r 12248 (sparseMask 0x1321e01) (by decide +kernel) fun h =>
  let h0 := neg h (eq4027 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed12249 (r : Model) : Yes (asgn r) (seeds 12249) :=
  moveClause r 12249 (sparseMask 0x1361e03) (by decide +kernel) fun h =>
  let h0 := neg h (eq4028 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed12250 (r : Model) : Yes (asgn r) (seeds 12250) :=
  moveClause r 12250 (sparseMask 0x1761e03) (by decide +kernel) fun h =>
  let h0 := neg h (eq4028 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed12251 (r : Model) : Yes (asgn r) (seeds 12251) :=
  moveClause r 12251 (sparseMask 0x19a1e05) (by decide +kernel) fun h =>
  let h0 := neg h (eq4029 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12254 (r : Model) : Yes (asgn r) (seeds 12254) :=
  moveClause r 12254 (sparseMask 0x17d1e07) (by decide +kernel) fun h =>
  let h0 := neg h (eq4030 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed12255 (r : Model) : Yes (asgn r) (seeds 12255) :=
  moveClause r 12255 (sparseMask 0x1761e07) (by decide +kernel) fun h =>
  let h0 := neg h (eq4030 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed12256 (r : Model) : Yes (asgn r) (seeds 12256) :=
  moveClause r 12256 (sparseMask 0x19a1e09) (by decide +kernel) fun h =>
  let h0 := neg h (eq4031 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12259 (r : Model) : Yes (asgn r) (seeds 12259) :=
  moveClause r 12259 (sparseMask 0x1881e0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4032 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.1

theorem seed12260 (r : Model) : Yes (asgn r) (seeds 12260) :=
  moveClause r 12260 (sparseMask 0x19a1e0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4032 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12262 (r : Model) : Yes (asgn r) (seeds 12262) :=
  moveClause r 12262 (sparseMask 0x87708f1096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1085 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq1146 r) rfl
  r.q.triangle 8 10 9 h0 h1 h2

theorem seed12266 (r : Model) : Yes (asgn r) (seeds 12266) :=
  moveClause r 12266 0x140000008 (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := pos h (eq3 r) rfl
  h2 ((r.q.mono 9 0 1 h0 (swap r 1 9 h1)))

theorem seed12267 (r : Model) : Yes (asgn r) (seeds 12267) :=
  moveClause r 12267 (sparseMask 0x5001f02c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq4 r) rfl
  r.q.route 9 0 1 h0 h1 h2

theorem seed12268 (r : Model) : Yes (asgn r) (seeds 12268) :=
  moveClause r 12268 (sparseMask 0x1f006e0081) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := pos h (eq56 r) rfl
  h2 ((r.q.mono 9 0 2 h0 (swap r 2 9 h1)))

theorem seed12269 (r : Model) : Yes (asgn r) (seeds 12269) :=
  moveClause r 12269 (sparseMask 0x1f006f03d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq57 r) rfl
  r.q.route 9 0 2 h0 h1 h2

theorem seed12271 (r : Model) : Yes (asgn r) (seeds 12271) :=
  moveClause r 12271 (sparseMask 0x8c1e0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4038 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed12272 (r : Model) : Yes (asgn r) (seeds 12272) :=
  moveClause r 12272 (sparseMask 0x901e0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4039 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed12273 (r : Model) : Yes (asgn r) (seeds 12273) :=
  moveClause r 12273 (sparseMask 0x1541e0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4039 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12274 (r : Model) : Yes (asgn r) (seeds 12274) :=
  moveClause r 12274 (sparseMask 0x431e11) (by decide +kernel) fun h =>
  let h0 := neg h (eq4040 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed12275 (r : Model) : Yes (asgn r) (seeds 12275) :=
  moveClause r 12275 (sparseMask 0x941e11) (by decide +kernel) fun h =>
  let h0 := neg h (eq4040 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed12276 (r : Model) : Yes (asgn r) (seeds 12276) :=
  moveClause r 12276 (sparseMask 0x17a1e11) (by decide +kernel) fun h =>
  let h0 := neg h (eq4040 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12277 (r : Model) : Yes (asgn r) (seeds 12277) :=
  moveClause r 12277 (sparseMask 0x981e13) (by decide +kernel) fun h =>
  let h0 := neg h (eq4041 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed12278 (r : Model) : Yes (asgn r) (seeds 12278) :=
  moveClause r 12278 (sparseMask 0x19a1e13) (by decide +kernel) fun h =>
  let h0 := neg h (eq4041 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12279 (r : Model) : Yes (asgn r) (seeds 12279) :=
  moveClause r 12279 (sparseMask 0xa01e15) (by decide +kernel) fun h =>
  let h0 := neg h (eq4042 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed12280 (r : Model) : Yes (asgn r) (seeds 12280) :=
  moveClause r 12280 (sparseMask 0x1b81e15) (by decide +kernel) fun h =>
  let h0 := neg h (eq4042 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12282 (r : Model) : Yes (asgn r) (seeds 12282) :=
  moveClause r 12282 (sparseMask 0x1f00a800bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq95 r) rfl
  let h2 := pos h (eq85 r) rfl
  h2 ((r.q.mono 9 0 3 h0 (swap r 3 9 h1)))

theorem seed12283 (r : Model) : Yes (asgn r) (seeds 12283) :=
  moveClause r 12283 (sparseMask 0x1f00a904db) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq86 r) rfl
  r.q.route 9 0 3 h0 h1 h2

theorem seed12285 (r : Model) : Yes (asgn r) (seeds 12285) :=
  moveClause r 12285 (sparseMask 0xc61e17) (by decide +kernel) fun h =>
  let h0 := neg h (eq4043 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed12286 (r : Model) : Yes (asgn r) (seeds 12286) :=
  moveClause r 12286 (sparseMask 0x1281e17) (by decide +kernel) fun h =>
  let h0 := neg h (eq4043 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12287 (r : Model) : Yes (asgn r) (seeds 12287) :=
  moveClause r 12287 (sparseMask 0x391e19) (by decide +kernel) fun h =>
  let h0 := neg h (eq4044 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed12288 (r : Model) : Yes (asgn r) (seeds 12288) :=
  moveClause r 12288 (sparseMask 0xca1e19) (by decide +kernel) fun h =>
  let h0 := neg h (eq4044 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed12289 (r : Model) : Yes (asgn r) (seeds 12289) :=
  moveClause r 12289 (sparseMask 0x1541e19) (by decide +kernel) fun h =>
  let h0 := neg h (eq4044 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12290 (r : Model) : Yes (asgn r) (seeds 12290) :=
  moveClause r 12290 (sparseMask 0x431e1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4045 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed12291 (r : Model) : Yes (asgn r) (seeds 12291) :=
  moveClause r 12291 (sparseMask 0xce1e1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4045 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed12292 (r : Model) : Yes (asgn r) (seeds 12292) :=
  moveClause r 12292 (sparseMask 0x17a1e1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4045 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12293 (r : Model) : Yes (asgn r) (seeds 12293) :=
  moveClause r 12293 (sparseMask 0xd21e1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4046 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed12294 (r : Model) : Yes (asgn r) (seeds 12294) :=
  moveClause r 12294 (sparseMask 0x19a1e1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4046 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12295 (r : Model) : Yes (asgn r) (seeds 12295) :=
  moveClause r 12295 (sparseMask 0xda1e1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4047 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed12296 (r : Model) : Yes (asgn r) (seeds 12296) :=
  moveClause r 12296 (sparseMask 0x1b81e1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4047 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12298 (r : Model) : Yes (asgn r) (seeds 12298) :=
  moveClause r 12298 (sparseMask 0x1f00e200f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq124 r) rfl
  let h2 := pos h (eq114 r) rfl
  h2 ((r.q.mono 9 0 4 h0 (swap r 4 9 h1)))

theorem seed12299 (r : Model) : Yes (asgn r) (seeds 12299) :=
  moveClause r 12299 (sparseMask 0x1f00e305dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq115 r) rfl
  r.q.route 9 0 4 h0 h1 h2

theorem seed12301 (r : Model) : Yes (asgn r) (seeds 12301) :=
  moveClause r 12301 (sparseMask 0x2f1e21) (by decide +kernel) fun h =>
  let h0 := neg h (eq4048 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.1 h1

theorem seed12302 (r : Model) : Yes (asgn r) (seeds 12302) :=
  moveClause r 12302 (sparseMask 0x1001e21) (by decide +kernel) fun h =>
  let h0 := neg h (eq4048 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed12303 (r : Model) : Yes (asgn r) (seeds 12303) :=
  moveClause r 12303 (sparseMask 0x1281e21) (by decide +kernel) fun h =>
  let h0 := neg h (eq4048 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12304 (r : Model) : Yes (asgn r) (seeds 12304) :=
  moveClause r 12304 (sparseMask 0x391e23) (by decide +kernel) fun h =>
  let h0 := neg h (eq4049 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed12305 (r : Model) : Yes (asgn r) (seeds 12305) :=
  moveClause r 12305 (sparseMask 0x1041e23) (by decide +kernel) fun h =>
  let h0 := neg h (eq4049 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed12306 (r : Model) : Yes (asgn r) (seeds 12306) :=
  moveClause r 12306 (sparseMask 0x1541e23) (by decide +kernel) fun h =>
  let h0 := neg h (eq4049 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12307 (r : Model) : Yes (asgn r) (seeds 12307) :=
  moveClause r 12307 (sparseMask 0x431e25) (by decide +kernel) fun h =>
  let h0 := neg h (eq4050 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed12308 (r : Model) : Yes (asgn r) (seeds 12308) :=
  moveClause r 12308 (sparseMask 0x1081e25) (by decide +kernel) fun h =>
  let h0 := neg h (eq4050 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed12309 (r : Model) : Yes (asgn r) (seeds 12309) :=
  moveClause r 12309 (sparseMask 0x17a1e25) (by decide +kernel) fun h =>
  let h0 := neg h (eq4050 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12310 (r : Model) : Yes (asgn r) (seeds 12310) :=
  moveClause r 12310 (sparseMask 0x10c1e27) (by decide +kernel) fun h =>
  let h0 := neg h (eq4051 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed12311 (r : Model) : Yes (asgn r) (seeds 12311) :=
  moveClause r 12311 (sparseMask 0x19a1e27) (by decide +kernel) fun h =>
  let h0 := neg h (eq4051 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12312 (r : Model) : Yes (asgn r) (seeds 12312) :=
  moveClause r 12312 (sparseMask 0x1141e29) (by decide +kernel) fun h =>
  let h0 := neg h (eq4052 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed12313 (r : Model) : Yes (asgn r) (seeds 12313) :=
  moveClause r 12313 (sparseMask 0x1b81e29) (by decide +kernel) fun h =>
  let h0 := neg h (eq4052 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12315 (r : Model) : Yes (asgn r) (seeds 12315) :=
  moveClause r 12315 (sparseMask 0x1f00300127) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := pos h (eq25 r) rfl
  h2 ((r.q.mono 9 0 5 h0 (swap r 5 9 h1)))

theorem seed12316 (r : Model) : Yes (asgn r) (seeds 12316) :=
  moveClause r 12316 (sparseMask 0x1f011906c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq867 r) rfl
  let h2 := neg h (eq142 r) rfl
  r.q.route 9 0 5 h0 h1 h2

theorem seed12318 (r : Model) : Yes (asgn r) (seeds 12318) :=
  moveClause r 12318 (sparseMask 0x391e2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4053 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed12319 (r : Model) : Yes (asgn r) (seeds 12319) :=
  moveClause r 12319 (sparseMask 0x1321e2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4053 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed12320 (r : Model) : Yes (asgn r) (seeds 12320) :=
  moveClause r 12320 (sparseMask 0x1541e2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4053 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12321 (r : Model) : Yes (asgn r) (seeds 12321) :=
  moveClause r 12321 (sparseMask 0x431e2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4054 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed12322 (r : Model) : Yes (asgn r) (seeds 12322) :=
  moveClause r 12322 (sparseMask 0x1361e2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4054 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed12323 (r : Model) : Yes (asgn r) (seeds 12323) :=
  moveClause r 12323 (sparseMask 0x17a1e2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4054 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12324 (r : Model) : Yes (asgn r) (seeds 12324) :=
  moveClause r 12324 (sparseMask 0x13a1e2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4055 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed12325 (r : Model) : Yes (asgn r) (seeds 12325) :=
  moveClause r 12325 (sparseMask 0x19a1e2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4055 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12326 (r : Model) : Yes (asgn r) (seeds 12326) :=
  moveClause r 12326 (sparseMask 0x1421e31) (by decide +kernel) fun h =>
  let h0 := neg h (eq4056 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed12327 (r : Model) : Yes (asgn r) (seeds 12327) :=
  moveClause r 12327 (sparseMask 0x1b81e31) (by decide +kernel) fun h =>
  let h0 := neg h (eq4056 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12329 (r : Model) : Yes (asgn r) (seeds 12329) :=
  moveClause r 12329 (sparseMask 0x1f003a0153) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq30 r) rfl
  h2 ((r.q.mono 9 0 6 h0 (swap r 6 9 h1)))

theorem seed12330 (r : Model) : Yes (asgn r) (seeds 12330) :=
  moveClause r 12330 (sparseMask 0x1f01470793) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq165 r) rfl
  r.q.route 9 0 6 h0 h1 h2

theorem seed12332 (r : Model) : Yes (asgn r) (seeds 12332) :=
  moveClause r 12332 (sparseMask 0x15e1e33) (by decide +kernel) fun h =>
  let h0 := neg h (eq4057 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed12333 (r : Model) : Yes (asgn r) (seeds 12333) :=
  moveClause r 12333 (sparseMask 0x17a1e33) (by decide +kernel) fun h =>
  let h0 := neg h (eq4057 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12334 (r : Model) : Yes (asgn r) (seeds 12334) :=
  moveClause r 12334 (sparseMask 0x19a1e35) (by decide +kernel) fun h =>
  let h0 := neg h (eq4058 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12335 (r : Model) : Yes (asgn r) (seeds 12335) :=
  moveClause r 12335 (sparseMask 0x16a1e37) (by decide +kernel) fun h =>
  let h0 := neg h (eq4059 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed12337 (r : Model) : Yes (asgn r) (seeds 12337) :=
  moveClause r 12337 (sparseMask 0x1f00440179) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq35 r) rfl
  h2 ((r.q.mono 9 0 7 h0 (swap r 7 9 h1)))

theorem seed12338 (r : Model) : Yes (asgn r) (seeds 12338) :=
  moveClause r 12338 (sparseMask 0x1f016f084d) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1064 r) rfl
  let h2 := neg h (eq185 r) rfl
  r.q.route 9 0 7 h0 h1 h2

theorem seed12340 (r : Model) : Yes (asgn r) (seeds 12340) :=
  moveClause r 12340 (sparseMask 0x4d1e39) (by decide +kernel) fun h =>
  let h0 := neg h (eq4060 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed12341 (r : Model) : Yes (asgn r) (seeds 12341) :=
  moveClause r 12341 (sparseMask 0x1841e39) (by decide +kernel) fun h =>
  let h0 := neg h (eq4060 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.1

theorem seed12342 (r : Model) : Yes (asgn r) (seeds 12342) :=
  moveClause r 12342 (sparseMask 0x19a1e39) (by decide +kernel) fun h =>
  let h0 := neg h (eq4060 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12343 (r : Model) : Yes (asgn r) (seeds 12343) :=
  moveClause r 12343 (sparseMask 0x18c1e3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4061 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.1

theorem seed12344 (r : Model) : Yes (asgn r) (seeds 12344) :=
  moveClause r 12344 (sparseMask 0x1b81e3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4061 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12346 (r : Model) : Yes (asgn r) (seeds 12346) :=
  moveClause r 12346 (sparseMask 0x1f004e0199) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq40 r) rfl
  h2 ((r.q.mono 9 0 8 h0 (swap r 8 9 h1)))

theorem seed12347 (r : Model) : Yes (asgn r) (seeds 12347) :=
  moveClause r 12347 (sparseMask 0x1f019108f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq202 r) rfl
  r.q.route 9 0 8 h0 h1 h2

theorem seed12349 (r : Model) : Yes (asgn r) (seeds 12349) :=
  moveClause r 12349 (sparseMask 0x1a81e3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4062 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.1

theorem seed12350 (r : Model) : Yes (asgn r) (seeds 12350) :=
  moveClause r 12350 (sparseMask 0x1b81e3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4062 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12352 (r : Model) : Yes (asgn r) (seeds 12352) :=
  moveClause r 12352 (sparseMask 0x1f006201b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq50 r) rfl
  h2 ((r.q.mono 9 0 10 h0 h1))

theorem seed12355 (r : Model) : Yes (asgn r) (seeds 12355) :=
  moveClause r 12355 0x5000000000000000000008 (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := pos h (eq3 r) rfl
  h2 (swap r 1 0 (r.q.mono 9 1 0 h0 (swap r 0 9 h1)))

theorem seed12356 (r : Model) : Yes (asgn r) (seeds 12356) :=
  moveClause r 12356 (sparseMask 0x1005501ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq216 r) rfl
  let h2 := neg h (eq2 r) rfl
  r.q.route 9 1 0 h0 h1 h2

theorem seed12358 (r : Model) : Yes (asgn r) (seeds 12358) :=
  moveClause r 12358 (sparseMask 0x81e3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4063 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed12359 (r : Model) : Yes (asgn r) (seeds 12359) :=
  moveClause r 12359 (sparseMask 0xe1e41) (by decide +kernel) fun h =>
  let h0 := neg h (eq4064 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed12360 (r : Model) : Yes (asgn r) (seeds 12360) :=
  moveClause r 12360 (sparseMask 0x141e43) (by decide +kernel) fun h =>
  let h0 := neg h (eq4065 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed12361 (r : Model) : Yes (asgn r) (seeds 12361) :=
  moveClause r 12361 (sparseMask 0x1a1e45) (by decide +kernel) fun h =>
  let h0 := neg h (eq4066 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed12362 (r : Model) : Yes (asgn r) (seeds 12362) :=
  moveClause r 12362 (sparseMask 0x261e47) (by decide +kernel) fun h =>
  let h0 := neg h (eq4067 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed12363 (r : Model) : Yes (asgn r) (seeds 12363) :=
  moveClause r 12363 (sparseMask 0x1b81e47) (by decide +kernel) fun h =>
  let h0 := neg h (eq4067 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12365 (r : Model) : Yes (asgn r) (seeds 12365) :=
  moveClause r 12365 (sparseMask 0x5500810206) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := pos h (eq260 r) rfl
  h2 ((r.q.mono 9 1 2 h0 (swap r 2 9 h1)))

theorem seed12366 (r : Model) : Yes (asgn r) (seeds 12366) :=
  moveClause r 12366 (sparseMask 0x55020703d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq261 r) rfl
  r.q.route 9 1 2 h0 h1 h2

theorem seed12368 (r : Model) : Yes (asgn r) (seeds 12368) :=
  moveClause r 12368 (sparseMask 0x91e49) (by decide +kernel) fun h =>
  let h0 := neg h (eq4068 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed12369 (r : Model) : Yes (asgn r) (seeds 12369) :=
  moveClause r 12369 (sparseMask 0x8c1e49) (by decide +kernel) fun h =>
  let h0 := neg h (eq4068 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed12370 (r : Model) : Yes (asgn r) (seeds 12370) :=
  moveClause r 12370 (sparseMask 0x1281e49) (by decide +kernel) fun h =>
  let h0 := neg h (eq4068 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12371 (r : Model) : Yes (asgn r) (seeds 12371) :=
  moveClause r 12371 (sparseMask 0xf1e4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4069 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed12372 (r : Model) : Yes (asgn r) (seeds 12372) :=
  moveClause r 12372 (sparseMask 0x901e4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4069 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed12373 (r : Model) : Yes (asgn r) (seeds 12373) :=
  moveClause r 12373 (sparseMask 0x1541e4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4069 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12374 (r : Model) : Yes (asgn r) (seeds 12374) :=
  moveClause r 12374 (sparseMask 0x941e4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4070 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed12375 (r : Model) : Yes (asgn r) (seeds 12375) :=
  moveClause r 12375 (sparseMask 0x17a1e4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4070 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12376 (r : Model) : Yes (asgn r) (seeds 12376) :=
  moveClause r 12376 (sparseMask 0x981e4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4071 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed12377 (r : Model) : Yes (asgn r) (seeds 12377) :=
  moveClause r 12377 (sparseMask 0x19a1e4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4071 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12378 (r : Model) : Yes (asgn r) (seeds 12378) :=
  moveClause r 12378 (sparseMask 0x1b81e51) (by decide +kernel) fun h =>
  let h0 := neg h (eq4072 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12380 (r : Model) : Yes (asgn r) (seeds 12380) :=
  moveClause r 12380 (sparseMask 0x5500bb0228) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq95 r) rfl
  let h2 := pos h (eq277 r) rfl
  h2 ((r.q.mono 9 1 3 h0 (swap r 3 9 h1)))

theorem seed12381 (r : Model) : Yes (asgn r) (seeds 12381) :=
  moveClause r 12381 (sparseMask 0x55022904db) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq278 r) rfl
  r.q.route 9 1 3 h0 h1 h2

theorem seed12383 (r : Model) : Yes (asgn r) (seeds 12383) :=
  moveClause r 12383 (sparseMask 0xc61e53) (by decide +kernel) fun h =>
  let h0 := neg h (eq4073 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed12384 (r : Model) : Yes (asgn r) (seeds 12384) :=
  moveClause r 12384 (sparseMask 0x1281e53) (by decide +kernel) fun h =>
  let h0 := neg h (eq4073 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12385 (r : Model) : Yes (asgn r) (seeds 12385) :=
  moveClause r 12385 (sparseMask 0xf1e55) (by decide +kernel) fun h =>
  let h0 := neg h (eq4074 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed12386 (r : Model) : Yes (asgn r) (seeds 12386) :=
  moveClause r 12386 (sparseMask 0xca1e55) (by decide +kernel) fun h =>
  let h0 := neg h (eq4074 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed12387 (r : Model) : Yes (asgn r) (seeds 12387) :=
  moveClause r 12387 (sparseMask 0x1541e55) (by decide +kernel) fun h =>
  let h0 := neg h (eq4074 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12388 (r : Model) : Yes (asgn r) (seeds 12388) :=
  moveClause r 12388 (sparseMask 0x151e57) (by decide +kernel) fun h =>
  let h0 := neg h (eq4075 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed12389 (r : Model) : Yes (asgn r) (seeds 12389) :=
  moveClause r 12389 (sparseMask 0xce1e57) (by decide +kernel) fun h =>
  let h0 := neg h (eq4075 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed12390 (r : Model) : Yes (asgn r) (seeds 12390) :=
  moveClause r 12390 (sparseMask 0x17a1e57) (by decide +kernel) fun h =>
  let h0 := neg h (eq4075 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12391 (r : Model) : Yes (asgn r) (seeds 12391) :=
  moveClause r 12391 (sparseMask 0x1b1e59) (by decide +kernel) fun h =>
  let h0 := neg h (eq4076 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed12392 (r : Model) : Yes (asgn r) (seeds 12392) :=
  moveClause r 12392 (sparseMask 0xd21e59) (by decide +kernel) fun h =>
  let h0 := neg h (eq4076 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed12393 (r : Model) : Yes (asgn r) (seeds 12393) :=
  moveClause r 12393 (sparseMask 0x19a1e59) (by decide +kernel) fun h =>
  let h0 := neg h (eq4076 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12394 (r : Model) : Yes (asgn r) (seeds 12394) :=
  moveClause r 12394 (sparseMask 0xda1e5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4077 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed12395 (r : Model) : Yes (asgn r) (seeds 12395) :=
  moveClause r 12395 (sparseMask 0x1b81e5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4077 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12397 (r : Model) : Yes (asgn r) (seeds 12397) :=
  moveClause r 12397 (sparseMask 0x5500f5024a) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq124 r) rfl
  let h2 := pos h (eq294 r) rfl
  h2 ((r.q.mono 9 1 4 h0 (swap r 4 9 h1)))

theorem seed12398 (r : Model) : Yes (asgn r) (seeds 12398) :=
  moveClause r 12398 (sparseMask 0x55024b05dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq295 r) rfl
  r.q.route 9 1 4 h0 h1 h2

theorem seed12400 (r : Model) : Yes (asgn r) (seeds 12400) :=
  moveClause r 12400 (sparseMask 0x91e5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4078 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed12401 (r : Model) : Yes (asgn r) (seeds 12401) :=
  moveClause r 12401 (sparseMask 0x1001e5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4078 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed12402 (r : Model) : Yes (asgn r) (seeds 12402) :=
  moveClause r 12402 (sparseMask 0x1281e5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4078 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed12403 (r : Model) : Yes (asgn r) (seeds 12403) :=
  moveClause r 12403 (sparseMask 0xf1e5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4079 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed12404 (r : Model) : Yes (asgn r) (seeds 12404) :=
  moveClause r 12404 (sparseMask 0x1041e5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4079 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed12405 (r : Model) : Yes (asgn r) (seeds 12405) :=
  moveClause r 12405 (sparseMask 0x1541e5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4079 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12406 (r : Model) : Yes (asgn r) (seeds 12406) :=
  moveClause r 12406 (sparseMask 0x1081e61) (by decide +kernel) fun h =>
  let h0 := neg h (eq4080 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed12407 (r : Model) : Yes (asgn r) (seeds 12407) :=
  moveClause r 12407 (sparseMask 0x17a1e61) (by decide +kernel) fun h =>
  let h0 := neg h (eq4080 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed12408 (r : Model) : Yes (asgn r) (seeds 12408) :=
  moveClause r 12408 (sparseMask 0x1b1e63) (by decide +kernel) fun h =>
  let h0 := neg h (eq4081 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed12409 (r : Model) : Yes (asgn r) (seeds 12409) :=
  moveClause r 12409 (sparseMask 0x19a1e63) (by decide +kernel) fun h =>
  let h0 := neg h (eq4081 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12410 (r : Model) : Yes (asgn r) (seeds 12410) :=
  moveClause r 12410 (sparseMask 0x1141e65) (by decide +kernel) fun h =>
  let h0 := neg h (eq4082 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed12411 (r : Model) : Yes (asgn r) (seeds 12411) :=
  moveClause r 12411 (sparseMask 0x1b81e65) (by decide +kernel) fun h =>
  let h0 := neg h (eq4082 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed12413 (r : Model) : Yes (asgn r) (seeds 12413) :=
  moveClause r 12413 (sparseMask 0xa00550127) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := pos h (eq6 r) rfl
  h2 ((r.q.mono 9 1 5 h0 (swap r 5 9 h1)))

theorem seed12414 (r : Model) : Yes (asgn r) (seeds 12414) :=
  moveClause r 12414 (sparseMask 0x55026906c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq867 r) rfl
  let h2 := neg h (eq310 r) rfl
  r.q.route 9 1 5 h0 h1 h2

theorem seed12416 (r : Model) : Yes (asgn r) (seeds 12416) :=
  moveClause r 12416 (sparseMask 0xf1e67) (by decide +kernel) fun h =>
  let h0 := neg h (eq4083 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed12417 (r : Model) : Yes (asgn r) (seeds 12417) :=
  moveClause r 12417 (sparseMask 0x1321e67) (by decide +kernel) fun h =>
  let h0 := neg h (eq4083 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed12418 (r : Model) : Yes (asgn r) (seeds 12418) :=
  moveClause r 12418 (sparseMask 0x1541e67) (by decide +kernel) fun h =>
  let h0 := neg h (eq4083 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed12419 (r : Model) : Yes (asgn r) (seeds 12419) :=
  moveClause r 12419 (sparseMask 0x10013101531e68) (by decide +kernel) fun h =>
  let h0 := pos h (eq4083 r) rfl
  let h1 := pos h (eq9 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq171 r) rfl
  h0 ⟨h1,h2,h3⟩

end ElevenFiveSAT
