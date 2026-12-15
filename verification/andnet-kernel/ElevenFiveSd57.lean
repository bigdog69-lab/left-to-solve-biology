import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed10260 (r : Model) : Yes (asgn r) (seeds 10260) :=
  moveClause r 10260 (sparseMask 0x1271911) (by decide +kernel) fun h =>
  let h0 := neg h (eq3349 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed10261 (r : Model) : Yes (asgn r) (seeds 10261) :=
  moveClause r 10261 (sparseMask 0x561911) (by decide +kernel) fun h =>
  let h0 := neg h (eq3349 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed10262 (r : Model) : Yes (asgn r) (seeds 10262) :=
  moveClause r 10262 (sparseMask 0x1541911) (by decide +kernel) fun h =>
  let h0 := neg h (eq3349 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10263 (r : Model) : Yes (asgn r) (seeds 10263) :=
  moveClause r 10263 (sparseMask 0x12b1913) (by decide +kernel) fun h =>
  let h0 := neg h (eq3350 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed10264 (r : Model) : Yes (asgn r) (seeds 10264) :=
  moveClause r 10264 (sparseMask 0x601913) (by decide +kernel) fun h =>
  let h0 := neg h (eq3350 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed10265 (r : Model) : Yes (asgn r) (seeds 10265) :=
  moveClause r 10265 (sparseMask 0x1581913) (by decide +kernel) fun h =>
  let h0 := neg h (eq3350 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10267 (r : Model) : Yes (asgn r) (seeds 10267) :=
  moveClause r 10267 (sparseMask 0x8b00900131) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := pos h (eq73 r) rfl
  h2 (r.q.trans 6 5 2 h0 h1)

theorem seed10268 (r : Model) : Yes (asgn r) (seeds 10268) :=
  moveClause r 10268 (sparseMask 0x7200750131) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq60 r) rfl
  let h2 := pos h (eq58 r) rfl
  h2 (swap r 5 2 (r.q.mono 6 5 2 h0 (swap r 2 6 h1)))

theorem seed10269 (r : Model) : Yes (asgn r) (seeds 10269) :=
  moveClause r 10269 (sparseMask 0x13102f10391) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq458 r) rfl
  let h2 := neg h (eq378 r) rfl
  r.q.route 6 5 2 h0 h1 h2

theorem seed10270 (r : Model) : Yes (asgn r) (seeds 10270) :=
  moveClause r 10270 (sparseMask 0x2f703770687) (by decide +kernel) fun h =>
  let h0 := neg h (eq837 r) rfl
  let h1 := neg h (eq445 r) rfl
  let h2 := neg h (eq381 r) rfl
  r.q.triangle 6 5 2 h0 h1 h2

theorem seed10272 (r : Model) : Yes (asgn r) (seeds 10272) :=
  moveClause r 10272 (sparseMask 0x14c1915) (by decide +kernel) fun h =>
  let h0 := neg h (eq3351 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10273 (r : Model) : Yes (asgn r) (seeds 10273) :=
  moveClause r 10273 (sparseMask 0x1501917) (by decide +kernel) fun h =>
  let h0 := neg h (eq3352 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10274 (r : Model) : Yes (asgn r) (seeds 10274) :=
  moveClause r 10274 (sparseMask 0x9c1919) (by decide +kernel) fun h =>
  let h0 := neg h (eq3353 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed10275 (r : Model) : Yes (asgn r) (seeds 10275) :=
  moveClause r 10275 (sparseMask 0x1541919) (by decide +kernel) fun h =>
  let h0 := neg h (eq3353 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10276 (r : Model) : Yes (asgn r) (seeds 10276) :=
  moveClause r 10276 (sparseMask 0x158191b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3354 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10278 (r : Model) : Yes (asgn r) (seeds 10278) :=
  moveClause r 10278 (sparseMask 0xc500ca0131) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := pos h (eq102 r) rfl
  h2 (r.q.trans 6 5 3 h0 h1)

theorem seed10279 (r : Model) : Yes (asgn r) (seeds 10279) :=
  moveClause r 10279 (sparseMask 0xac00af0131) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq89 r) rfl
  let h2 := pos h (eq87 r) rfl
  h2 (swap r 5 3 (r.q.mono 6 5 3 h0 (swap r 3 6 h1)))

theorem seed10280 (r : Model) : Yes (asgn r) (seeds 10280) :=
  moveClause r 10280 (sparseMask 0x13103ff0499) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq590 r) rfl
  let h2 := neg h (eq513 r) rfl
  r.q.route 6 5 3 h0 h1 h2

theorem seed10282 (r : Model) : Yes (asgn r) (seeds 10282) :=
  moveClause r 10282 (sparseMask 0xce191d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3355 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed10283 (r : Model) : Yes (asgn r) (seeds 10283) :=
  moveClause r 10283 (sparseMask 0xd2191f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3356 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed10284 (r : Model) : Yes (asgn r) (seeds 10284) :=
  moveClause r 10284 (sparseMask 0xd61921) (by decide +kernel) fun h =>
  let h0 := neg h (eq3357 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed10285 (r : Model) : Yes (asgn r) (seeds 10285) :=
  moveClause r 10285 (sparseMask 0x1581923) (by decide +kernel) fun h =>
  let h0 := neg h (eq3358 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10287 (r : Model) : Yes (asgn r) (seeds 10287) :=
  moveClause r 10287 (sparseMask 0xff01040131) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := pos h (eq131 r) rfl
  h2 (r.q.trans 6 5 4 h0 h1)

theorem seed10288 (r : Model) : Yes (asgn r) (seeds 10288) :=
  moveClause r 10288 (sparseMask 0xe600e90131) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq118 r) rfl
  let h2 := pos h (eq116 r) rfl
  h2 (swap r 5 4 (r.q.mono 6 5 4 h0 (swap r 4 6 h1)))

theorem seed10289 (r : Model) : Yes (asgn r) (seeds 10289) :=
  moveClause r 10289 (sparseMask 0x1310507059b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq719 r) rfl
  let h2 := neg h (eq645 r) rfl
  r.q.route 6 5 4 h0 h1 h2

theorem seed10291 (r : Model) : Yes (asgn r) (seeds 10291) :=
  moveClause r 10291 (sparseMask 0x14c1925) (by decide +kernel) fun h =>
  let h0 := neg h (eq3359 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10292 (r : Model) : Yes (asgn r) (seeds 10292) :=
  moveClause r 10292 (sparseMask 0x1501927) (by decide +kernel) fun h =>
  let h0 := neg h (eq3360 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10293 (r : Model) : Yes (asgn r) (seeds 10293) :=
  moveClause r 10293 (sparseMask 0x1541929) (by decide +kernel) fun h =>
  let h0 := neg h (eq3361 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10294 (r : Model) : Yes (asgn r) (seeds 10294) :=
  moveClause r 10294 (sparseMask 0x158192b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3362 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10296 (r : Model) : Yes (asgn r) (seeds 10296) :=
  moveClause r 10296 (sparseMask 0x1200131014b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq167 r) rfl
  let h2 := pos h (eq145 r) rfl
  h2 ((r.q.mono 6 5 7 h0 h1))

theorem seed10297 (r : Model) : Yes (asgn r) (seeds 10297) :=
  moveClause r 10297 (sparseMask 0x131069d06eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq887 r) rfl
  let h2 := neg h (eq848 r) rfl
  r.q.route 6 5 7 h0 h1 h2

theorem seed10299 (r : Model) : Yes (asgn r) (seeds 10299) :=
  moveClause r 10299 (sparseMask 0x150192d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3363 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.1

theorem seed10300 (r : Model) : Yes (asgn r) (seeds 10300) :=
  moveClause r 10300 (sparseMask 0x184192d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3363 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed10301 (r : Model) : Yes (asgn r) (seeds 10301) :=
  moveClause r 10301 (sparseMask 0x154192f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3364 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.1

theorem seed10302 (r : Model) : Yes (asgn r) (seeds 10302) :=
  moveClause r 10302 (sparseMask 0x188192f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3364 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed10303 (r : Model) : Yes (asgn r) (seeds 10303) :=
  moveClause r 10303 (sparseMask 0x1581931) (by decide +kernel) fun h =>
  let h0 := neg h (eq3365 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed10304 (r : Model) : Yes (asgn r) (seeds 10304) :=
  moveClause r 10304 (sparseMask 0x18c1931) (by decide +kernel) fun h =>
  let h0 := neg h (eq3365 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed10306 (r : Model) : Yes (asgn r) (seeds 10306) :=
  moveClause r 10306 (sparseMask 0x1240131014f) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := pos h (eq147 r) rfl
  h2 ((r.q.mono 6 5 8 h0 h1))

theorem seed10307 (r : Model) : Yes (asgn r) (seeds 10307) :=
  moveClause r 10307 (sparseMask 0x13106b106f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq890 r) rfl
  let h2 := neg h (eq858 r) rfl
  r.q.route 6 5 8 h0 h1 h2

theorem seed10309 (r : Model) : Yes (asgn r) (seeds 10309) :=
  moveClause r 10309 (sparseMask 0x1541933) (by decide +kernel) fun h =>
  let h0 := neg h (eq3366 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.1

theorem seed10310 (r : Model) : Yes (asgn r) (seeds 10310) :=
  moveClause r 10310 (sparseMask 0x1a41933) (by decide +kernel) fun h =>
  let h0 := neg h (eq3366 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed10311 (r : Model) : Yes (asgn r) (seeds 10311) :=
  moveClause r 10311 (sparseMask 0x1581935) (by decide +kernel) fun h =>
  let h0 := neg h (eq3367 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed10312 (r : Model) : Yes (asgn r) (seeds 10312) :=
  moveClause r 10312 (sparseMask 0x1a81935) (by decide +kernel) fun h =>
  let h0 := neg h (eq3367 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed10314 (r : Model) : Yes (asgn r) (seeds 10314) :=
  moveClause r 10314 (sparseMask 0x12801310153) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq149 r) rfl
  h2 ((r.q.mono 6 5 9 h0 h1))

theorem seed10315 (r : Model) : Yes (asgn r) (seeds 10315) :=
  moveClause r 10315 (sparseMask 0x13106c306f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq893 r) rfl
  let h2 := neg h (eq867 r) rfl
  r.q.route 6 5 9 h0 h1 h2

theorem seed10317 (r : Model) : Yes (asgn r) (seeds 10317) :=
  moveClause r 10317 (sparseMask 0x1581937) (by decide +kernel) fun h =>
  let h0 := neg h (eq3368 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed10318 (r : Model) : Yes (asgn r) (seeds 10318) :=
  moveClause r 10318 (sparseMask 0x1be1937) (by decide +kernel) fun h =>
  let h0 := neg h (eq3368 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed10320 (r : Model) : Yes (asgn r) (seeds 10320) :=
  moveClause r 10320 (sparseMask 0x12c01310157) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq151 r) rfl
  h2 ((r.q.mono 6 5 10 h0 h1))

theorem seed10321 (r : Model) : Yes (asgn r) (seeds 10321) :=
  moveClause r 10321 (sparseMask 0x13106d106fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq896 r) rfl
  let h2 := neg h (eq874 r) rfl
  r.q.route 6 5 10 h0 h1 h2

theorem seed10324 (r : Model) : Yes (asgn r) (seeds 10324) :=
  moveClause r 10324 (sparseMask 0x3b016f06eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq887 r) rfl
  let h1 := neg h (eq185 r) rfl
  let h2 := neg h (eq31 r) rfl
  r.q.triangle 6 7 0 h0 h1 h2

theorem seed10326 (r : Model) : Yes (asgn r) (seeds 10326) :=
  moveClause r 10326 (sparseMask 0x81939) (by decide +kernel) fun h =>
  let h0 := neg h (eq3369 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed10327 (r : Model) : Yes (asgn r) (seeds 10327) :=
  moveClause r 10327 (sparseMask 0x1a193b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3370 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed10328 (r : Model) : Yes (asgn r) (seeds 10328) :=
  moveClause r 10328 (sparseMask 0x150193b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3370 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10329 (r : Model) : Yes (asgn r) (seeds 10329) :=
  moveClause r 10329 (sparseMask 0x179193d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3371 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed10330 (r : Model) : Yes (asgn r) (seeds 10330) :=
  moveClause r 10330 (sparseMask 0x20193d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3371 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed10331 (r : Model) : Yes (asgn r) (seeds 10331) :=
  moveClause r 10331 (sparseMask 0x154193d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3371 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10332 (r : Model) : Yes (asgn r) (seeds 10332) :=
  moveClause r 10332 (sparseMask 0x17d193f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3372 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed10333 (r : Model) : Yes (asgn r) (seeds 10333) :=
  moveClause r 10333 (sparseMask 0x158193f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3372 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10335 (r : Model) : Yes (asgn r) (seeds 10335) :=
  moveClause r 10335 (sparseMask 0x1e3029b06eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq887 r) rfl
  let h1 := neg h (eq335 r) rfl
  let h2 := neg h (eq243 r) rfl
  r.q.triangle 6 7 1 h0 h1 h2

theorem seed10337 (r : Model) : Yes (asgn r) (seeds 10337) :=
  moveClause r 10337 (sparseMask 0x2e1941) (by decide +kernel) fun h =>
  let h0 := neg h (eq3373 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed10338 (r : Model) : Yes (asgn r) (seeds 10338) :=
  moveClause r 10338 (sparseMask 0x1751943) (by decide +kernel) fun h =>
  let h0 := neg h (eq3374 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed10339 (r : Model) : Yes (asgn r) (seeds 10339) :=
  moveClause r 10339 (sparseMask 0x4c1943) (by decide +kernel) fun h =>
  let h0 := neg h (eq3374 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed10340 (r : Model) : Yes (asgn r) (seeds 10340) :=
  moveClause r 10340 (sparseMask 0x1501943) (by decide +kernel) fun h =>
  let h0 := neg h (eq3374 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10341 (r : Model) : Yes (asgn r) (seeds 10341) :=
  moveClause r 10341 (sparseMask 0x1541945) (by decide +kernel) fun h =>
  let h0 := neg h (eq3375 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10342 (r : Model) : Yes (asgn r) (seeds 10342) :=
  moveClause r 10342 (sparseMask 0x601947) (by decide +kernel) fun h =>
  let h0 := neg h (eq3376 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed10343 (r : Model) : Yes (asgn r) (seeds 10343) :=
  moveClause r 10343 (sparseMask 0x1581947) (by decide +kernel) fun h =>
  let h0 := neg h (eq3376 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10346 (r : Model) : Yes (asgn r) (seeds 10346) :=
  moveClause r 10346 (sparseMask 0x8c1949) (by decide +kernel) fun h =>
  let h0 := neg h (eq3377 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed10347 (r : Model) : Yes (asgn r) (seeds 10347) :=
  moveClause r 10347 (sparseMask 0x175194b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3378 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed10348 (r : Model) : Yes (asgn r) (seeds 10348) :=
  moveClause r 10348 (sparseMask 0x150194b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3378 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10349 (r : Model) : Yes (asgn r) (seeds 10349) :=
  moveClause r 10349 (sparseMask 0x154194d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3379 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10350 (r : Model) : Yes (asgn r) (seeds 10350) :=
  moveClause r 10350 (sparseMask 0xa0194f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3380 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed10351 (r : Model) : Yes (asgn r) (seeds 10351) :=
  moveClause r 10351 (sparseMask 0x158194f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3380 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10353 (r : Model) : Yes (asgn r) (seeds 10353) :=
  moveClause r 10353 (sparseMask 0x50d05b306eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq887 r) rfl
  let h1 := neg h (eq731 r) rfl
  let h2 := neg h (eq648 r) rfl
  r.q.triangle 6 7 4 h0 h1 h2

theorem seed10355 (r : Model) : Yes (asgn r) (seeds 10355) :=
  moveClause r 10355 (sparseMask 0x11c1951) (by decide +kernel) fun h =>
  let h0 := neg h (eq3385 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed10356 (r : Model) : Yes (asgn r) (seeds 10356) :=
  moveClause r 10356 (sparseMask 0x10c1953) (by decide +kernel) fun h =>
  let h0 := neg h (eq3386 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed10357 (r : Model) : Yes (asgn r) (seeds 10357) :=
  moveClause r 10357 (sparseMask 0x1541955) (by decide +kernel) fun h =>
  let h0 := neg h (eq3387 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10358 (r : Model) : Yes (asgn r) (seeds 10358) :=
  moveClause r 10358 (sparseMask 0x1581957) (by decide +kernel) fun h =>
  let h0 := neg h (eq3388 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10361 (r : Model) : Yes (asgn r) (seeds 10361) :=
  moveClause r 10361 (sparseMask 0x13a1959) (by decide +kernel) fun h =>
  let h0 := neg h (eq3389 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed10362 (r : Model) : Yes (asgn r) (seeds 10362) :=
  moveClause r 10362 (sparseMask 0x1501959) (by decide +kernel) fun h =>
  let h0 := neg h (eq3389 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10363 (r : Model) : Yes (asgn r) (seeds 10363) :=
  moveClause r 10363 (sparseMask 0x154195b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3390 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10364 (r : Model) : Yes (asgn r) (seeds 10364) :=
  moveClause r 10364 (sparseMask 0x158195d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3391 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10366 (r : Model) : Yes (asgn r) (seeds 10366) :=
  moveClause r 10366 (sparseMask 0x6eb078307b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq887 r) rfl
  let h1 := neg h (eq990 r) rfl
  let h2 := neg h (eq963 r) rfl
  r.q.triangle 6 7 8 h0 h1 h2

theorem seed10368 (r : Model) : Yes (asgn r) (seeds 10368) :=
  moveClause r 10368 (sparseMask 0x154195f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3392 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.1

theorem seed10369 (r : Model) : Yes (asgn r) (seeds 10369) :=
  moveClause r 10369 (sparseMask 0x1a4195f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3392 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed10370 (r : Model) : Yes (asgn r) (seeds 10370) :=
  moveClause r 10370 (sparseMask 0x1581961) (by decide +kernel) fun h =>
  let h0 := neg h (eq3393 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed10371 (r : Model) : Yes (asgn r) (seeds 10371) :=
  moveClause r 10371 (sparseMask 0x1a81961) (by decide +kernel) fun h =>
  let h0 := neg h (eq3393 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed10376 (r : Model) : Yes (asgn r) (seeds 10376) :=
  moveClause r 10376 (sparseMask 0x6eb079f07c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq887 r) rfl
  let h1 := neg h (eq996 r) rfl
  let h2 := neg h (eq977 r) rfl
  r.q.triangle 6 7 10 h0 h1 h2

theorem seed10381 (r : Model) : Yes (asgn r) (seeds 10381) :=
  moveClause r 10381 (sparseMask 0x81963) (by decide +kernel) fun h =>
  let h0 := neg h (eq3395 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed10382 (r : Model) : Yes (asgn r) (seeds 10382) :=
  moveClause r 10382 (sparseMask 0x141965) (by decide +kernel) fun h =>
  let h0 := neg h (eq3396 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed10383 (r : Model) : Yes (asgn r) (seeds 10383) :=
  moveClause r 10383 (sparseMask 0x201967) (by decide +kernel) fun h =>
  let h0 := neg h (eq3397 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed10384 (r : Model) : Yes (asgn r) (seeds 10384) :=
  moveClause r 10384 (sparseMask 0x1541967) (by decide +kernel) fun h =>
  let h0 := neg h (eq3397 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10385 (r : Model) : Yes (asgn r) (seeds 10385) :=
  moveClause r 10385 (sparseMask 0x19d1969) (by decide +kernel) fun h =>
  let h0 := neg h (eq3398 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed10386 (r : Model) : Yes (asgn r) (seeds 10386) :=
  moveClause r 10386 (sparseMask 0x1581969) (by decide +kernel) fun h =>
  let h0 := neg h (eq3398 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10389 (r : Model) : Yes (asgn r) (seeds 10389) :=
  moveClause r 10389 (sparseMask 0x2e196b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3399 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed10390 (r : Model) : Yes (asgn r) (seeds 10390) :=
  moveClause r 10390 (sparseMask 0x42196d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3400 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed10391 (r : Model) : Yes (asgn r) (seeds 10391) :=
  moveClause r 10391 (sparseMask 0x199196f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3401 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed10392 (r : Model) : Yes (asgn r) (seeds 10392) :=
  moveClause r 10392 (sparseMask 0x154196f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3401 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10393 (r : Model) : Yes (asgn r) (seeds 10393) :=
  moveClause r 10393 (sparseMask 0x19d1971) (by decide +kernel) fun h =>
  let h0 := neg h (eq3402 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed10394 (r : Model) : Yes (asgn r) (seeds 10394) :=
  moveClause r 10394 (sparseMask 0x601971) (by decide +kernel) fun h =>
  let h0 := neg h (eq3402 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed10395 (r : Model) : Yes (asgn r) (seeds 10395) :=
  moveClause r 10395 (sparseMask 0x1581971) (by decide +kernel) fun h =>
  let h0 := neg h (eq3402 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10398 (r : Model) : Yes (asgn r) (seeds 10398) :=
  moveClause r 10398 (sparseMask 0x8c1973) (by decide +kernel) fun h =>
  let h0 := neg h (eq3403 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed10399 (r : Model) : Yes (asgn r) (seeds 10399) :=
  moveClause r 10399 (sparseMask 0x1751975) (by decide +kernel) fun h =>
  let h0 := neg h (eq3404 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed10400 (r : Model) : Yes (asgn r) (seeds 10400) :=
  moveClause r 10400 (sparseMask 0x941975) (by decide +kernel) fun h =>
  let h0 := neg h (eq3404 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed10401 (r : Model) : Yes (asgn r) (seeds 10401) :=
  moveClause r 10401 (sparseMask 0x1541977) (by decide +kernel) fun h =>
  let h0 := neg h (eq3405 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10402 (r : Model) : Yes (asgn r) (seeds 10402) :=
  moveClause r 10402 (sparseMask 0xa01979) (by decide +kernel) fun h =>
  let h0 := neg h (eq3406 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed10403 (r : Model) : Yes (asgn r) (seeds 10403) :=
  moveClause r 10403 (sparseMask 0x1581979) (by decide +kernel) fun h =>
  let h0 := neg h (eq3406 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10405 (r : Model) : Yes (asgn r) (seeds 10405) :=
  moveClause r 10405 (sparseMask 0x40504c706f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq890 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq516 r) rfl
  r.q.triangle 6 8 3 h0 h1 h2

theorem seed10407 (r : Model) : Yes (asgn r) (seeds 10407) :=
  moveClause r 10407 (sparseMask 0xc6197b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3407 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed10408 (r : Model) : Yes (asgn r) (seeds 10408) :=
  moveClause r 10408 (sparseMask 0x11c197b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3407 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed10409 (r : Model) : Yes (asgn r) (seeds 10409) :=
  moveClause r 10409 (sparseMask 0x14c197d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3408 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10410 (r : Model) : Yes (asgn r) (seeds 10410) :=
  moveClause r 10410 (sparseMask 0xd6197f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3409 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed10411 (r : Model) : Yes (asgn r) (seeds 10411) :=
  moveClause r 10411 (sparseMask 0x154197f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3409 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10412 (r : Model) : Yes (asgn r) (seeds 10412) :=
  moveClause r 10412 (sparseMask 0x1581981) (by decide +kernel) fun h =>
  let h0 := neg h (eq3410 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10415 (r : Model) : Yes (asgn r) (seeds 10415) :=
  moveClause r 10415 (sparseMask 0x1231983) (by decide +kernel) fun h =>
  let h0 := neg h (eq3411 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed10416 (r : Model) : Yes (asgn r) (seeds 10416) :=
  moveClause r 10416 (sparseMask 0x11c1983) (by decide +kernel) fun h =>
  let h0 := neg h (eq3411 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed10417 (r : Model) : Yes (asgn r) (seeds 10417) :=
  moveClause r 10417 (sparseMask 0x1751985) (by decide +kernel) fun h =>
  let h0 := neg h (eq3412 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed10418 (r : Model) : Yes (asgn r) (seeds 10418) :=
  moveClause r 10418 (sparseMask 0x1081985) (by decide +kernel) fun h =>
  let h0 := neg h (eq3412 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed10419 (r : Model) : Yes (asgn r) (seeds 10419) :=
  moveClause r 10419 (sparseMask 0x14c1985) (by decide +kernel) fun h =>
  let h0 := neg h (eq3412 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10420 (r : Model) : Yes (asgn r) (seeds 10420) :=
  moveClause r 10420 (sparseMask 0x1101987) (by decide +kernel) fun h =>
  let h0 := neg h (eq3413 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed10421 (r : Model) : Yes (asgn r) (seeds 10421) :=
  moveClause r 10421 (sparseMask 0x1541987) (by decide +kernel) fun h =>
  let h0 := neg h (eq3413 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10422 (r : Model) : Yes (asgn r) (seeds 10422) :=
  moveClause r 10422 (sparseMask 0x1141989) (by decide +kernel) fun h =>
  let h0 := neg h (eq3414 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed10423 (r : Model) : Yes (asgn r) (seeds 10423) :=
  moveClause r 10423 (sparseMask 0x1581989) (by decide +kernel) fun h =>
  let h0 := neg h (eq3414 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10426 (r : Model) : Yes (asgn r) (seeds 10426) :=
  moveClause r 10426 (sparseMask 0x6f10771083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq890 r) rfl
  let h1 := neg h (eq1057 r) rfl
  let h2 := neg h (eq954 r) rfl
  r.q.triangle 6 8 7 h0 h1 h2

theorem seed10429 (r : Model) : Yes (asgn r) (seeds 10429) :=
  moveClause r 10429 (sparseMask 0x6f107930871) (by decide +kernel) fun h =>
  let h0 := neg h (eq890 r) rfl
  let h1 := neg h (eq1082 r) rfl
  let h2 := neg h (eq971 r) rfl
  r.q.triangle 6 8 9 h0 h1 h2

theorem seed10431 (r : Model) : Yes (asgn r) (seeds 10431) :=
  moveClause r 10431 (sparseMask 0x19d198b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3420 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed10432 (r : Model) : Yes (asgn r) (seeds 10432) :=
  moveClause r 10432 (sparseMask 0x158198b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3420 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed10435 (r : Model) : Yes (asgn r) (seeds 10435) :=
  moveClause r 10435 (sparseMask 0x6f1079f0877) (by decide +kernel) fun h =>
  let h0 := neg h (eq890 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq977 r) rfl
  r.q.triangle 6 8 10 h0 h1 h2

end ElevenFiveSAT
