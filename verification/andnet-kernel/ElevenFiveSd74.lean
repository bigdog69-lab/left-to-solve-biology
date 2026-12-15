import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed13320 (r : Model) : Yes (asgn r) (seeds 13320) :=
  moveClause r 13320 (sparseMask 0x2e2079) (by decide +kernel) fun h =>
  let h0 := neg h (eq4378 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed13321 (r : Model) : Yes (asgn r) (seeds 13321) :=
  moveClause r 13321 (sparseMask 0x12c2079) (by decide +kernel) fun h =>
  let h0 := neg h (eq4378 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13322 (r : Model) : Yes (asgn r) (seeds 13322) :=
  moveClause r 13322 (sparseMask 0x38207b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4379 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed13323 (r : Model) : Yes (asgn r) (seeds 13323) :=
  moveClause r 13323 (sparseMask 0x158207b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4379 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13324 (r : Model) : Yes (asgn r) (seeds 13324) :=
  moveClause r 13324 (sparseMask 0x79207d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4380 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed13325 (r : Model) : Yes (asgn r) (seeds 13325) :=
  moveClause r 13325 (sparseMask 0x42207d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4380 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed13326 (r : Model) : Yes (asgn r) (seeds 13326) :=
  moveClause r 13326 (sparseMask 0x17e207d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4380 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13327 (r : Model) : Yes (asgn r) (seeds 13327) :=
  moveClause r 13327 (sparseMask 0x7d207f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4381 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed13328 (r : Model) : Yes (asgn r) (seeds 13328) :=
  moveClause r 13328 (sparseMask 0x4c207f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4381 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed13329 (r : Model) : Yes (asgn r) (seeds 13329) :=
  moveClause r 13329 (sparseMask 0x19e207f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4381 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13330 (r : Model) : Yes (asgn r) (seeds 13330) :=
  moveClause r 13330 (sparseMask 0x812081) (by decide +kernel) fun h =>
  let h0 := neg h (eq4382 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed13331 (r : Model) : Yes (asgn r) (seeds 13331) :=
  moveClause r 13331 (sparseMask 0x562081) (by decide +kernel) fun h =>
  let h0 := neg h (eq4382 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed13332 (r : Model) : Yes (asgn r) (seeds 13332) :=
  moveClause r 13332 (sparseMask 0x1b82081) (by decide +kernel) fun h =>
  let h0 := neg h (eq4382 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13334 (r : Model) : Yes (asgn r) (seeds 13334) :=
  moveClause r 13334 (sparseMask 0x9f00bf0336) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := pos h (eq412 r) rfl
  h2 ((r.q.mono 10 2 3 h0 (swap r 3 10 h1)))

theorem seed13335 (r : Model) : Yes (asgn r) (seeds 13335) :=
  moveClause r 13335 (sparseMask 0x9f033704eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq413 r) rfl
  r.q.route 10 2 3 h0 h1 h2

theorem seed13337 (r : Model) : Yes (asgn r) (seeds 13337) :=
  moveClause r 13337 (sparseMask 0x712083) (by decide +kernel) fun h =>
  let h0 := neg h (eq4383 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed13338 (r : Model) : Yes (asgn r) (seeds 13338) :=
  moveClause r 13338 (sparseMask 0xc62083) (by decide +kernel) fun h =>
  let h0 := neg h (eq4383 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed13339 (r : Model) : Yes (asgn r) (seeds 13339) :=
  moveClause r 13339 (sparseMask 0x12c2083) (by decide +kernel) fun h =>
  let h0 := neg h (eq4383 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13340 (r : Model) : Yes (asgn r) (seeds 13340) :=
  moveClause r 13340 (sparseMask 0x752085) (by decide +kernel) fun h =>
  let h0 := neg h (eq4384 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed13341 (r : Model) : Yes (asgn r) (seeds 13341) :=
  moveClause r 13341 (sparseMask 0xca2085) (by decide +kernel) fun h =>
  let h0 := neg h (eq4384 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed13342 (r : Model) : Yes (asgn r) (seeds 13342) :=
  moveClause r 13342 (sparseMask 0x1582085) (by decide +kernel) fun h =>
  let h0 := neg h (eq4384 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13343 (r : Model) : Yes (asgn r) (seeds 13343) :=
  moveClause r 13343 (sparseMask 0x792087) (by decide +kernel) fun h =>
  let h0 := neg h (eq4385 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed13344 (r : Model) : Yes (asgn r) (seeds 13344) :=
  moveClause r 13344 (sparseMask 0xce2087) (by decide +kernel) fun h =>
  let h0 := neg h (eq4385 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed13345 (r : Model) : Yes (asgn r) (seeds 13345) :=
  moveClause r 13345 (sparseMask 0x17e2087) (by decide +kernel) fun h =>
  let h0 := neg h (eq4385 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13346 (r : Model) : Yes (asgn r) (seeds 13346) :=
  moveClause r 13346 (sparseMask 0x7d2089) (by decide +kernel) fun h =>
  let h0 := neg h (eq4386 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed13347 (r : Model) : Yes (asgn r) (seeds 13347) :=
  moveClause r 13347 (sparseMask 0xd22089) (by decide +kernel) fun h =>
  let h0 := neg h (eq4386 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed13348 (r : Model) : Yes (asgn r) (seeds 13348) :=
  moveClause r 13348 (sparseMask 0x19e2089) (by decide +kernel) fun h =>
  let h0 := neg h (eq4386 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13349 (r : Model) : Yes (asgn r) (seeds 13349) :=
  moveClause r 13349 (sparseMask 0x81208b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4387 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed13350 (r : Model) : Yes (asgn r) (seeds 13350) :=
  moveClause r 13350 (sparseMask 0xd6208b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4387 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed13351 (r : Model) : Yes (asgn r) (seeds 13351) :=
  moveClause r 13351 (sparseMask 0x1b8208b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4387 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13353 (r : Model) : Yes (asgn r) (seeds 13353) :=
  moveClause r 13353 (sparseMask 0x9f00f90358) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := pos h (eq429 r) rfl
  h2 ((r.q.mono 10 2 4 h0 (swap r 4 10 h1)))

theorem seed13354 (r : Model) : Yes (asgn r) (seeds 13354) :=
  moveClause r 13354 (sparseMask 0x9f035905ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq430 r) rfl
  r.q.route 10 2 4 h0 h1 h2

theorem seed13356 (r : Model) : Yes (asgn r) (seeds 13356) :=
  moveClause r 13356 (sparseMask 0x71208d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4388 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed13357 (r : Model) : Yes (asgn r) (seeds 13357) :=
  moveClause r 13357 (sparseMask 0x100208d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4388 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed13358 (r : Model) : Yes (asgn r) (seeds 13358) :=
  moveClause r 13358 (sparseMask 0x12c208d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4388 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13359 (r : Model) : Yes (asgn r) (seeds 13359) :=
  moveClause r 13359 (sparseMask 0x75208f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4389 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed13360 (r : Model) : Yes (asgn r) (seeds 13360) :=
  moveClause r 13360 (sparseMask 0x104208f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4389 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed13361 (r : Model) : Yes (asgn r) (seeds 13361) :=
  moveClause r 13361 (sparseMask 0x158208f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4389 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13362 (r : Model) : Yes (asgn r) (seeds 13362) :=
  moveClause r 13362 (sparseMask 0x792091) (by decide +kernel) fun h =>
  let h0 := neg h (eq4390 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed13363 (r : Model) : Yes (asgn r) (seeds 13363) :=
  moveClause r 13363 (sparseMask 0x1082091) (by decide +kernel) fun h =>
  let h0 := neg h (eq4390 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed13364 (r : Model) : Yes (asgn r) (seeds 13364) :=
  moveClause r 13364 (sparseMask 0x17e2091) (by decide +kernel) fun h =>
  let h0 := neg h (eq4390 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13365 (r : Model) : Yes (asgn r) (seeds 13365) :=
  moveClause r 13365 (sparseMask 0x10c2093) (by decide +kernel) fun h =>
  let h0 := neg h (eq4391 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed13366 (r : Model) : Yes (asgn r) (seeds 13366) :=
  moveClause r 13366 (sparseMask 0x19e2093) (by decide +kernel) fun h =>
  let h0 := neg h (eq4391 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13367 (r : Model) : Yes (asgn r) (seeds 13367) :=
  moveClause r 13367 (sparseMask 0x812095) (by decide +kernel) fun h =>
  let h0 := neg h (eq4392 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed13368 (r : Model) : Yes (asgn r) (seeds 13368) :=
  moveClause r 13368 (sparseMask 0x1102095) (by decide +kernel) fun h =>
  let h0 := neg h (eq4392 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed13369 (r : Model) : Yes (asgn r) (seeds 13369) :=
  moveClause r 13369 (sparseMask 0x1b82095) (by decide +kernel) fun h =>
  let h0 := neg h (eq4392 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13371 (r : Model) : Yes (asgn r) (seeds 13371) :=
  moveClause r 13371 (sparseMask 0x72009f012b) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := pos h (eq58 r) rfl
  h2 ((r.q.mono 10 2 5 h0 (swap r 5 10 h1)))

theorem seed13372 (r : Model) : Yes (asgn r) (seeds 13372) :=
  moveClause r 13372 (sparseMask 0x9f037706d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq445 r) rfl
  r.q.route 10 2 5 h0 h1 h2

theorem seed13374 (r : Model) : Yes (asgn r) (seeds 13374) :=
  moveClause r 13374 (sparseMask 0x752097) (by decide +kernel) fun h =>
  let h0 := neg h (eq4393 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed13375 (r : Model) : Yes (asgn r) (seeds 13375) :=
  moveClause r 13375 (sparseMask 0x1322097) (by decide +kernel) fun h =>
  let h0 := neg h (eq4393 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed13376 (r : Model) : Yes (asgn r) (seeds 13376) :=
  moveClause r 13376 (sparseMask 0x1362099) (by decide +kernel) fun h =>
  let h0 := neg h (eq4394 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed13377 (r : Model) : Yes (asgn r) (seeds 13377) :=
  moveClause r 13377 (sparseMask 0x17e2099) (by decide +kernel) fun h =>
  let h0 := neg h (eq4394 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13378 (r : Model) : Yes (asgn r) (seeds 13378) :=
  moveClause r 13378 (sparseMask 0x13a209b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4395 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed13379 (r : Model) : Yes (asgn r) (seeds 13379) :=
  moveClause r 13379 (sparseMask 0x19e209b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4395 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13380 (r : Model) : Yes (asgn r) (seeds 13380) :=
  moveClause r 13380 (sparseMask 0x81209d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4396 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed13381 (r : Model) : Yes (asgn r) (seeds 13381) :=
  moveClause r 13381 (sparseMask 0x13e209d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4396 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed13382 (r : Model) : Yes (asgn r) (seeds 13382) :=
  moveClause r 13382 (sparseMask 0x1b8209d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4396 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13384 (r : Model) : Yes (asgn r) (seeds 13384) :=
  moveClause r 13384 (sparseMask 0x76009f0157) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq60 r) rfl
  h2 ((r.q.mono 10 2 6 h0 (swap r 6 10 h1)))

theorem seed13385 (r : Model) : Yes (asgn r) (seeds 13385) :=
  moveClause r 13385 (sparseMask 0x9f0391079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq458 r) rfl
  r.q.route 10 2 6 h0 h1 h2

theorem seed13387 (r : Model) : Yes (asgn r) (seeds 13387) :=
  moveClause r 13387 (sparseMask 0x79209f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4397 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed13388 (r : Model) : Yes (asgn r) (seeds 13388) :=
  moveClause r 13388 (sparseMask 0x15e209f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4397 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed13389 (r : Model) : Yes (asgn r) (seeds 13389) :=
  moveClause r 13389 (sparseMask 0x17e209f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4397 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13390 (r : Model) : Yes (asgn r) (seeds 13390) :=
  moveClause r 13390 (sparseMask 0x16220a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4398 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.1

theorem seed13391 (r : Model) : Yes (asgn r) (seeds 13391) :=
  moveClause r 13391 (sparseMask 0x19e20a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4398 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13392 (r : Model) : Yes (asgn r) (seeds 13392) :=
  moveClause r 13392 (sparseMask 0x8120a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4399 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed13393 (r : Model) : Yes (asgn r) (seeds 13393) :=
  moveClause r 13393 (sparseMask 0x16620a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4399 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed13394 (r : Model) : Yes (asgn r) (seeds 13394) :=
  moveClause r 13394 (sparseMask 0x1b820a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4399 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13396 (r : Model) : Yes (asgn r) (seeds 13396) :=
  moveClause r 13396 (sparseMask 0x7a009f017d) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq62 r) rfl
  h2 ((r.q.mono 10 2 7 h0 (swap r 7 10 h1)))

theorem seed13397 (r : Model) : Yes (asgn r) (seeds 13397) :=
  moveClause r 13397 (sparseMask 0x9f03a90857) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq470 r) rfl
  r.q.route 10 2 7 h0 h1 h2

theorem seed13399 (r : Model) : Yes (asgn r) (seeds 13399) :=
  moveClause r 13399 (sparseMask 0x7d20a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4400 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed13400 (r : Model) : Yes (asgn r) (seeds 13400) :=
  moveClause r 13400 (sparseMask 0x18420a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4400 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.1

theorem seed13401 (r : Model) : Yes (asgn r) (seeds 13401) :=
  moveClause r 13401 (sparseMask 0x19e20a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4400 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13402 (r : Model) : Yes (asgn r) (seeds 13402) :=
  moveClause r 13402 (sparseMask 0x8120a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4401 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed13403 (r : Model) : Yes (asgn r) (seeds 13403) :=
  moveClause r 13403 (sparseMask 0x18820a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4401 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.1

theorem seed13404 (r : Model) : Yes (asgn r) (seeds 13404) :=
  moveClause r 13404 (sparseMask 0x1b820a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4401 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13406 (r : Model) : Yes (asgn r) (seeds 13406) :=
  moveClause r 13406 (sparseMask 0x7e009f019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq64 r) rfl
  h2 ((r.q.mono 10 2 8 h0 (swap r 8 10 h1)))

theorem seed13407 (r : Model) : Yes (asgn r) (seeds 13407) :=
  moveClause r 13407 (sparseMask 0x9f03bf08f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq481 r) rfl
  r.q.route 10 2 8 h0 h1 h2

theorem seed13409 (r : Model) : Yes (asgn r) (seeds 13409) :=
  moveClause r 13409 (sparseMask 0x8120a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4402 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed13410 (r : Model) : Yes (asgn r) (seeds 13410) :=
  moveClause r 13410 (sparseMask 0x1b820a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4402 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13412 (r : Model) : Yes (asgn r) (seeds 13412) :=
  moveClause r 13412 (sparseMask 0x82009f01b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq66 r) rfl
  h2 ((r.q.mono 10 2 9 h0 (swap r 9 10 h1)))

theorem seed13413 (r : Model) : Yes (asgn r) (seeds 13413) :=
  moveClause r 13413 (sparseMask 0x9f03d3096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq491 r) rfl
  r.q.route 10 2 9 h0 h1 h2

theorem seed13416 (r : Model) : Yes (asgn r) (seeds 13416) :=
  moveClause r 13416 (sparseMask 0x6100a800d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq50 r) rfl
  let h2 := pos h (eq85 r) rfl
  h2 (swap r 3 0 (r.q.mono 10 3 0 h0 (swap r 0 10 h1)))

theorem seed13417 (r : Model) : Yes (asgn r) (seeds 13417) :=
  moveClause r 13417 (sparseMask 0xa500d901c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq226 r) rfl
  let h2 := neg h (eq84 r) rfl
  r.q.route 10 3 0 h0 h1 h2

theorem seed13419 (r : Model) : Yes (asgn r) (seeds 13419) :=
  moveClause r 13419 (sparseMask 0x820ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq4403 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed13420 (r : Model) : Yes (asgn r) (seeds 13420) :=
  moveClause r 13420 (sparseMask 0xe20ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq4404 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed13421 (r : Model) : Yes (asgn r) (seeds 13421) :=
  moveClause r 13421 (sparseMask 0x1420af) (by decide +kernel) fun h =>
  let h0 := neg h (eq4405 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed13422 (r : Model) : Yes (asgn r) (seeds 13422) :=
  moveClause r 13422 (sparseMask 0x1a20b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4406 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed13423 (r : Model) : Yes (asgn r) (seeds 13423) :=
  moveClause r 13423 (sparseMask 0x2020b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4407 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed13425 (r : Model) : Yes (asgn r) (seeds 13425) :=
  moveClause r 13425 (sparseMask 0x2700d90228) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := pos h (eq277 r) rfl
  h2 (swap r 3 1 (r.q.mono 10 3 1 h0 (swap r 1 10 h1)))

theorem seed13426 (r : Model) : Yes (asgn r) (seeds 13426) :=
  moveClause r 13426 (sparseMask 0xd9022502d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq276 r) rfl
  r.q.route 10 3 1 h0 h1 h2

theorem seed13428 (r : Model) : Yes (asgn r) (seeds 13428) :=
  moveClause r 13428 (sparseMask 0x2e20b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4408 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed13429 (r : Model) : Yes (asgn r) (seeds 13429) :=
  moveClause r 13429 (sparseMask 0x12c20b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4408 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13430 (r : Model) : Yes (asgn r) (seeds 13430) :=
  moveClause r 13430 (sparseMask 0xaf20b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4409 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed13431 (r : Model) : Yes (asgn r) (seeds 13431) :=
  moveClause r 13431 (sparseMask 0x3820b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4409 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed13432 (r : Model) : Yes (asgn r) (seeds 13432) :=
  moveClause r 13432 (sparseMask 0x15820b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4409 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13433 (r : Model) : Yes (asgn r) (seeds 13433) :=
  moveClause r 13433 (sparseMask 0xb320b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4410 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed13434 (r : Model) : Yes (asgn r) (seeds 13434) :=
  moveClause r 13434 (sparseMask 0x4220b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4410 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed13435 (r : Model) : Yes (asgn r) (seeds 13435) :=
  moveClause r 13435 (sparseMask 0x17e20b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4410 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13436 (r : Model) : Yes (asgn r) (seeds 13436) :=
  moveClause r 13436 (sparseMask 0xb720bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4411 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed13437 (r : Model) : Yes (asgn r) (seeds 13437) :=
  moveClause r 13437 (sparseMask 0x4c20bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4411 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed13438 (r : Model) : Yes (asgn r) (seeds 13438) :=
  moveClause r 13438 (sparseMask 0x19e20bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4411 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13439 (r : Model) : Yes (asgn r) (seeds 13439) :=
  moveClause r 13439 (sparseMask 0xbb20bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4412 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed13440 (r : Model) : Yes (asgn r) (seeds 13440) :=
  moveClause r 13440 (sparseMask 0x5620bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4412 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed13441 (r : Model) : Yes (asgn r) (seeds 13441) :=
  moveClause r 13441 (sparseMask 0x1b820bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4412 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13443 (r : Model) : Yes (asgn r) (seeds 13443) :=
  moveClause r 13443 (sparseMask 0x8500d90336) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := pos h (eq412 r) rfl
  h2 (swap r 3 2 (r.q.mono 10 3 2 h0 (swap r 2 10 h1)))

theorem seed13444 (r : Model) : Yes (asgn r) (seeds 13444) :=
  moveClause r 13444 (sparseMask 0xd9033303e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq411 r) rfl
  r.q.route 10 3 2 h0 h1 h2

theorem seed13446 (r : Model) : Yes (asgn r) (seeds 13446) :=
  moveClause r 13446 (sparseMask 0xab20bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4413 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.1 h1

theorem seed13447 (r : Model) : Yes (asgn r) (seeds 13447) :=
  moveClause r 13447 (sparseMask 0x8c20bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4413 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed13448 (r : Model) : Yes (asgn r) (seeds 13448) :=
  moveClause r 13448 (sparseMask 0x12c20bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4413 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13449 (r : Model) : Yes (asgn r) (seeds 13449) :=
  moveClause r 13449 (sparseMask 0xaf20c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4414 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed13450 (r : Model) : Yes (asgn r) (seeds 13450) :=
  moveClause r 13450 (sparseMask 0x9020c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4414 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed13451 (r : Model) : Yes (asgn r) (seeds 13451) :=
  moveClause r 13451 (sparseMask 0x15820c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4414 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13452 (r : Model) : Yes (asgn r) (seeds 13452) :=
  moveClause r 13452 (sparseMask 0xb320c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4415 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed13453 (r : Model) : Yes (asgn r) (seeds 13453) :=
  moveClause r 13453 (sparseMask 0x9420c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4415 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed13454 (r : Model) : Yes (asgn r) (seeds 13454) :=
  moveClause r 13454 (sparseMask 0x17e20c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4415 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13455 (r : Model) : Yes (asgn r) (seeds 13455) :=
  moveClause r 13455 (sparseMask 0xb720c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4416 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed13456 (r : Model) : Yes (asgn r) (seeds 13456) :=
  moveClause r 13456 (sparseMask 0x9820c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4416 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed13457 (r : Model) : Yes (asgn r) (seeds 13457) :=
  moveClause r 13457 (sparseMask 0x19e20c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4416 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13458 (r : Model) : Yes (asgn r) (seeds 13458) :=
  moveClause r 13458 (sparseMask 0xbb20c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4417 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed13459 (r : Model) : Yes (asgn r) (seeds 13459) :=
  moveClause r 13459 (sparseMask 0x9c20c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4417 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed13460 (r : Model) : Yes (asgn r) (seeds 13460) :=
  moveClause r 13460 (sparseMask 0x1b820c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4417 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13462 (r : Model) : Yes (asgn r) (seeds 13462) :=
  moveClause r 13462 (sparseMask 0xd900f90460) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := pos h (eq561 r) rfl
  h2 ((r.q.mono 10 3 4 h0 (swap r 4 10 h1)))

theorem seed13463 (r : Model) : Yes (asgn r) (seeds 13463) :=
  moveClause r 13463 (sparseMask 0xd9046105ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq562 r) rfl
  r.q.route 10 3 4 h0 h1 h2

theorem seed13465 (r : Model) : Yes (asgn r) (seeds 13465) :=
  moveClause r 13465 (sparseMask 0xab20c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4418 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.1 h1

theorem seed13466 (r : Model) : Yes (asgn r) (seeds 13466) :=
  moveClause r 13466 (sparseMask 0x10020c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4418 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed13467 (r : Model) : Yes (asgn r) (seeds 13467) :=
  moveClause r 13467 (sparseMask 0x12c20c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4418 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13468 (r : Model) : Yes (asgn r) (seeds 13468) :=
  moveClause r 13468 (sparseMask 0xaf20cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4419 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed13469 (r : Model) : Yes (asgn r) (seeds 13469) :=
  moveClause r 13469 (sparseMask 0x10420cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4419 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed13470 (r : Model) : Yes (asgn r) (seeds 13470) :=
  moveClause r 13470 (sparseMask 0x15820cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4419 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13471 (r : Model) : Yes (asgn r) (seeds 13471) :=
  moveClause r 13471 (sparseMask 0xb320cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4420 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed13472 (r : Model) : Yes (asgn r) (seeds 13472) :=
  moveClause r 13472 (sparseMask 0x10820cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4420 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed13473 (r : Model) : Yes (asgn r) (seeds 13473) :=
  moveClause r 13473 (sparseMask 0x17e20cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4420 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13474 (r : Model) : Yes (asgn r) (seeds 13474) :=
  moveClause r 13474 (sparseMask 0xb40107017d20ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq4420 r) rfl
  let h1 := pos h (eq91 r) rfl
  let h2 := neg h (eq133 r) rfl
  let h3 := neg h (eq192 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed13475 (r : Model) : Yes (asgn r) (seeds 13475) :=
  moveClause r 13475 (sparseMask 0xb720cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4421 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed13476 (r : Model) : Yes (asgn r) (seeds 13476) :=
  moveClause r 13476 (sparseMask 0x10c20cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4421 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed13477 (r : Model) : Yes (asgn r) (seeds 13477) :=
  moveClause r 13477 (sparseMask 0x19e20cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4421 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13478 (r : Model) : Yes (asgn r) (seeds 13478) :=
  moveClause r 13478 (sparseMask 0xb8010b019d20d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq4421 r) rfl
  let h1 := pos h (eq93 r) rfl
  let h2 := neg h (eq135 r) rfl
  let h3 := neg h (eq208 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed13479 (r : Model) : Yes (asgn r) (seeds 13479) :=
  moveClause r 13479 (sparseMask 0xbb20d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4422 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed13480 (r : Model) : Yes (asgn r) (seeds 13480) :=
  moveClause r 13480 (sparseMask 0x11020d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4422 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed13481 (r : Model) : Yes (asgn r) (seeds 13481) :=
  moveClause r 13481 (sparseMask 0x1b820d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4422 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13483 (r : Model) : Yes (asgn r) (seeds 13483) :=
  moveClause r 13483 (sparseMask 0xac00d9012b) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := pos h (eq87 r) rfl
  h2 ((r.q.mono 10 3 5 h0 (swap r 5 10 h1)))

theorem seed13484 (r : Model) : Yes (asgn r) (seeds 13484) :=
  moveClause r 13484 (sparseMask 0xd9047f06d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq577 r) rfl
  r.q.route 10 3 5 h0 h1 h2

theorem seed13486 (r : Model) : Yes (asgn r) (seeds 13486) :=
  moveClause r 13486 (sparseMask 0xaf20d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4423 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed13487 (r : Model) : Yes (asgn r) (seeds 13487) :=
  moveClause r 13487 (sparseMask 0x13220d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4423 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed13488 (r : Model) : Yes (asgn r) (seeds 13488) :=
  moveClause r 13488 (sparseMask 0x15820d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4423 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13489 (r : Model) : Yes (asgn r) (seeds 13489) :=
  moveClause r 13489 (sparseMask 0xb320d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4424 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed13490 (r : Model) : Yes (asgn r) (seeds 13490) :=
  moveClause r 13490 (sparseMask 0x13620d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4424 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed13491 (r : Model) : Yes (asgn r) (seeds 13491) :=
  moveClause r 13491 (sparseMask 0x17e20d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4424 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13492 (r : Model) : Yes (asgn r) (seeds 13492) :=
  moveClause r 13492 (sparseMask 0xb720d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4425 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed13493 (r : Model) : Yes (asgn r) (seeds 13493) :=
  moveClause r 13493 (sparseMask 0x13a20d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4425 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed13494 (r : Model) : Yes (asgn r) (seeds 13494) :=
  moveClause r 13494 (sparseMask 0x19e20d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4425 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13495 (r : Model) : Yes (asgn r) (seeds 13495) :=
  moveClause r 13495 (sparseMask 0xbb20d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4426 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed13496 (r : Model) : Yes (asgn r) (seeds 13496) :=
  moveClause r 13496 (sparseMask 0x13e20d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4426 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed13497 (r : Model) : Yes (asgn r) (seeds 13497) :=
  moveClause r 13497 (sparseMask 0x1b820d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4426 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13499 (r : Model) : Yes (asgn r) (seeds 13499) :=
  moveClause r 13499 (sparseMask 0xb000d90157) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq89 r) rfl
  h2 ((r.q.mono 10 3 6 h0 (swap r 6 10 h1)))

end ElevenFiveSAT
