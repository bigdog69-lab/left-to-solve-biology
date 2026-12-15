import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed4320 (r : Model) : Yes (asgn r) (seeds 4320) :=
  moveClause r 4320 (sparseMask 0x3d20aab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1367 r) rfl
  let h1 := pos h (eq490 r) rfl
  h1 h0.1

theorem seed4321 (r : Model) : Yes (asgn r) (seeds 4321) :=
  moveClause r 4321 (sparseMask 0x8a20aab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1367 r) rfl
  let h1 := pos h (eq1106 r) rfl
  h1 h0.2

theorem seed4322 (r : Model) : Yes (asgn r) (seeds 4322) :=
  moveClause r 4322 (sparseMask 0x3d108a10aac) (by decide +kernel) fun h =>
  let h0 := pos h (eq1367 r) rfl
  let h1 := neg h (eq490 r) rfl
  let h2 := neg h (eq1106 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4324 (r : Model) : Yes (asgn r) (seeds 4324) :=
  moveClause r 4324 (sparseMask 0x6b01ad0309) (by decide +kernel) fun h =>
  let h0 := neg h (eq55 r) rfl
  let h1 := neg h (eq390 r) rfl
  let h2 := neg h (eq216 r) rfl
  r.q.triangle 0 2 9 h0 h1 h2

theorem seed4326 (r : Model) : Yes (asgn r) (seeds 4326) :=
  moveClause r 4326 (sparseMask 0x850aad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1368 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed4327 (r : Model) : Yes (asgn r) (seeds 4327) :=
  moveClause r 4327 (sparseMask 0x620aad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1368 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4328 (r : Model) : Yes (asgn r) (seeds 4328) :=
  moveClause r 4328 (sparseMask 0x1be0aad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1368 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed4330 (r : Model) : Yes (asgn r) (seeds 4330) :=
  moveClause r 4330 (sparseMask 0x3d30aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1369 r) rfl
  let h1 := neg h (eq491 r) rfl
  h0.1 h1

theorem seed4331 (r : Model) : Yes (asgn r) (seeds 4331) :=
  moveClause r 4331 (sparseMask 0x820aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1369 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2

theorem seed4332 (r : Model) : Yes (asgn r) (seeds 4332) :=
  moveClause r 4332 (sparseMask 0x8103d40ab0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1369 r) rfl
  let h1 := pos h (eq491 r) rfl
  let h2 := neg h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4333 (r : Model) : Yes (asgn r) (seeds 4333) :=
  moveClause r 4333 (sparseMask 0x3e10ab1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1370 r) rfl
  let h1 := neg h (eq498 r) rfl
  h0.1 h1

theorem seed4334 (r : Model) : Yes (asgn r) (seeds 4334) :=
  moveClause r 4334 (sparseMask 0x9300ab1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1370 r) rfl
  let h1 := pos h (eq1177 r) rfl
  h1 h0.2

theorem seed4335 (r : Model) : Yes (asgn r) (seeds 4335) :=
  moveClause r 4335 (sparseMask 0x3e2092f0ab2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1370 r) rfl
  let h1 := pos h (eq498 r) rfl
  let h2 := neg h (eq1177 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4339 (r : Model) : Yes (asgn r) (seeds 4339) :=
  moveClause r 4339 (sparseMask 0x3e30ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1371 r) rfl
  let h1 := neg h (eq499 r) rfl
  h0.1 h1

theorem seed4340 (r : Model) : Yes (asgn r) (seeds 4340) :=
  moveClause r 4340 (sparseMask 0x860ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1371 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2

theorem seed4341 (r : Model) : Yes (asgn r) (seeds 4341) :=
  moveClause r 4341 (sparseMask 0x8503e40ab4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1371 r) rfl
  let h1 := pos h (eq499 r) rfl
  let h2 := neg h (eq68 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4343 (r : Model) : Yes (asgn r) (seeds 4343) :=
  moveClause r 4343 (sparseMask 0x500a50229) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := neg h (eq278 r) rfl
  let h2 := neg h (eq4 r) rfl
  r.q.triangle 0 3 1 h0 h1 h2

theorem seed4345 (r : Model) : Yes (asgn r) (seeds 4345) :=
  moveClause r 4345 (sparseMask 0x2e0ab5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1372 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed4346 (r : Model) : Yes (asgn r) (seeds 4346) :=
  moveClause r 4346 (sparseMask 0x300ab5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1372 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.2

theorem seed4347 (r : Model) : Yes (asgn r) (seeds 4347) :=
  moveClause r 4347 (sparseMask 0x380ab7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1373 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed4348 (r : Model) : Yes (asgn r) (seeds 4348) :=
  moveClause r 4348 (sparseMask 0x3a0ab7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1373 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.2

theorem seed4349 (r : Model) : Yes (asgn r) (seeds 4349) :=
  moveClause r 4349 (sparseMask 0xb30ab9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1374 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed4350 (r : Model) : Yes (asgn r) (seeds 4350) :=
  moveClause r 4350 (sparseMask 0x420ab9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1374 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed4351 (r : Model) : Yes (asgn r) (seeds 4351) :=
  moveClause r 4351 (sparseMask 0x440ab9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1374 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.2

theorem seed4352 (r : Model) : Yes (asgn r) (seeds 4352) :=
  moveClause r 4352 (sparseMask 0xb70abb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1375 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed4353 (r : Model) : Yes (asgn r) (seeds 4353) :=
  moveClause r 4353 (sparseMask 0x4c0abb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1375 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed4354 (r : Model) : Yes (asgn r) (seeds 4354) :=
  moveClause r 4354 (sparseMask 0x4e0abb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1375 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.2

theorem seed4355 (r : Model) : Yes (asgn r) (seeds 4355) :=
  moveClause r 4355 (sparseMask 0xbb0abd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1376 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed4356 (r : Model) : Yes (asgn r) (seeds 4356) :=
  moveClause r 4356 (sparseMask 0x560abd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1376 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed4357 (r : Model) : Yes (asgn r) (seeds 4357) :=
  moveClause r 4357 (sparseMask 0x580abd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1376 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.2

theorem seed4358 (r : Model) : Yes (asgn r) (seeds 4358) :=
  moveClause r 4358 (sparseMask 0xbf0abf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1377 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed4359 (r : Model) : Yes (asgn r) (seeds 4359) :=
  moveClause r 4359 (sparseMask 0x600abf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1377 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed4360 (r : Model) : Yes (asgn r) (seeds 4360) :=
  moveClause r 4360 (sparseMask 0x620abf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1377 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.2

theorem seed4362 (r : Model) : Yes (asgn r) (seeds 4362) :=
  moveClause r 4362 (sparseMask 0xa90ac1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1378 r) rfl
  let h1 := neg h (eq86 r) rfl
  h0.1 h1

theorem seed4363 (r : Model) : Yes (asgn r) (seeds 4363) :=
  moveClause r 4363 (sparseMask 0xa80ac1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1378 r) rfl
  let h1 := pos h (eq85 r) rfl
  h1 h0.2

theorem seed4364 (r : Model) : Yes (asgn r) (seeds 4364) :=
  moveClause r 4364 (sparseMask 0xa700aa0ac2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1378 r) rfl
  let h1 := pos h (eq86 r) rfl
  let h2 := neg h (eq85 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4365 (r : Model) : Yes (asgn r) (seeds 4365) :=
  moveClause r 4365 (sparseMask 0x2250ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq276 r) rfl
  h0.1 h1

theorem seed4366 (r : Model) : Yes (asgn r) (seeds 4366) :=
  moveClause r 4366 (sparseMask 0x2280ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := pos h (eq277 r) rfl
  h1 h0.2

theorem seed4367 (r : Model) : Yes (asgn r) (seeds 4367) :=
  moveClause r 4367 (sparseMask 0x22602270ac4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1379 r) rfl
  let h1 := pos h (eq276 r) rfl
  let h2 := neg h (eq277 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4369 (r : Model) : Yes (asgn r) (seeds 4369) :=
  moveClause r 4369 (sparseMask 0x6f00a50337) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := neg h (eq413 r) rfl
  let h2 := neg h (eq57 r) rfl
  r.q.triangle 0 3 2 h0 h1 h2

theorem seed4371 (r : Model) : Yes (asgn r) (seeds 4371) :=
  moveClause r 4371 (sparseMask 0x8c0ac5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1380 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed4372 (r : Model) : Yes (asgn r) (seeds 4372) :=
  moveClause r 4372 (sparseMask 0x3a0ac7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1381 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed4373 (r : Model) : Yes (asgn r) (seeds 4373) :=
  moveClause r 4373 (sparseMask 0x900ac7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1381 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed4374 (r : Model) : Yes (asgn r) (seeds 4374) :=
  moveClause r 4374 (sparseMask 0xb30ac9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1382 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed4375 (r : Model) : Yes (asgn r) (seeds 4375) :=
  moveClause r 4375 (sparseMask 0x440ac9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1382 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4376 (r : Model) : Yes (asgn r) (seeds 4376) :=
  moveClause r 4376 (sparseMask 0x940ac9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1382 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed4377 (r : Model) : Yes (asgn r) (seeds 4377) :=
  moveClause r 4377 (sparseMask 0xb70acb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1383 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed4378 (r : Model) : Yes (asgn r) (seeds 4378) :=
  moveClause r 4378 (sparseMask 0x4e0acb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1383 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4379 (r : Model) : Yes (asgn r) (seeds 4379) :=
  moveClause r 4379 (sparseMask 0x980acb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1383 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.2

theorem seed4380 (r : Model) : Yes (asgn r) (seeds 4380) :=
  moveClause r 4380 (sparseMask 0xbb0acd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1384 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed4381 (r : Model) : Yes (asgn r) (seeds 4381) :=
  moveClause r 4381 (sparseMask 0x580acd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1384 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4382 (r : Model) : Yes (asgn r) (seeds 4382) :=
  moveClause r 4382 (sparseMask 0x9c0acd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1384 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.2

theorem seed4383 (r : Model) : Yes (asgn r) (seeds 4383) :=
  moveClause r 4383 (sparseMask 0xbf0acf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1385 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed4384 (r : Model) : Yes (asgn r) (seeds 4384) :=
  moveClause r 4384 (sparseMask 0x620acf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1385 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4385 (r : Model) : Yes (asgn r) (seeds 4385) :=
  moveClause r 4385 (sparseMask 0xa00acf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1385 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.2

theorem seed4387 (r : Model) : Yes (asgn r) (seeds 4387) :=
  moveClause r 4387 (sparseMask 0x3330ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq411 r) rfl
  h0.1 h1

theorem seed4388 (r : Model) : Yes (asgn r) (seeds 4388) :=
  moveClause r 4388 (sparseMask 0x3360ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := pos h (eq412 r) rfl
  h1 h0.2

theorem seed4389 (r : Model) : Yes (asgn r) (seeds 4389) :=
  moveClause r 4389 (sparseMask 0x33403350ad2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1386 r) rfl
  let h1 := pos h (eq411 r) rfl
  let h2 := neg h (eq412 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4391 (r : Model) : Yes (asgn r) (seeds 4391) :=
  moveClause r 4391 (sparseMask 0xa500e3045d) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := neg h (eq560 r) rfl
  let h2 := neg h (eq115 r) rfl
  r.q.triangle 0 3 4 h0 h1 h2

theorem seed4393 (r : Model) : Yes (asgn r) (seeds 4393) :=
  moveClause r 4393 (sparseMask 0xab0ad3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1387 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.1 h1

theorem seed4394 (r : Model) : Yes (asgn r) (seeds 4394) :=
  moveClause r 4394 (sparseMask 0x300ad3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1387 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.1

theorem seed4395 (r : Model) : Yes (asgn r) (seeds 4395) :=
  moveClause r 4395 (sparseMask 0xaf0ad5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1388 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed4396 (r : Model) : Yes (asgn r) (seeds 4396) :=
  moveClause r 4396 (sparseMask 0x3a0ad5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1388 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed4397 (r : Model) : Yes (asgn r) (seeds 4397) :=
  moveClause r 4397 (sparseMask 0x1040ad5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1388 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed4398 (r : Model) : Yes (asgn r) (seeds 4398) :=
  moveClause r 4398 (sparseMask 0xb30ad7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1389 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed4399 (r : Model) : Yes (asgn r) (seeds 4399) :=
  moveClause r 4399 (sparseMask 0x440ad7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1389 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4400 (r : Model) : Yes (asgn r) (seeds 4400) :=
  moveClause r 4400 (sparseMask 0x1080ad7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1389 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed4401 (r : Model) : Yes (asgn r) (seeds 4401) :=
  moveClause r 4401 (sparseMask 0xb70ad9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1390 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed4402 (r : Model) : Yes (asgn r) (seeds 4402) :=
  moveClause r 4402 (sparseMask 0x4e0ad9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1390 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4403 (r : Model) : Yes (asgn r) (seeds 4403) :=
  moveClause r 4403 (sparseMask 0x10c0ad9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1390 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed4404 (r : Model) : Yes (asgn r) (seeds 4404) :=
  moveClause r 4404 (sparseMask 0xbb0adb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1391 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed4405 (r : Model) : Yes (asgn r) (seeds 4405) :=
  moveClause r 4405 (sparseMask 0x580adb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1391 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4406 (r : Model) : Yes (asgn r) (seeds 4406) :=
  moveClause r 4406 (sparseMask 0x1100adb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1391 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed4407 (r : Model) : Yes (asgn r) (seeds 4407) :=
  moveClause r 4407 (sparseMask 0xbf0add) (by decide +kernel) fun h =>
  let h0 := neg h (eq1392 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed4408 (r : Model) : Yes (asgn r) (seeds 4408) :=
  moveClause r 4408 (sparseMask 0x620add) (by decide +kernel) fun h =>
  let h0 := neg h (eq1392 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4409 (r : Model) : Yes (asgn r) (seeds 4409) :=
  moveClause r 4409 (sparseMask 0x1140add) (by decide +kernel) fun h =>
  let h0 := neg h (eq1392 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed4411 (r : Model) : Yes (asgn r) (seeds 4411) :=
  moveClause r 4411 (sparseMask 0x4610adf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1393 r) rfl
  let h1 := neg h (eq562 r) rfl
  h0.1 h1

theorem seed4412 (r : Model) : Yes (asgn r) (seeds 4412) :=
  moveClause r 4412 (sparseMask 0x4600adf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1393 r) rfl
  let h1 := pos h (eq561 r) rfl
  h1 h0.2

theorem seed4413 (r : Model) : Yes (asgn r) (seeds 4413) :=
  moveClause r 4413 (sparseMask 0x45f04620ae0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1393 r) rfl
  let h1 := pos h (eq562 r) rfl
  let h2 := neg h (eq561 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4414 (r : Model) : Yes (asgn r) (seeds 4414) :=
  moveClause r 4414 (sparseMask 0x47e0ae1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1394 r) rfl
  let h1 := pos h (eq576 r) rfl
  h1 h0.1

theorem seed4415 (r : Model) : Yes (asgn r) (seeds 4415) :=
  moveClause r 4415 (sparseMask 0x5800ae1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1394 r) rfl
  let h1 := pos h (eq705 r) rfl
  h1 h0.2

theorem seed4416 (r : Model) : Yes (asgn r) (seeds 4416) :=
  moveClause r 4416 (sparseMask 0x47d057f0ae2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1394 r) rfl
  let h1 := neg h (eq576 r) rfl
  let h2 := neg h (eq705 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4418 (r : Model) : Yes (asgn r) (seeds 4418) :=
  moveClause r 4418 (sparseMask 0xa5011903ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := neg h (eq513 r) rfl
  let h2 := neg h (eq142 r) rfl
  r.q.triangle 0 3 5 h0 h1 h2

theorem seed4420 (r : Model) : Yes (asgn r) (seeds 4420) :=
  moveClause r 4420 (sparseMask 0xaf0ae3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1395 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed4421 (r : Model) : Yes (asgn r) (seeds 4421) :=
  moveClause r 4421 (sparseMask 0x3a0ae3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1395 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed4422 (r : Model) : Yes (asgn r) (seeds 4422) :=
  moveClause r 4422 (sparseMask 0x1320ae3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1395 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed4423 (r : Model) : Yes (asgn r) (seeds 4423) :=
  moveClause r 4423 (sparseMask 0xb30ae5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1396 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed4424 (r : Model) : Yes (asgn r) (seeds 4424) :=
  moveClause r 4424 (sparseMask 0x440ae5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1396 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4425 (r : Model) : Yes (asgn r) (seeds 4425) :=
  moveClause r 4425 (sparseMask 0x1360ae5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1396 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed4426 (r : Model) : Yes (asgn r) (seeds 4426) :=
  moveClause r 4426 (sparseMask 0xb70ae7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1397 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed4427 (r : Model) : Yes (asgn r) (seeds 4427) :=
  moveClause r 4427 (sparseMask 0x4e0ae7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1397 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4428 (r : Model) : Yes (asgn r) (seeds 4428) :=
  moveClause r 4428 (sparseMask 0x13a0ae7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1397 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed4429 (r : Model) : Yes (asgn r) (seeds 4429) :=
  moveClause r 4429 (sparseMask 0xbb0ae9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1398 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed4430 (r : Model) : Yes (asgn r) (seeds 4430) :=
  moveClause r 4430 (sparseMask 0x580ae9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1398 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4431 (r : Model) : Yes (asgn r) (seeds 4431) :=
  moveClause r 4431 (sparseMask 0x13e0ae9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1398 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed4432 (r : Model) : Yes (asgn r) (seeds 4432) :=
  moveClause r 4432 (sparseMask 0xbf0aeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1399 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed4433 (r : Model) : Yes (asgn r) (seeds 4433) :=
  moveClause r 4433 (sparseMask 0x620aeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1399 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4434 (r : Model) : Yes (asgn r) (seeds 4434) :=
  moveClause r 4434 (sparseMask 0x1420aeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1399 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed4436 (r : Model) : Yes (asgn r) (seeds 4436) :=
  moveClause r 4436 (sparseMask 0x47f0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1400 r) rfl
  let h1 := neg h (eq577 r) rfl
  h0.1 h1

theorem seed4437 (r : Model) : Yes (asgn r) (seeds 4437) :=
  moveClause r 4437 (sparseMask 0xac0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1400 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2

theorem seed4438 (r : Model) : Yes (asgn r) (seeds 4438) :=
  moveClause r 4438 (sparseMask 0xab04800aee) (by decide +kernel) fun h =>
  let h0 := pos h (eq1400 r) rfl
  let h1 := pos h (eq577 r) rfl
  let h2 := neg h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4439 (r : Model) : Yes (asgn r) (seeds 4439) :=
  moveClause r 4439 (sparseMask 0x4980aef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1401 r) rfl
  let h1 := pos h (eq589 r) rfl
  h1 h0.1

theorem seed4440 (r : Model) : Yes (asgn r) (seeds 4440) :=
  moveClause r 4440 (sparseMask 0x66e0aef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1401 r) rfl
  let h1 := pos h (eq824 r) rfl
  h1 h0.2

theorem seed4441 (r : Model) : Yes (asgn r) (seeds 4441) :=
  moveClause r 4441 (sparseMask 0x497066d0af0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1401 r) rfl
  let h1 := neg h (eq589 r) rfl
  let h2 := neg h (eq824 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4443 (r : Model) : Yes (asgn r) (seeds 4443) :=
  moveClause r 4443 (sparseMask 0xa501470405) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := neg h (eq516 r) rfl
  let h2 := neg h (eq165 r) rfl
  r.q.triangle 0 3 6 h0 h1 h2

theorem seed4445 (r : Model) : Yes (asgn r) (seeds 4445) :=
  moveClause r 4445 (sparseMask 0xb30af1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1402 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed4446 (r : Model) : Yes (asgn r) (seeds 4446) :=
  moveClause r 4446 (sparseMask 0x440af1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1402 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4447 (r : Model) : Yes (asgn r) (seeds 4447) :=
  moveClause r 4447 (sparseMask 0x15e0af1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1402 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed4448 (r : Model) : Yes (asgn r) (seeds 4448) :=
  moveClause r 4448 (sparseMask 0xb70af3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1403 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed4449 (r : Model) : Yes (asgn r) (seeds 4449) :=
  moveClause r 4449 (sparseMask 0x4e0af3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1403 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4450 (r : Model) : Yes (asgn r) (seeds 4450) :=
  moveClause r 4450 (sparseMask 0x1620af3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1403 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed4451 (r : Model) : Yes (asgn r) (seeds 4451) :=
  moveClause r 4451 (sparseMask 0xbb0af5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1404 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed4452 (r : Model) : Yes (asgn r) (seeds 4452) :=
  moveClause r 4452 (sparseMask 0x580af5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1404 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4453 (r : Model) : Yes (asgn r) (seeds 4453) :=
  moveClause r 4453 (sparseMask 0x1660af5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1404 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed4454 (r : Model) : Yes (asgn r) (seeds 4454) :=
  moveClause r 4454 (sparseMask 0xbf0af7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1405 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed4455 (r : Model) : Yes (asgn r) (seeds 4455) :=
  moveClause r 4455 (sparseMask 0x620af7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1405 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4456 (r : Model) : Yes (asgn r) (seeds 4456) :=
  moveClause r 4456 (sparseMask 0x16a0af7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1405 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed4458 (r : Model) : Yes (asgn r) (seeds 4458) :=
  moveClause r 4458 (sparseMask 0x4990af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1406 r) rfl
  let h1 := neg h (eq590 r) rfl
  h0.1 h1

theorem seed4459 (r : Model) : Yes (asgn r) (seeds 4459) :=
  moveClause r 4459 (sparseMask 0xb00af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1406 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2

theorem seed4460 (r : Model) : Yes (asgn r) (seeds 4460) :=
  moveClause r 4460 (sparseMask 0xaf049a0afa) (by decide +kernel) fun h =>
  let h0 := pos h (eq1406 r) rfl
  let h1 := pos h (eq590 r) rfl
  let h2 := neg h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4461 (r : Model) : Yes (asgn r) (seeds 4461) :=
  moveClause r 4461 (sparseMask 0x4b00afb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1407 r) rfl
  let h1 := pos h (eq601 r) rfl
  h1 h0.1

theorem seed4462 (r : Model) : Yes (asgn r) (seeds 4462) :=
  moveClause r 4462 (sparseMask 0x7460afb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1407 r) rfl
  let h1 := pos h (eq932 r) rfl
  h1 h0.2

theorem seed4463 (r : Model) : Yes (asgn r) (seeds 4463) :=
  moveClause r 4463 (sparseMask 0x4af07450afc) (by decide +kernel) fun h =>
  let h0 := pos h (eq1407 r) rfl
  let h1 := neg h (eq601 r) rfl
  let h2 := neg h (eq932 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4465 (r : Model) : Yes (asgn r) (seeds 4465) :=
  moveClause r 4465 (sparseMask 0xa5016f040b) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := neg h (eq519 r) rfl
  let h2 := neg h (eq185 r) rfl
  r.q.triangle 0 3 7 h0 h1 h2

theorem seed4467 (r : Model) : Yes (asgn r) (seeds 4467) :=
  moveClause r 4467 (sparseMask 0xb70afd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1408 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed4468 (r : Model) : Yes (asgn r) (seeds 4468) :=
  moveClause r 4468 (sparseMask 0x4e0afd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1408 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4469 (r : Model) : Yes (asgn r) (seeds 4469) :=
  moveClause r 4469 (sparseMask 0x1840afd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1408 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed4470 (r : Model) : Yes (asgn r) (seeds 4470) :=
  moveClause r 4470 (sparseMask 0xbb0aff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1409 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed4471 (r : Model) : Yes (asgn r) (seeds 4471) :=
  moveClause r 4471 (sparseMask 0x580aff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1409 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4472 (r : Model) : Yes (asgn r) (seeds 4472) :=
  moveClause r 4472 (sparseMask 0x1880aff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1409 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed4473 (r : Model) : Yes (asgn r) (seeds 4473) :=
  moveClause r 4473 (sparseMask 0xbf0b01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1410 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed4474 (r : Model) : Yes (asgn r) (seeds 4474) :=
  moveClause r 4474 (sparseMask 0x620b01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1410 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4475 (r : Model) : Yes (asgn r) (seeds 4475) :=
  moveClause r 4475 (sparseMask 0x18c0b01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1410 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed4477 (r : Model) : Yes (asgn r) (seeds 4477) :=
  moveClause r 4477 (sparseMask 0x4b10b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq1411 r) rfl
  let h1 := neg h (eq602 r) rfl
  h0.1 h1

theorem seed4478 (r : Model) : Yes (asgn r) (seeds 4478) :=
  moveClause r 4478 (sparseMask 0xb40b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq1411 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2

theorem seed4479 (r : Model) : Yes (asgn r) (seeds 4479) :=
  moveClause r 4479 (sparseMask 0xb304b20b04) (by decide +kernel) fun h =>
  let h0 := pos h (eq1411 r) rfl
  let h1 := pos h (eq602 r) rfl
  let h2 := neg h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4480 (r : Model) : Yes (asgn r) (seeds 4480) :=
  moveClause r 4480 (sparseMask 0x4c60b05) (by decide +kernel) fun h =>
  let h0 := neg h (eq1412 r) rfl
  let h1 := pos h (eq612 r) rfl
  h1 h0.1

theorem seed4481 (r : Model) : Yes (asgn r) (seeds 4481) :=
  moveClause r 4481 (sparseMask 0x8080b05) (by decide +kernel) fun h =>
  let h0 := neg h (eq1412 r) rfl
  let h1 := pos h (eq1029 r) rfl
  h1 h0.2

theorem seed4482 (r : Model) : Yes (asgn r) (seeds 4482) :=
  moveClause r 4482 (sparseMask 0x4c508070b06) (by decide +kernel) fun h =>
  let h0 := pos h (eq1412 r) rfl
  let h1 := neg h (eq612 r) rfl
  let h2 := neg h (eq1029 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4484 (r : Model) : Yes (asgn r) (seeds 4484) :=
  moveClause r 4484 (sparseMask 0xa501910411) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := neg h (eq522 r) rfl
  let h2 := neg h (eq202 r) rfl
  r.q.triangle 0 3 8 h0 h1 h2

theorem seed4486 (r : Model) : Yes (asgn r) (seeds 4486) :=
  moveClause r 4486 (sparseMask 0xbb0b07) (by decide +kernel) fun h =>
  let h0 := neg h (eq1413 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed4487 (r : Model) : Yes (asgn r) (seeds 4487) :=
  moveClause r 4487 (sparseMask 0x580b07) (by decide +kernel) fun h =>
  let h0 := neg h (eq1413 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4488 (r : Model) : Yes (asgn r) (seeds 4488) :=
  moveClause r 4488 (sparseMask 0x1a40b07) (by decide +kernel) fun h =>
  let h0 := neg h (eq1413 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed4489 (r : Model) : Yes (asgn r) (seeds 4489) :=
  moveClause r 4489 (sparseMask 0xbf0b09) (by decide +kernel) fun h =>
  let h0 := neg h (eq1414 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed4490 (r : Model) : Yes (asgn r) (seeds 4490) :=
  moveClause r 4490 (sparseMask 0x620b09) (by decide +kernel) fun h =>
  let h0 := neg h (eq1414 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4491 (r : Model) : Yes (asgn r) (seeds 4491) :=
  moveClause r 4491 (sparseMask 0x1a80b09) (by decide +kernel) fun h =>
  let h0 := neg h (eq1414 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed4493 (r : Model) : Yes (asgn r) (seeds 4493) :=
  moveClause r 4493 (sparseMask 0x4c70b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1415 r) rfl
  let h1 := neg h (eq613 r) rfl
  h0.1 h1

theorem seed4494 (r : Model) : Yes (asgn r) (seeds 4494) :=
  moveClause r 4494 (sparseMask 0xb80b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1415 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2

theorem seed4495 (r : Model) : Yes (asgn r) (seeds 4495) :=
  moveClause r 4495 (sparseMask 0xb704c80b0c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1415 r) rfl
  let h1 := pos h (eq613 r) rfl
  let h2 := neg h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4496 (r : Model) : Yes (asgn r) (seeds 4496) :=
  moveClause r 4496 (sparseMask 0x4da0b0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1416 r) rfl
  let h1 := pos h (eq622 r) rfl
  h1 h0.1

theorem seed4497 (r : Model) : Yes (asgn r) (seeds 4497) :=
  moveClause r 4497 (sparseMask 0x8b40b0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1416 r) rfl
  let h1 := pos h (eq1115 r) rfl
  h1 h0.2

theorem seed4498 (r : Model) : Yes (asgn r) (seeds 4498) :=
  moveClause r 4498 (sparseMask 0x4d908b30b0e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1416 r) rfl
  let h1 := neg h (eq622 r) rfl
  let h2 := neg h (eq1115 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
