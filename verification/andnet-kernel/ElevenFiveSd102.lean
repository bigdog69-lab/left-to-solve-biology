import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed18360 (r : Model) : Yes (asgn r) (seeds 18360) :=
  moveClause r 18360 (sparseMask 0xfa2721) (by decide +kernel) fun h =>
  let h0 := neg h (eq5252 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2

theorem seed18361 (r : Model) : Yes (asgn r) (seeds 18361) :=
  moveClause r 18361 (sparseMask 0xf905282722) (by decide +kernel) fun h =>
  let h0 := pos h (eq5252 r) rfl
  let h1 := pos h (eq661 r) rfl
  let h2 := neg h (eq126 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18362 (r : Model) : Yes (asgn r) (seeds 18362) :=
  moveClause r 18362 (sparseMask 0x6212723) (by decide +kernel) fun h =>
  let h0 := neg h (eq5253 r) rfl
  let h1 := neg h (eq786 r) rfl
  h0.1 h1

theorem seed18363 (r : Model) : Yes (asgn r) (seeds 18363) :=
  moveClause r 18363 (sparseMask 0x12c2723) (by decide +kernel) fun h =>
  let h0 := neg h (eq5253 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2

theorem seed18364 (r : Model) : Yes (asgn r) (seeds 18364) :=
  moveClause r 18364 (sparseMask 0x6ff2725) (by decide +kernel) fun h =>
  let h0 := neg h (eq5254 r) rfl
  let h1 := neg h (eq897 r) rfl
  h0.1 h1

theorem seed18365 (r : Model) : Yes (asgn r) (seeds 18365) :=
  moveClause r 18365 (sparseMask 0x1582725) (by decide +kernel) fun h =>
  let h0 := neg h (eq5254 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2

theorem seed18366 (r : Model) : Yes (asgn r) (seeds 18366) :=
  moveClause r 18366 (sparseMask 0x7c72727) (by decide +kernel) fun h =>
  let h0 := neg h (eq5255 r) rfl
  let h1 := neg h (eq997 r) rfl
  h0.1 h1

theorem seed18367 (r : Model) : Yes (asgn r) (seeds 18367) :=
  moveClause r 18367 (sparseMask 0x17e2727) (by decide +kernel) fun h =>
  let h0 := neg h (eq5255 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed18368 (r : Model) : Yes (asgn r) (seeds 18368) :=
  moveClause r 18368 (sparseMask 0x17d07c82728) (by decide +kernel) fun h =>
  let h0 := pos h (eq5255 r) rfl
  let h1 := pos h (eq997 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18369 (r : Model) : Yes (asgn r) (seeds 18369) :=
  moveClause r 18369 (sparseMask 0x8792729) (by decide +kernel) fun h =>
  let h0 := neg h (eq5256 r) rfl
  let h1 := neg h (eq1086 r) rfl
  h0.1 h1

theorem seed18370 (r : Model) : Yes (asgn r) (seeds 18370) :=
  moveClause r 18370 (sparseMask 0x19e2729) (by decide +kernel) fun h =>
  let h0 := neg h (eq5256 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed18371 (r : Model) : Yes (asgn r) (seeds 18371) :=
  moveClause r 18371 (sparseMask 0x90f272b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5257 r) rfl
  let h1 := neg h (eq1161 r) rfl
  h0.1 h1

theorem seed18372 (r : Model) : Yes (asgn r) (seeds 18372) :=
  moveClause r 18372 (sparseMask 0x1b8272b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5257 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed18374 (r : Model) : Yes (asgn r) (seeds 18374) :=
  moveClause r 18374 (sparseMask 0x3272d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5294 r) rfl
  let h1 := neg h (eq3 r) rfl
  h0.2 h1

theorem seed18375 (r : Model) : Yes (asgn r) (seeds 18375) :=
  moveClause r 18375 (sparseMask 0xac3272f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5295 r) rfl
  let h1 := neg h (eq1379 r) rfl
  h0.2.1 h1

theorem seed18376 (r : Model) : Yes (asgn r) (seeds 18376) :=
  moveClause r 18376 (sparseMask 0x9e1272f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5295 r) rfl
  let h1 := neg h (eq1266 r) rfl
  h0.2.2 h1

theorem seed18377 (r : Model) : Yes (asgn r) (seeds 18377) :=
  moveClause r 18377 (sparseMask 0x9e20ac4272e2730) (by decide +kernel) fun h =>
  let h0 := pos h (eq5295 r) rfl
  let h1 := pos h (eq5294 r) rfl
  let h2 := pos h (eq1379 r) rfl
  let h3 := pos h (eq1266 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18378 (r : Model) : Yes (asgn r) (seeds 18378) :=
  moveClause r 18378 (sparseMask 0x6d2731) (by decide +kernel) fun h =>
  let h0 := neg h (eq5296 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.2 h1

theorem seed18379 (r : Model) : Yes (asgn r) (seeds 18379) :=
  moveClause r 18379 (sparseMask 0xad12733) (by decide +kernel) fun h =>
  let h0 := neg h (eq5297 r) rfl
  let h1 := neg h (eq1386 r) rfl
  h0.2.1 h1

theorem seed18380 (r : Model) : Yes (asgn r) (seeds 18380) :=
  moveClause r 18380 (sparseMask 0xa5d2733) (by decide +kernel) fun h =>
  let h0 := neg h (eq5297 r) rfl
  let h1 := neg h (eq1328 r) rfl
  h0.2.2 h1

theorem seed18381 (r : Model) : Yes (asgn r) (seeds 18381) :=
  moveClause r 18381 (sparseMask 0xa5e0ad227322734) (by decide +kernel) fun h =>
  let h0 := pos h (eq5297 r) rfl
  let h1 := pos h (eq5296 r) rfl
  let h2 := pos h (eq1386 r) rfl
  let h3 := pos h (eq1328 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18382 (r : Model) : Yes (asgn r) (seeds 18382) :=
  moveClause r 18382 (sparseMask 0x45f2735) (by decide +kernel) fun h =>
  let h0 := neg h (eq5298 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed18383 (r : Model) : Yes (asgn r) (seeds 18383) :=
  moveClause r 18383 (sparseMask 0xe12735) (by decide +kernel) fun h =>
  let h0 := neg h (eq5298 r) rfl
  let h1 := neg h (eq114 r) rfl
  h0.2 h1

theorem seed18384 (r : Model) : Yes (asgn r) (seeds 18384) :=
  moveClause r 18384 (sparseMask 0xe204602736) (by decide +kernel) fun h =>
  let h0 := pos h (eq5298 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq114 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18385 (r : Model) : Yes (asgn r) (seeds 18385) :=
  moveClause r 18385 (sparseMask 0x27352737) (by decide +kernel) fun h =>
  let h0 := neg h (eq5299 r) rfl
  let h1 := neg h (eq5298 r) rfl
  h0.1 h1

theorem seed18386 (r : Model) : Yes (asgn r) (seeds 18386) :=
  moveClause r 18386 (sparseMask 0xb232737) (by decide +kernel) fun h =>
  let h0 := neg h (eq5299 r) rfl
  let h1 := neg h (eq1427 r) rfl
  h0.2.1 h1

theorem seed18387 (r : Model) : Yes (asgn r) (seeds 18387) :=
  moveClause r 18387 (sparseMask 0xadf2737) (by decide +kernel) fun h =>
  let h0 := neg h (eq5299 r) rfl
  let h1 := neg h (eq1393 r) rfl
  h0.2.2 h1

theorem seed18388 (r : Model) : Yes (asgn r) (seeds 18388) :=
  moveClause r 18388 (sparseMask 0xae00b2427362738) (by decide +kernel) fun h =>
  let h0 := pos h (eq5299 r) rfl
  let h1 := pos h (eq5298 r) rfl
  let h2 := pos h (eq1427 r) rfl
  let h3 := pos h (eq1393 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18389 (r : Model) : Yes (asgn r) (seeds 18389) :=
  moveClause r 18389 (sparseMask 0xab2739) (by decide +kernel) fun h =>
  let h0 := neg h (eq5300 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.1 h1

theorem seed18390 (r : Model) : Yes (asgn r) (seeds 18390) :=
  moveClause r 18390 (sparseMask 0x2f2739) (by decide +kernel) fun h =>
  let h0 := neg h (eq5300 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.2 h1

theorem seed18391 (r : Model) : Yes (asgn r) (seeds 18391) :=
  moveClause r 18391 (sparseMask 0x3000ac273a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5300 r) rfl
  let h1 := pos h (eq87 r) rfl
  let h2 := pos h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18392 (r : Model) : Yes (asgn r) (seeds 18392) :=
  moveClause r 18392 (sparseMask 0x2739273b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5301 r) rfl
  let h1 := neg h (eq5300 r) rfl
  h0.1 h1

theorem seed18393 (r : Model) : Yes (asgn r) (seeds 18393) :=
  moveClause r 18393 (sparseMask 0xb81273b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5301 r) rfl
  let h1 := neg h (eq1474 r) rfl
  h0.2.1 h1

theorem seed18394 (r : Model) : Yes (asgn r) (seeds 18394) :=
  moveClause r 18394 (sparseMask 0xaed273b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5301 r) rfl
  let h1 := neg h (eq1400 r) rfl
  h0.2.2 h1

theorem seed18395 (r : Model) : Yes (asgn r) (seeds 18395) :=
  moveClause r 18395 (sparseMask 0xaee0b82273a273c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5301 r) rfl
  let h1 := pos h (eq5300 r) rfl
  let h2 := pos h (eq1474 r) rfl
  let h3 := pos h (eq1400 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18396 (r : Model) : Yes (asgn r) (seeds 18396) :=
  moveClause r 18396 (sparseMask 0xaf273d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5302 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed18397 (r : Model) : Yes (asgn r) (seeds 18397) :=
  moveClause r 18397 (sparseMask 0x39273d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5302 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.2 h1

theorem seed18398 (r : Model) : Yes (asgn r) (seeds 18398) :=
  moveClause r 18398 (sparseMask 0x3a00b0273e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5302 r) rfl
  let h1 := pos h (eq89 r) rfl
  let h2 := pos h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18399 (r : Model) : Yes (asgn r) (seeds 18399) :=
  moveClause r 18399 (sparseMask 0x273d273f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5303 r) rfl
  let h1 := neg h (eq5302 r) rfl
  h0.1 h1

theorem seed18400 (r : Model) : Yes (asgn r) (seeds 18400) :=
  moveClause r 18400 (sparseMask 0xbc7273f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5303 r) rfl
  let h1 := neg h (eq1509 r) rfl
  h0.2.1 h1

theorem seed18401 (r : Model) : Yes (asgn r) (seeds 18401) :=
  moveClause r 18401 (sparseMask 0xaf9273f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5303 r) rfl
  let h1 := neg h (eq1406 r) rfl
  h0.2.2 h1

theorem seed18402 (r : Model) : Yes (asgn r) (seeds 18402) :=
  moveClause r 18402 (sparseMask 0xafa0bc8273e2740) (by decide +kernel) fun h =>
  let h0 := pos h (eq5303 r) rfl
  let h1 := pos h (eq5302 r) rfl
  let h2 := pos h (eq1509 r) rfl
  let h3 := pos h (eq1406 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18403 (r : Model) : Yes (asgn r) (seeds 18403) :=
  moveClause r 18403 (sparseMask 0xb32741) (by decide +kernel) fun h =>
  let h0 := neg h (eq5304 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed18404 (r : Model) : Yes (asgn r) (seeds 18404) :=
  moveClause r 18404 (sparseMask 0x432741) (by decide +kernel) fun h =>
  let h0 := neg h (eq5304 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.2 h1

theorem seed18405 (r : Model) : Yes (asgn r) (seeds 18405) :=
  moveClause r 18405 (sparseMask 0x4400b42742) (by decide +kernel) fun h =>
  let h0 := pos h (eq5304 r) rfl
  let h1 := pos h (eq91 r) rfl
  let h2 := pos h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18406 (r : Model) : Yes (asgn r) (seeds 18406) :=
  moveClause r 18406 (sparseMask 0x27412743) (by decide +kernel) fun h =>
  let h0 := neg h (eq5305 r) rfl
  let h1 := neg h (eq5304 r) rfl
  h0.1 h1

theorem seed18407 (r : Model) : Yes (asgn r) (seeds 18407) :=
  moveClause r 18407 (sparseMask 0xc0b2743) (by decide +kernel) fun h =>
  let h0 := neg h (eq5305 r) rfl
  let h1 := neg h (eq1543 r) rfl
  h0.2.1 h1

theorem seed18408 (r : Model) : Yes (asgn r) (seeds 18408) :=
  moveClause r 18408 (sparseMask 0xb032743) (by decide +kernel) fun h =>
  let h0 := neg h (eq5305 r) rfl
  let h1 := neg h (eq1411 r) rfl
  h0.2.2 h1

theorem seed18409 (r : Model) : Yes (asgn r) (seeds 18409) :=
  moveClause r 18409 (sparseMask 0xb040c0c27422744) (by decide +kernel) fun h =>
  let h0 := pos h (eq5305 r) rfl
  let h1 := pos h (eq5304 r) rfl
  let h2 := pos h (eq1543 r) rfl
  let h3 := pos h (eq1411 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18410 (r : Model) : Yes (asgn r) (seeds 18410) :=
  moveClause r 18410 (sparseMask 0xb72745) (by decide +kernel) fun h =>
  let h0 := neg h (eq5306 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed18411 (r : Model) : Yes (asgn r) (seeds 18411) :=
  moveClause r 18411 (sparseMask 0x4d2745) (by decide +kernel) fun h =>
  let h0 := neg h (eq5306 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.2 h1

theorem seed18412 (r : Model) : Yes (asgn r) (seeds 18412) :=
  moveClause r 18412 (sparseMask 0x4e00b82746) (by decide +kernel) fun h =>
  let h0 := pos h (eq5306 r) rfl
  let h1 := pos h (eq93 r) rfl
  let h2 := pos h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18413 (r : Model) : Yes (asgn r) (seeds 18413) :=
  moveClause r 18413 (sparseMask 0x27452747) (by decide +kernel) fun h =>
  let h0 := neg h (eq5307 r) rfl
  let h1 := neg h (eq5306 r) rfl
  h0.1 h1

theorem seed18414 (r : Model) : Yes (asgn r) (seeds 18414) :=
  moveClause r 18414 (sparseMask 0xc4d2747) (by decide +kernel) fun h =>
  let h0 := neg h (eq5307 r) rfl
  let h1 := neg h (eq1576 r) rfl
  h0.2.1 h1

theorem seed18415 (r : Model) : Yes (asgn r) (seeds 18415) :=
  moveClause r 18415 (sparseMask 0xb0b2747) (by decide +kernel) fun h =>
  let h0 := neg h (eq5307 r) rfl
  let h1 := neg h (eq1415 r) rfl
  h0.2.2 h1

theorem seed18416 (r : Model) : Yes (asgn r) (seeds 18416) :=
  moveClause r 18416 (sparseMask 0xb0c0c4e27462748) (by decide +kernel) fun h =>
  let h0 := pos h (eq5307 r) rfl
  let h1 := pos h (eq5306 r) rfl
  let h2 := pos h (eq1576 r) rfl
  let h3 := pos h (eq1415 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18417 (r : Model) : Yes (asgn r) (seeds 18417) :=
  moveClause r 18417 (sparseMask 0xbb2749) (by decide +kernel) fun h =>
  let h0 := neg h (eq5308 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed18418 (r : Model) : Yes (asgn r) (seeds 18418) :=
  moveClause r 18418 (sparseMask 0x572749) (by decide +kernel) fun h =>
  let h0 := neg h (eq5308 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.2 h1

theorem seed18419 (r : Model) : Yes (asgn r) (seeds 18419) :=
  moveClause r 18419 (sparseMask 0x5800bc274a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5308 r) rfl
  let h1 := pos h (eq95 r) rfl
  let h2 := pos h (eq45 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18420 (r : Model) : Yes (asgn r) (seeds 18420) :=
  moveClause r 18420 (sparseMask 0x2749274b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5309 r) rfl
  let h1 := neg h (eq5308 r) rfl
  h0.1 h1

theorem seed18421 (r : Model) : Yes (asgn r) (seeds 18421) :=
  moveClause r 18421 (sparseMask 0xc8d274b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5309 r) rfl
  let h1 := neg h (eq1608 r) rfl
  h0.2.1 h1

theorem seed18422 (r : Model) : Yes (asgn r) (seeds 18422) :=
  moveClause r 18422 (sparseMask 0xb11274b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5309 r) rfl
  let h1 := neg h (eq1418 r) rfl
  h0.2.2 h1

theorem seed18423 (r : Model) : Yes (asgn r) (seeds 18423) :=
  moveClause r 18423 (sparseMask 0xb120c8e274a274c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5309 r) rfl
  let h1 := pos h (eq5308 r) rfl
  let h2 := pos h (eq1608 r) rfl
  let h3 := pos h (eq1418 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18424 (r : Model) : Yes (asgn r) (seeds 18424) :=
  moveClause r 18424 (sparseMask 0xbf274d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5310 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed18425 (r : Model) : Yes (asgn r) (seeds 18425) :=
  moveClause r 18425 (sparseMask 0x61274d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5310 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.2 h1

theorem seed18426 (r : Model) : Yes (asgn r) (seeds 18426) :=
  moveClause r 18426 (sparseMask 0x6200c0274e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5310 r) rfl
  let h1 := pos h (eq97 r) rfl
  let h2 := pos h (eq50 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18427 (r : Model) : Yes (asgn r) (seeds 18427) :=
  moveClause r 18427 (sparseMask 0x274d274f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5311 r) rfl
  let h1 := neg h (eq5310 r) rfl
  h0.1 h1

theorem seed18428 (r : Model) : Yes (asgn r) (seeds 18428) :=
  moveClause r 18428 (sparseMask 0xccb274f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5311 r) rfl
  let h1 := neg h (eq1639 r) rfl
  h0.2.1 h1

theorem seed18429 (r : Model) : Yes (asgn r) (seeds 18429) :=
  moveClause r 18429 (sparseMask 0xb15274f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5311 r) rfl
  let h1 := neg h (eq1420 r) rfl
  h0.2.2 h1

theorem seed18430 (r : Model) : Yes (asgn r) (seeds 18430) :=
  moveClause r 18430 (sparseMask 0xb160ccc274e2750) (by decide +kernel) fun h =>
  let h0 := pos h (eq5311 r) rfl
  let h1 := pos h (eq5310 r) rfl
  let h2 := pos h (eq1639 r) rfl
  let h3 := pos h (eq1420 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18432 (r : Model) : Yes (asgn r) (seeds 18432) :=
  moveClause r 18432 (sparseMask 0x32751) (by decide +kernel) fun h =>
  let h0 := neg h (eq5312 r) rfl
  let h1 := neg h (eq3 r) rfl
  h0.2 h1

theorem seed18433 (r : Model) : Yes (asgn r) (seeds 18433) :=
  moveClause r 18433 (sparseMask 0xb252753) (by decide +kernel) fun h =>
  let h0 := neg h (eq5313 r) rfl
  let h1 := neg h (eq1428 r) rfl
  h0.2.1 h1

theorem seed18434 (r : Model) : Yes (asgn r) (seeds 18434) :=
  moveClause r 18434 (sparseMask 0x9e12753) (by decide +kernel) fun h =>
  let h0 := neg h (eq5313 r) rfl
  let h1 := neg h (eq1266 r) rfl
  h0.2.2 h1

theorem seed18435 (r : Model) : Yes (asgn r) (seeds 18435) :=
  moveClause r 18435 (sparseMask 0x9e20b2627522754) (by decide +kernel) fun h =>
  let h0 := pos h (eq5313 r) rfl
  let h1 := pos h (eq5312 r) rfl
  let h2 := pos h (eq1428 r) rfl
  let h3 := pos h (eq1266 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18436 (r : Model) : Yes (asgn r) (seeds 18436) :=
  moveClause r 18436 (sparseMask 0x6d2755) (by decide +kernel) fun h =>
  let h0 := neg h (eq5314 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.2 h1

theorem seed18437 (r : Model) : Yes (asgn r) (seeds 18437) :=
  moveClause r 18437 (sparseMask 0xb332757) (by decide +kernel) fun h =>
  let h0 := neg h (eq5315 r) rfl
  let h1 := neg h (eq1435 r) rfl
  h0.2.1 h1

theorem seed18438 (r : Model) : Yes (asgn r) (seeds 18438) :=
  moveClause r 18438 (sparseMask 0xa5d2757) (by decide +kernel) fun h =>
  let h0 := neg h (eq5315 r) rfl
  let h1 := neg h (eq1328 r) rfl
  h0.2.2 h1

theorem seed18439 (r : Model) : Yes (asgn r) (seeds 18439) :=
  moveClause r 18439 (sparseMask 0xa5e0b3427562758) (by decide +kernel) fun h =>
  let h0 := pos h (eq5315 r) rfl
  let h1 := pos h (eq5314 r) rfl
  let h2 := pos h (eq1435 r) rfl
  let h3 := pos h (eq1328 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18440 (r : Model) : Yes (asgn r) (seeds 18440) :=
  moveClause r 18440 (sparseMask 0x45f2759) (by decide +kernel) fun h =>
  let h0 := neg h (eq5316 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed18441 (r : Model) : Yes (asgn r) (seeds 18441) :=
  moveClause r 18441 (sparseMask 0xa72759) (by decide +kernel) fun h =>
  let h0 := neg h (eq5316 r) rfl
  let h1 := neg h (eq85 r) rfl
  h0.2 h1

theorem seed18442 (r : Model) : Yes (asgn r) (seeds 18442) :=
  moveClause r 18442 (sparseMask 0xa80460275a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5316 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq85 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18443 (r : Model) : Yes (asgn r) (seeds 18443) :=
  moveClause r 18443 (sparseMask 0x2759275b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5317 r) rfl
  let h1 := neg h (eq5316 r) rfl
  h0.1 h1

theorem seed18444 (r : Model) : Yes (asgn r) (seeds 18444) :=
  moveClause r 18444 (sparseMask 0xb41275b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5317 r) rfl
  let h1 := neg h (eq1442 r) rfl
  h0.2.1 h1

theorem seed18445 (r : Model) : Yes (asgn r) (seeds 18445) :=
  moveClause r 18445 (sparseMask 0xac1275b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5317 r) rfl
  let h1 := neg h (eq1378 r) rfl
  h0.2.2 h1

theorem seed18446 (r : Model) : Yes (asgn r) (seeds 18446) :=
  moveClause r 18446 (sparseMask 0xac20b42275a275c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5317 r) rfl
  let h1 := pos h (eq5316 r) rfl
  let h2 := pos h (eq1442 r) rfl
  let h3 := pos h (eq1378 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18447 (r : Model) : Yes (asgn r) (seeds 18447) :=
  moveClause r 18447 (sparseMask 0xe5275d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5318 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.1 h1

theorem seed18448 (r : Model) : Yes (asgn r) (seeds 18448) :=
  moveClause r 18448 (sparseMask 0x2f275d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5318 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.2 h1

theorem seed18449 (r : Model) : Yes (asgn r) (seeds 18449) :=
  moveClause r 18449 (sparseMask 0x3000e6275e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5318 r) rfl
  let h1 := pos h (eq116 r) rfl
  let h2 := pos h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18450 (r : Model) : Yes (asgn r) (seeds 18450) :=
  moveClause r 18450 (sparseMask 0x275d275f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5319 r) rfl
  let h1 := neg h (eq5318 r) rfl
  h0.1 h1

theorem seed18451 (r : Model) : Yes (asgn r) (seeds 18451) :=
  moveClause r 18451 (sparseMask 0xb81275f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5319 r) rfl
  let h1 := neg h (eq1474 r) rfl
  h0.2.1 h1

theorem seed18452 (r : Model) : Yes (asgn r) (seeds 18452) :=
  moveClause r 18452 (sparseMask 0xb4d275f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5319 r) rfl
  let h1 := neg h (eq1448 r) rfl
  h0.2.2 h1

theorem seed18453 (r : Model) : Yes (asgn r) (seeds 18453) :=
  moveClause r 18453 (sparseMask 0xb4e0b82275e2760) (by decide +kernel) fun h =>
  let h0 := pos h (eq5319 r) rfl
  let h1 := pos h (eq5318 r) rfl
  let h2 := pos h (eq1474 r) rfl
  let h3 := pos h (eq1448 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18454 (r : Model) : Yes (asgn r) (seeds 18454) :=
  moveClause r 18454 (sparseMask 0xe92761) (by decide +kernel) fun h =>
  let h0 := neg h (eq5320 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed18455 (r : Model) : Yes (asgn r) (seeds 18455) :=
  moveClause r 18455 (sparseMask 0x392761) (by decide +kernel) fun h =>
  let h0 := neg h (eq5320 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.2 h1

theorem seed18456 (r : Model) : Yes (asgn r) (seeds 18456) :=
  moveClause r 18456 (sparseMask 0x3a00ea2762) (by decide +kernel) fun h =>
  let h0 := pos h (eq5320 r) rfl
  let h1 := pos h (eq118 r) rfl
  let h2 := pos h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18457 (r : Model) : Yes (asgn r) (seeds 18457) :=
  moveClause r 18457 (sparseMask 0x27612763) (by decide +kernel) fun h =>
  let h0 := neg h (eq5321 r) rfl
  let h1 := neg h (eq5320 r) rfl
  h0.1 h1

theorem seed18458 (r : Model) : Yes (asgn r) (seeds 18458) :=
  moveClause r 18458 (sparseMask 0xbc72763) (by decide +kernel) fun h =>
  let h0 := neg h (eq5321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  h0.2.1 h1

theorem seed18459 (r : Model) : Yes (asgn r) (seeds 18459) :=
  moveClause r 18459 (sparseMask 0xb592763) (by decide +kernel) fun h =>
  let h0 := neg h (eq5321 r) rfl
  let h1 := neg h (eq1454 r) rfl
  h0.2.2 h1

theorem seed18460 (r : Model) : Yes (asgn r) (seeds 18460) :=
  moveClause r 18460 (sparseMask 0xb5a0bc827622764) (by decide +kernel) fun h =>
  let h0 := pos h (eq5321 r) rfl
  let h1 := pos h (eq5320 r) rfl
  let h2 := pos h (eq1509 r) rfl
  let h3 := pos h (eq1454 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18461 (r : Model) : Yes (asgn r) (seeds 18461) :=
  moveClause r 18461 (sparseMask 0xed2765) (by decide +kernel) fun h =>
  let h0 := neg h (eq5322 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed18462 (r : Model) : Yes (asgn r) (seeds 18462) :=
  moveClause r 18462 (sparseMask 0x432765) (by decide +kernel) fun h =>
  let h0 := neg h (eq5322 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.2 h1

theorem seed18463 (r : Model) : Yes (asgn r) (seeds 18463) :=
  moveClause r 18463 (sparseMask 0x4400ee2766) (by decide +kernel) fun h =>
  let h0 := pos h (eq5322 r) rfl
  let h1 := pos h (eq120 r) rfl
  let h2 := pos h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18464 (r : Model) : Yes (asgn r) (seeds 18464) :=
  moveClause r 18464 (sparseMask 0x27652767) (by decide +kernel) fun h =>
  let h0 := neg h (eq5323 r) rfl
  let h1 := neg h (eq5322 r) rfl
  h0.1 h1

theorem seed18465 (r : Model) : Yes (asgn r) (seeds 18465) :=
  moveClause r 18465 (sparseMask 0xc0b2767) (by decide +kernel) fun h =>
  let h0 := neg h (eq5323 r) rfl
  let h1 := neg h (eq1543 r) rfl
  h0.2.1 h1

theorem seed18466 (r : Model) : Yes (asgn r) (seeds 18466) :=
  moveClause r 18466 (sparseMask 0xb632767) (by decide +kernel) fun h =>
  let h0 := neg h (eq5323 r) rfl
  let h1 := neg h (eq1459 r) rfl
  h0.2.2 h1

theorem seed18467 (r : Model) : Yes (asgn r) (seeds 18467) :=
  moveClause r 18467 (sparseMask 0xb640c0c27662768) (by decide +kernel) fun h =>
  let h0 := pos h (eq5323 r) rfl
  let h1 := pos h (eq5322 r) rfl
  let h2 := pos h (eq1543 r) rfl
  let h3 := pos h (eq1459 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18468 (r : Model) : Yes (asgn r) (seeds 18468) :=
  moveClause r 18468 (sparseMask 0xf12769) (by decide +kernel) fun h =>
  let h0 := neg h (eq5324 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed18469 (r : Model) : Yes (asgn r) (seeds 18469) :=
  moveClause r 18469 (sparseMask 0x4d2769) (by decide +kernel) fun h =>
  let h0 := neg h (eq5324 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.2 h1

theorem seed18470 (r : Model) : Yes (asgn r) (seeds 18470) :=
  moveClause r 18470 (sparseMask 0x4e00f2276a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5324 r) rfl
  let h1 := pos h (eq122 r) rfl
  let h2 := pos h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18471 (r : Model) : Yes (asgn r) (seeds 18471) :=
  moveClause r 18471 (sparseMask 0x2769276b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5325 r) rfl
  let h1 := neg h (eq5324 r) rfl
  h0.1 h1

theorem seed18472 (r : Model) : Yes (asgn r) (seeds 18472) :=
  moveClause r 18472 (sparseMask 0xc4d276b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5325 r) rfl
  let h1 := neg h (eq1576 r) rfl
  h0.2.1 h1

theorem seed18473 (r : Model) : Yes (asgn r) (seeds 18473) :=
  moveClause r 18473 (sparseMask 0xb6b276b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5325 r) rfl
  let h1 := neg h (eq1463 r) rfl
  h0.2.2 h1

theorem seed18474 (r : Model) : Yes (asgn r) (seeds 18474) :=
  moveClause r 18474 (sparseMask 0xb6c0c4e276a276c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5325 r) rfl
  let h1 := pos h (eq5324 r) rfl
  let h2 := pos h (eq1576 r) rfl
  let h3 := pos h (eq1463 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18475 (r : Model) : Yes (asgn r) (seeds 18475) :=
  moveClause r 18475 (sparseMask 0xf5276d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5326 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed18476 (r : Model) : Yes (asgn r) (seeds 18476) :=
  moveClause r 18476 (sparseMask 0x57276d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5326 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.2 h1

theorem seed18477 (r : Model) : Yes (asgn r) (seeds 18477) :=
  moveClause r 18477 (sparseMask 0x5800f6276e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5326 r) rfl
  let h1 := pos h (eq124 r) rfl
  let h2 := pos h (eq45 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18478 (r : Model) : Yes (asgn r) (seeds 18478) :=
  moveClause r 18478 (sparseMask 0x276d276f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5327 r) rfl
  let h1 := neg h (eq5326 r) rfl
  h0.1 h1

theorem seed18479 (r : Model) : Yes (asgn r) (seeds 18479) :=
  moveClause r 18479 (sparseMask 0xc8d276f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5327 r) rfl
  let h1 := neg h (eq1608 r) rfl
  h0.2.1 h1

theorem seed18480 (r : Model) : Yes (asgn r) (seeds 18480) :=
  moveClause r 18480 (sparseMask 0xb71276f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5327 r) rfl
  let h1 := neg h (eq1466 r) rfl
  h0.2.2 h1

theorem seed18481 (r : Model) : Yes (asgn r) (seeds 18481) :=
  moveClause r 18481 (sparseMask 0xb720c8e276e2770) (by decide +kernel) fun h =>
  let h0 := pos h (eq5327 r) rfl
  let h1 := pos h (eq5326 r) rfl
  let h2 := pos h (eq1608 r) rfl
  let h3 := pos h (eq1466 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18482 (r : Model) : Yes (asgn r) (seeds 18482) :=
  moveClause r 18482 (sparseMask 0xf92771) (by decide +kernel) fun h =>
  let h0 := neg h (eq5328 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed18483 (r : Model) : Yes (asgn r) (seeds 18483) :=
  moveClause r 18483 (sparseMask 0x612771) (by decide +kernel) fun h =>
  let h0 := neg h (eq5328 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.2 h1

theorem seed18484 (r : Model) : Yes (asgn r) (seeds 18484) :=
  moveClause r 18484 (sparseMask 0x6200fa2772) (by decide +kernel) fun h =>
  let h0 := pos h (eq5328 r) rfl
  let h1 := pos h (eq126 r) rfl
  let h2 := pos h (eq50 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18485 (r : Model) : Yes (asgn r) (seeds 18485) :=
  moveClause r 18485 (sparseMask 0x27712773) (by decide +kernel) fun h =>
  let h0 := neg h (eq5329 r) rfl
  let h1 := neg h (eq5328 r) rfl
  h0.1 h1

theorem seed18486 (r : Model) : Yes (asgn r) (seeds 18486) :=
  moveClause r 18486 (sparseMask 0xccb2773) (by decide +kernel) fun h =>
  let h0 := neg h (eq5329 r) rfl
  let h1 := neg h (eq1639 r) rfl
  h0.2.1 h1

theorem seed18487 (r : Model) : Yes (asgn r) (seeds 18487) :=
  moveClause r 18487 (sparseMask 0xb752773) (by decide +kernel) fun h =>
  let h0 := neg h (eq5329 r) rfl
  let h1 := neg h (eq1468 r) rfl
  h0.2.2 h1

theorem seed18488 (r : Model) : Yes (asgn r) (seeds 18488) :=
  moveClause r 18488 (sparseMask 0xb760ccc27722774) (by decide +kernel) fun h =>
  let h0 := pos h (eq5329 r) rfl
  let h1 := pos h (eq5328 r) rfl
  let h2 := pos h (eq1639 r) rfl
  let h3 := pos h (eq1468 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18490 (r : Model) : Yes (asgn r) (seeds 18490) :=
  moveClause r 18490 (sparseMask 0x32775) (by decide +kernel) fun h =>
  let h0 := neg h (eq5330 r) rfl
  let h1 := neg h (eq3 r) rfl
  h0.2 h1

theorem seed18491 (r : Model) : Yes (asgn r) (seeds 18491) :=
  moveClause r 18491 (sparseMask 0x9e12777) (by decide +kernel) fun h =>
  let h0 := neg h (eq5331 r) rfl
  let h1 := neg h (eq1266 r) rfl
  h0.2.1 h1

theorem seed18492 (r : Model) : Yes (asgn r) (seeds 18492) :=
  moveClause r 18492 (sparseMask 0x1df2777) (by decide +kernel) fun h =>
  let h0 := neg h (eq5331 r) rfl
  let h1 := neg h (eq241 r) rfl
  h0.2.2 h1

theorem seed18493 (r : Model) : Yes (asgn r) (seeds 18493) :=
  moveClause r 18493 (sparseMask 0x1e009e227762778) (by decide +kernel) fun h =>
  let h0 := pos h (eq5331 r) rfl
  let h1 := pos h (eq5330 r) rfl
  let h2 := pos h (eq1266 r) rfl
  let h3 := pos h (eq241 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18494 (r : Model) : Yes (asgn r) (seeds 18494) :=
  moveClause r 18494 (sparseMask 0x6d2779) (by decide +kernel) fun h =>
  let h0 := neg h (eq5332 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.2 h1

theorem seed18495 (r : Model) : Yes (asgn r) (seeds 18495) :=
  moveClause r 18495 (sparseMask 0xa5d277b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5333 r) rfl
  let h1 := neg h (eq1328 r) rfl
  h0.2.1 h1

theorem seed18496 (r : Model) : Yes (asgn r) (seeds 18496) :=
  moveClause r 18496 (sparseMask 0x2f3277b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5333 r) rfl
  let h1 := neg h (eq379 r) rfl
  h0.2.2 h1

theorem seed18497 (r : Model) : Yes (asgn r) (seeds 18497) :=
  moveClause r 18497 (sparseMask 0x2f40a5e277a277c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5333 r) rfl
  let h1 := pos h (eq5332 r) rfl
  let h2 := pos h (eq1328 r) rfl
  let h3 := pos h (eq379 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18498 (r : Model) : Yes (asgn r) (seeds 18498) :=
  moveClause r 18498 (sparseMask 0xab277d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5334 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.1 h1

theorem seed18499 (r : Model) : Yes (asgn r) (seeds 18499) :=
  moveClause r 18499 (sparseMask 0xa7277d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5334 r) rfl
  let h1 := neg h (eq85 r) rfl
  h0.2 h1

theorem seed18500 (r : Model) : Yes (asgn r) (seeds 18500) :=
  moveClause r 18500 (sparseMask 0xa800ac277e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5334 r) rfl
  let h1 := pos h (eq87 r) rfl
  let h2 := pos h (eq85 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18501 (r : Model) : Yes (asgn r) (seeds 18501) :=
  moveClause r 18501 (sparseMask 0x277d277f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5335 r) rfl
  let h1 := neg h (eq5334 r) rfl
  h0.1 h1

theorem seed18502 (r : Model) : Yes (asgn r) (seeds 18502) :=
  moveClause r 18502 (sparseMask 0xac1277f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5335 r) rfl
  let h1 := neg h (eq1378 r) rfl
  h0.2.1 h1

theorem seed18503 (r : Model) : Yes (asgn r) (seeds 18503) :=
  moveClause r 18503 (sparseMask 0x401277f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5335 r) rfl
  let h1 := neg h (eq514 r) rfl
  h0.2.2 h1

theorem seed18504 (r : Model) : Yes (asgn r) (seeds 18504) :=
  moveClause r 18504 (sparseMask 0x4020ac2277e2780) (by decide +kernel) fun h =>
  let h0 := pos h (eq5335 r) rfl
  let h1 := pos h (eq5334 r) rfl
  let h2 := pos h (eq1378 r) rfl
  let h3 := pos h (eq514 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18505 (r : Model) : Yes (asgn r) (seeds 18505) :=
  moveClause r 18505 (sparseMask 0xe52781) (by decide +kernel) fun h =>
  let h0 := neg h (eq5336 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.1 h1

theorem seed18506 (r : Model) : Yes (asgn r) (seeds 18506) :=
  moveClause r 18506 (sparseMask 0xe12781) (by decide +kernel) fun h =>
  let h0 := neg h (eq5336 r) rfl
  let h1 := neg h (eq114 r) rfl
  h0.2 h1

theorem seed18507 (r : Model) : Yes (asgn r) (seeds 18507) :=
  moveClause r 18507 (sparseMask 0xe200e62782) (by decide +kernel) fun h =>
  let h0 := pos h (eq5336 r) rfl
  let h1 := pos h (eq116 r) rfl
  let h2 := pos h (eq114 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18508 (r : Model) : Yes (asgn r) (seeds 18508) :=
  moveClause r 18508 (sparseMask 0x27812783) (by decide +kernel) fun h =>
  let h0 := neg h (eq5337 r) rfl
  let h1 := neg h (eq5336 r) rfl
  h0.1 h1

theorem seed18509 (r : Model) : Yes (asgn r) (seeds 18509) :=
  moveClause r 18509 (sparseMask 0xb232783) (by decide +kernel) fun h =>
  let h0 := neg h (eq5337 r) rfl
  let h1 := neg h (eq1427 r) rfl
  h0.2.1 h1

theorem seed18510 (r : Model) : Yes (asgn r) (seeds 18510) :=
  moveClause r 18510 (sparseMask 0x5092783) (by decide +kernel) fun h =>
  let h0 := neg h (eq5337 r) rfl
  let h1 := neg h (eq646 r) rfl
  h0.2.2 h1

theorem seed18511 (r : Model) : Yes (asgn r) (seeds 18511) :=
  moveClause r 18511 (sparseMask 0x50a0b2427822784) (by decide +kernel) fun h =>
  let h0 := pos h (eq5337 r) rfl
  let h1 := pos h (eq5336 r) rfl
  let h2 := pos h (eq1427 r) rfl
  let h3 := pos h (eq646 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18512 (r : Model) : Yes (asgn r) (seeds 18512) :=
  moveClause r 18512 (sparseMask 0x11b2785) (by decide +kernel) fun h =>
  let h0 := neg h (eq5338 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed18513 (r : Model) : Yes (asgn r) (seeds 18513) :=
  moveClause r 18513 (sparseMask 0x392785) (by decide +kernel) fun h =>
  let h0 := neg h (eq5338 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.2 h1

theorem seed18514 (r : Model) : Yes (asgn r) (seeds 18514) :=
  moveClause r 18514 (sparseMask 0x3a011c2786) (by decide +kernel) fun h =>
  let h0 := pos h (eq5338 r) rfl
  let h1 := pos h (eq143 r) rfl
  let h2 := pos h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18515 (r : Model) : Yes (asgn r) (seeds 18515) :=
  moveClause r 18515 (sparseMask 0x27852787) (by decide +kernel) fun h =>
  let h0 := neg h (eq5339 r) rfl
  let h1 := neg h (eq5338 r) rfl
  h0.1 h1

theorem seed18516 (r : Model) : Yes (asgn r) (seeds 18516) :=
  moveClause r 18516 (sparseMask 0xbc72787) (by decide +kernel) fun h =>
  let h0 := neg h (eq5339 r) rfl
  let h1 := neg h (eq1509 r) rfl
  h0.2.1 h1

theorem seed18517 (r : Model) : Yes (asgn r) (seeds 18517) :=
  moveClause r 18517 (sparseMask 0x6e72787) (by decide +kernel) fun h =>
  let h0 := neg h (eq5339 r) rfl
  let h1 := neg h (eq885 r) rfl
  h0.2.2 h1

theorem seed18518 (r : Model) : Yes (asgn r) (seeds 18518) :=
  moveClause r 18518 (sparseMask 0x6e80bc827862788) (by decide +kernel) fun h =>
  let h0 := pos h (eq5339 r) rfl
  let h1 := pos h (eq5338 r) rfl
  let h2 := pos h (eq1509 r) rfl
  let h3 := pos h (eq885 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18519 (r : Model) : Yes (asgn r) (seeds 18519) :=
  moveClause r 18519 (sparseMask 0x11f2789) (by decide +kernel) fun h =>
  let h0 := neg h (eq5340 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed18520 (r : Model) : Yes (asgn r) (seeds 18520) :=
  moveClause r 18520 (sparseMask 0x432789) (by decide +kernel) fun h =>
  let h0 := neg h (eq5340 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.2 h1

theorem seed18521 (r : Model) : Yes (asgn r) (seeds 18521) :=
  moveClause r 18521 (sparseMask 0x440120278a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5340 r) rfl
  let h1 := pos h (eq145 r) rfl
  let h2 := pos h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18522 (r : Model) : Yes (asgn r) (seeds 18522) :=
  moveClause r 18522 (sparseMask 0x2789278b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5341 r) rfl
  let h1 := neg h (eq5340 r) rfl
  h0.1 h1

theorem seed18523 (r : Model) : Yes (asgn r) (seeds 18523) :=
  moveClause r 18523 (sparseMask 0xc0b278b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5341 r) rfl
  let h1 := neg h (eq1543 r) rfl
  h0.2.1 h1

theorem seed18524 (r : Model) : Yes (asgn r) (seeds 18524) :=
  moveClause r 18524 (sparseMask 0x7b1278b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5341 r) rfl
  let h1 := neg h (eq986 r) rfl
  h0.2.2 h1

theorem seed18525 (r : Model) : Yes (asgn r) (seeds 18525) :=
  moveClause r 18525 (sparseMask 0x7b20c0c278a278c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5341 r) rfl
  let h1 := pos h (eq5340 r) rfl
  let h2 := pos h (eq1543 r) rfl
  let h3 := pos h (eq986 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18526 (r : Model) : Yes (asgn r) (seeds 18526) :=
  moveClause r 18526 (sparseMask 0x123278d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5342 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed18527 (r : Model) : Yes (asgn r) (seeds 18527) :=
  moveClause r 18527 (sparseMask 0x4d278d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5342 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.2 h1

theorem seed18528 (r : Model) : Yes (asgn r) (seeds 18528) :=
  moveClause r 18528 (sparseMask 0x4e0124278e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5342 r) rfl
  let h1 := pos h (eq147 r) rfl
  let h2 := pos h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18529 (r : Model) : Yes (asgn r) (seeds 18529) :=
  moveClause r 18529 (sparseMask 0x278d278f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5343 r) rfl
  let h1 := neg h (eq5342 r) rfl
  h0.1 h1

theorem seed18530 (r : Model) : Yes (asgn r) (seeds 18530) :=
  moveClause r 18530 (sparseMask 0xc4d278f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5343 r) rfl
  let h1 := neg h (eq1576 r) rfl
  h0.2.1 h1

theorem seed18531 (r : Model) : Yes (asgn r) (seeds 18531) :=
  moveClause r 18531 (sparseMask 0x865278f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5343 r) rfl
  let h1 := neg h (eq1076 r) rfl
  h0.2.2 h1

theorem seed18532 (r : Model) : Yes (asgn r) (seeds 18532) :=
  moveClause r 18532 (sparseMask 0x8660c4e278e2790) (by decide +kernel) fun h =>
  let h0 := pos h (eq5343 r) rfl
  let h1 := pos h (eq5342 r) rfl
  let h2 := pos h (eq1576 r) rfl
  let h3 := pos h (eq1076 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18533 (r : Model) : Yes (asgn r) (seeds 18533) :=
  moveClause r 18533 (sparseMask 0x1272791) (by decide +kernel) fun h =>
  let h0 := neg h (eq5344 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed18534 (r : Model) : Yes (asgn r) (seeds 18534) :=
  moveClause r 18534 (sparseMask 0x572791) (by decide +kernel) fun h =>
  let h0 := neg h (eq5344 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.2 h1

theorem seed18535 (r : Model) : Yes (asgn r) (seeds 18535) :=
  moveClause r 18535 (sparseMask 0x5801282792) (by decide +kernel) fun h =>
  let h0 := pos h (eq5344 r) rfl
  let h1 := pos h (eq149 r) rfl
  let h2 := pos h (eq45 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18536 (r : Model) : Yes (asgn r) (seeds 18536) :=
  moveClause r 18536 (sparseMask 0x27912793) (by decide +kernel) fun h =>
  let h0 := neg h (eq5345 r) rfl
  let h1 := neg h (eq5344 r) rfl
  h0.1 h1

theorem seed18537 (r : Model) : Yes (asgn r) (seeds 18537) :=
  moveClause r 18537 (sparseMask 0xc8d2793) (by decide +kernel) fun h =>
  let h0 := neg h (eq5345 r) rfl
  let h1 := neg h (eq1608 r) rfl
  h0.2.1 h1

theorem seed18538 (r : Model) : Yes (asgn r) (seeds 18538) :=
  moveClause r 18538 (sparseMask 0x8fd2793) (by decide +kernel) fun h =>
  let h0 := neg h (eq5345 r) rfl
  let h1 := neg h (eq1152 r) rfl
  h0.2.2 h1

theorem seed18539 (r : Model) : Yes (asgn r) (seeds 18539) :=
  moveClause r 18539 (sparseMask 0x8fe0c8e27922794) (by decide +kernel) fun h =>
  let h0 := pos h (eq5345 r) rfl
  let h1 := pos h (eq5344 r) rfl
  let h2 := pos h (eq1608 r) rfl
  let h3 := pos h (eq1152 r) rfl
  h0 ⟨h1,h2,h3⟩

end ElevenFiveSAT
