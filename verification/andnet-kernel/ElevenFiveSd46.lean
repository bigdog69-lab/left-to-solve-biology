import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed8280 (r : Model) : Yes (asgn r) (seeds 8280) :=
  moveClause r 8280 (sparseMask 0x15145b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2653 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed8281 (r : Model) : Yes (asgn r) (seeds 8281) :=
  moveClause r 8281 (sparseMask 0xee145b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2653 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.1

theorem seed8282 (r : Model) : Yes (asgn r) (seeds 8282) :=
  moveClause r 8282 (sparseMask 0x136145b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2653 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed8283 (r : Model) : Yes (asgn r) (seeds 8283) :=
  moveClause r 8283 (sparseMask 0xf2145d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2654 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8284 (r : Model) : Yes (asgn r) (seeds 8284) :=
  moveClause r 8284 (sparseMask 0x13a145d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2654 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed8285 (r : Model) : Yes (asgn r) (seeds 8285) :=
  moveClause r 8285 (sparseMask 0x21145f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2655 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed8286 (r : Model) : Yes (asgn r) (seeds 8286) :=
  moveClause r 8286 (sparseMask 0xf6145f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2655 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8287 (r : Model) : Yes (asgn r) (seeds 8287) :=
  moveClause r 8287 (sparseMask 0x13e145f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2655 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed8288 (r : Model) : Yes (asgn r) (seeds 8288) :=
  moveClause r 8288 (sparseMask 0x271461) (by decide +kernel) fun h =>
  let h0 := neg h (eq2656 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed8289 (r : Model) : Yes (asgn r) (seeds 8289) :=
  moveClause r 8289 (sparseMask 0xfa1461) (by decide +kernel) fun h =>
  let h0 := neg h (eq2656 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8290 (r : Model) : Yes (asgn r) (seeds 8290) :=
  moveClause r 8290 (sparseMask 0x1421461) (by decide +kernel) fun h =>
  let h0 := neg h (eq2656 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed8292 (r : Model) : Yes (asgn r) (seeds 8292) :=
  moveClause r 8292 (sparseMask 0x1e3024b059b) (by decide +kernel) fun h =>
  let h0 := neg h (eq295 r) rfl
  let h1 := neg h (eq243 r) rfl
  let h2 := neg h (eq719 r) rfl
  r.q.triangle 4 1 6 h0 h1 h2

theorem seed8294 (r : Model) : Yes (asgn r) (seeds 8294) :=
  moveClause r 8294 (sparseMask 0x151463) (by decide +kernel) fun h =>
  let h0 := neg h (eq2657 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed8295 (r : Model) : Yes (asgn r) (seeds 8295) :=
  moveClause r 8295 (sparseMask 0xee1463) (by decide +kernel) fun h =>
  let h0 := neg h (eq2657 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.1

theorem seed8296 (r : Model) : Yes (asgn r) (seeds 8296) :=
  moveClause r 8296 (sparseMask 0x15e1463) (by decide +kernel) fun h =>
  let h0 := neg h (eq2657 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed8297 (r : Model) : Yes (asgn r) (seeds 8297) :=
  moveClause r 8297 (sparseMask 0x1b1465) (by decide +kernel) fun h =>
  let h0 := neg h (eq2658 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed8298 (r : Model) : Yes (asgn r) (seeds 8298) :=
  moveClause r 8298 (sparseMask 0xf21465) (by decide +kernel) fun h =>
  let h0 := neg h (eq2658 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8299 (r : Model) : Yes (asgn r) (seeds 8299) :=
  moveClause r 8299 (sparseMask 0x1621465) (by decide +kernel) fun h =>
  let h0 := neg h (eq2658 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed8300 (r : Model) : Yes (asgn r) (seeds 8300) :=
  moveClause r 8300 (sparseMask 0x211467) (by decide +kernel) fun h =>
  let h0 := neg h (eq2659 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed8301 (r : Model) : Yes (asgn r) (seeds 8301) :=
  moveClause r 8301 (sparseMask 0xf61467) (by decide +kernel) fun h =>
  let h0 := neg h (eq2659 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8302 (r : Model) : Yes (asgn r) (seeds 8302) :=
  moveClause r 8302 (sparseMask 0x1661467) (by decide +kernel) fun h =>
  let h0 := neg h (eq2659 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed8303 (r : Model) : Yes (asgn r) (seeds 8303) :=
  moveClause r 8303 (sparseMask 0x271469) (by decide +kernel) fun h =>
  let h0 := neg h (eq2660 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed8304 (r : Model) : Yes (asgn r) (seeds 8304) :=
  moveClause r 8304 (sparseMask 0xfa1469) (by decide +kernel) fun h =>
  let h0 := neg h (eq2660 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8305 (r : Model) : Yes (asgn r) (seeds 8305) :=
  moveClause r 8305 (sparseMask 0x16a1469) (by decide +kernel) fun h =>
  let h0 := neg h (eq2660 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed8307 (r : Model) : Yes (asgn r) (seeds 8307) :=
  moveClause r 8307 (sparseMask 0x1e9024b05b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq295 r) rfl
  let h1 := neg h (eq246 r) rfl
  let h2 := neg h (eq731 r) rfl
  r.q.triangle 4 1 7 h0 h1 h2

theorem seed8309 (r : Model) : Yes (asgn r) (seeds 8309) :=
  moveClause r 8309 (sparseMask 0x1b146b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2661 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed8310 (r : Model) : Yes (asgn r) (seeds 8310) :=
  moveClause r 8310 (sparseMask 0xf2146b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2661 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8311 (r : Model) : Yes (asgn r) (seeds 8311) :=
  moveClause r 8311 (sparseMask 0x184146b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2661 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed8312 (r : Model) : Yes (asgn r) (seeds 8312) :=
  moveClause r 8312 (sparseMask 0xf6146d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2662 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8313 (r : Model) : Yes (asgn r) (seeds 8313) :=
  moveClause r 8313 (sparseMask 0x188146d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2662 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed8314 (r : Model) : Yes (asgn r) (seeds 8314) :=
  moveClause r 8314 (sparseMask 0x27146f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2663 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed8315 (r : Model) : Yes (asgn r) (seeds 8315) :=
  moveClause r 8315 (sparseMask 0xfa146f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2663 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8316 (r : Model) : Yes (asgn r) (seeds 8316) :=
  moveClause r 8316 (sparseMask 0x18c146f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2663 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed8318 (r : Model) : Yes (asgn r) (seeds 8318) :=
  moveClause r 8318 (sparseMask 0x1ef024b05c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq295 r) rfl
  let h1 := neg h (eq249 r) rfl
  let h2 := neg h (eq742 r) rfl
  r.q.triangle 4 1 8 h0 h1 h2

theorem seed8320 (r : Model) : Yes (asgn r) (seeds 8320) :=
  moveClause r 8320 (sparseMask 0x211471) (by decide +kernel) fun h =>
  let h0 := neg h (eq2664 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed8321 (r : Model) : Yes (asgn r) (seeds 8321) :=
  moveClause r 8321 (sparseMask 0xf61471) (by decide +kernel) fun h =>
  let h0 := neg h (eq2664 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8322 (r : Model) : Yes (asgn r) (seeds 8322) :=
  moveClause r 8322 (sparseMask 0x1a41471) (by decide +kernel) fun h =>
  let h0 := neg h (eq2664 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed8323 (r : Model) : Yes (asgn r) (seeds 8323) :=
  moveClause r 8323 (sparseMask 0x271473) (by decide +kernel) fun h =>
  let h0 := neg h (eq2665 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed8324 (r : Model) : Yes (asgn r) (seeds 8324) :=
  moveClause r 8324 (sparseMask 0xfa1473) (by decide +kernel) fun h =>
  let h0 := neg h (eq2665 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8325 (r : Model) : Yes (asgn r) (seeds 8325) :=
  moveClause r 8325 (sparseMask 0x1a81473) (by decide +kernel) fun h =>
  let h0 := neg h (eq2665 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed8327 (r : Model) : Yes (asgn r) (seeds 8327) :=
  moveClause r 8327 (sparseMask 0x1f5024b05dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq295 r) rfl
  let h1 := neg h (eq252 r) rfl
  let h2 := neg h (eq752 r) rfl
  r.q.triangle 4 1 9 h0 h1 h2

theorem seed8329 (r : Model) : Yes (asgn r) (seeds 8329) :=
  moveClause r 8329 (sparseMask 0x271475) (by decide +kernel) fun h =>
  let h0 := neg h (eq2666 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed8330 (r : Model) : Yes (asgn r) (seeds 8330) :=
  moveClause r 8330 (sparseMask 0xfa1475) (by decide +kernel) fun h =>
  let h0 := neg h (eq2666 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8331 (r : Model) : Yes (asgn r) (seeds 8331) :=
  moveClause r 8331 (sparseMask 0x1be1475) (by decide +kernel) fun h =>
  let h0 := neg h (eq2666 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed8332 (r : Model) : Yes (asgn r) (seeds 8332) :=
  moveClause r 8332 (sparseMask 0x2800f901bd1476) (by decide +kernel) fun h =>
  let h0 := pos h (eq2666 r) rfl
  let h1 := pos h (eq21 r) rfl
  let h2 := neg h (eq126 r) rfl
  let h3 := neg h (eq224 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed8334 (r : Model) : Yes (asgn r) (seeds 8334) :=
  moveClause r 8334 (sparseMask 0x1fb024b05ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq295 r) rfl
  let h1 := neg h (eq255 r) rfl
  let h2 := neg h (eq760 r) rfl
  r.q.triangle 4 1 10 h0 h1 h2

theorem seed8338 (r : Model) : Yes (asgn r) (seeds 8338) :=
  moveClause r 8338 (sparseMask 0x81477) (by decide +kernel) fun h =>
  let h0 := neg h (eq2667 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed8339 (r : Model) : Yes (asgn r) (seeds 8339) :=
  moveClause r 8339 (sparseMask 0xe1479) (by decide +kernel) fun h =>
  let h0 := neg h (eq2668 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed8340 (r : Model) : Yes (asgn r) (seeds 8340) :=
  moveClause r 8340 (sparseMask 0xea1479) (by decide +kernel) fun h =>
  let h0 := neg h (eq2668 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8341 (r : Model) : Yes (asgn r) (seeds 8341) :=
  moveClause r 8341 (sparseMask 0x14147b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2669 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed8342 (r : Model) : Yes (asgn r) (seeds 8342) :=
  moveClause r 8342 (sparseMask 0xee147b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2669 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8343 (r : Model) : Yes (asgn r) (seeds 8343) :=
  moveClause r 8343 (sparseMask 0x1a147d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2670 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed8344 (r : Model) : Yes (asgn r) (seeds 8344) :=
  moveClause r 8344 (sparseMask 0xf2147d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2670 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8345 (r : Model) : Yes (asgn r) (seeds 8345) :=
  moveClause r 8345 (sparseMask 0x81147f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2671 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed8346 (r : Model) : Yes (asgn r) (seeds 8346) :=
  moveClause r 8346 (sparseMask 0x20147f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2671 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed8347 (r : Model) : Yes (asgn r) (seeds 8347) :=
  moveClause r 8347 (sparseMask 0xf6147f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2671 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8348 (r : Model) : Yes (asgn r) (seeds 8348) :=
  moveClause r 8348 (sparseMask 0x851481) (by decide +kernel) fun h =>
  let h0 := neg h (eq2672 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed8349 (r : Model) : Yes (asgn r) (seeds 8349) :=
  moveClause r 8349 (sparseMask 0x261481) (by decide +kernel) fun h =>
  let h0 := neg h (eq2672 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed8350 (r : Model) : Yes (asgn r) (seeds 8350) :=
  moveClause r 8350 (sparseMask 0xfa1481) (by decide +kernel) fun h =>
  let h0 := neg h (eq2672 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8353 (r : Model) : Yes (asgn r) (seeds 8353) :=
  moveClause r 8353 (sparseMask 0x2e1483) (by decide +kernel) fun h =>
  let h0 := neg h (eq2673 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed8354 (r : Model) : Yes (asgn r) (seeds 8354) :=
  moveClause r 8354 (sparseMask 0x381485) (by decide +kernel) fun h =>
  let h0 := neg h (eq2674 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed8355 (r : Model) : Yes (asgn r) (seeds 8355) :=
  moveClause r 8355 (sparseMask 0x421487) (by decide +kernel) fun h =>
  let h0 := neg h (eq2675 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed8356 (r : Model) : Yes (asgn r) (seeds 8356) :=
  moveClause r 8356 (sparseMask 0xee1487) (by decide +kernel) fun h =>
  let h0 := neg h (eq2675 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8357 (r : Model) : Yes (asgn r) (seeds 8357) :=
  moveClause r 8357 (sparseMask 0x7d1489) (by decide +kernel) fun h =>
  let h0 := neg h (eq2676 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed8358 (r : Model) : Yes (asgn r) (seeds 8358) :=
  moveClause r 8358 (sparseMask 0x4c1489) (by decide +kernel) fun h =>
  let h0 := neg h (eq2676 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed8359 (r : Model) : Yes (asgn r) (seeds 8359) :=
  moveClause r 8359 (sparseMask 0xf21489) (by decide +kernel) fun h =>
  let h0 := neg h (eq2676 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8360 (r : Model) : Yes (asgn r) (seeds 8360) :=
  moveClause r 8360 (sparseMask 0x81148b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2677 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed8361 (r : Model) : Yes (asgn r) (seeds 8361) :=
  moveClause r 8361 (sparseMask 0x56148b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2677 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed8362 (r : Model) : Yes (asgn r) (seeds 8362) :=
  moveClause r 8362 (sparseMask 0xf6148b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2677 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8363 (r : Model) : Yes (asgn r) (seeds 8363) :=
  moveClause r 8363 (sparseMask 0x85148d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2678 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed8364 (r : Model) : Yes (asgn r) (seeds 8364) :=
  moveClause r 8364 (sparseMask 0x60148d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2678 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed8365 (r : Model) : Yes (asgn r) (seeds 8365) :=
  moveClause r 8365 (sparseMask 0xfa148d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2678 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8367 (r : Model) : Yes (asgn r) (seeds 8367) :=
  moveClause r 8367 (sparseMask 0x3330359045d) (by decide +kernel) fun h =>
  let h0 := neg h (eq430 r) rfl
  let h1 := neg h (eq411 r) rfl
  let h2 := neg h (eq560 r) rfl
  r.q.triangle 4 2 3 h0 h1 h2

theorem seed8369 (r : Model) : Yes (asgn r) (seeds 8369) :=
  moveClause r 8369 (sparseMask 0xc6148f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2679 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed8370 (r : Model) : Yes (asgn r) (seeds 8370) :=
  moveClause r 8370 (sparseMask 0xe6148f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2679 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2.2

theorem seed8371 (r : Model) : Yes (asgn r) (seeds 8371) :=
  moveClause r 8371 (sparseMask 0x751491) (by decide +kernel) fun h =>
  let h0 := neg h (eq2680 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed8372 (r : Model) : Yes (asgn r) (seeds 8372) :=
  moveClause r 8372 (sparseMask 0xca1491) (by decide +kernel) fun h =>
  let h0 := neg h (eq2680 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed8373 (r : Model) : Yes (asgn r) (seeds 8373) :=
  moveClause r 8373 (sparseMask 0xea1491) (by decide +kernel) fun h =>
  let h0 := neg h (eq2680 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8374 (r : Model) : Yes (asgn r) (seeds 8374) :=
  moveClause r 8374 (sparseMask 0x791493) (by decide +kernel) fun h =>
  let h0 := neg h (eq2681 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed8375 (r : Model) : Yes (asgn r) (seeds 8375) :=
  moveClause r 8375 (sparseMask 0xce1493) (by decide +kernel) fun h =>
  let h0 := neg h (eq2681 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed8376 (r : Model) : Yes (asgn r) (seeds 8376) :=
  moveClause r 8376 (sparseMask 0xee1493) (by decide +kernel) fun h =>
  let h0 := neg h (eq2681 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8377 (r : Model) : Yes (asgn r) (seeds 8377) :=
  moveClause r 8377 (sparseMask 0x7d1495) (by decide +kernel) fun h =>
  let h0 := neg h (eq2682 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed8378 (r : Model) : Yes (asgn r) (seeds 8378) :=
  moveClause r 8378 (sparseMask 0xd21495) (by decide +kernel) fun h =>
  let h0 := neg h (eq2682 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed8379 (r : Model) : Yes (asgn r) (seeds 8379) :=
  moveClause r 8379 (sparseMask 0xf21495) (by decide +kernel) fun h =>
  let h0 := neg h (eq2682 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8380 (r : Model) : Yes (asgn r) (seeds 8380) :=
  moveClause r 8380 (sparseMask 0x811497) (by decide +kernel) fun h =>
  let h0 := neg h (eq2683 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed8381 (r : Model) : Yes (asgn r) (seeds 8381) :=
  moveClause r 8381 (sparseMask 0xd61497) (by decide +kernel) fun h =>
  let h0 := neg h (eq2683 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed8382 (r : Model) : Yes (asgn r) (seeds 8382) :=
  moveClause r 8382 (sparseMask 0xf61497) (by decide +kernel) fun h =>
  let h0 := neg h (eq2683 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8383 (r : Model) : Yes (asgn r) (seeds 8383) :=
  moveClause r 8383 (sparseMask 0x851499) (by decide +kernel) fun h =>
  let h0 := neg h (eq2684 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed8384 (r : Model) : Yes (asgn r) (seeds 8384) :=
  moveClause r 8384 (sparseMask 0xda1499) (by decide +kernel) fun h =>
  let h0 := neg h (eq2684 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed8385 (r : Model) : Yes (asgn r) (seeds 8385) :=
  moveClause r 8385 (sparseMask 0xfa1499) (by decide +kernel) fun h =>
  let h0 := neg h (eq2684 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8388 (r : Model) : Yes (asgn r) (seeds 8388) :=
  moveClause r 8388 (sparseMask 0x2f70359059b) (by decide +kernel) fun h =>
  let h0 := neg h (eq430 r) rfl
  let h1 := neg h (eq381 r) rfl
  let h2 := neg h (eq719 r) rfl
  r.q.triangle 4 2 6 h0 h1 h2

theorem seed8390 (r : Model) : Yes (asgn r) (seeds 8390) :=
  moveClause r 8390 (sparseMask 0x79149b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2690 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed8391 (r : Model) : Yes (asgn r) (seeds 8391) :=
  moveClause r 8391 (sparseMask 0xee149b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2690 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.1

theorem seed8392 (r : Model) : Yes (asgn r) (seeds 8392) :=
  moveClause r 8392 (sparseMask 0x15e149b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2690 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed8393 (r : Model) : Yes (asgn r) (seeds 8393) :=
  moveClause r 8393 (sparseMask 0x7d149d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2691 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed8394 (r : Model) : Yes (asgn r) (seeds 8394) :=
  moveClause r 8394 (sparseMask 0xf2149d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2691 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8395 (r : Model) : Yes (asgn r) (seeds 8395) :=
  moveClause r 8395 (sparseMask 0x162149d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2691 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed8396 (r : Model) : Yes (asgn r) (seeds 8396) :=
  moveClause r 8396 (sparseMask 0x81149f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2692 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed8397 (r : Model) : Yes (asgn r) (seeds 8397) :=
  moveClause r 8397 (sparseMask 0xf6149f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2692 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8398 (r : Model) : Yes (asgn r) (seeds 8398) :=
  moveClause r 8398 (sparseMask 0x166149f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2692 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed8399 (r : Model) : Yes (asgn r) (seeds 8399) :=
  moveClause r 8399 (sparseMask 0x8514a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2693 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed8400 (r : Model) : Yes (asgn r) (seeds 8400) :=
  moveClause r 8400 (sparseMask 0xfa14a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2693 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8401 (r : Model) : Yes (asgn r) (seeds 8401) :=
  moveClause r 8401 (sparseMask 0x16a14a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2693 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed8403 (r : Model) : Yes (asgn r) (seeds 8403) :=
  moveClause r 8403 (sparseMask 0x2fd035905b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq430 r) rfl
  let h1 := neg h (eq384 r) rfl
  let h2 := neg h (eq731 r) rfl
  r.q.triangle 4 2 7 h0 h1 h2

theorem seed8405 (r : Model) : Yes (asgn r) (seeds 8405) :=
  moveClause r 8405 (sparseMask 0x7d14a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2694 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed8406 (r : Model) : Yes (asgn r) (seeds 8406) :=
  moveClause r 8406 (sparseMask 0xf214a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2694 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8407 (r : Model) : Yes (asgn r) (seeds 8407) :=
  moveClause r 8407 (sparseMask 0x18414a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2694 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed8408 (r : Model) : Yes (asgn r) (seeds 8408) :=
  moveClause r 8408 (sparseMask 0x8114a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2695 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed8409 (r : Model) : Yes (asgn r) (seeds 8409) :=
  moveClause r 8409 (sparseMask 0xf614a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2695 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8410 (r : Model) : Yes (asgn r) (seeds 8410) :=
  moveClause r 8410 (sparseMask 0x18814a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2695 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed8411 (r : Model) : Yes (asgn r) (seeds 8411) :=
  moveClause r 8411 (sparseMask 0x8514a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2696 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed8412 (r : Model) : Yes (asgn r) (seeds 8412) :=
  moveClause r 8412 (sparseMask 0xfa14a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2696 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8413 (r : Model) : Yes (asgn r) (seeds 8413) :=
  moveClause r 8413 (sparseMask 0x18c14a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2696 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed8415 (r : Model) : Yes (asgn r) (seeds 8415) :=
  moveClause r 8415 (sparseMask 0x303035905c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq430 r) rfl
  let h1 := neg h (eq387 r) rfl
  let h2 := neg h (eq742 r) rfl
  r.q.triangle 4 2 8 h0 h1 h2

theorem seed8417 (r : Model) : Yes (asgn r) (seeds 8417) :=
  moveClause r 8417 (sparseMask 0x8114a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2697 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed8418 (r : Model) : Yes (asgn r) (seeds 8418) :=
  moveClause r 8418 (sparseMask 0xf614a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2697 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8419 (r : Model) : Yes (asgn r) (seeds 8419) :=
  moveClause r 8419 (sparseMask 0x1a414a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2697 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed8420 (r : Model) : Yes (asgn r) (seeds 8420) :=
  moveClause r 8420 (sparseMask 0x8514ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2698 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed8421 (r : Model) : Yes (asgn r) (seeds 8421) :=
  moveClause r 8421 (sparseMask 0xfa14ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2698 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8422 (r : Model) : Yes (asgn r) (seeds 8422) :=
  moveClause r 8422 (sparseMask 0x1a814ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2698 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed8423 (r : Model) : Yes (asgn r) (seeds 8423) :=
  moveClause r 8423 (sparseMask 0x8600f901a714ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq2698 r) rfl
  let h1 := pos h (eq68 r) rfl
  let h2 := neg h (eq126 r) rfl
  let h3 := neg h (eq213 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed8425 (r : Model) : Yes (asgn r) (seeds 8425) :=
  moveClause r 8425 (sparseMask 0x309035905dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq430 r) rfl
  let h1 := neg h (eq390 r) rfl
  let h2 := neg h (eq752 r) rfl
  r.q.triangle 4 2 9 h0 h1 h2

theorem seed8427 (r : Model) : Yes (asgn r) (seeds 8427) :=
  moveClause r 8427 (sparseMask 0x8514ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2699 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed8428 (r : Model) : Yes (asgn r) (seeds 8428) :=
  moveClause r 8428 (sparseMask 0xfa14ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2699 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8429 (r : Model) : Yes (asgn r) (seeds 8429) :=
  moveClause r 8429 (sparseMask 0x1be14ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2699 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed8431 (r : Model) : Yes (asgn r) (seeds 8431) :=
  moveClause r 8431 (sparseMask 0x30f035905ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq430 r) rfl
  let h1 := neg h (eq393 r) rfl
  let h2 := neg h (eq760 r) rfl
  r.q.triangle 4 2 10 h0 h1 h2

theorem seed8435 (r : Model) : Yes (asgn r) (seeds 8435) :=
  moveClause r 8435 (sparseMask 0x814af) (by decide +kernel) fun h =>
  let h0 := neg h (eq2700 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed8436 (r : Model) : Yes (asgn r) (seeds 8436) :=
  moveClause r 8436 (sparseMask 0xe14b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2701 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed8437 (r : Model) : Yes (asgn r) (seeds 8437) :=
  moveClause r 8437 (sparseMask 0xea14b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2701 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8438 (r : Model) : Yes (asgn r) (seeds 8438) :=
  moveClause r 8438 (sparseMask 0x1414b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2702 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed8439 (r : Model) : Yes (asgn r) (seeds 8439) :=
  moveClause r 8439 (sparseMask 0xee14b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2702 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8440 (r : Model) : Yes (asgn r) (seeds 8440) :=
  moveClause r 8440 (sparseMask 0xb714b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2703 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed8441 (r : Model) : Yes (asgn r) (seeds 8441) :=
  moveClause r 8441 (sparseMask 0x1a14b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2703 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed8442 (r : Model) : Yes (asgn r) (seeds 8442) :=
  moveClause r 8442 (sparseMask 0xf214b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2703 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8443 (r : Model) : Yes (asgn r) (seeds 8443) :=
  moveClause r 8443 (sparseMask 0xbb14b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2704 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed8444 (r : Model) : Yes (asgn r) (seeds 8444) :=
  moveClause r 8444 (sparseMask 0x2014b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2704 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed8445 (r : Model) : Yes (asgn r) (seeds 8445) :=
  moveClause r 8445 (sparseMask 0xf614b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2704 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8446 (r : Model) : Yes (asgn r) (seeds 8446) :=
  moveClause r 8446 (sparseMask 0xbf14b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2705 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed8447 (r : Model) : Yes (asgn r) (seeds 8447) :=
  moveClause r 8447 (sparseMask 0x2614b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2705 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed8448 (r : Model) : Yes (asgn r) (seeds 8448) :=
  moveClause r 8448 (sparseMask 0xfa14b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2705 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8449 (r : Model) : Yes (asgn r) (seeds 8449) :=
  moveClause r 8449 (sparseMask 0x2500c000f914ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq2705 r) rfl
  let h1 := pos h (eq97 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq126 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed8452 (r : Model) : Yes (asgn r) (seeds 8452) :=
  moveClause r 8452 (sparseMask 0x2e14bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2706 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed8453 (r : Model) : Yes (asgn r) (seeds 8453) :=
  moveClause r 8453 (sparseMask 0x3814bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2707 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed8454 (r : Model) : Yes (asgn r) (seeds 8454) :=
  moveClause r 8454 (sparseMask 0xea14bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2707 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8455 (r : Model) : Yes (asgn r) (seeds 8455) :=
  moveClause r 8455 (sparseMask 0xb314bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2708 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed8456 (r : Model) : Yes (asgn r) (seeds 8456) :=
  moveClause r 8456 (sparseMask 0x4214bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2708 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed8457 (r : Model) : Yes (asgn r) (seeds 8457) :=
  moveClause r 8457 (sparseMask 0xee14bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2708 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8458 (r : Model) : Yes (asgn r) (seeds 8458) :=
  moveClause r 8458 (sparseMask 0xb714c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2709 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed8459 (r : Model) : Yes (asgn r) (seeds 8459) :=
  moveClause r 8459 (sparseMask 0x4c14c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2709 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

end ElevenFiveSAT
