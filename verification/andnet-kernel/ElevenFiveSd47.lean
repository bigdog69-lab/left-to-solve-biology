import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed8460 (r : Model) : Yes (asgn r) (seeds 8460) :=
  moveClause r 8460 (sparseMask 0xf214c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2709 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8461 (r : Model) : Yes (asgn r) (seeds 8461) :=
  moveClause r 8461 (sparseMask 0xbb14c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2710 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed8462 (r : Model) : Yes (asgn r) (seeds 8462) :=
  moveClause r 8462 (sparseMask 0x5614c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2710 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed8463 (r : Model) : Yes (asgn r) (seeds 8463) :=
  moveClause r 8463 (sparseMask 0xf614c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2710 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8464 (r : Model) : Yes (asgn r) (seeds 8464) :=
  moveClause r 8464 (sparseMask 0xbf14c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2711 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed8465 (r : Model) : Yes (asgn r) (seeds 8465) :=
  moveClause r 8465 (sparseMask 0x6014c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2711 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed8466 (r : Model) : Yes (asgn r) (seeds 8466) :=
  moveClause r 8466 (sparseMask 0xfa14c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2711 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8468 (r : Model) : Yes (asgn r) (seeds 8468) :=
  moveClause r 8468 (sparseMask 0x33703550461) (by decide +kernel) fun h =>
  let h0 := neg h (eq562 r) rfl
  let h1 := neg h (eq413 r) rfl
  let h2 := neg h (eq428 r) rfl
  r.q.triangle 4 3 2 h0 h1 h2

theorem seed8470 (r : Model) : Yes (asgn r) (seeds 8470) :=
  moveClause r 8470 (sparseMask 0x8c14c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2712 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed8471 (r : Model) : Yes (asgn r) (seeds 8471) :=
  moveClause r 8471 (sparseMask 0x9014c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2713 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed8472 (r : Model) : Yes (asgn r) (seeds 8472) :=
  moveClause r 8472 (sparseMask 0xea14c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2713 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8473 (r : Model) : Yes (asgn r) (seeds 8473) :=
  moveClause r 8473 (sparseMask 0x9414cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2714 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed8474 (r : Model) : Yes (asgn r) (seeds 8474) :=
  moveClause r 8474 (sparseMask 0xee14cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2714 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8475 (r : Model) : Yes (asgn r) (seeds 8475) :=
  moveClause r 8475 (sparseMask 0xb714cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2715 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed8476 (r : Model) : Yes (asgn r) (seeds 8476) :=
  moveClause r 8476 (sparseMask 0x9814cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2715 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed8477 (r : Model) : Yes (asgn r) (seeds 8477) :=
  moveClause r 8477 (sparseMask 0xf214cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2715 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8478 (r : Model) : Yes (asgn r) (seeds 8478) :=
  moveClause r 8478 (sparseMask 0xbb14cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2716 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed8479 (r : Model) : Yes (asgn r) (seeds 8479) :=
  moveClause r 8479 (sparseMask 0x9c14cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2716 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed8480 (r : Model) : Yes (asgn r) (seeds 8480) :=
  moveClause r 8480 (sparseMask 0xf614cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2716 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8481 (r : Model) : Yes (asgn r) (seeds 8481) :=
  moveClause r 8481 (sparseMask 0xbf14d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2717 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed8482 (r : Model) : Yes (asgn r) (seeds 8482) :=
  moveClause r 8482 (sparseMask 0xa014d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2717 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed8483 (r : Model) : Yes (asgn r) (seeds 8483) :=
  moveClause r 8483 (sparseMask 0xfa14d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2717 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8485 (r : Model) : Yes (asgn r) (seeds 8485) :=
  moveClause r 8485 (sparseMask 0x3ff04610581) (by decide +kernel) fun h =>
  let h0 := neg h (eq562 r) rfl
  let h1 := neg h (eq513 r) rfl
  let h2 := neg h (eq706 r) rfl
  r.q.triangle 4 3 5 h0 h1 h2

theorem seed8487 (r : Model) : Yes (asgn r) (seeds 8487) :=
  moveClause r 8487 (sparseMask 0xaf14d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2718 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed8488 (r : Model) : Yes (asgn r) (seeds 8488) :=
  moveClause r 8488 (sparseMask 0xea14d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2718 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.1

theorem seed8489 (r : Model) : Yes (asgn r) (seeds 8489) :=
  moveClause r 8489 (sparseMask 0xb314d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2719 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed8490 (r : Model) : Yes (asgn r) (seeds 8490) :=
  moveClause r 8490 (sparseMask 0xee14d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2719 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.1

theorem seed8491 (r : Model) : Yes (asgn r) (seeds 8491) :=
  moveClause r 8491 (sparseMask 0xf214d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2720 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8492 (r : Model) : Yes (asgn r) (seeds 8492) :=
  moveClause r 8492 (sparseMask 0x13a14d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2720 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed8493 (r : Model) : Yes (asgn r) (seeds 8493) :=
  moveClause r 8493 (sparseMask 0xf614d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2721 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8494 (r : Model) : Yes (asgn r) (seeds 8494) :=
  moveClause r 8494 (sparseMask 0x13e14d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2721 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed8495 (r : Model) : Yes (asgn r) (seeds 8495) :=
  moveClause r 8495 (sparseMask 0xfa14db) (by decide +kernel) fun h =>
  let h0 := neg h (eq2722 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8497 (r : Model) : Yes (asgn r) (seeds 8497) :=
  moveClause r 8497 (sparseMask 0x4050461059b) (by decide +kernel) fun h =>
  let h0 := neg h (eq562 r) rfl
  let h1 := neg h (eq516 r) rfl
  let h2 := neg h (eq719 r) rfl
  r.q.triangle 4 3 6 h0 h1 h2

theorem seed8499 (r : Model) : Yes (asgn r) (seeds 8499) :=
  moveClause r 8499 (sparseMask 0xb314dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2723 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed8500 (r : Model) : Yes (asgn r) (seeds 8500) :=
  moveClause r 8500 (sparseMask 0xee14dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2723 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.1

theorem seed8501 (r : Model) : Yes (asgn r) (seeds 8501) :=
  moveClause r 8501 (sparseMask 0x15e14dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2723 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed8502 (r : Model) : Yes (asgn r) (seeds 8502) :=
  moveClause r 8502 (sparseMask 0xf214df) (by decide +kernel) fun h =>
  let h0 := neg h (eq2724 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8503 (r : Model) : Yes (asgn r) (seeds 8503) :=
  moveClause r 8503 (sparseMask 0x16214df) (by decide +kernel) fun h =>
  let h0 := neg h (eq2724 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed8504 (r : Model) : Yes (asgn r) (seeds 8504) :=
  moveClause r 8504 (sparseMask 0xf614e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2725 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8505 (r : Model) : Yes (asgn r) (seeds 8505) :=
  moveClause r 8505 (sparseMask 0x16614e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2725 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed8506 (r : Model) : Yes (asgn r) (seeds 8506) :=
  moveClause r 8506 (sparseMask 0xbf14e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2726 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed8507 (r : Model) : Yes (asgn r) (seeds 8507) :=
  moveClause r 8507 (sparseMask 0xfa14e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2726 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8508 (r : Model) : Yes (asgn r) (seeds 8508) :=
  moveClause r 8508 (sparseMask 0x16a14e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2726 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed8510 (r : Model) : Yes (asgn r) (seeds 8510) :=
  moveClause r 8510 (sparseMask 0x40b046105b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq562 r) rfl
  let h1 := neg h (eq519 r) rfl
  let h2 := neg h (eq731 r) rfl
  r.q.triangle 4 3 7 h0 h1 h2

theorem seed8512 (r : Model) : Yes (asgn r) (seeds 8512) :=
  moveClause r 8512 (sparseMask 0xb714e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2727 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed8513 (r : Model) : Yes (asgn r) (seeds 8513) :=
  moveClause r 8513 (sparseMask 0xf214e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2727 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8514 (r : Model) : Yes (asgn r) (seeds 8514) :=
  moveClause r 8514 (sparseMask 0x18414e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2727 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed8515 (r : Model) : Yes (asgn r) (seeds 8515) :=
  moveClause r 8515 (sparseMask 0xbb14e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2728 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed8516 (r : Model) : Yes (asgn r) (seeds 8516) :=
  moveClause r 8516 (sparseMask 0xf614e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2728 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8517 (r : Model) : Yes (asgn r) (seeds 8517) :=
  moveClause r 8517 (sparseMask 0x18814e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2728 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed8518 (r : Model) : Yes (asgn r) (seeds 8518) :=
  moveClause r 8518 (sparseMask 0xbf14e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2729 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed8519 (r : Model) : Yes (asgn r) (seeds 8519) :=
  moveClause r 8519 (sparseMask 0xfa14e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2729 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8520 (r : Model) : Yes (asgn r) (seeds 8520) :=
  moveClause r 8520 (sparseMask 0x18c14e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2729 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed8522 (r : Model) : Yes (asgn r) (seeds 8522) :=
  moveClause r 8522 (sparseMask 0x411046105c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq562 r) rfl
  let h1 := neg h (eq522 r) rfl
  let h2 := neg h (eq742 r) rfl
  r.q.triangle 4 3 8 h0 h1 h2

theorem seed8524 (r : Model) : Yes (asgn r) (seeds 8524) :=
  moveClause r 8524 (sparseMask 0xbb14eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2730 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed8525 (r : Model) : Yes (asgn r) (seeds 8525) :=
  moveClause r 8525 (sparseMask 0xf614eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2730 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8526 (r : Model) : Yes (asgn r) (seeds 8526) :=
  moveClause r 8526 (sparseMask 0x1a414eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2730 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed8527 (r : Model) : Yes (asgn r) (seeds 8527) :=
  moveClause r 8527 (sparseMask 0xbf14ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2731 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed8528 (r : Model) : Yes (asgn r) (seeds 8528) :=
  moveClause r 8528 (sparseMask 0xfa14ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2731 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8529 (r : Model) : Yes (asgn r) (seeds 8529) :=
  moveClause r 8529 (sparseMask 0x1a814ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2731 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed8531 (r : Model) : Yes (asgn r) (seeds 8531) :=
  moveClause r 8531 (sparseMask 0x417046105dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq562 r) rfl
  let h1 := neg h (eq525 r) rfl
  let h2 := neg h (eq752 r) rfl
  r.q.triangle 4 3 9 h0 h1 h2

theorem seed8533 (r : Model) : Yes (asgn r) (seeds 8533) :=
  moveClause r 8533 (sparseMask 0xbf14ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq2732 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed8534 (r : Model) : Yes (asgn r) (seeds 8534) :=
  moveClause r 8534 (sparseMask 0xfa14ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq2732 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8535 (r : Model) : Yes (asgn r) (seeds 8535) :=
  moveClause r 8535 (sparseMask 0x1be14ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq2732 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed8537 (r : Model) : Yes (asgn r) (seeds 8537) :=
  moveClause r 8537 (sparseMask 0x41d046105ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq562 r) rfl
  let h1 := neg h (eq528 r) rfl
  let h2 := neg h (eq760 r) rfl
  r.q.triangle 4 3 10 h0 h1 h2

theorem seed8540 (r : Model) : Yes (asgn r) (seeds 8540) :=
  moveClause r 8540 (sparseMask 0xdf01190507) (by decide +kernel) fun h =>
  let h0 := neg h (eq645 r) rfl
  let h1 := neg h (eq142 r) rfl
  let h2 := neg h (eq113 r) rfl
  r.q.triangle 4 5 0 h0 h1 h2

theorem seed8542 (r : Model) : Yes (asgn r) (seeds 8542) :=
  moveClause r 8542 (sparseMask 0xe14f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2733 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed8543 (r : Model) : Yes (asgn r) (seeds 8543) :=
  moveClause r 8543 (sparseMask 0xea14f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2733 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8544 (r : Model) : Yes (asgn r) (seeds 8544) :=
  moveClause r 8544 (sparseMask 0x1414f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2734 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed8545 (r : Model) : Yes (asgn r) (seeds 8545) :=
  moveClause r 8545 (sparseMask 0xee14f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2734 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8546 (r : Model) : Yes (asgn r) (seeds 8546) :=
  moveClause r 8546 (sparseMask 0x1a14f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2735 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed8547 (r : Model) : Yes (asgn r) (seeds 8547) :=
  moveClause r 8547 (sparseMask 0xf214f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2735 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8548 (r : Model) : Yes (asgn r) (seeds 8548) :=
  moveClause r 8548 (sparseMask 0xf614f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2736 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8549 (r : Model) : Yes (asgn r) (seeds 8549) :=
  moveClause r 8549 (sparseMask 0xfa14f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2737 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8551 (r : Model) : Yes (asgn r) (seeds 8551) :=
  moveClause r 8551 (sparseMask 0x24702690507) (by decide +kernel) fun h =>
  let h0 := neg h (eq645 r) rfl
  let h1 := neg h (eq310 r) rfl
  let h2 := neg h (eq293 r) rfl
  r.q.triangle 4 5 1 h0 h1 h2

theorem seed8553 (r : Model) : Yes (asgn r) (seeds 8553) :=
  moveClause r 8553 (sparseMask 0x3814fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2738 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed8554 (r : Model) : Yes (asgn r) (seeds 8554) :=
  moveClause r 8554 (sparseMask 0xea14fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2738 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8555 (r : Model) : Yes (asgn r) (seeds 8555) :=
  moveClause r 8555 (sparseMask 0x4214fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2739 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed8556 (r : Model) : Yes (asgn r) (seeds 8556) :=
  moveClause r 8556 (sparseMask 0xee14fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2739 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8557 (r : Model) : Yes (asgn r) (seeds 8557) :=
  moveClause r 8557 (sparseMask 0x12314ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2740 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed8558 (r : Model) : Yes (asgn r) (seeds 8558) :=
  moveClause r 8558 (sparseMask 0x4c14ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2740 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed8559 (r : Model) : Yes (asgn r) (seeds 8559) :=
  moveClause r 8559 (sparseMask 0xf214ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2740 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8560 (r : Model) : Yes (asgn r) (seeds 8560) :=
  moveClause r 8560 (sparseMask 0x1271501) (by decide +kernel) fun h =>
  let h0 := neg h (eq2741 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed8561 (r : Model) : Yes (asgn r) (seeds 8561) :=
  moveClause r 8561 (sparseMask 0x561501) (by decide +kernel) fun h =>
  let h0 := neg h (eq2741 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed8562 (r : Model) : Yes (asgn r) (seeds 8562) :=
  moveClause r 8562 (sparseMask 0xf61501) (by decide +kernel) fun h =>
  let h0 := neg h (eq2741 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8563 (r : Model) : Yes (asgn r) (seeds 8563) :=
  moveClause r 8563 (sparseMask 0x601503) (by decide +kernel) fun h =>
  let h0 := neg h (eq2742 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed8564 (r : Model) : Yes (asgn r) (seeds 8564) :=
  moveClause r 8564 (sparseMask 0xfa1503) (by decide +kernel) fun h =>
  let h0 := neg h (eq2742 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8566 (r : Model) : Yes (asgn r) (seeds 8566) :=
  moveClause r 8566 (sparseMask 0x45d047f0507) (by decide +kernel) fun h =>
  let h0 := neg h (eq645 r) rfl
  let h1 := neg h (eq577 r) rfl
  let h2 := neg h (eq560 r) rfl
  r.q.triangle 4 5 3 h0 h1 h2

theorem seed8568 (r : Model) : Yes (asgn r) (seeds 8568) :=
  moveClause r 8568 (sparseMask 0xea1505) (by decide +kernel) fun h =>
  let h0 := neg h (eq2748 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8569 (r : Model) : Yes (asgn r) (seeds 8569) :=
  moveClause r 8569 (sparseMask 0xee1507) (by decide +kernel) fun h =>
  let h0 := neg h (eq2749 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8570 (r : Model) : Yes (asgn r) (seeds 8570) :=
  moveClause r 8570 (sparseMask 0xf21509) (by decide +kernel) fun h =>
  let h0 := neg h (eq2750 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8571 (r : Model) : Yes (asgn r) (seeds 8571) :=
  moveClause r 8571 (sparseMask 0xf6150b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2751 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8572 (r : Model) : Yes (asgn r) (seeds 8572) :=
  moveClause r 8572 (sparseMask 0xfa150d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2752 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8574 (r : Model) : Yes (asgn r) (seeds 8574) :=
  moveClause r 8574 (sparseMask 0x507059b0607) (by decide +kernel) fun h =>
  let h0 := neg h (eq645 r) rfl
  let h1 := neg h (eq773 r) rfl
  let h2 := neg h (eq719 r) rfl
  r.q.triangle 4 5 6 h0 h1 h2

theorem seed8576 (r : Model) : Yes (asgn r) (seeds 8576) :=
  moveClause r 8576 (sparseMask 0x11f150f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2753 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed8577 (r : Model) : Yes (asgn r) (seeds 8577) :=
  moveClause r 8577 (sparseMask 0xf21511) (by decide +kernel) fun h =>
  let h0 := neg h (eq2754 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8578 (r : Model) : Yes (asgn r) (seeds 8578) :=
  moveClause r 8578 (sparseMask 0xf61513) (by decide +kernel) fun h =>
  let h0 := neg h (eq2755 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8579 (r : Model) : Yes (asgn r) (seeds 8579) :=
  moveClause r 8579 (sparseMask 0xfa1515) (by decide +kernel) fun h =>
  let h0 := neg h (eq2756 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8581 (r : Model) : Yes (asgn r) (seeds 8581) :=
  moveClause r 8581 (sparseMask 0x50705b3060d) (by decide +kernel) fun h =>
  let h0 := neg h (eq645 r) rfl
  let h1 := neg h (eq776 r) rfl
  let h2 := neg h (eq731 r) rfl
  r.q.triangle 4 5 7 h0 h1 h2

theorem seed8583 (r : Model) : Yes (asgn r) (seeds 8583) :=
  moveClause r 8583 (sparseMask 0xf21517) (by decide +kernel) fun h =>
  let h0 := neg h (eq2757 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8584 (r : Model) : Yes (asgn r) (seeds 8584) :=
  moveClause r 8584 (sparseMask 0x1841517) (by decide +kernel) fun h =>
  let h0 := neg h (eq2757 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed8585 (r : Model) : Yes (asgn r) (seeds 8585) :=
  moveClause r 8585 (sparseMask 0xf61519) (by decide +kernel) fun h =>
  let h0 := neg h (eq2758 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8586 (r : Model) : Yes (asgn r) (seeds 8586) :=
  moveClause r 8586 (sparseMask 0x1881519) (by decide +kernel) fun h =>
  let h0 := neg h (eq2758 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed8587 (r : Model) : Yes (asgn r) (seeds 8587) :=
  moveClause r 8587 (sparseMask 0xfa151b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2759 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8591 (r : Model) : Yes (asgn r) (seeds 8591) :=
  moveClause r 8591 (sparseMask 0x1a4151d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2760 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed8592 (r : Model) : Yes (asgn r) (seeds 8592) :=
  moveClause r 8592 (sparseMask 0x12b151f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2761 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed8596 (r : Model) : Yes (asgn r) (seeds 8596) :=
  moveClause r 8596 (sparseMask 0xfa1521) (by decide +kernel) fun h =>
  let h0 := neg h (eq2762 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8597 (r : Model) : Yes (asgn r) (seeds 8597) :=
  moveClause r 8597 (sparseMask 0x1be1521) (by decide +kernel) fun h =>
  let h0 := neg h (eq2762 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed8600 (r : Model) : Yes (asgn r) (seeds 8600) :=
  moveClause r 8600 (sparseMask 0x50705ed061f) (by decide +kernel) fun h =>
  let h0 := neg h (eq645 r) rfl
  let h1 := neg h (eq785 r) rfl
  let h2 := neg h (eq760 r) rfl
  r.q.triangle 4 5 10 h0 h1 h2

theorem seed8604 (r : Model) : Yes (asgn r) (seeds 8604) :=
  moveClause r 8604 (sparseMask 0xdf0147050d) (by decide +kernel) fun h =>
  let h0 := neg h (eq648 r) rfl
  let h1 := neg h (eq165 r) rfl
  let h2 := neg h (eq113 r) rfl
  r.q.triangle 4 6 0 h0 h1 h2

theorem seed8606 (r : Model) : Yes (asgn r) (seeds 8606) :=
  moveClause r 8606 (sparseMask 0x81523) (by decide +kernel) fun h =>
  let h0 := neg h (eq2763 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed8607 (r : Model) : Yes (asgn r) (seeds 8607) :=
  moveClause r 8607 (sparseMask 0x141525) (by decide +kernel) fun h =>
  let h0 := neg h (eq2764 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed8608 (r : Model) : Yes (asgn r) (seeds 8608) :=
  moveClause r 8608 (sparseMask 0xee1525) (by decide +kernel) fun h =>
  let h0 := neg h (eq2764 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8609 (r : Model) : Yes (asgn r) (seeds 8609) :=
  moveClause r 8609 (sparseMask 0x1a1527) (by decide +kernel) fun h =>
  let h0 := neg h (eq2765 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed8610 (r : Model) : Yes (asgn r) (seeds 8610) :=
  moveClause r 8610 (sparseMask 0xf21527) (by decide +kernel) fun h =>
  let h0 := neg h (eq2765 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8611 (r : Model) : Yes (asgn r) (seeds 8611) :=
  moveClause r 8611 (sparseMask 0xf61529) (by decide +kernel) fun h =>
  let h0 := neg h (eq2766 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8612 (r : Model) : Yes (asgn r) (seeds 8612) :=
  moveClause r 8612 (sparseMask 0xfa152b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2767 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8614 (r : Model) : Yes (asgn r) (seeds 8614) :=
  moveClause r 8614 (sparseMask 0x2470283050d) (by decide +kernel) fun h =>
  let h0 := neg h (eq648 r) rfl
  let h1 := neg h (eq323 r) rfl
  let h2 := neg h (eq293 r) rfl
  r.q.triangle 4 6 1 h0 h1 h2

theorem seed8616 (r : Model) : Yes (asgn r) (seeds 8616) :=
  moveClause r 8616 (sparseMask 0x2e152d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2768 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed8617 (r : Model) : Yes (asgn r) (seeds 8617) :=
  moveClause r 8617 (sparseMask 0x42152f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2769 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed8618 (r : Model) : Yes (asgn r) (seeds 8618) :=
  moveClause r 8618 (sparseMask 0xee152f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2769 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8619 (r : Model) : Yes (asgn r) (seeds 8619) :=
  moveClause r 8619 (sparseMask 0x14f1531) (by decide +kernel) fun h =>
  let h0 := neg h (eq2770 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed8620 (r : Model) : Yes (asgn r) (seeds 8620) :=
  moveClause r 8620 (sparseMask 0x4c1531) (by decide +kernel) fun h =>
  let h0 := neg h (eq2770 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed8621 (r : Model) : Yes (asgn r) (seeds 8621) :=
  moveClause r 8621 (sparseMask 0xf21531) (by decide +kernel) fun h =>
  let h0 := neg h (eq2770 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8622 (r : Model) : Yes (asgn r) (seeds 8622) :=
  moveClause r 8622 (sparseMask 0x561533) (by decide +kernel) fun h =>
  let h0 := neg h (eq2771 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed8623 (r : Model) : Yes (asgn r) (seeds 8623) :=
  moveClause r 8623 (sparseMask 0xf61533) (by decide +kernel) fun h =>
  let h0 := neg h (eq2771 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8624 (r : Model) : Yes (asgn r) (seeds 8624) :=
  moveClause r 8624 (sparseMask 0x1571535) (by decide +kernel) fun h =>
  let h0 := neg h (eq2772 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed8625 (r : Model) : Yes (asgn r) (seeds 8625) :=
  moveClause r 8625 (sparseMask 0x601535) (by decide +kernel) fun h =>
  let h0 := neg h (eq2772 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed8626 (r : Model) : Yes (asgn r) (seeds 8626) :=
  moveClause r 8626 (sparseMask 0xfa1535) (by decide +kernel) fun h =>
  let h0 := neg h (eq2772 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8628 (r : Model) : Yes (asgn r) (seeds 8628) :=
  moveClause r 8628 (sparseMask 0x3550391050d) (by decide +kernel) fun h =>
  let h0 := neg h (eq648 r) rfl
  let h1 := neg h (eq458 r) rfl
  let h2 := neg h (eq428 r) rfl
  r.q.triangle 4 6 2 h0 h1 h2

theorem seed8630 (r : Model) : Yes (asgn r) (seeds 8630) :=
  moveClause r 8630 (sparseMask 0x8c1537) (by decide +kernel) fun h =>
  let h0 := neg h (eq2773 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed8631 (r : Model) : Yes (asgn r) (seeds 8631) :=
  moveClause r 8631 (sparseMask 0x941539) (by decide +kernel) fun h =>
  let h0 := neg h (eq2774 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed8632 (r : Model) : Yes (asgn r) (seeds 8632) :=
  moveClause r 8632 (sparseMask 0xee1539) (by decide +kernel) fun h =>
  let h0 := neg h (eq2774 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8633 (r : Model) : Yes (asgn r) (seeds 8633) :=
  moveClause r 8633 (sparseMask 0xf2153b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2775 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8634 (r : Model) : Yes (asgn r) (seeds 8634) :=
  moveClause r 8634 (sparseMask 0x9c153d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2776 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed8635 (r : Model) : Yes (asgn r) (seeds 8635) :=
  moveClause r 8635 (sparseMask 0xf6153d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2776 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8636 (r : Model) : Yes (asgn r) (seeds 8636) :=
  moveClause r 8636 (sparseMask 0x157153f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2777 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed8637 (r : Model) : Yes (asgn r) (seeds 8637) :=
  moveClause r 8637 (sparseMask 0xa0153f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2777 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed8639 (r : Model) : Yes (asgn r) (seeds 8639) :=
  moveClause r 8639 (sparseMask 0x45d0499050d) (by decide +kernel) fun h =>
  let h0 := neg h (eq648 r) rfl
  let h1 := neg h (eq590 r) rfl
  let h2 := neg h (eq560 r) rfl
  r.q.triangle 4 6 3 h0 h1 h2

end ElevenFiveSAT
