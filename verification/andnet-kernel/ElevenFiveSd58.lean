import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed10440 (r : Model) : Yes (asgn r) (seeds 10440) :=
  moveClause r 10440 (sparseMask 0x8198d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3421 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed10441 (r : Model) : Yes (asgn r) (seeds 10441) :=
  moveClause r 10441 (sparseMask 0x14198f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3422 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed10442 (r : Model) : Yes (asgn r) (seeds 10442) :=
  moveClause r 10442 (sparseMask 0x1a1991) (by decide +kernel) fun h =>
  let h0 := neg h (eq3423 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed10443 (r : Model) : Yes (asgn r) (seeds 10443) :=
  moveClause r 10443 (sparseMask 0x1b71993) (by decide +kernel) fun h =>
  let h0 := neg h (eq3424 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed10444 (r : Model) : Yes (asgn r) (seeds 10444) :=
  moveClause r 10444 (sparseMask 0x1581993) (by decide +kernel) fun h =>
  let h0 := neg h (eq3424 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10447 (r : Model) : Yes (asgn r) (seeds 10447) :=
  moveClause r 10447 (sparseMask 0x2f703d306f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq893 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq381 r) rfl
  r.q.triangle 6 9 2 h0 h1 h2

theorem seed10449 (r : Model) : Yes (asgn r) (seeds 10449) :=
  moveClause r 10449 (sparseMask 0x8c1995) (by decide +kernel) fun h =>
  let h0 := neg h (eq3429 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed10450 (r : Model) : Yes (asgn r) (seeds 10450) :=
  moveClause r 10450 (sparseMask 0x941997) (by decide +kernel) fun h =>
  let h0 := neg h (eq3430 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed10451 (r : Model) : Yes (asgn r) (seeds 10451) :=
  moveClause r 10451 (sparseMask 0x14c1997) (by decide +kernel) fun h =>
  let h0 := neg h (eq3430 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10452 (r : Model) : Yes (asgn r) (seeds 10452) :=
  moveClause r 10452 (sparseMask 0x1991999) (by decide +kernel) fun h =>
  let h0 := neg h (eq3431 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed10453 (r : Model) : Yes (asgn r) (seeds 10453) :=
  moveClause r 10453 (sparseMask 0x1501999) (by decide +kernel) fun h =>
  let h0 := neg h (eq3431 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10454 (r : Model) : Yes (asgn r) (seeds 10454) :=
  moveClause r 10454 (sparseMask 0xa0199b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3432 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed10455 (r : Model) : Yes (asgn r) (seeds 10455) :=
  moveClause r 10455 (sparseMask 0x158199b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3432 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10458 (r : Model) : Yes (asgn r) (seeds 10458) :=
  moveClause r 10458 (sparseMask 0xc6199d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3433 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed10459 (r : Model) : Yes (asgn r) (seeds 10459) :=
  moveClause r 10459 (sparseMask 0x14c199f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3434 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10460 (r : Model) : Yes (asgn r) (seeds 10460) :=
  moveClause r 10460 (sparseMask 0x15019a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3435 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10461 (r : Model) : Yes (asgn r) (seeds 10461) :=
  moveClause r 10461 (sparseMask 0xda19a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3436 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed10462 (r : Model) : Yes (asgn r) (seeds 10462) :=
  moveClause r 10462 (sparseMask 0x15819a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3436 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10464 (r : Model) : Yes (asgn r) (seeds 10464) :=
  moveClause r 10464 (sparseMask 0x50d05dd06f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq893 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq648 r) rfl
  r.q.triangle 6 9 4 h0 h1 h2

theorem seed10466 (r : Model) : Yes (asgn r) (seeds 10466) :=
  moveClause r 10466 (sparseMask 0x11c19a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3437 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed10467 (r : Model) : Yes (asgn r) (seeds 10467) :=
  moveClause r 10467 (sparseMask 0x10819a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3438 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed10468 (r : Model) : Yes (asgn r) (seeds 10468) :=
  moveClause r 10468 (sparseMask 0x14c19a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3438 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10469 (r : Model) : Yes (asgn r) (seeds 10469) :=
  moveClause r 10469 (sparseMask 0x10c19a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3439 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed10470 (r : Model) : Yes (asgn r) (seeds 10470) :=
  moveClause r 10470 (sparseMask 0x15019a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3439 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10471 (r : Model) : Yes (asgn r) (seeds 10471) :=
  moveClause r 10471 (sparseMask 0x1b719ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq3440 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed10472 (r : Model) : Yes (asgn r) (seeds 10472) :=
  moveClause r 10472 (sparseMask 0x11419ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq3440 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed10475 (r : Model) : Yes (asgn r) (seeds 10475) :=
  moveClause r 10475 (sparseMask 0x14c19ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq3441 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10476 (r : Model) : Yes (asgn r) (seeds 10476) :=
  moveClause r 10476 (sparseMask 0x13a19af) (by decide +kernel) fun h =>
  let h0 := neg h (eq3442 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed10477 (r : Model) : Yes (asgn r) (seeds 10477) :=
  moveClause r 10477 (sparseMask 0x14219b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3443 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed10480 (r : Model) : Yes (asgn r) (seeds 10480) :=
  moveClause r 10480 (sparseMask 0x18419b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3444 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed10481 (r : Model) : Yes (asgn r) (seeds 10481) :=
  moveClause r 10481 (sparseMask 0x18c19b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3445 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed10484 (r : Model) : Yes (asgn r) (seeds 10484) :=
  moveClause r 10484 (sparseMask 0x15819b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3446 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed10487 (r : Model) : Yes (asgn r) (seeds 10487) :=
  moveClause r 10487 (sparseMask 0x6f7079f090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq893 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq977 r) rfl
  r.q.triangle 6 9 10 h0 h1 h2

theorem seed10490 (r : Model) : Yes (asgn r) (seeds 10490) :=
  moveClause r 10490 (sparseMask 0x1e302d506fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq896 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq243 r) rfl
  r.q.triangle 6 10 1 h0 h1 h2

theorem seed10492 (r : Model) : Yes (asgn r) (seeds 10492) :=
  moveClause r 10492 (sparseMask 0x2e19b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3451 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed10493 (r : Model) : Yes (asgn r) (seeds 10493) :=
  moveClause r 10493 (sparseMask 0x17d19bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3452 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed10494 (r : Model) : Yes (asgn r) (seeds 10494) :=
  moveClause r 10494 (sparseMask 0x14c19bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3452 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10495 (r : Model) : Yes (asgn r) (seeds 10495) :=
  moveClause r 10495 (sparseMask 0x15019bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3453 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10496 (r : Model) : Yes (asgn r) (seeds 10496) :=
  moveClause r 10496 (sparseMask 0x5619bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3454 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed10497 (r : Model) : Yes (asgn r) (seeds 10497) :=
  moveClause r 10497 (sparseMask 0x15419bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3454 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10500 (r : Model) : Yes (asgn r) (seeds 10500) :=
  moveClause r 10500 (sparseMask 0x8c19c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3455 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed10501 (r : Model) : Yes (asgn r) (seeds 10501) :=
  moveClause r 10501 (sparseMask 0x11c19c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3455 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed10502 (r : Model) : Yes (asgn r) (seeds 10502) :=
  moveClause r 10502 (sparseMask 0x9419c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3456 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed10503 (r : Model) : Yes (asgn r) (seeds 10503) :=
  moveClause r 10503 (sparseMask 0x14c19c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3456 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10504 (r : Model) : Yes (asgn r) (seeds 10504) :=
  moveClause r 10504 (sparseMask 0x19d19c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3457 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed10505 (r : Model) : Yes (asgn r) (seeds 10505) :=
  moveClause r 10505 (sparseMask 0x15019c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3457 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10506 (r : Model) : Yes (asgn r) (seeds 10506) :=
  moveClause r 10506 (sparseMask 0x15419c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3458 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10509 (r : Model) : Yes (asgn r) (seeds 10509) :=
  moveClause r 10509 (sparseMask 0xc619c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3459 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed10510 (r : Model) : Yes (asgn r) (seeds 10510) :=
  moveClause r 10510 (sparseMask 0x14c19cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3460 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10511 (r : Model) : Yes (asgn r) (seeds 10511) :=
  moveClause r 10511 (sparseMask 0x15019cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3461 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10512 (r : Model) : Yes (asgn r) (seeds 10512) :=
  moveClause r 10512 (sparseMask 0xd619cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3462 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed10514 (r : Model) : Yes (asgn r) (seeds 10514) :=
  moveClause r 10514 (sparseMask 0x50d05ed06fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq896 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq648 r) rfl
  r.q.triangle 6 10 4 h0 h1 h2

theorem seed10516 (r : Model) : Yes (asgn r) (seeds 10516) :=
  moveClause r 10516 (sparseMask 0x11c19d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3463 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed10517 (r : Model) : Yes (asgn r) (seeds 10517) :=
  moveClause r 10517 (sparseMask 0x14c19d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3464 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10518 (r : Model) : Yes (asgn r) (seeds 10518) :=
  moveClause r 10518 (sparseMask 0x10c19d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3465 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed10519 (r : Model) : Yes (asgn r) (seeds 10519) :=
  moveClause r 10519 (sparseMask 0x15019d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3465 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10520 (r : Model) : Yes (asgn r) (seeds 10520) :=
  moveClause r 10520 (sparseMask 0x11019d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3466 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed10521 (r : Model) : Yes (asgn r) (seeds 10521) :=
  moveClause r 10521 (sparseMask 0x15419d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3466 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10524 (r : Model) : Yes (asgn r) (seeds 10524) :=
  moveClause r 10524 (sparseMask 0x6fd07710857) (by decide +kernel) fun h =>
  let h0 := neg h (eq896 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq954 r) rfl
  r.q.triangle 6 10 7 h0 h1 h2

theorem seed10526 (r : Model) : Yes (asgn r) (seeds 10526) :=
  moveClause r 10526 (sparseMask 0x15019d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3470 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.1

theorem seed10527 (r : Model) : Yes (asgn r) (seeds 10527) :=
  moveClause r 10527 (sparseMask 0x15419db) (by decide +kernel) fun h =>
  let h0 := neg h (eq3471 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.1

theorem seed10530 (r : Model) : Yes (asgn r) (seeds 10530) :=
  moveClause r 10530 (sparseMask 0x6fd078308f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq896 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq963 r) rfl
  r.q.triangle 6 10 8 h0 h1 h2

theorem seed10532 (r : Model) : Yes (asgn r) (seeds 10532) :=
  moveClause r 10532 (sparseMask 0x1a419dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3472 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed10535 (r : Model) : Yes (asgn r) (seeds 10535) :=
  moveClause r 10535 (sparseMask 0x6fd0793096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq896 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq971 r) rfl
  r.q.triangle 6 10 9 h0 h1 h2

theorem seed10539 (r : Model) : Yes (asgn r) (seeds 10539) :=
  moveClause r 10539 (sparseMask 0x50013029b) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq335 r) rfl
  let h2 := neg h (eq4 r) rfl
  r.q.route 7 0 1 h0 h1 h2

theorem seed10541 (r : Model) : Yes (asgn r) (seeds 10541) :=
  moveClause r 10541 (sparseMask 0x2e19df) (by decide +kernel) fun h =>
  let h0 := neg h (eq3473 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed10542 (r : Model) : Yes (asgn r) (seeds 10542) :=
  moveClause r 10542 (sparseMask 0x3819e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3474 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed10543 (r : Model) : Yes (asgn r) (seeds 10543) :=
  moveClause r 10543 (sparseMask 0x4d19e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3475 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed10544 (r : Model) : Yes (asgn r) (seeds 10544) :=
  moveClause r 10544 (sparseMask 0x4c19e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3475 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed10545 (r : Model) : Yes (asgn r) (seeds 10545) :=
  moveClause r 10545 (sparseMask 0x17619e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3475 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10546 (r : Model) : Yes (asgn r) (seeds 10546) :=
  moveClause r 10546 (sparseMask 0x5719e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3476 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed10547 (r : Model) : Yes (asgn r) (seeds 10547) :=
  moveClause r 10547 (sparseMask 0x5619e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3476 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed10548 (r : Model) : Yes (asgn r) (seeds 10548) :=
  moveClause r 10548 (sparseMask 0x17a19e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3476 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10549 (r : Model) : Yes (asgn r) (seeds 10549) :=
  moveClause r 10549 (sparseMask 0x6019e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3477 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed10550 (r : Model) : Yes (asgn r) (seeds 10550) :=
  moveClause r 10550 (sparseMask 0x17e19e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3477 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10552 (r : Model) : Yes (asgn r) (seeds 10552) :=
  moveClause r 10552 0x1002000000000000000000000040000 (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq62 r) rfl
  let h2 := pos h (eq56 r) rfl
  h2 ((r.q.mono 7 0 2 h0 (swap r 2 7 h1)))

theorem seed10553 (r : Model) : Yes (asgn r) (seeds 10553) :=
  moveClause r 10553 (sparseMask 0x13006f03a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq470 r) rfl
  let h2 := neg h (eq57 r) rfl
  r.q.route 7 0 2 h0 h1 h2

theorem seed10555 (r : Model) : Yes (asgn r) (seeds 10555) :=
  moveClause r 10555 (sparseMask 0x8c19e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3478 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed10556 (r : Model) : Yes (asgn r) (seeds 10556) :=
  moveClause r 10556 (sparseMask 0x9019eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3479 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed10557 (r : Model) : Yes (asgn r) (seeds 10557) :=
  moveClause r 10557 (sparseMask 0x14c19eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3479 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10558 (r : Model) : Yes (asgn r) (seeds 10558) :=
  moveClause r 10558 (sparseMask 0x4d19ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq3480 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed10559 (r : Model) : Yes (asgn r) (seeds 10559) :=
  moveClause r 10559 (sparseMask 0x17619ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq3480 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10560 (r : Model) : Yes (asgn r) (seeds 10560) :=
  moveClause r 10560 (sparseMask 0x9c19ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq3481 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed10561 (r : Model) : Yes (asgn r) (seeds 10561) :=
  moveClause r 10561 (sparseMask 0xa019f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3482 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed10562 (r : Model) : Yes (asgn r) (seeds 10562) :=
  moveClause r 10562 (sparseMask 0x17e19f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3482 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10564 (r : Model) : Yes (asgn r) (seeds 10564) :=
  moveClause r 10564 (sparseMask 0x1300a800b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq91 r) rfl
  let h2 := pos h (eq85 r) rfl
  h2 ((r.q.mono 7 0 3 h0 (swap r 3 7 h1)))

theorem seed10565 (r : Model) : Yes (asgn r) (seeds 10565) :=
  moveClause r 10565 (sparseMask 0x1300a904b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq602 r) rfl
  let h2 := neg h (eq86 r) rfl
  r.q.route 7 0 3 h0 h1 h2

theorem seed10567 (r : Model) : Yes (asgn r) (seeds 10567) :=
  moveClause r 10567 (sparseMask 0x2f19f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3483 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.1 h1

theorem seed10568 (r : Model) : Yes (asgn r) (seeds 10568) :=
  moveClause r 10568 (sparseMask 0xc619f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3483 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed10569 (r : Model) : Yes (asgn r) (seeds 10569) :=
  moveClause r 10569 (sparseMask 0x12019f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3483 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed10570 (r : Model) : Yes (asgn r) (seeds 10570) :=
  moveClause r 10570 (sparseMask 0x3919f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3484 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed10571 (r : Model) : Yes (asgn r) (seeds 10571) :=
  moveClause r 10571 (sparseMask 0xca19f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3484 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed10572 (r : Model) : Yes (asgn r) (seeds 10572) :=
  moveClause r 10572 (sparseMask 0x14c19f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3484 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10573 (r : Model) : Yes (asgn r) (seeds 10573) :=
  moveClause r 10573 (sparseMask 0x4d19f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3485 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed10574 (r : Model) : Yes (asgn r) (seeds 10574) :=
  moveClause r 10574 (sparseMask 0xd219f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3485 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed10575 (r : Model) : Yes (asgn r) (seeds 10575) :=
  moveClause r 10575 (sparseMask 0x17619f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3485 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10576 (r : Model) : Yes (asgn r) (seeds 10576) :=
  moveClause r 10576 (sparseMask 0xd619f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3486 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed10577 (r : Model) : Yes (asgn r) (seeds 10577) :=
  moveClause r 10577 (sparseMask 0x17a19f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3486 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10578 (r : Model) : Yes (asgn r) (seeds 10578) :=
  moveClause r 10578 (sparseMask 0x6119fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3487 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed10579 (r : Model) : Yes (asgn r) (seeds 10579) :=
  moveClause r 10579 (sparseMask 0xda19fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3487 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed10580 (r : Model) : Yes (asgn r) (seeds 10580) :=
  moveClause r 10580 (sparseMask 0x17e19fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3487 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10582 (r : Model) : Yes (asgn r) (seeds 10582) :=
  moveClause r 10582 (sparseMask 0x1300e200ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq120 r) rfl
  let h2 := pos h (eq114 r) rfl
  h2 ((r.q.mono 7 0 4 h0 (swap r 4 7 h1)))

theorem seed10583 (r : Model) : Yes (asgn r) (seeds 10583) :=
  moveClause r 10583 (sparseMask 0x1300e305b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq731 r) rfl
  let h2 := neg h (eq115 r) rfl
  r.q.route 7 0 4 h0 h1 h2

theorem seed10585 (r : Model) : Yes (asgn r) (seeds 10585) :=
  moveClause r 10585 (sparseMask 0x2f19fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3488 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.1 h1

theorem seed10586 (r : Model) : Yes (asgn r) (seeds 10586) :=
  moveClause r 10586 (sparseMask 0x12019fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3488 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed10587 (r : Model) : Yes (asgn r) (seeds 10587) :=
  moveClause r 10587 (sparseMask 0x3919ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3489 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed10588 (r : Model) : Yes (asgn r) (seeds 10588) :=
  moveClause r 10588 (sparseMask 0x10419ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3489 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed10589 (r : Model) : Yes (asgn r) (seeds 10589) :=
  moveClause r 10589 (sparseMask 0x14c19ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3489 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10590 (r : Model) : Yes (asgn r) (seeds 10590) :=
  moveClause r 10590 (sparseMask 0x4d1a01) (by decide +kernel) fun h =>
  let h0 := neg h (eq3490 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed10591 (r : Model) : Yes (asgn r) (seeds 10591) :=
  moveClause r 10591 (sparseMask 0x10c1a01) (by decide +kernel) fun h =>
  let h0 := neg h (eq3490 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed10592 (r : Model) : Yes (asgn r) (seeds 10592) :=
  moveClause r 10592 (sparseMask 0x1761a01) (by decide +kernel) fun h =>
  let h0 := neg h (eq3490 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10593 (r : Model) : Yes (asgn r) (seeds 10593) :=
  moveClause r 10593 (sparseMask 0x1101a03) (by decide +kernel) fun h =>
  let h0 := neg h (eq3491 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed10594 (r : Model) : Yes (asgn r) (seeds 10594) :=
  moveClause r 10594 (sparseMask 0x17a1a03) (by decide +kernel) fun h =>
  let h0 := neg h (eq3491 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10595 (r : Model) : Yes (asgn r) (seeds 10595) :=
  moveClause r 10595 (sparseMask 0x1141a05) (by decide +kernel) fun h =>
  let h0 := neg h (eq3492 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed10596 (r : Model) : Yes (asgn r) (seeds 10596) :=
  moveClause r 10596 (sparseMask 0x17e1a05) (by decide +kernel) fun h =>
  let h0 := neg h (eq3492 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10598 (r : Model) : Yes (asgn r) (seeds 10598) :=
  moveClause r 10598 (sparseMask 0x130030011f) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq145 r) rfl
  let h2 := pos h (eq25 r) rfl
  h2 ((r.q.mono 7 0 5 h0 (swap r 5 7 h1)))

theorem seed10599 (r : Model) : Yes (asgn r) (seeds 10599) :=
  moveClause r 10599 (sparseMask 0x130119069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq848 r) rfl
  let h2 := neg h (eq142 r) rfl
  r.q.route 7 0 5 h0 h1 h2

theorem seed10601 (r : Model) : Yes (asgn r) (seeds 10601) :=
  moveClause r 10601 (sparseMask 0x391a07) (by decide +kernel) fun h =>
  let h0 := neg h (eq3493 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed10602 (r : Model) : Yes (asgn r) (seeds 10602) :=
  moveClause r 10602 (sparseMask 0x1321a07) (by decide +kernel) fun h =>
  let h0 := neg h (eq3493 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed10603 (r : Model) : Yes (asgn r) (seeds 10603) :=
  moveClause r 10603 (sparseMask 0x14c1a07) (by decide +kernel) fun h =>
  let h0 := neg h (eq3493 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10604 (r : Model) : Yes (asgn r) (seeds 10604) :=
  moveClause r 10604 (sparseMask 0x4d1a09) (by decide +kernel) fun h =>
  let h0 := neg h (eq3494 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed10605 (r : Model) : Yes (asgn r) (seeds 10605) :=
  moveClause r 10605 (sparseMask 0x13a1a09) (by decide +kernel) fun h =>
  let h0 := neg h (eq3494 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed10606 (r : Model) : Yes (asgn r) (seeds 10606) :=
  moveClause r 10606 (sparseMask 0x1761a09) (by decide +kernel) fun h =>
  let h0 := neg h (eq3494 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10607 (r : Model) : Yes (asgn r) (seeds 10607) :=
  moveClause r 10607 (sparseMask 0x571a0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3495 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed10608 (r : Model) : Yes (asgn r) (seeds 10608) :=
  moveClause r 10608 (sparseMask 0x13e1a0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3495 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed10609 (r : Model) : Yes (asgn r) (seeds 10609) :=
  moveClause r 10609 (sparseMask 0x17a1a0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3495 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10610 (r : Model) : Yes (asgn r) (seeds 10610) :=
  moveClause r 10610 (sparseMask 0x1421a0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3496 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed10611 (r : Model) : Yes (asgn r) (seeds 10611) :=
  moveClause r 10611 (sparseMask 0x17e1a0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3496 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10613 (r : Model) : Yes (asgn r) (seeds 10613) :=
  moveClause r 10613 (sparseMask 0x13003a014b) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq167 r) rfl
  let h2 := pos h (eq30 r) rfl
  h2 ((r.q.mono 7 0 6 h0 (swap r 6 7 h1)))

theorem seed10614 (r : Model) : Yes (asgn r) (seeds 10614) :=
  moveClause r 10614 (sparseMask 0x1301470771) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq954 r) rfl
  let h2 := neg h (eq165 r) rfl
  r.q.route 7 0 6 h0 h1 h2

theorem seed10616 (r : Model) : Yes (asgn r) (seeds 10616) :=
  moveClause r 10616 (sparseMask 0x4d1a0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3497 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed10617 (r : Model) : Yes (asgn r) (seeds 10617) :=
  moveClause r 10617 (sparseMask 0x1621a0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3497 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.1

theorem seed10618 (r : Model) : Yes (asgn r) (seeds 10618) :=
  moveClause r 10618 (sparseMask 0x1761a0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3497 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10619 (r : Model) : Yes (asgn r) (seeds 10619) :=
  moveClause r 10619 (sparseMask 0x571a11) (by decide +kernel) fun h =>
  let h0 := neg h (eq3498 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

end ElevenFiveSAT
